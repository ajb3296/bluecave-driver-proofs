/-
  Formal verification of custom userspace boot/hotplug/RPS/RPC protocols:
    1. `etc/uci-defaults/99-bluecave-wireless` vs `S10boot` (`/sbin/wifi config`)
    2. `etc/hotplug.d/net/99-fw4-flowtable` (`if_lock` vs `rl_lock` cleanup on signal)
    3. `etc/init.d/grx500-rps` + `99-grx500-rps` + `packet-steering.sh` (IRQ/RPS isolation)
    4. `package/luci-app-temp-status/.../luci.temp-status` (sysfs path confinement)
-/

namespace BlueCaveVerify.UserspaceProtocols

/-! ### 1. `99-bluecave-wireless` Dead on Clean First Boot (`base-files/etc/uci-defaults/99-bluecave-wireless:9`) -/

structure BootWifiState where
  boardJsonExists   : Bool := false
  wirelessNonEmpty  : Bool := false
  wifiEnabled       : Bool := false
  ssidIsBlueCave    : Bool := false
  defaultsScriptDel : Bool := false
  deriving DecidableEq, Repr

/-- Exact boot sequence on ASUS Blue Cave (`CONFIG_WAV500_WIFI=y` built-in):
    1. Preinit `82_config_generate` creates `/etc/board.json`.
    2. `S10boot` (`/etc/init.d/boot:48`) runs `[ -f /etc/board.json ] && /sbin/wifi config`,
       generating `/etc/config/wireless` with `disabled='1'`, `ssid='OpenWrt'`.
    3. `S10boot` (`/etc/init.d/boot:52`) runs `uci_apply_defaults` -> `99-bluecave-wireless`:
       line 9 checks `[ -s /etc/config/wireless ] && exit 0` -> EXITS IMMEDIATELY and is DELETED! -/
theorem bug_99_bluecave_wireless_dead_on_first_boot :
    let s0 : BootWifiState := {}
    -- Step 1: 82_config_generate
    let s1 : BootWifiState := { s0 with boardJsonExists := true }
    -- Step 2: S10boot line 48: /sbin/wifi config (built-in wav500 already registered!)
    let s2 : BootWifiState :=
      if s1.boardJsonExists then { s1 with wirelessNonEmpty := true, wifiEnabled := false, ssidIsBlueCave := false }
      else s1
    -- Step 3: S10boot line 52: 99-bluecave-wireless (`[ -s /etc/config/wireless ] && exit 0`)
    let s3 : BootWifiState :=
      if s2.wirelessNonEmpty then { s2 with defaultsScriptDel := true }
      else { s2 with wirelessNonEmpty := true, wifiEnabled := true, ssidIsBlueCave := true, defaultsScriptDel := true }
    s3.wifiEnabled = false ∧ s3.ssidIsBlueCave = false ∧ s3.defaultsScriptDel = true := by
  decide

/-! ### 2. `99-fw4-flowtable` Permanent `rl_lock` Deadlock on Signal (`base-files/etc/hotplug.d/net/99-fw4-flowtable:27,44`) -/

structure FlowtableLockState where
  ifLockHeld : Bool := false
  rlLockHeld : Bool := false
  deriving DecidableEq, Repr

/-- Exact mirror of `trap 'rmdir "$if_lock" 2>/dev/null' EXIT` (`99-fw4-flowtable:27`):
    when `SIGTERM`/OOM hits while holding both `if_lock` and `rl_lock`, the `EXIT`
    trap removes ONLY `if_lock`, leaving `rl_lock` permanently leaked! -/
def runExitTrapCurrent (s : FlowtableLockState) : FlowtableLockState :=
  { s with ifLockHeld := false } -- rlLockHeld NOT released!

def runExitTrapFixed (_s : FlowtableLockState) : FlowtableLockState :=
  { ifLockHeld := false, rlLockHeld := false }

theorem bug_fw4_flowtable_leaks_rl_lock_on_signal :
    let duringReload : FlowtableLockState := { ifLockHeld := true, rlLockHeld := true }
    let afterSignal  := runExitTrapCurrent duringReload
    afterSignal.ifLockHeld = false ∧ afterSignal.rlLockHeld = true := by
  decide

theorem fixed_fw4_flowtable_releases_all_locks (s : FlowtableLockState) :
    let after := runExitTrapFixed s
    after.ifLockHeld = false ∧ after.rlLockHeld = false := by
  simp [runExitTrapFixed]

/-! ### 3. `grx500-rps` IRQ Virq-Order Inversion & `packet_steering=0` Bypass -/

/-- CPU bitmask helpers (4 VPEs: CPU0=1, CPU1=2, CPU2=4, CPU3=8). -/
def RPS_5G_MASK : UInt8 := 0x0b -- CPU0 | CPU1 | CPU3 (intended to exclude CPU2!)
def RPS_2G_MASK : UInt8 := 0x0a -- CPU1 | CPU3 (intended to exclude CPU0 & CPU2!)

/-- `grx500-rps:35-42` pins the FIRST `wav500` line in `/proc/interrupts` to CPU1 (0x2)
    and the SECOND to CPU2 (0x4). If 5GHz (`pcie1`, GIC 37..44) gets a lower virq than
    2.4GHz (`pcie0`, GIC 128..135), 5GHz IRQ lands on CPU1 (0x2) which OVERLAPS
    `RPS_5G_MASK` (0x0b)! -/
theorem bug_grx500_rps_virq_order_breaks_5ghz_core_isolation :
    let irq5gCpuMaskWhenFirst : UInt8 := 0x02 -- CPU1
    let irq5gCpuMaskWhenSecond : UInt8 := 0x04 -- CPU2
    (irq5gCpuMaskWhenFirst &&& RPS_5G_MASK) ≠ 0 ∧
    (irq5gCpuMaskWhenSecond &&& RPS_5G_MASK) = 0 := by
  decide

/-- HIDDEN BUG 3.2 (`grx500-rps` + `99-grx500-rps` ignore `packet_steering=0`):
    Even when `packet-steering.sh 0` zeroes `rps_cpus`, `grx500-rps` unconditionally
    overwrites it to `0x0b`. -/
def applyPacketSteering (enabled : Bool) : UInt8 := if enabled then RPS_5G_MASK else 0
def applyGrx500RpsCurrent (_enabled : Bool) : UInt8 := RPS_5G_MASK

theorem bug_grx500_rps_ignores_packet_steering_disabled :
    applyPacketSteering false = 0 ∧ applyGrx500RpsCurrent false = 0x0b := by
  decide

/-! ### 4. `luci.temp-status` Sysfs Symlink Path Confinement (`luci.temp-status:178-195`) -/

def startsWithCs (s pre : List Char) : Bool :=
  pre.isPrefixOf s

def containsDotDotCs : List Char → Bool
  | '.' :: '.' :: _ => true
  | _ :: rest       => containsDotDotCs rest
  | []              => false

def splitSlash (cs : List Char) : List (List Char) :=
  let rec go (cur : List Char) : List Char → List (List Char)
    | []      => [cur.reverse]
    | c :: xs => if c == '/' then cur.reverse :: go [] xs else go (c :: cur) xs
  go [] cs

/-- Exact mirror of `luci.temp-status:178-188` check: prefix `/sys/class/hwmon/` or
    `/sys/class/thermal/` AND no `..` substring. -/
def currentRpcPathCheck (p : List Char) : Bool :=
  (startsWithCs p "/sys/class/hwmon/".toList || startsWithCs p "/sys/class/thermal/".toList) &&
  !containsDotDotCs p

/-- Strict allowlist: path must be a direct leaf `temp<N>_input` or `temp` (no `device/` symlink traversal). -/
def isDirectTempLeaf (p : List Char) : Bool :=
  match splitSlash p with
  | [[], s1, s2, s3, hw, leaf] =>
    if s1 == "sys".toList && s2 == "class".toList && s3 == "hwmon".toList then
      startsWithCs hw "hwmon".toList && startsWithCs leaf "temp".toList
    else if s1 == "sys".toList && s2 == "class".toList && s3 == "thermal".toList then
      startsWithCs hw "thermal_zone".toList && leaf == "temp".toList
    else false
  | _ => false

/-- SECURITY BUG 4.1 (`luci.temp-status:178-195`):
    `/sys/class/hwmon/hwmon0/device/uevent` passes `currentRpcPathCheck` (no `..`!)
    yet traverses the `device` symlink outside the temperature-sensor leaf allowlist! -/
theorem bug_luci_temp_status_symlink_escape :
    let escapePath := "/sys/class/hwmon/hwmon0/device/uevent".toList
    let validPath  := "/sys/class/hwmon/hwmon0/temp1_input".toList
    currentRpcPathCheck escapePath = true ∧
    isDirectTempLeaf escapePath = false ∧
    isDirectTempLeaf validPath = true := by
  decide

end BlueCaveVerify.UserspaceProtocols
