/-
  Formal model & exhaustive fault-injection verification of:
    - `target/linux/grx500/base-files/lib/upgrade/platform.sh`
    - `969-ubi-block-bluecave-ab-rootfs.patch`
    - `bluecave-bank-commit`
    - Stock ASUS Blue Cave U-Boot A/B `update_chk` state machine

  Models EVERY failure point during `platform_do_upgrade` and checks whether
  ANY single failure can:
    1. Corrupt the active bank's kernel or rootfs
    2. Leave the router unbootable
    3. Arm `update_chk` to boot the NEW bank even though `platform_do_upgrade`
       reported failure (`nand_do_upgrade_failed`) or left stale `rootfs_data`!
-/

namespace BlueCaveVerify.SysupgradeAB

inductive Bank where
  | A | B
  deriving DecidableEq, Repr

def Bank.other : Bank → Bank
  | .A => .B
  | .B => .A

inductive VolState where
  | missing
  | oldValid
  | partialCorrupt
  | newValid
  deriving DecidableEq, Repr

inductive DataVolState where
  | missing
  | oldStale
  | freshCleanWithCfg
  | freshCleanNoCfg
  deriving DecidableEq, Repr

/-- Stock U-Boot `update_chk` values (0=perm A, 1=trial B->0, 2=perm B, 3=trial A->2). -/
inductive UpdateChk where
  | permA  -- 0
  | trialB -- 1
  | permB  -- 2
  | trialA -- 3
  deriving DecidableEq, Repr

def UpdateChk.nextBootBank : UpdateChk → Bank
  | .permA  => .A
  | .trialA => .A
  | .permB  => .B
  | .trialB => .B

structure FlashState where
  activeBank : Bank
  kernelA    : VolState
  rootfsA    : VolState
  kernelB    : VolState
  rootfsB    : VolState
  rootfsData : DataVolState
  updateChk  : UpdateChk
  deriving DecidableEq, Repr

def FlashState.getKern (s : FlashState) : Bank → VolState
  | .A => s.kernelA
  | .B => s.kernelB

def FlashState.setKern (s : FlashState) (b : Bank) (v : VolState) : FlashState :=
  match b with
  | .A => { s with kernelA := v }
  | .B => { s with kernelB := v }

def FlashState.getRoot (s : FlashState) : Bank → VolState
  | .A => s.rootfsA
  | .B => s.rootfsB

def FlashState.setRoot (s : FlashState) (b : Bank) (v : VolState) : FlashState :=
  match b with
  | .A => { s with rootfsA := v }
  | .B => { s with rootfsB := v }

/-- Fault-injection profile for a single sysupgrade run. -/
structure Faults where
  reclaimDataForSpace : Bool := false -- avail_lebs < need_lebs in bluecave_prepare_ubi
  mkKernFail          : Bool := false
  mkRootFail          : Bool := false
  writeRootFail       : Bool := false
  writeKernFail       : Bool := false
  setenvFail          : Bool := false
  resetRmDataFail     : Bool := false
  resetMkDataFail     : Bool := false
  recoverMkDataFail   : Bool := false
  deriving DecidableEq, Repr

inductive Outcome where
  | upgradeSuccess (s : FlashState)
  | upgradeFailed  (s : FlashState)
  deriving DecidableEq, Repr

def Outcome.state : Outcome → FlashState
  | .upgradeSuccess s => s
  | .upgradeFailed s  => s

/-- Exact mirror of `platform_do_upgrade()` in `platform.sh` lines 208-242. -/
def runCurrentPlatformSh (init : FlashState) (f : Faults) : Outcome :=
  let target := init.activeBank.other
  let nextChk : UpdateChk := match init.activeBank with
    | .B => .trialA  -- 3
    | .A => .trialB  -- 1

  -- 1. bluecave_prepare_ubi: remove inactive bank volumes
  let s1 := (init.setKern target .missing).setRoot target .missing
  let s2 := if f.reclaimDataForSpace then { s1 with rootfsData := .missing } else s1

  -- ubimkvol kernel + rootfs
  if f.mkKernFail then
    recoverOnFail s2 f
  else
    let s3 := s2.setKern target .partialCorrupt
    if f.mkRootFail then
      recoverOnFail s3 f
    else
      let s4 := s3.setRoot target .partialCorrupt
      -- 2. ubiupdatevol rootfs then kernel
      if f.writeRootFail then
        recoverOnFail s4 f
      else
        let s5 := s4.setRoot target .newValid
        if f.writeKernFail then
          recoverOnFail s5 f
        else
          let s6 := s5.setKern target .newValid
          -- 3. fw_setenv update_chk "$next_chk"
          if f.setenvFail then
            recoverOnFail s6 f
          else
            let s7 := { s6 with updateChk := nextChk }
            -- 4. bluecave_reset_rootfs_data "$ubidev"
            if s7.rootfsData != .missing && f.resetRmDataFail then
              recoverOnFail s7 f
            else
              let s8 := { s7 with rootfsData := .missing }
              if f.resetMkDataFail then
                recoverOnFail s8 f
              else
                -- nand_do_upgrade_success restores /tmp/sysupgrade.tgz
                .upgradeSuccess { s8 with rootfsData := .freshCleanWithCfg }
where
  /-- Exact mirror of lines 237-242 of `platform.sh`! -/
  recoverOnFail (s : FlashState) (f : Faults) : Outcome :=
    if s.rootfsData == .missing then
      if f.recoverMkDataFail then .upgradeFailed s
      else .upgradeFailed { s with rootfsData := .freshCleanWithCfg }
    else
      .upgradeFailed s

def initBankA : FlashState := {
  activeBank := .A
  kernelA    := .oldValid
  rootfsA    := .oldValid
  kernelB    := .oldValid
  rootfsB    := .oldValid
  rootfsData := .oldStale
  updateChk  := .permA
}

def initBankB : FlashState := {
  activeBank := .B
  kernelA    := .oldValid
  rootfsA    := .oldValid
  kernelB    := .oldValid
  rootfsB    := .oldValid
  rootfsData := .oldStale
  updateChk  := .permB
}

/-- Theorem 1 (Active bank immutability — PROVEN):
    Across ALL 2^9 = 512 fault combinations on Bank A and Bank B,
    `platform.sh` NEVER modifies or corrupts the currently active bank! -/
theorem active_bank_never_corrupted :
    ∀ (isB r1 r2 r3 r4 r5 r6 r7 r8 r9 : Bool),
      let init := if isB then initBankB else initBankA
      let f : Faults := {
        reclaimDataForSpace := r1, mkKernFail := r2, mkRootFail := r3,
        writeRootFail := r4, writeKernFail := r5, setenvFail := r6,
        resetRmDataFail := r7, resetMkDataFail := r8, recoverMkDataFail := r9
      }
      let out := (runCurrentPlatformSh init f).state
      out.getKern init.activeBank = .oldValid ∧
      out.getRoot init.activeBank = .oldValid := by
  decide

/-- Theorem 2 (Bootability invariant — PROVEN):
    The bank that U-Boot will boot next ALWAYS has a valid kernel & valid rootfs! -/
theorem next_boot_always_bootable :
    ∀ (isB r1 r2 r3 r4 r5 r6 r7 r8 r9 : Bool),
      let init := if isB then initBankB else initBankA
      let f : Faults := {
        reclaimDataForSpace := r1, mkKernFail := r2, mkRootFail := r3,
        writeRootFail := r4, writeKernFail := r5, setenvFail := r6,
        resetRmDataFail := r7, resetMkDataFail := r8, recoverMkDataFail := r9
      }
      let out := (runCurrentPlatformSh init f).state
      let bootBank := out.updateChk.nextBootBank
      (out.getKern bootBank = .oldValid ∨ out.getKern bootBank = .newValid) ∧
      (out.getRoot bootBank = .oldValid ∨ out.getRoot bootBank = .newValid) := by
  decide

/-- HIDDEN BUG DISCOVERED BY LEAN (Counterexample Theorem 3)!
    In `platform.sh` lines 223-242:
    `fw_setenv update_chk "$next_chk"` runs BEFORE `bluecave_reset_rootfs_data "$ubidev"`.
    If `bluecave_reset_rootfs_data` fails at `ubirmvol` (`resetRmDataFail = true`),
    `platform_do_upgrade` falls through to `nand_do_upgrade_failed` WITHOUT rolling back
    `update_chk` — so on reboot U-Boot STILL boots into the NEW bank (`Bank B`),
    carrying the OLD STALE `rootfs_data` overlay (the exact shadowing bug!), despite
    reporting `upgrade failed`!
    Even worse: if `resetMkDataFail = true` AND `recoverMkDataFail = true`, U-Boot
    boots the NEW bank with `rootfs_data = missing`! -/
def isFailedWithStaleNewBank : Outcome → Bool
  | .upgradeFailed s =>
    (s.updateChk == .trialB) &&
    (s.updateChk.nextBootBank == .B) &&
    (s.rootfsData == .oldStale)
  | .upgradeSuccess _ => false

theorem hidden_bug_failed_reset_still_boots_new_bank_with_stale_overlay :
    let f : Faults := { resetRmDataFail := true }
    isFailedWithStaleNewBank (runCurrentPlatformSh initBankA f) = true := by
  decide

/-- Proposed fix check: if `bluecave_reset_rootfs_data()` fails after `fw_setenv`,
    revert `update_chk` back to the active bank (`0` for A, `2` for B) — OR do
    `bluecave_reset_rootfs_data()` BEFORE `fw_setenv update_chk`?
    Wait: if `reset_rootfs_data` runs BEFORE `fw_setenv`, and `fw_setenv` fails,
    then we ALREADY recreated clean `rootfs_data` + `nand_do_restore_config` for the
    old bank! Whereas if `fw_setenv` runs BEFORE `reset_rootfs_data`, reverting
    `update_chk` on `reset_rootfs_data` failure keeps the old bank's `rootfs_data`
    intact if `ubirmvol` failed, AND boots the old bank cleanly on abort! -/
def runFixedPlatformSh (init : FlashState) (f : Faults) : Outcome :=
  let target := init.activeBank.other
  let oldChk  : UpdateChk := match init.activeBank with | .A => .permA | .B => .permB
  let nextChk : UpdateChk := match init.activeBank with | .B => .trialA | .A => .trialB
  let s1 := (init.setKern target .missing).setRoot target .missing
  let s2 := if f.reclaimDataForSpace then { s1 with rootfsData := .missing } else s1
  if f.mkKernFail then recoverOnFail s2 f
  else
    let s3 := s2.setKern target .partialCorrupt
    if f.mkRootFail then recoverOnFail s3 f
    else
      let s4 := s3.setRoot target .partialCorrupt
      if f.writeRootFail then recoverOnFail s4 f
      else
        let s5 := s4.setRoot target .newValid
        if f.writeKernFail then recoverOnFail s5 f
        else
          let s6 := s5.setKern target .newValid
          if f.setenvFail then recoverOnFail s6 f
          else
            let s7 := { s6 with updateChk := nextChk }
            if s7.rootfsData != .missing && f.resetRmDataFail then
              recoverOnFail { s7 with updateChk := oldChk } f
            else
              let s8 := { s7 with rootfsData := .missing }
              if f.resetMkDataFail then
                recoverOnFail { s8 with updateChk := oldChk } f
              else
                .upgradeSuccess { s8 with rootfsData := .freshCleanWithCfg }
where
  recoverOnFail (s : FlashState) (f : Faults) : Outcome :=
    if s.rootfsData == .missing then
      if f.recoverMkDataFail then .upgradeFailed s
      else .upgradeFailed { s with rootfsData := .freshCleanWithCfg }
    else
      .upgradeFailed s

def isStrictlyAtomic (init : FlashState) : Outcome → Bool
  | .upgradeSuccess s =>
    (s.updateChk.nextBootBank == init.activeBank.other) &&
    (s.getKern init.activeBank.other == .newValid) &&
    (s.getRoot init.activeBank.other == .newValid) &&
    (s.rootfsData == .freshCleanWithCfg)
  | .upgradeFailed s =>
    (s.updateChk.nextBootBank == init.activeBank) &&
    (s.getKern init.activeBank == .oldValid) &&
    (s.getRoot init.activeBank == .oldValid)

/-- Theorem 4: With the `update_chk` rollback fix, EVERY `upgradeFailed` outcome
    stays on `init.activeBank`, and EVERY `upgradeSuccess` outcome boots `target`
    with a guaranteed `freshCleanWithCfg` `rootfs_data`! -/
theorem fixed_platform_sh_strict_atomicity :
    ∀ (isB r1 r2 r3 r4 r5 r6 r7 r8 r9 : Bool),
      let init := if isB then initBankB else initBankA
      let f : Faults := {
        reclaimDataForSpace := r1, mkKernFail := r2, mkRootFail := r3,
        writeRootFail := r4, writeKernFail := r5, setenvFail := r6,
        resetRmDataFail := r7, resetMkDataFail := r8, recoverMkDataFail := r9
      }
      isStrictlyAtomic init (runFixedPlatformSh init f) = true := by
  decide

end BlueCaveVerify.SysupgradeAB
