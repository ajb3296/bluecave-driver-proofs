# bluecave-driver-proofs

Lean 4 formal verification models and machine-checked proofs for the custom Linux 6.18 drivers, patches, and userspace protocols of the ASUS Blue Cave (Intel/Lantiq GRX350/xRX500) OpenWrt port ([`ajb3296/openwrt-bluecave`](https://github.com/ajb3296/openwrt-bluecave)).

- **Toolchain**: `leanprover/lean4:v4.37.1`
- **Axiom hygiene**: 0 `sorry`, 0 custom axioms (`propext`, `Classical.choice`, `Quot.sound` only)
- **Scope**: 22 Lean 4 modules covering Wi-Fi (WAV500), dual-band DirectConnect (`DC_MODE_0`) + UMT + GSWIP-R PAE hardware flow offload, CBM zero-copy, HDMA/TMU/GSWIP3, PCIe MSI PIC, SoC drivers, MIPS EVA/boot, and A/B `sysupgrade`.

## Quick Start

```bash
lake build
lake exe check
```

## Modules (22)

| # | Module | Target Subsystem / Key Theorems |
|---|---|---|
| 1 | `BlueCaveVerify/Wav500Lifecycle.lean` | WAV500 UMI firmware lifecycle BFS model & violation witnesses |
| 2 | `BlueCaveVerify/Wav500LifecycleFixed.lean` | Hardened WAV500 UMI lifecycle invariants |
| 3 | `BlueCaveVerify/Watchdog.lean` | STA link watchdog sleeping-client safety & `jiffies == 0` edge cases |
| 4 | `BlueCaveVerify/NapiStuckIrq.lean` | NAPI stuck-IRQ 3-poll termination & exit guarantees |
| 5 | `BlueCaveVerify/Regdom972.lean` | Patch 972 regdom memory safety & world regdb preservation |
| 6 | `BlueCaveVerify/SysupgradeAB.lean` | A/B UBI `sysupgrade` active-bank protection & `update_chk` state machine |
| 7 | `BlueCaveVerify/CbmZeroCopy.lean` | MIPS32 CBM zero-copy headroom/tailroom, cache invalidation & ownership conservation |
| 8 | `BlueCaveVerify/SocDrivers.lean` | GRX500 clock, GPTC, LED, thermal, watchdog & PCIe MSI driver checks |
| 9 | `BlueCaveVerify/ArchAndBoot.lean` | MIPS EVA/DTS disjointness, NAND, PCIe bus aliasing & UBI block boot |
| 10 | `BlueCaveVerify/NetCbmGswip.lean` | xRX500 CBM, HDMA, GSWIP-3.0 DSA & `tag_gswip3` datapath checks |
| 11 | `BlueCaveVerify/Wav500StaAndSec.lean` | WAV500 STA table lifecycle, authorization & 802.11w IGTK/IPN invariants |
| 12 | `BlueCaveVerify/Wav500CsaCocRings.lean` | WAV500 CSA, CoC antenna scaling, DMA rings & CHI/PSDB parsers |
| 13 | `BlueCaveVerify/UserspaceProtocols.lean` | Wireless init, `99-fw4-flowtable`, RPS affinity & LuCI status protocols |
| 14 | `BlueCaveVerify/Wav500PciAndLocks.lean` | WAV500 PCI lifecycle & lock ordering |
| 15 | `BlueCaveVerify/HdmaCallbackAndDmaCache.lean` | HDMA callback synchronization & DMA cache coherence |
| 16 | `BlueCaveVerify/DeepAuditGswipCbmWav500.lean` | Deep audit witnesses across GSWIP, CBM, HDMA & WAV500 |
| 17 | `BlueCaveVerify/AuxiliaryAndMultiVap.lean` | Multi-VAP UMI, ring cleanup UAF, MSI PIC bounds & `tag_gswip3` SKB ownership |
| 18 | `BlueCaveVerify/VendorBlueCaveCrossCheck.lean` | Cross-check against official ASUS Blue Cave GPL (`mtlk.ko` & `clk.c`) |
| 19 | `BlueCaveVerify/LifetimeAndUnwindAudit.lean` | Concurrency lifetime, error-unwind & RXCSUM/ZC PA math |
| 20 | `BlueCaveVerify/AuditBatch20Hardening.lean` | CBM/TMU/HDMA/WAV500/MSI PIC batch hardening proofs |
| 21 | `BlueCaveVerify/PAEHash.lean` | GSWIP-R PAE coalesced hash table (`lantiq_gswip_pae.h`) for arbitrary `N` (incl. `N = 4096`): `init_inv`, `relocate_inv`, `addEmpty_inv`, `addStub_inv`, `addAppend_inv`, `add_err_slot_inv`, `del_inv`, `hwLookup_complete` |
| 22 | `BlueCaveVerify/DcdpWifiOffload.lean` | Dual-band DirectConnect (`DC_MODE_0`) + Hybrid HW/SW UMT + GSWIP-R PAE Wi-Fi offload (`grx500_umt.c`, `xrx500_cbm_dcdp.h`, `xrx500_cbm_pae.h`, `wav500_*.c`): D1–D7 invariants & B1–B5 concurrency/lifecycle hardening proofs |
