import ConLecheX86.F2.Prove.F10.BiInit.Entry
import ConLecheX86.F2.Prove.F10.BiInit.Loop
import ConLecheX86.F2.Prove.F10.BiInit.ArmCopy
import ConLecheX86.F2.Prove.F10.BiInit.ArmLit
import ConLecheX86.F2.Prove.F10.BiInit.ArmApp
import ConLecheX86.F2.Prove.F10.BiInit.ArmPi
import ConLecheX86.F2.Prove.F10.BiInit.ArmLam
import ConLecheX86.F2.Prove.F10.BiInit.ArmConst
import ConLecheX86.F2.Prove.F10.BiInit.ArmBVar
import ConLecheX86.F2.Prove.F10.BiInit.ArmNStr
import ConLecheX86.F2.Prove.F10.BiInit.ArmStr
import ConLecheX86.F2.Prove.F10.BiInit.ArmLList
import ConLecheX86.F2.Prove.F10.BiInit.ArmSort
import ConLecheX86.F2.Prove.F10.BiInit.ArmLParam
import ConLecheX86.F2.Prove.F10.BiInit.ArmLSucc
import ConLecheX86.F2.Prove.F10.BiInit.ArmLMax
import ConLecheX86.F2.Prove.F10.BiInit.ArmFVar
import ConLecheX86.F2.Prove.F10.BiInit.ArmNAnon
import ConLecheX86.F2.Prove.F10.BiInit.ArmLZero
import ConLecheX86.F2.Prove.F10.BiInit.ArmFlag
import ConLecheX86.F2.Prove.F10.BiInit.ArmProj
import ConLecheX86.F2.Prove.F10.BiInit.ArmNatLit

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F10.BiInit

variable [XHost]

/-- **`bi_init` meets its contract** on the block `code`, placed anywhere (`hk`). -/
theorem bi_init_meets_code {k : Nat} (hk : XInfixAt code k) {T : BiTabs} (hmk : BiMakers T) :
    (biInitC T).Meets 48 (Kraken.Labels.label! "bi_init") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun
      | .entry => r_entry hk x R ra t
      | .loop j c => r_loop hk x R ra t j c
      | .arm .copy j c => r_copy hk x R ra t j c
      | .arm .lit j c => r_lit hk x R ra t j c
      | .arm .app j c => r_app hk hmk x R ra t j c
      | .arm .pi j c => r_pi hk hmk x R ra t j c
      | .arm .lam j c => r_lam hk hmk x R ra t j c
      | .arm .const j c => r_const hk hmk x R ra t j c
      | .arm .bvar j c => r_bvar hk hmk x R ra t j c
      | .arm .nstr j c => r_nstr hk hmk x R ra t j c
      | .arm .str j c => r_str hk hmk x R ra t j c
      | .arm .llist j c => r_llist hk hmk x R ra t j c
      | .arm .sort j c => r_sort hk hmk x R ra t j c
      | .arm .lparam j c => r_lparam hk hmk x R ra t j c
      | .arm .lsucc j c => r_lsucc hk hmk x R ra t j c
      | .arm .lmax j c => r_lmax hk hmk x R ra t j c
      | .arm .fvar j c => r_fvar hk hmk x R ra t j c
      | .arm .nanon j c => r_nanon hk hmk x R ra t j c
      | .arm .lzero j c => r_lzero hk hmk x R ra t j c
      | .arm .flag j c => r_flag hk x R ra t j c
      | .arm .proj j c => r_proj hk hmk x R ra t j c
      | .arm .natlit j c => r_natlit hk hmk x R ra t j c)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.F2.Prove.F10.BiInit
