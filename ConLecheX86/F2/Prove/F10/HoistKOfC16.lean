import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F10.HoistKRRAC16
import ConLecheX86.F2.Prove.F10.HoistKRRAcC16
import ConLecheX86.F2.Prove.F10.HoistKRR1C16
import ConLecheX86.F2.Prove.F10.HoistKRR1bC16
import ConLecheX86.F2.Prove.F10.HoistKRR1bnC16
import ConLecheX86.F2.Prove.F10.HoistKRR15aC16
import ConLecheX86.F2.Prove.F10.HoistKRR15bC16
import ConLecheX86.F2.Prove.F10.HoistKRR15cC16
import ConLecheX86.F2.Prove.F10.HoistKRR15dC16
import ConLecheX86.F2.Prove.F10.HoistKRRBC16
import ConLecheX86.F2.Prove.F10.HoistKRR2aC16
import ConLecheX86.F2.Prove.F10.HoistKRR2dC16
import ConLecheX86.F2.Prove.F10.HoistKRR2dsC16
import ConLecheX86.F2.Prove.F10.HoistKRR2bC16
import ConLecheX86.F2.Prove.F10.HoistKRR2eC16
import ConLecheX86.F2.Prove.F10.HoistKRR3C16
import ConLecheX86.F2.Prove.F10.HoistKRR3qC16
import ConLecheX86.F2.Prove.F10.HoistKEndC16
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)

namespace ConLecheX86.F2.Prove.F10.HoistC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.HoistC16

open ConLecheX86.F2.Prove.F10.PrepTwinC16 (hoistTC hoistCK hiKeep16)

variable [XHost]

theorem pr_hoist_meets_codeK_of
    (hv : ∀ {k : Nat} (_ : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64) (t : MachineData) (g : Geo)
      (im : FImg) (og : OpG) (w : WalkG) (e d : Nat),
      (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.vprobe g im og w e d))
    {k : Nat} (hk : XInfixAt code k) :
    hoistTC.Meets 664 (Kraken.Labels.label! "pr_hoist") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun
      | .entry => r_entryK hk x R ra t
      | .cap fw => r_capK hk x R ra t fw
      | .vcap lg fw => r_vcapK hk x R ra t lg fw
      | .fp0 g fw => r_fp0K hk x R ra t g fw
      | .h1Rec g im => r_h1RecK hk x R ra t g im
      | .n1Probe g im n d => r_n1ProbeK hk x R ra t g im n d
      | .h1Mem g im blk nm => r_h1MemK hk x R ra t g im blk nm
      | .n2Probe g im blk nm n d => r_n2ProbeK hk x R ra t g im blk nm n d
      | .h2Op g im og => r_h2OpK hk x R ra t g im og
      | .h2G g im og => r_h2GK hk x R ra t g im og
      | .dfs g im og ds => r_dfsK hk x R ra t g im og ds
      | .dset g im og ds0 k => r_dsetK hk x R ra t g im og ds0 k
      | .root g im og w => r_rootK hk x R ra t g im og w
      | .wl g im og w => r_wlK hk x R ra t g im og w
      | .vprobe g im og w e d => hv hk x R ra t g im og w e d
      | .eprobe g im og w e n pend d => r_eprobeK hk x R ra t g im og w e n pend d
      | .copy g im tg => r_copyK hk x R ra t g im tg
      | .mP g im tg => r_mPK hk x R ra t g im tg
      | .mQ g im tg => r_mQK hk x R ra t g im tg
      | .ret g im ord => r_retK hk x R ra t g im ord)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.F2.Prove.F10.HoistC16
