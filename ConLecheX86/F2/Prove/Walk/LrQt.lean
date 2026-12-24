import ConLecheX86.F2.Prove.Walk.LrAsm
import ConLecheX86.F2.Prove.Walk.LrQtHead
import ConLecheX86.F2.Prove.Walk.LrQtKnA
import ConLecheX86.F2.Prove.Walk.LrQtJoinF
import ConLecheX86.F2.Prove.Walk.LrQtApp
import ConLecheX86.F2.Prove.Walk.LrQtNtab
import ConLecheX86.F2.Prove.Walk.LrQtOut

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

open ConLecheX86.F2.Prove.Walk.Whole (MeetsW)

namespace ConLecheX86.F2.Prove.Walk.Lr.T
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide} [XHost]

theorem lrGoT_meets_at {k : Nat} (hk : XInfixAt SpineCode.code_inst_lr_go_t k) {dm dd : Nat} (cal : CalleesL V Λ dm) (hsl : ConLecheX86.Prove.F7.cStackSlack ≤ 48 + dm)
    (hgo : ∀ dd', dd' ≤ dd → MeetsW (lrGoC V Λ dm dd') (lrX dd') dd' (Kraken.Labels.label! "inst_lr_go")) (hlow : MeetsW (B.lrGoBC V Λ dm dd) (lrX dd) dd (Kraken.Labels.label! "inst_lr_go_s")) :
    MeetsW (lrGoC V Λ dm dd) (lrX dd) dd (Kraken.Labels.label! "inst_lr_go_t") := by
  have ih : LrBelow V Λ dm dd := fun dd' h => hgo dd' (Nat.le_of_lt h)
  refine meets_ownW (fun _ _ _ => rfl) (fun _ p _ h => ⟨h.1.at_pl p, h.2⟩) (fun _ _ _ h => h) (fun _ _ _ _ => lpost_pl) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) ?_
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    have G : Given V Λ dm dd x t := ⟨hargs.1, hacc, hstk, hdd, hal, hsl, hargs.2 ▸ Wn.isPlace_slot _⟩
    refine (cuts V Λ dd x R ra t).runs_label (fun c => ?_) .entry rfl ⟨rfl, hdf⟩ hmem
    exact match c with
    | .entry => r_entry hk (hgo dd (Nat.le_refl _)) hlow ih x R ra t G
    | .kn .f κ c => r_kn_f hk cal x R ra t G κ c (done_depth G)
    | .kn .a κ c => r_kn_a hk cal x R ra t G κ c (done_depth G)
    | .kl σ κ c => r_kl hk cal x R ra t G σ κ c
    | .kw .f κ st c r => r_kwf hk ih x R ra t G κ st c r
    | .kw .a κ st c r => r_kwa hk cal x R ra t G κ st c r
    | .ntab c f' a' => r_ntab hk cal x R ra t G c f' a'
    | .out c r => r_out hk x R ra t G c r
  · exact Whole.MeetsW.of_large hdd _

end ConLecheX86.F2.Prove.Walk.Lr.T
