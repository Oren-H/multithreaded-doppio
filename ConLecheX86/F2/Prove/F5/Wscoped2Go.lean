import ConLecheX86.F2.Prove.F5.Wscoped2Cuts
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5.Wscoped
import ConLecheX86.F2.Prove.F5.Wscoped2C
import ConLecheX86.F2.Prove.F5.Wscoped2Code
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F5.Wscoped2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5 ConLecheX86.Prove.F5.Wscoped2

/-- The two cuts before the frame. -/
def Cut.isTop : Cut → Bool
  | .entry | .loop .. => true
  | _ => false

variable [XHost]

/-- **The regions of the two cuts before the frame** (`entry`, `loop`) for the code at `k`. -/
def TopRegions (k n : Nat) : Prop :=
  XInfixAt code k → ∀ (x : WsArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i : Cut), i.isTop = true →
    (cuts n x R ra t).Region ((goCn (n + 1)).Outcome 0 x R ra t) i

/-- **The regions of the seven cuts after the miss** (`miss`, `two`, `lett`, `letV`, `last`, `out1`, `out0`) for
the code at `k`, given the walk for handles below `n` (the recursive calls). -/
def OtherRegions (k n : Nat) : Prop :=
  XInfixAt code k → (goCn n).Meets 0 (Kraken.Labels.label! "wscoped_go") →
    ∀ (x : WsArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i : Cut), i.isTop = false →
      (cuts n x R ra t).Region ((goCn (n + 1)).Outcome 0 x R ra t) i

/-- **The step**: the walk for handles below `n + 1` from the walk for handles below `n`. -/
theorem go_step {k : Nat} (hk : XInfixAt code k) (n : Nat) (htop : TopRegions k n) (ho : OtherRegions k n)
    (ih : (goCn n).Meets 0 (Kraken.Labels.label! "wscoped_go")) :
    (goCn (n + 1)).Meets 0 (Kraken.Labels.label! "wscoped_go") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts n x R ra t).runs_label
    (fun
      | .entry => htop hk x R ra t .entry rfl
      | .loop c cur => htop hk x R ra t (.loop c cur) rfl
      | .miss c cur => ho hk ih x R ra t (.miss c cur) rfl
      | .two c cur f a ws1 => ho hk ih x R ra t (.two c cur f a ws1) rfl
      | .lett c cur ty v b ws1 => ho hk ih x R ra t (.lett c cur ty v b ws1) rfl
      | .letV c cur ty v b ws1 => ho hk ih x R ra t (.letV c cur ty v b ws1) rfl
      | .last c cur lc ws1 => ho hk ih x R ra t (.last c cur lc ws1) rfl
      | .out1 c cur ws1 => ho hk ih x R ra t (.out1 c cur ws1) rfl
      | .out0 c cur ws1 => ho hk ih x R ra t (.out0 c cur ws1) rfl)
    .entry rfl ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, rfl, rfl, ⟨hargs, hacc, hal⟩,
      hstk.ret (by decide)⟩ hmem

/-- The walk for handles below every bound. -/
theorem go_all {k : Nat} (hk : XInfixAt code k) (htop : ∀ n, TopRegions k n) (ho : ∀ n, OtherRegions k n) :
    ∀ n, (goCn n).Meets 0 (Kraken.Labels.label! "wscoped_go")
  | 0 => fun _ _ _ _ _ hargs _ _ => absurd hargs.2 (Nat.not_lt_zero _)
  | n + 1 => go_step hk n (htop n) (ho n) (go_all hk htop ho n)

theorem wscoped_go_meets_of {k : Nat} (hk : XInfixAt code k) (htop : ∀ n, TopRegions k n)
    (ho : ∀ n, OtherRegions k n) :
    wscopedGoC.Meets 0 (Kraken.Labels.label! "wscoped_go") := by
  intro x R ra t hcall hargs hacc hstk
  exact go_all hk htop ho (t.regs.rdi.toBitVec.toNat + 1) x R ra t hcall ⟨hargs, Nat.lt_succ_self _⟩ hacc hstk

end ConLecheX86.F2.Prove.F5.Wscoped2
