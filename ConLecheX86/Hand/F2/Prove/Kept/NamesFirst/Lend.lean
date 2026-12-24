import ConLecheX86.Hand.Compose.LpuLend
import ConLecheX86.Hand.F2.Prove.F9.NamesFirstC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.Prove.Walk (aWords StampsLe LiveFrom)
open ConLecheX86.Hand.Kept
open ConLecheX86.Hand.Prove.Lpu.Top (RInv)
open ConLecheX86.Hand.Kept (FrLater.Img FrLater.Holds)
open ConLecheX86.Hand.Prove.Lpu2.Top (RInv2 TArgs2 TCells2 firstC)
open ConLecheX86.Hand.Compose.LpuLend (NQU keepQU keepQU_noRO tcells_eq)
open ConLecheX86.F2.Prove.F9.Arms (firstW)

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesFirst

/-- **The answer's word in `eax`**, from the whole register. -/
theorem firstW_rax {r : Option Bool} {w : BitVec 64} (h : w.toNat = ConLecheX86.Hand.Prove.Lpu2.Top.firstW r) : w.setWidth 32 = firstW r := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, h]
  rcases r with _ | _ | _ <;> rfl

variable [XHost] {l : Int64}

/-- **The lending form**: the names held exclusively at the call and at the return. -/
def firstL : Contract TArgs2 :=
  lendC firstC (fun x t => X86WP.Heap.pointsToWords32 t.regs.rdi.toBitVec x.n.pv)
    (fun x t => NQU x t.regs.r14.toBitVec t.regs.r15.toBitVec x.n.gen x.n.aws x.D x.dw x.ws x.D2 x.dw2 x.ws2 x.q
      t.regs.rsp.toBitVec)
    (fun x t _ => keepQU x t)

/-- **From the routine's contract** (the names lent read-only). -/
theorem firstL_meets (h : firstC.Meets 0 l) : firstL.Meets 0 l :=
  meets_lend h (fun x t => X86WP.Heap.pointsToWords32 t.regs.rdi.toBitVec x.n.pv)
    (fun x t => ConLecheX86.Prove.F9.pointsToWords32RO t.regs.rdi.toBitVec x.n.pv)
    (fun x t => NQU x t.regs.r14.toBitVec t.regs.r15.toBitVec x.n.gen x.n.aws x.D x.dw x.ws x.D2 x.dw2 x.ws2 x.q
      t.regs.rsp.toBitVec)
    (fun x t _ => keepQU x t) (fun _ _ => ConLecheX86.Prove.F9.Pin.lends_words32 _ _)
    (fun x t => Entails.of_eq (tcells_eq x _ _ _ _ _ _ _ _ _ _ _ _ _).symm)
    (fun x t _ => by
      show (∃∗ gen' : BitVec 32, ∃∗ aws' : List (BitVec 64), ∃∗ D' : List Handle, ∃∗ dw' : List (BitVec 32),
          ∃∗ ws' : List (BitVec 64), ∃∗ D2' : List Handle, ∃∗ dw2' : List (BitVec 32), ∃∗ ws2' : List (BitVec 64),
          ∃∗ q' : FrLater.Img,
          ⌜(aws'.length = aWords ∧ StampsLe gen' aws' ∧
              ∀ k, k < 16 → k ≠ ConLecheX86.Prove.F9.Lp.lpKind → LiveFrom k x.n.gen x.n.aws gen' aws') ∧
            x.D <+: D' ∧ x.D2 <+: D2' ∧ RInv x.n.st D' dw' ws' ∧ RInv2 x.n.st D' D2' dw2' ws2' ∧ FrLater.Holds x.n.st q'⌝ ∗
          TCells2 x.n t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rdi.toBitVec gen' aws' D' dw' ws' D2' dw2' ws2' q'
            t.regs.rsp.toBitVec) ⊢ keepQU x t ∗ anyHeap
      refine sepExists_elim fun gen' => sepExists_elim fun aws' => sepExists_elim fun D' =>
        sepExists_elim fun dw' => sepExists_elim fun ws' => sepExists_elim fun D2' =>
        sepExists_elim fun dw2' => sepExists_elim fun ws2' => sepExists_elim fun q' => ?_
      rw [tcells_eq]
      refine pure_elim fun hφ => ?_
      refine entails_trans (Entails.of_eq (sepConj_comm _ _)) (sepConj_mono ?_ (entails_anyHeap _))
      refine entails_trans ?_ (sepExists_intro gen')
      refine entails_trans ?_ (sepExists_intro aws')
      refine entails_trans ?_ (sepExists_intro D')
      refine entails_trans ?_ (sepExists_intro dw')
      refine entails_trans ?_ (sepExists_intro ws')
      refine entails_trans ?_ (sepExists_intro D2')
      refine entails_trans ?_ (sepExists_intro dw2')
      refine entails_trans ?_ (sepExists_intro ws2')
      refine entails_trans ?_ (sepExists_intro q')
      exact pure_intro hφ)
    (fun x t _ => keepQU_noRO x t)

end ConLecheX86.Hand.F2.Prove.Kept.NamesFirst
