import ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.Top
import ConLecheX86.Hand.Compose.LpuLend
import ConLecheX86.Compose.Bridge.RefineRes

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Hand.Kept

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesConsts

/-- The list's cells. -/
def lst (ro : Bool) (L : BitVec 64) (pv : List (BitVec 32)) : SepProp := if ro then pointsToWords32RO L pv else X86WP.Heap.pointsToWords32 L pv

/-- The cells of a call but the list. -/
def TRest (B S : BitVec 64) (x : TArgs) (v : NSt) (p : BitVec 64) : SepProp := NCells B S x.a v p ∗ ((S + 536#64) ↦₆₄ x.ovl)

theorem tcells_lst {B S L : BitVec 64} {x : TArgs} {v : NSt} {p : BitVec 64} : TCells B S L x v p = (lst true L x.pv ∗ TRest B S x v p) := by
  unfold TCells TRest lst
  simp only [ite_true]
  ac_rfl

variable [XHost]

/-- **The contract of `names_consts`** with the list's cells in either form. -/
def namesConstsB (ro : Bool) : Contract TArgs where
  pre x t := lst ro t.regs.rdi.toBitVec x.pv ∗ TRest t.regs.r15.toBitVec t.regs.r14.toBitVec x x.a.st0 t.regs.rsp.toBitVec
  args := namesConstsC.args
  post x t s := ∃∗ b : Bool, ∃∗ v : NSt, ⌜NTop x b v ∧ s.regs.rax.toBitVec.toNat = b.toNat⌝ ∗ (lst ro t.regs.rdi.toBitVec x.pv ∗ TRest t.regs.r15.toBitVec t.regs.r14.toBitVec x v t.regs.rsp.toBitVec)
  ends := namesConstsC.ends
  acc := namesConstsC.acc

/-- What the caller keeps of the call but the list. -/
def tkeep (x : TArgs) (t s : MachineData) : SepProp :=
  ∃∗ b : Bool, ∃∗ v : NSt, ⌜NTop x b v ∧ s.regs.rax.toBitVec.toNat = b.toNat⌝ ∗ TRest t.regs.r15.toBitVec t.regs.r14.toBitVec x v t.regs.rsp.toBitVec

omit [XHost] in
theorem trest_noRO (B S : BitVec 64) (x : TArgs) (v : NSt) (p : BitVec 64) : SepProp.NoRO (TRest B S x v p) := by
  unfold TRest NCells ConLecheX86.F2.Prove.Kept.Fresh.rwCells
  exact (((FrLpu.words32_noro _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj (SepProp.NoRO.memRegion _ _)))).sepConj
    (ConLecheX86.Hand.Compose.LpuLend.rcells_noRO _ _ _ _)).sepConj (SepProp.NoRO.pointsTo64 _ _)

/-- **The routine meets it in both forms.** -/
theorem namesConstsB_meets {l : Int64} (h : namesConstsC.Meets 0 l) (ro : Bool) : (namesConstsB ro).Meets 0 l := by
  cases ro
  · have h2 := meets_lend h (fun x t => X86WP.Heap.pointsToWords32 t.regs.rdi.toBitVec x.pv) (fun x t => pointsToWords32RO t.regs.rdi.toBitVec x.pv)
      (fun x t => TRest t.regs.r15.toBitVec t.regs.r14.toBitVec x x.a.st0 t.regs.rsp.toBitVec) (fun x t s => tkeep x t s) (fun _ _ => ConLecheX86.Prove.F9.Pin.lends_words32 _ _)
      (fun x t => Entails.of_eq (by show _ = TCells _ _ _ _ _ _; rw [tcells_lst]; rfl))
      (fun x t s => by
        show (∃∗ b : Bool, ∃∗ v : NSt, ⌜NTop x b v ∧ s.regs.rax.toBitVec.toNat = b.toNat⌝ ∗ TCells _ _ _ x v _) ⊢ tkeep x t s ∗ anyHeap
        refine sepExists_elim fun b => sepExists_elim fun v => ?_
        rw [tcells_lst]
        refine pure_elim fun hφ => ?_
        refine entails_trans (Entails.of_eq (sepConj_comm _ _)) (sepConj_mono ?_ (entails_anyHeap _))
        refine entails_trans ?_ (sepExists_intro b)
        refine entails_trans ?_ (sepExists_intro v)
        exact pure_intro hφ)
      (fun x t s => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => (SepProp.NoRO.pure _).sepConj (trest_noRO _ _ _ _ _))
    refine ConLecheX86.Compose.Bridge.RefineRes.meets_refine_res h2 fun y t _ _ hargs hacc _ => ⟨y, emp, ?_, hargs, hacc, fun s _ => ?_, fun _ h => h, fun _ _ h => h⟩
    · rw [sepConj_emp]
      exact entails_refl _
    · rw [sepConj_emp]
      show X86WP.Heap.pointsToWords32 _ _ ∗ tkeep y t.noMem s ⊢ _
      unfold tkeep
      rw [sepConj_sepExists]
      refine sepExists_elim fun b => ?_
      rw [sepConj_sepExists]
      refine sepExists_elim fun v => ?_
      rw [sepConj_pure_left_comm]
      refine pure_elim fun hφ => ?_
      refine entails_trans ?_ (sepExists_intro b)
      refine entails_trans ?_ (sepExists_intro v)
      exact pure_intro hφ
  · intro x R ra t hcall hargs hacc hstk
    have e1 : (namesConstsB true).pre x t.noMem = namesConstsC.pre x t.noMem := by show _ = TCells _ _ _ _ _ _; rw [tcells_lst]; rfl
    have e2 : ∀ s, (namesConstsB true).post x t.noMem s = namesConstsC.post x t.noMem s := by
      intro s
      show (∃∗ b : Bool, ∃∗ v : NSt, _) = (∃∗ b : Bool, ∃∗ v : NSt, _)
      congr 1; funext b; congr 1; funext v
      rw [tcells_lst]
    rw [e1] at hcall
    refine Runs.mono (h x R ra t hcall hargs hacc hstk) fun st ho => ?_
    unfold Contract.Outcome at ho ⊢
    rw [e2]
    exact ho

end ConLecheX86.Hand.F2.Prove.Kept.NamesConsts
