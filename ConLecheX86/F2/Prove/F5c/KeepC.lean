import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.F5c.Contracts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.F7 (StoreStep2)

namespace ConLecheX86.F2.Prove.F5c

variable [XHost]

/-- **`ilpGoC` with the live slots of kind 0 kept** (the walk stays at the call's generation). -/
def ilpGoKC (V : Tables2) : Contract (LPArgs V) :=
  { ilpGoC V with
    post := fun x t s => ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ws' : List (BitVec 64),
      ⌜instLPGoTF2 x.L.ksL x.L.vsL t.regs.rdi.toBitVec.toNat { st := x.st, tab := lpTabOf x.gen x.ws } =
          some (s.regs.rax.toBitVec.toNat, { st := st', tab := lpTabOf x.gen ws' }) ∧
        StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep2 x.st st' x.img img' ∧
        ws'.length = aWords ∧ StampsLe x.gen ws' ∧ LPTabDec st' (lpTabOf x.gen ws') ∧
        LiveFrom 0 x.gen x.ws x.gen ws'⌝ ∗
      LPMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' x.gen ws' }

/-- **`ilpC` with the live slots of kind 0 kept.** -/
def ilpKC (V : Tables2) : Contract (LPArgs V) :=
  { ilpC V with
    post := fun x t s => ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32,
      ∃∗ ws' : List (BitVec 64),
      ⌜instLPWTF2 memoAlways x.st x.L.ksL x.L.vsL t.regs.rcx.toBitVec.toNat = some (s.regs.rax.toBitVec.toNat, st') ∧
        StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep2 x.st st' x.img img' ∧
        ws'.length = aWords ∧ StampsLe gen' ws' ∧ LiveFrom 0 x.gen x.ws gen' ws'⌝ ∗
      LPMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' gen' ws' }

/-- `ilpGoC` from `ilpGoKC`: the clause dropped. -/
theorem ilpGoKC_meets {V : Tables2} {d : Nat} {e : Int64} (h : (ilpGoKC V).Meets d e) : (ilpGoC V).Meets d e := by
  refine h.refine fun x t m R ha hacc _ =>
    ⟨x, emp, ?_, ha, hacc, fun s => ?_, fun _ hr => hr, fun _ _ he => he⟩
  · rw [sepConj_emp]; exact entails_refl _
  · rw [sepConj_emp]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => sepExists_elim fun ws' =>
      pure_elim fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ => ?_
    exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
      (Entails.sepExists_right ws' (SepProp.pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩))))

/-- `ilpC` from `ilpKC`: the clause dropped. -/
theorem ilpKC_meets {V : Tables2} {d : Nat} {e : Int64} (h : (ilpKC V).Meets d e) : (ilpC V).Meets d e := by
  refine h.refine fun x t m R ha hacc _ =>
    ⟨x, emp, ?_, ha, hacc, fun s => ?_, fun _ hr => hr, fun _ _ he => he⟩
  · rw [sepConj_emp]; exact entails_refl _
  · rw [sepConj_emp]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => sepExists_elim fun gen' =>
      sepExists_elim fun ws' => pure_elim fun ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ => ?_
    exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
      (Entails.sepExists_right gen' (Entails.sepExists_right ws'
        (SepProp.pure_intro ⟨h1, h2, h3, h4, h5, h6, h7⟩)))))

end ConLecheX86.F2.Prove.F5c
