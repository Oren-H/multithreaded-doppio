import ConLecheX86.F2.Prove.F1.Gap.Obj.Base

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PlacedObj

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc ConLecheX86.Prove.F1.PiObj
open ConLecheX86.F2.Prove.F1.Gap (Rd Spans Pairs)
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs)

attribute [local irreducible] ConLecheX86.F2.Prove.F1.Gap.Rd.cells

theorem grantO_lt (r : Nat) (q : BitVec 64) (hd : dObj r < 2 ^ 64) :
    memRegion (q - BitVec.ofNat 64 (dObj r)) (dObj r) =
      memRegion (q - 8#64) 8 ∗ (memRegion (q - 16#64) 8 ∗ (memRegion (q - 24#64) 8 ∗
        (memRegion (q - 32#64) 8 ∗ (memRegion (q - 40#64) 8 ∗ (memRegion (q - 48#64) 8 ∗
        memRegion (q - 48#64 - BitVec.ofNat 64 (dIn r)) (dIn r)))))) := by
  have hdo : dObj r = 136 + 96 * r := rfl
  have e0 : q - BitVec.ofNat 64 (dObj r) = q - BitVec.ofNat 64 0 - BitVec.ofNat 64 (dObj r) := by
    rw [addr_sub, Nat.zero_add]
  rw [e0, split8 q 0 (dObj r) (by omega) hd, split8 q (0 + 8) (dObj r - 8) (by omega) (by omega),
    split8 q (0 + 8 + 8) (dObj r - 8 - 8) (by omega) (by omega),
    split8 q (0 + 8 + 8 + 8) (dObj r - 8 - 8 - 8) (by omega) (by omega),
    split8 q (0 + 8 + 8 + 8 + 8) (dObj r - 8 - 8 - 8 - 8) (by omega) (by omega),
    split8 q (0 + 8 + 8 + 8 + 8 + 8) (dObj r - 8 - 8 - 8 - 8 - 8) (by omega) (by omega),
    show dObj r - 8 - 8 - 8 - 8 - 8 - 8 = dIn r by simp only [hdo, dIn]; omega]

theorem grantNl_lt (r : Nat) (q : BitVec 64) (hd : dIn r < 2 ^ 64) :
    memRegion (q - 8#64 - BitVec.ofNat 64 (dIn r)) (dIn r) =
      memRegion (q - 8#64 - BitVec.ofNat 64 88) 88 ∗
        memRegion (q - 8#64 - BitVec.ofNat 64 88 - BitVec.ofNat 64 (96 * r)) (96 * r) := by
  have hdi : dIn r = 88 + 96 * r := rfl
  rw [X86WP.region_top_split (r := q - 8#64) (n := 88) (by omega) hd, show dIn r - 88 = 96 * r by omega]

variable [XHost]

/-- The slot's word given up as a region. -/
theorem fmem_slot (r : Nat) (x : OArgs) (R : SepProp) (ra : Int64) (t : MachineData) (q w : BitVec 64)
    (cc : Cells) : FMem r x R ra t q (q ↦₆₄ w) cc ⊢ FMem r x R ra t q (memRegion q 8) cc := by
  unfold FMem
  exact SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono (SepProp.entails_refl _)
    (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono (SepProp.entails_refl _)
    (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono_left (pointsTo64_memRegion _ _))))))

omit [XHost] in
theorem any_frame {Q R : SepProp} : (Q ∗ R) ⊢ anyHeap ∗ R := SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

/-- A jump to one of the three exits: the contract's end, the caller's frame unchanged. -/
theorem ob_rej {r : Nat} {x : OArgs} {Q : Rd} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} {P : SepProp}
    (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (ha : ConLecheX86.Prove.Exit.GiveUp a := by
      first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr rfl)) :
    (objC r).Outcome (dObj r) (x, Q) R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, SepProp.Satisfies.mono hP hm⟩

/-- A callee's give-up exit: the contract's end, the caller's frame unchanged. -/
theorem ob_end {r : Nat} {x : OArgs} {Q : Rd} {R : SepProp} {ra : Int64} {t c st : MachineData} {a : Int64}
    {F : SepProp} (he : GiveUpAt c a st) (h14 : c.regs.r14 = t.regs.r14) (h15 : c.regs.r15 = t.regs.r15)
    (hkc : Kept t c) (hm : st.dmem ⊨ anyHeap ∗ F) (hF : anyHeap ∗ F ⊢ anyHeap ∗ R) :
    (objC r).Outcome (dObj r) (x, Q) R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨he.1, he.2.1.trans h14, he.2.2.1.trans h15, he.2.2.2.1,
    ConLecheX86.Prove.Exit.kept_trans hkc he.2.2.2.2⟩, SepProp.Satisfies.mono hF hm⟩

/-- A return of `pi_obj`: what the contract's outcome asks, from the result and the memory. -/
theorem ob_ret {r : Nat} {x : OArgs} {Q : Rd} {R : SepProp} {ra : Int64} {t st : MachineData} (cf : Cells)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : ObjRes Q x st.regs.rdx.toBitVec cf)
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dObj r)) (dObj r) ∗
      (((x.p ↦ᵣ x.L) ∗ DescImg ∗ ObjCells x.S cf) ∗ (Q.cells x.S ∗ R))) :
    (objC r).Outcome (dObj r) (x, Q) R ra t ⟨st, ra⟩ := by
  by_cases hd : dObj r ≤ 2 ^ 64
  · refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
    apply sysv_ret_mem hd
    rw [← SepProp.sepConj_assoc (_ ∗ DescImg ∗ _)] at hm
    refine SepProp.Satisfies.mono ?_ hm
    refine SepProp.sepConj_mono (SepProp.entails_refl _)
      (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono_left ?_))
    simp only [objC]
    exact X86WP.Heap.Entails.sepExists_right cf (SepProp.pure_intro hres)
  · exact (region_big_false (by omega) hm).elim

end ConLecheX86.Prove.F1.PlacedObj
