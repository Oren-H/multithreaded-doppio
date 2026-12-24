import ConLecheX86.F2.Prove.F9.CrCuts
import ConLecheX86.F2.Store.Tag2
import ConLecheX86.Prove.F9.LpOut
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Env
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells)

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

theorem aokf_init {ans : Handle → Option Bool} {x : GArgs} (hm : MOK ans x.nst) : AOKf ans x x.nst x.f :=
  ⟨⟨hm, SameNum.refl _⟩, Nat.le_refl _⟩

variable [XHost]

omit [XHost] in
theorem post_intro {ans : Handle → Option Bool} {x : GArgs} {nst : NumSt} {f : Nat} {r : BitVec 64}
    (hok : AOKf ans x nst f) : CrCells x nst f r ⊢ ∃∗ nst' : NumSt, ∃∗ f' : Nat,
      ⌜AOK ans x nst' ∧ f' ≤ x.f⌝ ∗ CrCells x nst' f' r :=
  X86WP.Heap.Entails.sepExists_right nst (X86WP.Heap.Entails.sepExists_right f (SepProp.pure_intro hok))

/-- **A return with nothing pushed.** -/
theorem cr_ret0 {ans : Handle → Option Bool} {x : GArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    {nst : NumSt} {f : Nat} {b : Bool}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hok : AOKf ans x nst f)
    (hans : ans x.h = some b) (hres : st.regs.rax.toBitVec = if b then 1#64 else 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      (CrCells x nst f t.regs.rsp.toBitVec ∗ R)) :
    OutC ans x R ra t ⟨st, ra⟩ := by
  refine Or.inl (Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨b, hans, hres⟩⟩)
  apply sysv_ret_mem (by lia)
  refine SepProp.Satisfies.mono ?_ hm
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono_left (post_intro hok)))

omit [XHost] in
/-- The word pushed below `r` and the area below it are the area up to `r`. -/
theorem frame1_merge {lo r : BitVec 64} (hlo : lo.toNat + 8 ≤ r.toNat) (a : BitVec 64) :
    ((r - 8#64) ↦₆₄ a) ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) ⊢ memRegion lo (r.toNat - lo.toNat) := by
  have hr := r.isLt
  have e8 : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 8) hlo, e8]
  have e0 : r - BitVec.ofNat 64 8 = r - 8#64 := rfl
  rw [e0]
  exact SepProp.sepConj_mono_left (pointsTo64_memRegion (r - 8#64) a)

/-- **A return after the pop** (`cr_go__pop`): the pushed word goes back into the stack area. -/
theorem cr_ret1 {ans : Handle → Option Bool} {x : GArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    {nst : NumSt} {f : Nat} {b : Bool} (hlo : x.lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hok : AOKf ans x nst f)
    (hans : ans x.h = some b) (hres : st.regs.rax.toBitVec = if b then 1#64 else 0#64)
    (hm : st.dmem ⊨ Mem1 x R ra t nst f) :
    OutC ans x R ra t ⟨st, ra⟩ := by
  refine cr_ret0 (nst := nst) (f := f) hrsp hdf hsaved hkept hok hans hres (SepProp.Satisfies.mono ?_ hm)
  simp only [Mem1, CrCells]
  have hm1 := frame1_merge hlo t.regs.rbp.toBitVec
  rw [memRegion_zero]
  refine SepProp.entails_trans (Q := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ emp ∗
        ((StoreCells2 x.B x.S x.img ∗ EnvCells x.S x.e ∗ FuelCell x.S f ∗ LitCell x.S x.lr ∗
          ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.hs ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗
          NumCells x.S nst) ∗
          (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
            memRegion x.lo ((t.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat)) ∗ R)) (by xent) ?_
  refine SepProp.entails_trans (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono
    (SepProp.entails_refl _) (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono_left hm1)))) ?_
  xent

/-- **A give-up** (`cl_exhausted`), with `r14`, `r15` as at the call. -/
theorem cr_exh {ans : Handle → Option Bool} {x : GArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    {P : SepProp} (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ P ∗ R) :
    OutC ans x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inl (Or.inr ⟨⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, rfl⟩,
    SepProp.Satisfies.mono (SepProp.sepConj_mono_left (X86WP.Heap.SepProp.entails_anyHeap _)) hm⟩)

omit [XHost] in
theorem mem0_wholeC {ans : Handle → Option Bool} {x : GArgs} {R : SepProp} {ra : Int64} {t : MachineData} {c : NumSt} (hok : AOK ans x c) :
    Mem0 x R ra t c ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (WholeC ans x t.regs.rsp.toBitVec ∗ R) := by
  unfold Mem0 WholeC CrCells
  rw [memRegion_zero, emp_sepConj]
  have hf : FuelCell x.S x.f ⊢ ∃∗ f : Nat, ⌜f ≤ x.f⌝ ∗ FuelCell x.S f := Entails.sepExists_right x.f (pure_intro (Nat.le_refl _))
  have hc : NumCells x.S c ⊢ ∃∗ c : NumSt, ⌜AOK ans x c⌝ ∗ NumCells x.S c := Entails.sepExists_right c (pure_intro hok)
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono hf
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hc))))))))) ?_
  generalize (∃∗ f : Nat, ⌜f ≤ x.f⌝ ∗ FuelCell x.S f) = A
  generalize (∃∗ c : NumSt, ⌜AOK ans x c⌝ ∗ NumCells x.S c) = N
  exact Entails.of_eq (by ac_rfl)

omit [XHost] in
theorem whole_upC {ans : Handle → Option Bool} {x : GArgs} {c : NumSt} {f : Nat} {h : Handle} (hok : AOKf ans x c f) {r : BitVec 64} (hlo : x.lo.toNat + 16 ≤ r.toNat)
    (w a : BitVec 64) (R : SepProp) :
    memRegion (r - 8#64 - 8#64) 8 ∗ (WholeC ans { x with h := h, nst := c, f := f } (r - 8#64 - 8#64) ∗ (((r - 8#64) ↦₆₄ w) ∗ ((r ↦₆₄ a) ∗ R))) ⊢ (r ↦₆₄ a) ∗ (WholeC ans x r ∗ R) := by
  have h32 := r.isLt
  have hA : memRegion x.lo (r.toNat - x.lo.toNat) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 8#64 - 8#64) 8 ∗ memRegion x.lo ((r - 8#64 - 8#64).toNat - x.lo.toNat)) := by
    rw [split_ret (lo := x.lo) (r := r) (by lia), split_ret (lo := x.lo) (r := r - 8#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)]
  unfold WholeC
  dsimp only
  rw [hA]
  have hf : (∃∗ f' : Nat, ⌜f' ≤ f⌝ ∗ FuelCell x.S f') ⊢ ∃∗ f' : Nat, ⌜f' ≤ x.f⌝ ∗ FuelCell x.S f' := by
    rintro m ⟨f', hm⟩
    refine ⟨f', ?_⟩
    dsimp only at hm ⊢
    rw [pure_sepConj] at hm ⊢
    exact ⟨Nat.le_trans hm.1 hok.2, hm.2⟩
  have hc : (∃∗ c' : NumSt, ⌜AOK ans { x with h := h, nst := c, f := f } c'⌝ ∗ NumCells x.S c') ⊢ ∃∗ c' : NumSt, ⌜AOK ans x c'⌝ ∗ NumCells x.S c' := by
    rintro m ⟨c', hm⟩
    refine ⟨c', ?_⟩
    dsimp only at hm ⊢
    rw [pure_sepConj] at hm ⊢
    exact ⟨⟨hm.1.1, hok.1.2.trans hm.1.2⟩, hm.2⟩
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono hf (sepConj_mono_left hc)))))))
    (sepConj_mono_left (pointsTo64_memRegion _ _)))) ?_
  generalize (∃∗ f : Nat, ⌜f ≤ x.f⌝ ∗ FuelCell x.S f) = A
  generalize (∃∗ c : NumSt, ⌜AOK ans x c⌝ ∗ NumCells x.S c) = N
  exact Entails.of_eq (by ac_rfl)

/-- `cr_exh` with the memory as the region's assertion has it (`A ∗ (B ∗ R)`). -/
theorem cr_exh2 {ans : Handle → Option Bool} {x : GArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    {A B : SepProp} (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ A ∗ (B ∗ R)) :
    OutC ans x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ :=
  cr_exh (P := A ∗ B) h14 h15 hdf hkept (by rw [SepProp.sepConj_assoc]; exact hm)

/-! ## The tag tests and the base test -/

omit [XHost] in
/-- The tag byte of a live node's header unit. -/
theorem rd_tag2 {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) : BitVec.setWidth 8 (us.getD h 0#32) = BitVec.ofNat 8 (tagOf v) := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  have ht := har.tag_byte hent
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hlt := ConLecheX86.Prove.F10.B3.rd_tagOf_lt ent.node
  exact ht.trans (Nat.mod_eq_of_lt (by lia)).symm

omit [XHost] in
theorem tag_of {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) {k : Nat} (hk : k < 256)
    (ht : BitVec.setWidth 8 (us.getD h 0#32) = BitVec.ofNat 8 k) : tagOf v = k :=
  ConLecheX86.Prove.F9.Lp.tag_eq ((rd_tag2 har hv).symm.trans ht) hk

omit [XHost] in
/-- Bit 10 of a word, read through its low 32 bits and the mask `1024`, is the header field `fld w 10 1`. -/
theorem rd_and1024_iff (w : BitVec 64) :
    (BitVec.setWidth 32 w &&& 1024#32 = 0#32) ↔ ¬ (ConLecheX86.Prove.Store.fld w 10 1 = 1) := by
  unfold ConLecheX86.Prove.Store.fld
  have key : (BitVec.setWidth 32 w &&& 1024#32 = 0#32) ↔ w.getLsbD 10 = false := by
    constructor
    · intro h
      have := congrArg (fun x => x.getLsbD 10) h
      simpa [BitVec.getLsbD_and, BitVec.getLsbD_setWidth] using this
    · intro h
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
      by_cases h10 : i = 10
      · subst h10
        rw [BitVec.getLsbD_eq_getElem (by lia)] at h
        simp [h]
      · have : (1024#32).getLsbD i = false := by
          rw [BitVec.getLsbD_ofNat]
          have : Nat.testBit 1024 i = false := by
            rw [show (1024 : Nat) = 2 ^ 10 by rfl, Nat.testBit_two_pow]
            simp; lia
          simp [this]
        simp [this]
  rw [key, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  simp

omit [XHost] in
/-- **The R bit**: F_NRES clear iff the node is in the store's R set. -/
theorem rd_res {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) :
    (us.getD h 0#32 &&& 1024#32 = 0#32) ↔ st.resBit h = true := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  have hn : (ConLecheX86.Prove.Store.fld (hdrAt us h) 10 1 = 1) = (st.resBit h = false) :=
    (har.node h ent hent).1.nres
  have hw : BitVec.setWidth 32 (hdrAt us h) = us.getD h 0#32 := by
    unfold hdrAt; exact BitVec.setWidth_setWidth_of_le _ (by decide)
  rw [← hw, rd_and1024_iff, hn]
  simp

omit [XHost] in
/-- A live node lies in the arena units, from unit 2, in at least 3 units; the arena has at most `2 ^ 32` units. -/
theorem rd_live2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : Node}
    (hv : st.node? h = some v) :
    2 ≤ h ∧ h + v.units ≤ img.us.length ∧ 3 ≤ v.units ∧ img.us.length ≤ 2 ^ 32 := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  have h1 := hok.wf2.span h ent hent
  have h2 := hok.wf2.top_le
  have h3 := hok.wf2.cap_le
  have h4 := hok.arena.len
  have h5 : 3 ≤ ent.node.units := by
    unfold Node.units; split
    · lia
    · have := ConLecheX86.Prove.Store.two_le_words ent.node; lia
  simp only [Handle] at *
  lia

end ConLecheX86.F2.Prove.F9.Cr
