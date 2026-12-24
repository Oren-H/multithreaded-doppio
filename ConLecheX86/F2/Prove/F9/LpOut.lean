import ConLecheX86.F2.Prove.F9.LpCuts
import ConLecheX86.Prove.F9.LpOut
import ConLecheX86.F2.Store.Tag2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F9.Lp (andA LpKind allA stepA LpSpec PsOK names lpKind LpP kid1 kid2 kid3 rest2 frame3_merge
  tag_eq)

namespace ConLecheX86.F2.Prove.F9.Lp
open_if_ns ConLecheX86.Prove.F9.Lp

/-- The entry's area keeps what the post asks. -/
theorem aok_init {ans : Handle → Option Bool} {x : LArgs} (hl : x.aws.length = aWords)
    (hm : MemoOK (LpP ans) lpKind x.gen x.aws) (hs : StampsLe x.gen x.aws) : AOK ans x x.aws :=
  ⟨hl, hm, hs, fun k _ _ => LiveFrom.refl k x.gen x.aws⟩

variable [XHost]

omit [XHost] in
theorem post_intro {ans : Handle → Option Bool} {x : LArgs} {aws : List (BitVec 64)} {r : BitVec 64}
    (hok : AOK ans x aws) : LpCells x aws r ⊢ ∃∗ aws' : List (BitVec 64),
      ⌜aws'.length = aWords ∧ MemoOK (LpP ans) lpKind x.gen aws' ∧ StampsLe x.gen aws' ∧
        ∀ k, k < 16 → k ≠ lpKind → LiveFrom k x.gen x.aws x.gen aws'⌝ ∗ LpCells x aws' r :=
  X86WP.Heap.Entails.sepExists_right aws (SepProp.pure_intro hok)

/-- **A return with nothing pushed**, whatever is answered. -/
theorem lp_retA0 {ans : Handle → Option Bool} {x : LArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    {aws : List (BitVec 64)}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hok : AOK ans x aws)
    (hres : LpAns ans x.h st.regs)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      (LpCells x aws t.regs.rsp.toBitVec ∗ R)) :
    (lpGoC ans).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  refine SepProp.Satisfies.mono ?_ hm
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono_left (post_intro hok)))

/-- **A return with nothing pushed.** -/
theorem lp_ret0 {ans : Handle → Option Bool} {x : LArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    {aws : List (BitVec 64)} {b : Bool}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hok : AOK ans x aws)
    (hans : ans x.h = some b) (hres : st.regs.rax.toBitVec = if b then 1#64 else 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      (LpCells x aws t.regs.rsp.toBitVec ∗ R)) :
    (lpGoC ans).Outcome 0 x R ra t ⟨st, ra⟩ :=
  lp_retA0 hrsp hdf hsaved hkept hok (.inl ⟨b, hans, hres⟩) hm

/-- **A return after the pops, whatever is answered** (`lp_go__pop`): the three pushed words (the slot address among them) go back into
the stack area. -/
theorem lp_retA3 {ans : Handle → Option Bool} {x : LArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    {aws : List (BitVec 64)} (hlo : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hok : AOK ans x aws)
    (hres : LpAns ans x.h st.regs)
    (hm : st.dmem ⊨ Mem3 x R ra t aws) :
    (lpGoC ans).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine lp_retA0 (aws := aws) hrsp hdf hsaved hkept hok hres (SepProp.Satisfies.mono ?_ hm)
  simp only [Mem3, LpCells]
  have hm3 := frame3_merge hlo t.regs.rbp.toBitVec t.regs.r13.toBitVec
  rw [memRegion_zero]
  refine SepProp.entails_trans (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono
    (SepProp.entails_refl _) (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono
      (pointsTo64_memRegion _ _) (SepProp.entails_refl _))))) ?_
  refine SepProp.entails_trans (Q := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ emp ∗
        (((X86WP.Heap.pointsToWords32 x.B x.us) ∗ ConLecheX86.Prove.F9.pointsToWords32RO x.ps x.pv ∗
          ((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 532#64) ↦₃₂ x.gen) ∗ (x.A ↦₆₄* aws)) ∗
          (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
            ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗
            memRegion x.lo ((t.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat)) ∗ R)) (by xent) ?_
  refine SepProp.entails_trans (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono
    (SepProp.entails_refl _) (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono_left hm3)))) ?_
  xent

/-- **A return after the pops** (`lp_go__pop`): the three pushed words (the slot address among them) go back into
the stack area. -/
theorem lp_ret3 {ans : Handle → Option Bool} {x : LArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    {aws : List (BitVec 64)} {b : Bool} (hlo : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hok : AOK ans x aws)
    (hans : ans x.h = some b) (hres : st.regs.rax.toBitVec = if b then 1#64 else 0#64)
    (hm : st.dmem ⊨ Mem3 x R ra t aws) :
    (lpGoC ans).Outcome 0 x R ra t ⟨st, ra⟩ :=
  lp_retA3 hlo hrsp hdf hsaved hkept hok (.inl ⟨b, hans, hres⟩) hm

/-- `lp_exh` with the memory as the region's assertion has it (`A ∗ (B ∗ R)`). -/
theorem lp_exh2 {ans : Handle → Option Bool} {x : LArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    {A B : SepProp} (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ A ∗ (B ∗ R)) :
    (lpGoC ans).Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ :=
  lp_exh (P := A ∗ B) h14 h15 hdf hkept (by rw [SepProp.sepConj_assoc]; exact hm)

/-! ## The header reads -/

omit [XHost] in
/-- The tag byte of a live node's header unit. -/
theorem rd_tag2 {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) : BitVec.setWidth 8 (us.getD h 0#32) = BitVec.ofNat 8 (tagOf v) := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  have ht := har.tag_byte hent
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hlt := ConLecheX86.Prove.F10.B3.rd_tagOf_lt ent.node
  exact ht.trans (Nat.mod_eq_of_lt (by omega)).symm

omit [XHost] in
/-- **The F_LPARAM bit**: clear iff the node's `hasLP` is false. -/
theorem rd_lp2 {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) : (us.getD h 0#32 &&& 512#32 = 0#32) ↔ st.hasLP h = false := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  have hlp : (fld (hdrAt us h) 9 1 = 1) = (ent.hdr.lp = true) := (har.node h ent hent).1.lp
  have hh : st.hasLP h = ent.hdr.lp := by
    simp [Store.hasLP, Store.hdrD, Store.hdr?, hent]
  have hw : BitVec.setWidth 32 (hdrAt us h) = us.getD h 0#32 := by
    unfold hdrAt; exact BitVec.setWidth_setWidth_of_le _ (by decide)
  rw [← hw, ConLecheX86.Prove.F10.B3.rd_and512_iff, hh, hlp]
  simp

omit [XHost] in
/-- A live node lies in the arena units, from unit 2, in at least 3 units; the arena has at most `2 ^ 32` units. -/
theorem rd_live2 {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) :
    2 ≤ h ∧ h + v.units ≤ us.length ∧ 3 ≤ v.units ∧ us.length ≤ 2 ^ 32 := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  have h1 := hwf.span h ent hent
  have h2 := hwf.top_le
  have h3 := hwf.cap_le
  have h4 := har.len
  have h5 : 3 ≤ ent.node.units := by
    unfold Node.units; split
    · omega
    · have := ConLecheX86.Prove.Store.two_le_words ent.node; omega
  simp only [Handle] at *
  omega

omit [XHost] in
theorem compound_units {v : Node} (hc : Compound v) : v.units = 2 * v.words := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> first | exact False.elim hc | rfl

omit [XHost] in
theorem compound_of_tag {v : Node} {k : Nat} (h : tagOf v = k)
    (hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 8 ∨ k = 11 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 21) :
    Compound v := by
  subst h
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf, Compound] at hk ⊢

omit [XHost] in
theorem compound3_of_tag {v : Node} {k : Nat} (h : tagOf v = k) (hk : k = 5 ∨ k = 6 ∨ k = 7) :
    Compound3 v := by
  subst h
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf, Compound3] at hk ⊢

end ConLecheX86.F2.Prove.F9.Lp
