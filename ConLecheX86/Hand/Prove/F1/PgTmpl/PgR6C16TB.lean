import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16B
import ConLecheX86.Prove.F1.SkipWs
import ConLecheX86.Prove.F1.PsStr
import ConLecheX86.Prove.F1.PsStrC16
import ConLecheX86.Prove.F1.PiKey
import ConLecheX86.Prove.F1.PsNat
import X86WP.Heap.LendContract
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16TB
import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F1.PgTmplCode

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open_if_ns ConLecheX86.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)

open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)  
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)

set_option maxRecDepth 8192

/-- The LREC kinds of the object loop, as a list. -/
def kindsL_r6 : List Nat := [1, 2, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21]

theorem kinds_mem_r6 {k : Nat} (hk : IsObjKind k) : k ∈ kindsL_r6 := by
  unfold IsObjKind at hk
  simp only [kindsL_r6, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- The words of LREC a row of value kind `vk` at word `o` reads (as `rowWords`). -/
def rwds_r6 (vk o : Nat) : List Nat :=
  if vk = 3 ∨ vk = 4 then [o, o + 1] else if vk = 6 then [7, 8] else if vk = 7 then [] else [o]

theorem rowWords_eq_r6 (k j : Nat) : rowWords k j = rwds_r6 (drowVk k j) (drowW k j) := rfl

/-- The descriptor facts R6 reads, decided on the table. -/
theorem tab_r6 : ∀ k ∈ kindsL_r6, nrows k ≤ 7 ∧ ∀ j ∈ List.range 7, j < nrows k →
    (drowVk k j = 5 → ∀ j' ∈ List.range 7, j' < nrows k → drowVk k j' ≠ 4) ∧
    (drowVk k j = 6 → ∀ j' ∈ List.range 7, j' < nrows k → j' ≠ j → 7 ∉ rowWords k j' ∧ 8 ∉ rowWords k j') := by
  decide +kernel

theorem nrows_le_r6 {k : Nat} (hk : IsObjKind k) : nrows k ≤ 7 := (tab_r6 k (kinds_mem_r6 hk)).1

theorem binfo_nostr_r6 {k j : Nat} (hk : IsObjKind k) (hj : j < nrows k) (hv : drowVk k j = 5) :
    ∀ j' < nrows k, drowVk k j' ≠ 4 := by
  have h7 := nrows_le_r6 hk
  intro j' hj'
  exact ((tab_r6 k (kinds_mem_r6 hk)).2 j (List.mem_range.mpr (by omega)) hj).1 hv j'
    (List.mem_range.mpr (by omega)) hj'

theorem hints_words_r6 {k j : Nat} (hk : IsObjKind k) (hj : j < nrows k) (hv : drowVk k j = 6) :
    ∀ j' < nrows k, j' ≠ j → 7 ∉ rowWords k j' ∧ 8 ∉ rowWords k j' := by
  have h7 := nrows_le_r6 hk
  intro j' hj' hne
  exact ((tab_r6 k (kinds_mem_r6 hk)).2 j (List.mem_range.mpr (by omega)) hj).2 hv j'
    (List.mem_range.mpr (by omega)) hj' hne

/-! ## RowAt / RowZero / OEnc kept -/

theorem natsAt_c_r6 {wi wi' : LImg} (hc : wi'.c = wi.c) {ptr : BitVec 64} {cnt : Nat} {xs : List Nat}
    (h : NatsAt wi ptr cnt xs) : NatsAt wi' ptr cnt xs := by
  unfold NatsAt at *; rw [hc]; exact h

theorem wn_congr_r6 {lr lr' : List (BitVec 64)} {i : Nat} (h : wd lr' i = wd lr i) : PgLine.wn lr' i = PgLine.wn lr i :=
  congrArg BitVec.toNat h

theorem rowAt_congr_r6 {base : BitVec 64} {L : List (BitVec 8)} {wi wi' : LImg} {lr lr' : List (BitVec 64)}
    {fresh fresh' : Bool} {vk o : Nat} {rv : RV} (hc : wi'.c = wi.c)
    (hw : ∀ i ∈ rwds_r6 vk o, wd lr' i = wd lr i)
    (hf : vk = 4 → fresh' = true → fresh = true ∧ ∀ ptr s, StrAt base L wi ptr s → StrAt base L wi' ptr s)
    (h : RowAt base L wi lr fresh vk o rv) : RowAt base L wi' lr' fresh' vk o rv := by
  unfold RowAt at *
  unfold rwds_r6 at hw
  by_cases h1 : vk = 1
  · subst h1
    simp only [ite_true] at h ⊢
    obtain ⟨n, hn, hw'⟩ := h
    refine ⟨n, hn, ?_⟩
    rw [wn_congr_r6 (hw o (by simp))]; exact hw'
  by_cases h2 : vk = 2
  · subst h2
    simp only [ite_true, show (2 = 1) = False by decide, ite_false] at h ⊢
    obtain ⟨n, hn, hw'⟩ := h
    refine ⟨n, hn, ?_⟩
    rw [wn_congr_r6 (hw o (by simp))]; exact hw'
  by_cases h3 : vk = 3
  · subst h3
    simp only [show (3 = 1) = False by decide, show (3 = 2) = False by decide, ite_false, ite_true,
      true_or] at h hw ⊢
    obtain ⟨xs, hx, hn⟩ := h
    refine ⟨xs, hx, ?_⟩
    rw [hw o (by simp), wn_congr_r6 (hw (o + 1) (by simp))]; exact natsAt_c_r6 hc hn
  by_cases h4 : vk = 4
  · subst h4
    simp only [show (4 = 1) = False by decide, show (4 = 2) = False by decide, show (4 = 3) = False by decide,
      ite_false, ite_true, or_true] at h hw ⊢
    obtain ⟨s, hs, hn, hst⟩ := h
    refine ⟨s, hs, by rw [wn_congr_r6 (hw (o + 1) (by simp))]; exact hn, fun hf' => ?_⟩
    obtain ⟨hf1, hf2⟩ := hf rfl hf'
    rw [hw o (by simp)]; exact hf2 _ _ (hst hf1)
  by_cases h5 : vk = 5
  · subst h5
    simp only [show (5 = 1) = False by decide, show (5 = 2) = False by decide, show (5 = 3) = False by decide,
      show (5 = 4) = False by decide, ite_false, ite_true, or_self, show (5 = 6) = False by decide,
      show (5 = 7) = False by decide] at h hw ⊢
    obtain ⟨n, hn, hw'⟩ := h
    refine ⟨n, hn, ?_⟩
    rw [wn_congr_r6 (hw o (by simp))]; exact hw'
  by_cases h6 : vk = 6
  · subst h6
    simp only [show (6 = 1) = False by decide, show (6 = 2) = False by decide, show (6 = 3) = False by decide,
      show (6 = 4) = False by decide, show (6 = 5) = False by decide, ite_false, ite_true, or_self] at h hw ⊢
    obtain ⟨n, hn, h7, h8⟩ := h
    exact ⟨n, hn, by rw [wn_congr_r6 (hw 7 (by simp))]; exact h7, by rw [wn_congr_r6 (hw 8 (by simp))]; exact h8⟩
  simp only [h1, h2, h3, h4, h5, h6, ite_false] at h ⊢

theorem rowZero_congr_r6 {lr lr' : List (BitVec 64)} {vk o : Nat} (hw : ∀ i ∈ rwds_r6 vk o, wd lr' i = wd lr i)
    (h : RowZero lr vk o) : RowZero lr' vk o := by
  unfold RowZero at *
  unfold rwds_r6 at hw
  by_cases h34 : vk = 3 ∨ vk = 4
  · simp only [h34, ite_true] at h hw ⊢
    rw [hw o (by simp), hw (o + 1) (by simp)]; exact h
  · simp only [h34, ite_false] at h hw ⊢
    by_cases h6 : vk = 6
    · simp only [h6, ite_true] at h hw ⊢
      rw [hw 7 (by simp), hw 8 (by simp)]; exact h
    · simp only [h6, ite_false] at h hw ⊢
      by_cases h7 : vk = 7
      · simp only [h7, ite_true] at h ⊢
      · simp only [h7, ite_false] at h hw ⊢
        rw [hw o (by simp)]; exact h

/-- A callee that changes STRBUF only: `OEnc` kept for a kind without a STRING row. -/
theorem oenc_sbuf_r6 {k : Nat} {base : BitVec 64} {L : List (BitVec 8)} {wi wi' : LImg} {lr : List (BitVec 64)}
    {st : (okind k).σ} {seen : Nat} {fresh : Bool} (h : OEnc k base L wi lr st seen fresh)
    (hns : ∀ j < nrows k, drowVk k j ≠ 4) (hc : wi'.c = wi.c) : OEnc k base L wi' lr st seen fresh := by
  obtain ⟨hrows, hfr⟩ := h
  refine ⟨fun j hj => ⟨fun hs => ?_, (hrows j hj).2⟩, hfr⟩
  exact rowAt_congr_r6 hc (fun _ _ => rfl) (fun h4 => absurd h4 (hns j hj)) ((hrows j hj).1 hs)

theorem testBit_or_pow_r6 (seen j j' : Nat) :
    (seen ||| 2 ^ j).testBit j' = (seen.testBit j' || decide (j' = j)) := by
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases h : j' = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem oenc_hints_r6 {k j : Nat} {base : BitVec 64} {L : List (BitVec 8)} {wi wi' : LImg}
    {lr lr' : List (BitVec 64)} {st st' : (okind k).σ} {seen : Nat} {fresh : Bool} {hh : HintsRec}
    (h : OEnc k base L wi lr st seen fresh) (hk : IsObjKind k) (hj : j < nrows k) (hsj : seen.testBit j = false)
    (hv : drowVk k j = 6) (hget : (okind k).get st' j = .hints hh)
    (hfr : ∀ j' < nrows k, j' ≠ j → (okind k).get st' j' = (okind k).get st j') (hc : wi'.c = wi.c)
    (hw : ∀ i, i ≠ 7 → i ≠ 8 → wd lr' i = wd lr i) (h7 : PgLine.wn lr' 7 = hCode hh) (h8 : PgLine.wn lr' 8 = hHeight hh) :
    OEnc k base L wi' lr' st' (seen ||| 2 ^ j) false := by
  obtain ⟨hrows, -⟩ := h
  refine ⟨fun j' hj' => ?_, fun _ => ⟨j, hj, by rw [testBit_or_pow_r6]; simp, hv⟩⟩
  by_cases hjj : j' = j
  · subst hjj
    refine ⟨fun _ => ?_, fun h' => by rw [testBit_or_pow_r6] at h'; simp at h'⟩
    rw [hv, hget]
    unfold RowAt
    simp only [show (6 = 1) = False by decide, show (6 = 2) = False by decide, show (6 = 3) = False by decide,
      show (6 = 4) = False by decide, show (6 = 5) = False by decide, ite_false, ite_true]
    exact ⟨hh, rfl, h7, h8⟩
  · have hb : (seen ||| 2 ^ j).testBit j' = seen.testBit j' := by rw [testBit_or_pow_r6]; simp [hjj]
    obtain ⟨hn7, hn8⟩ := hints_words_r6 hk hj hv j' hj' hjj
    have hw' : ∀ i ∈ rwds_r6 (drowVk k j') (drowW k j'), wd lr' i = wd lr i := by
      intro i hi
      rw [← rowWords_eq_r6] at hi
      exact hw i (fun e => hn7 (e ▸ hi)) (fun e => hn8 (e ▸ hi))
    rw [hb, hfr j' hj' hjj]
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · exact rowAt_congr_r6 hc hw' (fun _ hf => absurd hf (by simp)) ((hrows j' hj').1 hs)
    · obtain ⟨hz, hi⟩ := (hrows j' hj').2 hs
      exact ⟨rowZero_congr_r6 hw' hz, hi⟩

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-! ### R6 helpers: memory and calls -/

omit [XHost] in
theorem lend_split_r6 (a : BitVec 64) (L : List (BitVec 8)) {j : Nat} (hj : j ≤ L.length) :
    (a ↦ᵣ L) = (a ↦ᵣ L.take j) ∗ ((a + BitVec.ofNat 64 j) ↦ᵣ L.drop j) := by
  conv => lhs; rw [← List.take_append_drop j L]
  rw [pointsToBytesRO_append, List.length_take, Nat.min_eq_left hj]

theorem wpS_slot_r6 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M F : SepProp} {r : BitVec 64} (hM : M ⊢ memRegion r 16 ∗ F)
    (h : ∀ w0 w1 : BitVec 64, wpS p Q E s (Satisfies ((r ↦₆₄* [w0, w1]) ∗ F))) : wpS p Q E s (Satisfies M) := by
  intro m hm
  have h1 := Satisfies.mono hM hm
  rw [show (16 : Nat) = 8 + 8 from rfl, memRegion_split r 8 8 (by omega), memRegion_eight, memRegion_eight] at h1
  simp only [sepExists_sepConj, sepConj_sepExists] at h1
  obtain ⟨hp, hh, hk⟩ := h1
  obtain ⟨v, hh⟩ := hh
  obtain ⟨w, hh⟩ := hh
  refine h w v m ⟨hp, ?_, hk⟩
  rw [pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
  exact hh

omit [XHost] in
theorem words2_region_r6 (r a b : BitVec 64) : (r ↦₆₄* [a, b]) ⊢ memRegion r 16 := by
  rw [pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp,
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split r 8 8 (by omega)]
  exact sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)

omit [XHost] in
theorem dup_r6 {D P X : SepProp} (hD : ROPlain D) (h1 : P ⊢ D ∗ X) (h2 : D ∗ X ⊢ P) : P ⊢ D ∗ P := by
  refine entails_trans h1 (entails_trans (sepConj_mono_left (Lend.dup hD)) ?_)
  rw [sepConj_assoc]; exact sepConj_mono_right h2

/-- The post of a lent call opened. -/
theorem wpS_openL_r6 {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B O F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b ∗ (O ∗ F))))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((O ∗ ∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) := by
  rw [sepConj_assoc O, sepConj_left_comm O]
  exact wpS_open2 h

/-- `ps_str` with STRBUF's base word and its size word `S_STRBUF_BYTES` (read-write in `pg_line`'s cells) lent
read-only. -/
def strOwn_r6 (x : PsStrC16.StrArgs) (_ : MachineData) : SepProp :=
  ((x.S + 1616#64) ↦₆₄ x.base) ∗ ((x.S + 2176#64) ↦₆₄ BitVec.ofNat 64 x.cap)
def strQ_r6 (x : PsStrC16.StrArgs) (_ : MachineData) : SepProp :=
  (x.p ↦ᵣ x.L) ∗ (PsStr.clsAddr ↦ᵣ PsStr.clsBytes) ∗ (x.sl ↦₆₄* [x.w0, x.w1]) ∗ (x.base ↦ₛ x.buf)
def strQ'_r6 (x : PsStrC16.StrArgs) (_ s : MachineData) : SepProp :=
  ∃∗ ptr : BitVec 64, ∃∗ buf' : List (BitVec 8),
    ⌜PsStrC16.StrRes x s.regs.rax.toBitVec s.regs.rdx.toBitVec ptr buf'⌝ ∗
    ((x.sl ↦₆₄* [ptr, s.regs.rax.toBitVec]) ∗ (x.base ↦ₛ buf'))

omit [XHost] in
theorem post_str_r6 {φ : Prop} {A B C C' D E : SepProp} :
    ⌜φ⌝ ∗ (A ∗ B ∗ C ∗ C' ∗ D ∗ E) ⊢ (⌜φ⌝ ∗ (D ∗ E)) ∗ anyHeap := by
  refine pure_elim (fun hφ => ?_)
  have e : (A ∗ B ∗ C ∗ C' ∗ D ∗ E) = ((D ∗ E) ∗ (A ∗ B ∗ C ∗ C')) := by ac_rfl
  rw [e]
  exact sepConj_mono (pure_intro hφ) (entails_anyHeap _)

theorem lend_str_r6 {dc : Nat} (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str")) :
    (lendC PsStrC16.psStrC strOwn_r6 strQ_r6 strQ'_r6).Meets dc (Kraken.Labels.label! "ps_str") :=
  meets_lend hstr strOwn_r6
    (fun x _ => ((x.S + 1616#64) ↦₆₄ᵣ x.base) ∗ ((x.S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap)) strQ_r6 strQ'_r6
    (fun _ _ => Lends.sepConj (Lends.pointsTo64 _ _) (Lends.pointsTo64 _ _))
    (fun _ _ => by simp only [strQ_r6, PsStrC16.psStrC, PsStrC16.clsAddr, PsStr.clsAddr]; xent)
    (fun _ _ _ => by
      simp only [PsStrC16.psStrC, strQ'_r6]
      exact Lend.post_sepExists fun _ => Lend.post_sepExists fun _ => post_str_r6)
    (fun _ _ _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _)
        (SepProp.NoRO.sepConj (SepProp.NoRO.pointsToWords64 _ _) (SepProp.NoRO.pointsToBytes _ _)))

omit [XHost] in
theorem Wcells_r6 [XHost] (S : BitVec 64) (wi : LImg) :
    (W cap pre).cells S wi = (Decl.DeclCells S wi.d ∗ LCellsC cap S wi) := rfl

/-- A give-up of a callee called at `s` (`r14`, `r15` there as at the entry `t`): `pg_line`'s end. -/
theorem pg_end_r6' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64}
    {t s st : MachineData} {a : Int64} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hkept : Kept t s) (hends : GiveUpAt s a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1, Kept.trans' hkept hends.2.2.2.2⟩,
    hm⟩

/-- `pg_line`'s own give-up at `cl_reject`. -/
theorem pg_give_r6' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64}
    {t st : MachineData} (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, Kraken.Labels.label! "cl_reject"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, hdf, hkept⟩, hm⟩

omit [XHost] in
theorem give_mem_r6 {m : DataMem} {A B : SepProp} (hm : m ⊨ A ∗ B) : m ⊨ anyHeap ∗ B :=
  SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb_r6 {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- Everything in front of the frame `R` dropped into `anyHeap`. -/
macro "r6_drop " h:ident : tactic =>
  `(tactic| (simp only [sepConj_assoc] at $h:ident; replace $h:ident := give_mem_r6 $h:ident; repeat (first | exact $h:ident | replace $h:ident := any_absorb_r6 $h:ident)))

/-- The callee's stack at a call from a cut (`rsp` = `r`, the entry's `rsp` `r + 72`). -/
theorem stk_call_r6 {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 72#64) (hstk : StackAt (dc + 80) tr)
    (hdc : dc + 88 < 2 ^ 64) : StackAt dc (r - 8) := by
  subst hsp
  have e : r - 8 - BitVec.ofNat 64 dc = r + 72#64 - BitVec.ofNat 64 (dc + 80) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; bv_omega
  refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> omega

/-- The frame's 72 bytes at the cut's `rsp` are writable. -/
theorem frame_wr_r6 {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 72#64) (hstk : StackAt (dc + 80) tr)
    (hdc : dc + 88 < 2 ^ 64) : WrOK r 72 := by
  subst hsp
  refine hstk.2.within ?_
  have e : r - (r + 72#64 - BitVec.ofNat 64 (dc + 80)) = BitVec.ofNat 64 (dc + 8) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; bv_omega
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

omit [XHost] in
theorem lineInv_drop_r6 {L : List (BitVec 8)} {i : Nat} (h : LineAt L) (hno : 0x0A#8 ∉ L.take i) :
    LineInv (L.drop i) := by
  obtain ⟨⟨eL, heL, hlen⟩, hL64⟩ := h
  have hi : i ≤ eL := by
    rcases Nat.lt_or_ge eL i with hc | hc
    · exfalso; apply hno
      rw [List.mem_iff_getElem?]
      exact ⟨eL, by rw [List.getElem?_take, if_pos hc, heL]⟩
    · exact hc
  refine ⟨⟨eL - i, ?_, ?_⟩, ?_⟩
  · rw [List.getElem?_drop, show i + (eL - i) = eL by omega, heL]
  · rw [List.length_drop]; omega
  · rw [List.length_drop]; omega

omit [XHost] in
theorem lf_lt_r6 {L : List (BitVec 8)} {i : Nat} (h : LineAt L) (hno : 0x0A#8 ∉ L.take i) : i + 65 ≤ L.length := by
  obtain ⟨⟨eL, heL, hlen⟩, hL64⟩ := h
  have hi : i ≤ eL := by
    rcases Nat.lt_or_ge eL i with hc | hc
    · exfalso; apply hno
      rw [List.mem_iff_getElem?]
      exact ⟨eL, by rw [List.getElem?_take, if_pos hc, heL]⟩
    · exact hc
  omega

omit [XHost] in
theorem addr_add_r6 (b : BitVec 64) (x c : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 c = b + BitVec.ofNat 64 (x + c) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

omit [XHost] in
theorem byte_eq_r6 {L : List (BitVec 8)} {o : Nat} {b : BitVec 8} (h : o < L.length)
    (hb : wordOfBytes .W8 ((L.drop o).take 1) = b) : L[o]? = some b := by
  rw [take1_of_lt h] at hb
  have := wob8_toNat L[o]
  rw [hb] at this
  rw [List.getElem?_eq_getElem h, BitVec.eq_of_toNat_eq this.symm]

theorem wpS_rd_r6 {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M F : SepProp} {a addr : BitVec 64} {L : List (BitVec 8)} (o : Nat) (w : Width)
    (hM : M ⊢ (a ↦ᵣ L) ∗ F) (hb : o + w.bytes ≤ L.length) (haddr : addr = a + BitVec.ofNat 64 o)
    (h : X86WP.MemRd (Satisfies M) addr w (wordOfBytes w ((L.drop o).take w.bytes)) →
      wpS pr Q E s (Satisfies M)) :
    wpS pr Q E s (Satisfies M) := h (rd_at o w hM hb haddr)

/-! ### R6 helpers: the cut invariants kept -/

omit [XHost] in
theorem sat_slotback_r6 {m : DataMem} {M F T : SepProp} {r a b : BitVec 64} (hM : M ⊢ (r ↦₆₄* [a, b]) ∗ F)
    (hT : memRegion r 16 ∗ F ⊢ T) (hm : m ⊨ M) : m ⊨ T :=
  Satisfies.mono (entails_trans hM (entails_trans (sepConj_mono_left (words2_region_r6 r a b)) hT)) hm

theorem pm_lt_r6 {x : RArgs V cap pre} {a b r1 r2 : Nat} (hab : a < b) (hb : b ≤ x.L.length + 1)
    (hr : r1 < 2 ^ 29 := by omega) : pm V cap pre x b r1 < pm V cap pre x a r2 := by
  simp only [pm, K]
  have h1 : x.L.length + 1 - b + 1 ≤ x.L.length + 1 - a := by omega
  have h2 := Nat.mul_le_mul_right (x.L.length + 2 ^ 29) h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

theorem pm_rk_r6 {x : RArgs V cap pre} {a r1 r2 : Nat} (h : r1 < r2) : pm V cap pre x a r1 < pm V cap pre x a r2 := by
  simp only [pm]; omega

theorem linv_wi_r6 {x : RArgs V cap pre} {B S : BitVec 64} {g : LS} {lr' : List (BitVec 64)}
    {sb' : List (BitVec 8)} (h : LInv V cap pre x B S g) (hl : lr'.length = 12) (hs : sb'.length = cap)
    (h1 : wd lr' 1 = wd g.wi.lr 1) :
    LInv V cap pre x B S { g with wi := { g.wi with lr := lr', sbuf := sb' } } := by
  obtain ⟨⟨hi, hv, hd, hok⟩, hacc, hdec, hw1, hc, hnl, hkp⟩ := h
  exact ⟨⟨hi, hv, hd, { hok with lr := hl, sbuf := hs }⟩, hacc, hdec,
    ⟨fun a b => (wn_congr_r6 h1).trans (hw1.1 a b), fun a => h1.trans (hw1.2 a)⟩, hc, hnl, hkp⟩

theorem obase_sbuf_r6 {x : RArgs V cap pre} {g : LS} {o : OS} {s s' : MachineData} {sb' : List (BitVec 8)}
    (h : OBase V cap pre x g o s) (hns : ∀ j < nrows o.k, drowVk o.k j ≠ 4) (hrbp : s'.regs.rbp = s.regs.rbp) :
    OBase V cap pre x { g with wi := { g.wi with sbuf := sb' } } o s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, oenc_sbuf_r6 h13 hns rfl, h14, h15, h16, hrbp ▸ h17⟩

omit [XHost] in
theorem wd_set_ne_r6 {lr : List (BitVec 64)} {i i' : Nat} {v : BitVec 64} (h : i' ≠ i) :
    wd (lr.set i v) i' = wd lr i' := by
  simp only [wd, List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm h, if_false]

omit [XHost] in
theorem wd_set_eq_r6 {lr : List (BitVec 64)} {i : Nat} {v : BitVec 64} (h : i < lr.length) :
    wd (lr.set i v) i = v := by
  simp [wd, List.getD_eq_getElem?_getD, List.getElem?_set, h]

omit [XHost] in
theorem u32_step_r6 {seen j : Nat} {mask : UInt32} (hm : mask.toNat = 2 ^ j) (hs : seen < 2 ^ 32)
    (hj : 2 ^ j < 2 ^ 32) (hb : seen.testBit j = false) :
    UInt32.ofNat seen &&& mask = 0 ∧ UInt32.ofNat seen ||| mask = UInt32.ofNat (seen ||| 2 ^ j) := by
  have hand : seen &&& 2 ^ j = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases h : j = i
    · subst h; simp [hb]
    · simp [h]
  have hor : seen ||| 2 ^ j < 2 ^ 32 := Nat.or_lt_two_pow hs hj
  have e1 : (UInt32.ofNat seen).toNat = seen := UInt32.toNat_ofNat_of_lt' hs
  have e2 : (UInt32.ofNat (seen ||| 2 ^ j)).toNat = seen ||| 2 ^ j := UInt32.toNat_ofNat_of_lt' hor
  constructor
  · apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, e1, hm, hand]; rfl
  · apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_or, e1, e2, hm]

omit [XHost] in
theorem dm_row_r6 {o : OS} {j : Nat} {v : Json} {rv : RV} (hk : IsObjKind o.k) (hj : j < nrows o.k)
    (hsj : o.seen.testBit j = false) (hs : o.seen < 2 ^ nrows o.k)
    (hdm : decodeMembers (okind o.k).fields o.okvs 0 (okind o.k).init = .ok (UInt32.ofNat o.seen, o.st))
    (hrv : rvOf (drowVk o.k j) v = some rv) :
    ∃ st', decodeMembers (okind o.k).fields (o.okvs ++ [(descSpell o.k j, v)]) 0 (okind o.k).init =
        .ok (UInt32.ofNat (o.seen ||| 2 ^ j), st') ∧ (okind o.k).get st' j = rv ∧
      ∀ j' < nrows o.k, j' ≠ j → (okind o.k).get st' j' = (okind o.k).get o.st j' := by
  obtain ⟨-, -, -, -, -, f, hf, hm, hfo⟩ := desc_row_pk hk hj
  obtain ⟨st', hr, hg, hfr⟩ := hfo v o.st rv hrv
  have h7 := nrows_le_r6 hk
  have hj32 : 2 ^ j < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hs32 : o.seen < 2 ^ 32 := Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨ha, ho⟩ := u32_step_r6 hm hs32 hj32 hsj
  exact ⟨st', by rw [dm_step_pj hdm hf ha hr, ho], hg, hfr⟩

theorem obase_hints_r6 {x : RArgs V cap pre} {g : LS} {o : OS} {s s' : MachineData} {j e : Nat} {v : Json}
    {hh : HintsRec} {wi' : LImg} {st' : (okind o.k).σ}
    (h : OBase V cap pre x g o s) (hj : j < nrows o.k) (hsj : o.seen.testBit j = false) (hvk : drowVk o.k j = 6)
    (hdm : decodeMembers (okind o.k).fields (o.okvs ++ [(descSpell o.k j, v)]) 0 (okind o.k).init =
      .ok (UInt32.ofNat (o.seen ||| 2 ^ j), st'))
    (hget : (okind o.k).get st' j = .hints hh)
    (hfr : ∀ j' < nrows o.k, j' ≠ j → (okind o.k).get st' j' = (okind o.k).get o.st j')
    (hc : wi'.c = g.wi.c) (hw : ∀ i, i ≠ 7 → i ≠ 8 → wd wi'.lr i = wd g.wi.lr i)
    (h7 : PgLine.wn wi'.lr 7 = hCode hh) (h8 : PgLine.wn wi'.lr 8 = hHeight hh)
    (hce : o.c < e) (he : e < x.L.length) (hnl : 0x0A#8 ∉ x.L.take e) (hrbp : s'.regs.rbp = s.regs.rbp) :
    OBase V cap pre x { g with wi := wi' }
      ⟨o.k, o.r, o.cv, e, o.okvs ++ [(descSpell o.k j, v)], o.seen ||| 2 ^ j, st', false⟩ s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7', h8', h9, -, -, h12, h13, -, h15, h16, h17⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7', h8', (show o.cv < e by omega), he, hnl,
    (wn_congr_r6 (hw 0 (by decide) (by decide))).trans h12,
    oenc_hints_r6 h13 h5 hj hsj hvk hget hfr hc hw h7 h8, hdm, ?_, ?_, hrbp ▸ h17⟩
  · exact Nat.or_lt_two_pow h15 (Nat.pow_lt_pow_right (by decide) hj)
  · intro j' hj' hb hv4
    by_cases hjj : j' = j
    · subst hjj; rw [hvk] at hv4; exact absurd hv4 (by decide)
    · rw [testBit_or_pow_r6] at hb
      simp only [hjj, decide_false, Bool.or_false] at hb
      obtain ⟨sb, str, rest, e1, e2, e3, e4, e5⟩ := h16 j' hj' hb hv4
      exact ⟨sb, str, rest, e1, (hfr j' hj' hjj).trans e2, e3, e4, e5⟩

/-- The HINTS row unseen: words 7, 8 are 0. -/
theorem hints_zero_r6 {k j : Nat} {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {lr : List (BitVec 64)}
    {st : (okind k).σ} {seen : Nat} {fresh : Bool} (h : OEnc k base L wi lr st seen fresh) (hj : j < nrows k)
    (hsj : seen.testBit j = false) (hv : drowVk k j = 6) : wd lr 7 = 0#64 ∧ wd lr 8 = 0#64 := by
  have hz := ((h.1 j hj).2 hsj).1
  rw [hv] at hz
  unfold RowZero at hz
  simpa using hz

omit [XHost] in
theorem lrec_mid_r6 (a : BitVec 64) (lr : List (BitVec 64)) (h : lr.length = 12) :
    (a ↦₆₄* lr) = (a ↦₆₄* lr.take 7) ∗ ((a + 56#64) ↦₆₄ wd lr 7) ∗ ((a + 64#64) ↦₆₄ wd lr 8) ∗
      ((a + 72#64) ↦₆₄* lr.drop 9) := by
  rw [ConLecheX86.WordArrays.words_split a lr 7 (by omega), List.drop_eq_getElem_cons (show 8 < lr.length by omega),
    pointsToWords64_cons]
  have e1 : BitVec.ofNat 64 7 * 8#64 = 56#64 := by decide
  have e2 : a + 56#64 + 8#64 = a + 64#64 := by rw [BitVec.add_assoc]; rfl
  have e3 : a + 64#64 + 8#64 = a + 72#64 := by rw [BitVec.add_assoc]; rfl
  rw [e1, e2, e3]
  have e4 : lr[8] = wd lr 8 := by
    simp only [wd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 8 < lr.length by omega),
      Option.getD_some]
  rw [e4]

omit [XHost] in
theorem lrec_set2_r6 (a : BitVec 64) (lr : List (BitVec 64)) (h : lr.length = 12) (u v : BitVec 64) :
    (a ↦₆₄* (lr.set 7 u).set 8 v) = (a ↦₆₄* lr.take 7) ∗ ((a + 56#64) ↦₆₄ u) ∗ ((a + 64#64) ↦₆₄ v) ∗
      ((a + 72#64) ↦₆₄* lr.drop 9) := by
  rw [lrec_mid_r6 a _ (by simp only [List.length_set]; exact h)]
  have t1 : ((lr.set 7 u).set 8 v).take 7 = lr.take 7 := by
    rw [List.take_set_of_le (by omega), List.take_set_of_le (by omega)]
  have t2 : ((lr.set 7 u).set 8 v).drop 9 = lr.drop 9 := by
    rw [List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega)]
  have t3 : wd ((lr.set 7 u).set 8 v) 7 = u := by
    rw [wd_set_ne_r6 (by decide), wd_set_eq_r6 (by omega)]
  have t4 : wd ((lr.set 7 u).set 8 v) 8 = v := wd_set_eq_r6 (by simp only [List.length_set]; omega)
  rw [t1, t2, t3, t4]

omit [XHost] in
theorem lrec_set1_r6 (a : BitVec 64) (lr : List (BitVec 64)) (h : lr.length = 12) (u : BitVec 64) :
    (a ↦₆₄* lr.set 7 u) = (a ↦₆₄* lr.take 7) ∗ ((a + 56#64) ↦₆₄ u) ∗ ((a + 64#64) ↦₆₄ wd lr 8) ∗
      ((a + 72#64) ↦₆₄* lr.drop 9) := by
  rw [lrec_mid_r6 a _ (by simp only [List.length_set]; exact h), List.take_set_of_le (by omega),
    List.drop_set_of_lt (by omega), wd_set_eq_r6 (by omega), wd_set_ne_r6 (by decide)]

omit [XHost] in
theorem lrec_set1n_r6 (S : BitVec 64) (lr : List (BitVec 64)) (h : lr.length = 12) (u : BitVec 64) :
    ((S + 1280#64) ↦₆₄* lr.set 7 u) = ((S + 1280#64) ↦₆₄* lr.take 7) ∗ ((S + 1336#64) ↦₆₄ u) ∗
      ((S + 1344#64) ↦₆₄ wd lr 8) ∗ ((S + 1352#64) ↦₆₄* lr.drop 9) := by
  have e1 : (1280#64 + 56#64 : BitVec 64) = 1336#64 := by decide
  have e2 : (1280#64 + 64#64 : BitVec 64) = 1344#64 := by decide
  have e3 : (1280#64 + 72#64 : BitVec 64) = 1352#64 := by decide
  rw [lrec_set1_r6 _ lr h u, BitVec.add_assoc S 1280#64 56#64, BitVec.add_assoc S 1280#64 64#64,
    BitVec.add_assoc S 1280#64 72#64, e1, e2, e3]

/-- `oval 5` (`pg_line__obinfo`): a binder info string, checked by `ps_str`, its row on the BINFO table. -/
theorem r_obinfo' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str")) (hkey : Key.keyC.Meets dc (Kraken.Labels.label! "pi_key"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.oval 5 g o j cv') := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, h12, hob, ⟨hj, hsj, hom, hcc, hat, hdi, hsi, hs16⟩,
    hvk, -, -, h13⟩ := hpre
  have hcvl : cv' < x.L.length := hat.1
  have hrd : RdOK s.regs.rdi.toBitVec 1 := by
    rw [hdi]; exact hrL.sub cv' 1 (by omega)
  simp only [FMem] at hmem ⊢
  refine wpS_rd_r6 (a := x.base) (L := x.L) cv' .W8 (addr := s.regs.rdi.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdi (fun r0 => ?_)
  xrun hk
  · xend
    exact pg_give_r6' h14 h15 hdf hkept (by r6_drop hm)
  rename_i hq
  have hq' : x.L[cv']? = some 0x22#8 := byte_eq_r6 hcvl hq
  have hnl1 : 0x0A#8 ∉ x.L.take (cv' + 1) := nolf_succ_pj hat.2.1 hq' (by decide)
  have hla : LAccC cap t.regs.r14.toBitVec g.wi := hinv.2.1.2.2.2.2
  have hok : LOKc cap x.p g.wi := hinv.1.2.2.2
  have hfw := frame_wr_r6 hsp hstk hdc
  simp only [PCells, Wcells_r6, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, qw]
  rw [← h14, ← h15]
  refine wpS_slot_r6 (r := s.regs.rsp.toBitVec) (by xent) (fun w0 w1 => ?_)
  xcallHe (lend_str_r6 hstr) with (⟨x.base + BitVec.ofNat 64 (cv' + 1), x.L.drop (cv' + 1), s.regs.rsp.toBitVec, w0, w1,
    s.regs.r14.toBitVec, g.wi.sbase, g.wi.sbuf, cap⟩ : PsStrC16.StrArgs) (frame := F1)
  case hd => omega
  case hmem =>
    simp only [lendC, strOwn_r6, strQ_r6, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [lend_split_r6 x.base x.L (j := cv' + 1) (by omega)]
    refine entails_trans (dup_r6 (D := ((x.base + BitVec.ofNat 64 (cv' + 1)) ↦ᵣ x.L.drop (cv' + 1)) ∗
      (PsStr.clsAddr ↦ᵣ PsStr.clsBytes)) (X := ?dX) ((ROPlain.pointsToBytesRO _ _).sepConj
      (ROPlain.pointsToBytesRO _ _)) ?da ?db) ?dc
    case da => xent
    case db => xent
    case dc => xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, rfl, rfl, lineInv_drop_r6 hLA hnl1, hok.sbuf, hok.cap28⟩
    show s.regs.rdi.toBitVec + 1#64 = _
    rw [hdi, addr_add_r6]
  case hacc =>
    have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hla.1
    refine ⟨?_, hla.2.2.2.2.2.2, ?_, hfw.within (by simp), hla.2.2.1, by have h2176 := hla.rd_strbytes; rw [← h14] at h2176; exact h2176⟩
    · show RdOK (x.base + BitVec.ofNat 64 (cv' + 1)) (x.L.drop (cv' + 1)).length
      rw [List.length_drop]; exact hrL.sub (cv' + 1) _ (by omega)
    · show RdOK (s.regs.r14.toBitVec + 1616#64) 8
      exact RdOK.within_wr hS (by
        rw [show s.regs.r14.toBitVec + 1616#64 - s.regs.r14.toBitVec = 1616#64 by bv_omega]; decide)
  case hstk => exact stk_call_r6 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (pg_end_r6' h14 h15 hkept hends (by r6_drop hm')))
  case hret =>
    intro s2 _
    simp only [lendC, strOwn_r6, strQ'_r6]
    refine wpS_openL_r6 (fun ptr buf' hφ => ?_)
    have hbl : buf'.length = cap := by
      obtain ⟨n, str, -, hwh⟩ := hφ
      rcases hwh with ⟨-, hb, -⟩ | ⟨-, hb, -⟩
      · rw [hb]; exact hok.sbuf
      · exact hb
    xrun hk
    xcallHe hkey with (⟨x.base + BitVec.ofNat 64 cv', x.L.drop cv', PgTables.binfoAddr, PgTables.binfoW, 4⟩ :
      Key.Args) (frame := F2)
    case hd => omega
    case hmem =>
      simp only [Key.keyC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, PgTables.TabImg_def]
      rw [← lend_split_r6 x.base x.L (j := cv' + 1) (by omega), lend_split_r6 x.base x.L (j := cv') (by omega)]
      xent
    case hal => exact hal
    case hdf => rfl
    case hargs =>
      refine ⟨hdi, lineInv_drop_r6 hLA hat.2.1, rfl, rfl, ?_, ?_⟩
      · show (4 : Nat) < 2 ^ 31; decide
      · show 4 * 4 ≤ PgTables.binfoW.length; rw [PgTables.binfoW_length]; decide
    case hacc =>
      refine ⟨?_, ?_⟩
      · show RdOK (x.base + BitVec.ofNat 64 cv') (x.L.drop cv').length
        rw [List.length_drop]; exact hrL.sub cv' _ (by omega)
      · show RdOK PgTables.binfoAddr (8 * PgTables.binfoW.length)
        rw [PgTables.binfoW_length]; exact hla.2.2.2.2.2.1.2.2.1
    case hstk => exact stk_call_r6 hsp hstk hdc
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (pg_end_r6' h14 h15 hkept hends (by r6_drop hm')))
    case hret =>
      intro s3 hres3
      simp only [Key.keyC]
      obtain ⟨n, cs, r, hdx3, hax3, hr4, hn2, hnl, hnlf, hq3, -, hpv, hlet, hl15, hpk⟩ :=
        key_step_pj (L := x.L) (a := cv') rfl (by omega) hat.2.1 hres3
      obtain ⟨b, hb, hbc⟩ := binfo_pk hr4 hlet hl15 hpk
      xrun hk
      xcut (.ostore { g with wi := { g.wi with sbuf := buf' } } o j cv' (cv' + n) (.str (String.ofList cs)) (.binfo b))
      · have hob' := obase_sbuf_r6 (s' := s) (sb' := buf') hob (binfo_nostr_r6 hob.2.2.2.2.1 hj hvk) rfl
        refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩, linv_wi_r6 hinv hok.lr hbl rfl, h12,
          hob', hj, hsj, Or.inr (Or.inr hvk), hom, hcc, hat, hpv, by omega, hnl, hnlf, ?_, ?_, ?_, ?_, hs16, h13⟩
        · rw [hvk]; simp [rvOf, Json.binderInfo?, binderInfoOfString_spec, hb]
        · intro n' h'; cases h'
        · show _ = BitVec.ofNat 64 (biCode b); rw [hbc]; exact hax3
        · exact hdx3.trans (addr_add_r6 _ _ _)
      · simp only [Reg64s.get64] at hm
        simp only [FMem, qw, PCells, Wcells_r6, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def,
          PgTables.TabImg_def]
        rw [← h14, ← h15, lend_split_r6 x.base x.L (j := cv') (by omega)]
        refine sat_slotback_r6 (r := s.regs.rsp.toBitVec) (a := ptr) (b := s2.regs.rax.toBitVec) (by xent) ?_ hm
        rw [show (8 : BitVec 64) = 8#64 from rfl]
        simp only [LImg.xcap]
        xent
      · exact pm_lt_r6 (by omega) (by omega)

/-- `oval 6` (`pg_line__ohints`): a hints string (its row on the HSTR table into LREC word 7), or the object. -/
theorem r_ohints' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hstr : PsStrC16.psStrC.Meets dc (Kraken.Labels.label! "ps_str")) (hkey : Key.keyC.Meets dc (Kraken.Labels.label! "pi_key"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.oval 6 g o j cv') := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, h12, hob, ⟨hj, hsj, hom, hcc, hat, hdi, hsi, hs16⟩,
    hvk, -, -, h13⟩ := hpre
  have hcvl : cv' < x.L.length := hat.1
  have hrd : RdOK s.regs.rdi.toBitVec 1 := by
    rw [hdi]; exact hrL.sub cv' 1 (by omega)
  simp only [FMem] at hmem ⊢
  refine wpS_rd_r6 (a := x.base) (L := x.L) cv' .W8 (addr := s.regs.rdi.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdi (fun r0 => ?_)
  xrun hk
  · xcut (.ohobj g o j cv')
    · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, h12, hob,
        ⟨hj, hsj, hom, hcc, hat, hdi, hsi, hs16⟩, hvk, h13⟩
    · simp only [FMem]; exact hm
    · exact pm_rk_r6 (by decide)
  rename_i hq
  have hq' : x.L[cv']? = some 0x22#8 := byte_eq_r6 hcvl hq
  have hnl1 : 0x0A#8 ∉ x.L.take (cv' + 1) := nolf_succ_pj hat.2.1 hq' (by decide)
  have hla : LAccC cap t.regs.r14.toBitVec g.wi := hinv.2.1.2.2.2.2
  have hok : LOKc cap x.p g.wi := hinv.1.2.2.2
  have hfw := frame_wr_r6 hsp hstk hdc
  simp only [PCells, Wcells_r6, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, qw]
  rw [← h14, ← h15]
  refine wpS_slot_r6 (r := s.regs.rsp.toBitVec) (by xent) (fun w0 w1 => ?_)
  xcallHe (lend_str_r6 hstr) with (⟨x.base + BitVec.ofNat 64 (cv' + 1), x.L.drop (cv' + 1), s.regs.rsp.toBitVec, w0, w1,
    s.regs.r14.toBitVec, g.wi.sbase, g.wi.sbuf, cap⟩ : PsStrC16.StrArgs) (frame := F1)
  case hd => omega
  case hmem =>
    simp only [lendC, strOwn_r6, strQ_r6, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [lend_split_r6 x.base x.L (j := cv' + 1) (by omega)]
    refine entails_trans (dup_r6 (D := ((x.base + BitVec.ofNat 64 (cv' + 1)) ↦ᵣ x.L.drop (cv' + 1)) ∗
      (PsStr.clsAddr ↦ᵣ PsStr.clsBytes)) (X := ?dX) ((ROPlain.pointsToBytesRO _ _).sepConj
      (ROPlain.pointsToBytesRO _ _)) ?da ?db) ?dc
    case da => xent
    case db => xent
    case dc => xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, rfl, rfl, lineInv_drop_r6 hLA hnl1, hok.sbuf, hok.cap28⟩
    show s.regs.rdi.toBitVec + 1#64 = _
    rw [hdi, addr_add_r6]
  case hacc =>
    have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hla.1
    refine ⟨?_, hla.2.2.2.2.2.2, ?_, hfw.within (by simp), hla.2.2.1, by have h2176 := hla.rd_strbytes; rw [← h14] at h2176; exact h2176⟩
    · show RdOK (x.base + BitVec.ofNat 64 (cv' + 1)) (x.L.drop (cv' + 1)).length
      rw [List.length_drop]; exact hrL.sub (cv' + 1) _ (by omega)
    · show RdOK (s.regs.r14.toBitVec + 1616#64) 8
      exact RdOK.within_wr hS (by
        rw [show s.regs.r14.toBitVec + 1616#64 - s.regs.r14.toBitVec = 1616#64 by bv_omega]; decide)
  case hstk => exact stk_call_r6 hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (pg_end_r6' h14 h15 hkept hends (by r6_drop hm')))
  case hret =>
    intro s2 _
    simp only [lendC, strOwn_r6, strQ'_r6]
    refine wpS_openL_r6 (fun ptr buf' hφ => ?_)
    have hbl : buf'.length = cap := by
      obtain ⟨n, str, -, hwh⟩ := hφ
      rcases hwh with ⟨-, hb, -⟩ | ⟨-, hb, -⟩
      · rw [hb]; exact hok.sbuf
      · exact hb
    xrun hk
    xcallHe hkey with (⟨x.base + BitVec.ofNat 64 cv', x.L.drop cv', PgTables.hstrAddr, PgTables.hstrW, 2⟩ :
      Key.Args) (frame := F2)
    case hd => omega
    case hmem =>
      simp only [Key.keyC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, PgTables.TabImg_def]
      rw [← lend_split_r6 x.base x.L (j := cv' + 1) (by omega), lend_split_r6 x.base x.L (j := cv') (by omega)]
      xent
    case hal => exact hal
    case hdf => rfl
    case hargs =>
      refine ⟨hdi, lineInv_drop_r6 hLA hat.2.1, rfl, rfl, ?_, ?_⟩
      · show (2 : Nat) < 2 ^ 31; decide
      · show 4 * 2 ≤ PgTables.hstrW.length; rw [PgTables.hstrW_length]; decide
    case hacc =>
      refine ⟨?_, ?_⟩
      · show RdOK (x.base + BitVec.ofNat 64 cv') (x.L.drop cv').length
        rw [List.length_drop]; exact hrL.sub cv' _ (by omega)
      · show RdOK PgTables.hstrAddr (8 * PgTables.hstrW.length)
        rw [PgTables.hstrW_length]; exact hla.2.2.2.2.2.1.2.2.2.1
    case hstk => exact stk_call_r6 hsp hstk hdc
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (pg_end_r6' h14 h15 hkept hends (by r6_drop hm')))
    case hret =>
      intro s3 hres3
      simp only [Key.keyC]
      obtain ⟨n, cs, r, hdx3, hax3, hr4, hn2, hnl, hnlf, hq3, -, hpv, hlet, hl15, hpk⟩ :=
        key_step_pj (L := x.L) (a := cv') rfl (by omega) hat.2.1 hres3
      obtain ⟨hh, hhs, hhc, hhh⟩ := hstr_pk hr4 hlet hl15 hpk
      have hk' : IsObjKind o.k := hob.2.2.2.2.1
      have hrv : rvOf (drowVk o.k j) (.str (String.ofList cs)) = some (.hints hh) := by
        rw [hvk]; simp [rvOf, Json.hints?, hintsOfString_spec, hhs]
      obtain ⟨st', hdm', hget, hfr⟩ := dm_row_r6 hk' hj hsj hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hob.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hrv
      obtain ⟨hz7, hz8⟩ := hints_zero_r6 hob.2.2.2.2.2.2.2.2.2.2.2.2.1 hj hsj hvk
      have hlr : g.wi.lr.length = 12 := hok.lr
      have he65 := lf_lt_r6 hLA hnlf
      have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hla.1
      have hW7 : WrOK (s.regs.r14.toBitVec + 1280#64 + 56#64) 8 := hS.within (by
        rw [show s.regs.r14.toBitVec + 1280#64 + 56#64 - s.regs.r14.toBitVec = 1336#64 by bv_omega]; decide)
      rw [lrec_mid_r6 (s.regs.r14.toBitVec + 1280#64) g.wi.lr hlr]
      xrun hk
      xcut (.oafter { g with wi := { g.wi with lr := g.wi.lr.set 7 (BitVec.ofNat 64 r), sbuf := buf' } }
        ⟨o.k, o.r, o.cv, cv' + n, o.okvs ++ [(descSpell o.k j, .str (String.ofList cs))], o.seen ||| 2 ^ j, st',
          false⟩)
      · have hw : ∀ i, i ≠ 7 → i ≠ 8 → wd (g.wi.lr.set 7 (BitVec.ofNat 64 r)) i = wd g.wi.lr i :=
          fun i h7 _ => wd_set_ne_r6 h7
        have hw7 : PgLine.wn (g.wi.lr.set 7 (BitVec.ofNat 64 r)) 7 = hCode hh := by
          show (wd (g.wi.lr.set 7 (BitVec.ofNat 64 r)) 7).toNat = _
          have hr2 : r < 2 := hr4
          rw [wd_set_eq_r6 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hhc]
        have hw8 : PgLine.wn (g.wi.lr.set 7 (BitVec.ofNat 64 r)) 8 = hHeight hh := by
          show (wd (g.wi.lr.set 7 (BitVec.ofNat 64 r)) 8).toNat = _
          rw [wd_set_ne_r6 (by decide), hz8, hhh]; rfl
        have hob' := obase_hints_r6 (s' := s) (e := cv' + n)
          (wi' := { g.wi with lr := g.wi.lr.set 7 (BitVec.ofNat 64 r), sbuf := buf' }) hob hj hsj hvk hdm' hget hfr
          rfl hw hw7 hw8 (by omega) (by omega) hnlf rfl
        refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hLA, hrL, hstk, hdc⟩,
          linv_wi_r6 hinv (by rw [List.length_set]; exact hlr) hbl (wd_set_ne_r6 (by decide)), h12, hob', h13,
          hom _ _ (by omega) hnl hnlf hpv, ?_⟩
        exact hdx3.trans (addr_add_r6 _ _ _)
      · have hax3' : s3.regs.rax.toBitVec = BitVec.ofNat 64 r := hax3
        simp only [FMem, qw, PCells, Wcells_r6, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def,
          PgTables.TabImg_def, LImg.xcap] at hm ⊢
        rw [← h14, ← h15, lend_split_r6 x.base x.L (j := cv') (by omega), lrec_set1n_r6 _ g.wi.lr hlr, ← hax3']
        refine sat_slotback_r6 (r := s.regs.rsp.toBitVec) (a := ptr) (b := s2.regs.rax.toBitVec) (by xent) ?_ hm
        xent
      · exact pm_lt_r6 (by omega) (by omega)

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
