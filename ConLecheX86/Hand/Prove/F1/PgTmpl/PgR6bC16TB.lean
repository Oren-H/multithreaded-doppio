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

/-! ## Table facts and `OEnc` kept -/

/-- The LREC kinds of the object loop, as a list. -/
def kindsL_r6b : List Nat := [1, 2, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21]

theorem kinds_mem_r6b {k : Nat} (hk : IsObjKind k) : k ∈ kindsL_r6b := by
  unfold IsObjKind at hk
  simp only [kindsL_r6b, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- The words of LREC a row of value kind `vk` at word `o` reads (as `rowWords`). -/
def rwds_r6b (vk o : Nat) : List Nat :=
  if vk = 3 ∨ vk = 4 then [o, o + 1] else if vk = 6 then [7, 8] else if vk = 7 then [] else [o]

theorem rowWords_eq_r6b (k j : Nat) : rowWords k j = rwds_r6b (drowVk k j) (drowW k j) := rfl

/-- The descriptor facts R6b reads, decided on the table. -/
theorem tab_r6b : ∀ k ∈ kindsL_r6b, nrows k ≤ 7 ∧ ∀ j ∈ List.range 7, j < nrows k →
    (drowVk k j = 6 → ∀ j' ∈ List.range 7, j' < nrows k → j' ≠ j → 7 ∉ rowWords k j' ∧ 8 ∉ rowWords k j') := by
  decide +kernel

theorem nrows_le_r6b {k : Nat} (hk : IsObjKind k) : nrows k ≤ 7 := (tab_r6b k (kinds_mem_r6b hk)).1

theorem hints_words_r6b {k j : Nat} (hk : IsObjKind k) (hj : j < nrows k) (hv : drowVk k j = 6) :
    ∀ j' < nrows k, j' ≠ j → 7 ∉ rowWords k j' ∧ 8 ∉ rowWords k j' := by
  have h7 := nrows_le_r6b hk
  intro j' hj' hne
  exact (tab_r6b k (kinds_mem_r6b hk)).2 j (List.mem_range.mpr (by omega)) hj hv j'
    (List.mem_range.mpr (by omega)) hj' hne

theorem natsAt_c_r6b {wi wi' : LImg} (hc : wi'.c = wi.c) {ptr : BitVec 64} {cnt : Nat} {xs : List Nat}
    (h : NatsAt wi ptr cnt xs) : NatsAt wi' ptr cnt xs := by
  unfold NatsAt at *; rw [hc]; exact h

theorem wn_congr_r6b {lr lr' : List (BitVec 64)} {i : Nat} (h : wd lr' i = wd lr i) : PgLine.wn lr' i = PgLine.wn lr i :=
  congrArg BitVec.toNat h

theorem rowAt_congr_r6b {base : BitVec 64} {L : List (BitVec 8)} {wi wi' : LImg} {lr lr' : List (BitVec 64)}
    {fresh fresh' : Bool} {vk o : Nat} {rv : RV} (hc : wi'.c = wi.c)
    (hw : ∀ i ∈ rwds_r6b vk o, wd lr' i = wd lr i)
    (hf : vk = 4 → fresh' = true → fresh = true ∧ ∀ ptr s, StrAt base L wi ptr s → StrAt base L wi' ptr s)
    (h : RowAt base L wi lr fresh vk o rv) : RowAt base L wi' lr' fresh' vk o rv := by
  unfold RowAt at *
  unfold rwds_r6b at hw
  by_cases h1 : vk = 1
  · subst h1
    simp only [ite_true] at h ⊢
    obtain ⟨n, hn, hw'⟩ := h
    refine ⟨n, hn, ?_⟩
    rw [wn_congr_r6b (hw o (by simp))]; exact hw'
  by_cases h2 : vk = 2
  · subst h2
    simp only [ite_true, show (2 = 1) = False by decide, ite_false] at h ⊢
    obtain ⟨n, hn, hw'⟩ := h
    refine ⟨n, hn, ?_⟩
    rw [wn_congr_r6b (hw o (by simp))]; exact hw'
  by_cases h3 : vk = 3
  · subst h3
    simp only [show (3 = 1) = False by decide, show (3 = 2) = False by decide, ite_false, ite_true,
      true_or] at h hw ⊢
    obtain ⟨xs, hx, hn⟩ := h
    refine ⟨xs, hx, ?_⟩
    rw [hw o (by simp), wn_congr_r6b (hw (o + 1) (by simp))]; exact natsAt_c_r6b hc hn
  by_cases h4 : vk = 4
  · subst h4
    simp only [show (4 = 1) = False by decide, show (4 = 2) = False by decide, show (4 = 3) = False by decide,
      ite_false, ite_true, or_true] at h hw ⊢
    obtain ⟨s, hs, hn, hst⟩ := h
    refine ⟨s, hs, by rw [wn_congr_r6b (hw (o + 1) (by simp))]; exact hn, fun hf' => ?_⟩
    obtain ⟨hf1, hf2⟩ := hf rfl hf'
    rw [hw o (by simp)]; exact hf2 _ _ (hst hf1)
  by_cases h5 : vk = 5
  · subst h5
    simp only [show (5 = 1) = False by decide, show (5 = 2) = False by decide, show (5 = 3) = False by decide,
      show (5 = 4) = False by decide, ite_false, ite_true, or_self, show (5 = 6) = False by decide,
      show (5 = 7) = False by decide] at h hw ⊢
    obtain ⟨n, hn, hw'⟩ := h
    refine ⟨n, hn, ?_⟩
    rw [wn_congr_r6b (hw o (by simp))]; exact hw'
  by_cases h6 : vk = 6
  · subst h6
    simp only [show (6 = 1) = False by decide, show (6 = 2) = False by decide, show (6 = 3) = False by decide,
      show (6 = 4) = False by decide, show (6 = 5) = False by decide, ite_false, ite_true, or_self] at h hw ⊢
    obtain ⟨n, hn, h7, h8⟩ := h
    exact ⟨n, hn, by rw [wn_congr_r6b (hw 7 (by simp))]; exact h7, by rw [wn_congr_r6b (hw 8 (by simp))]; exact h8⟩
  simp only [h1, h2, h3, h4, h5, h6, ite_false] at h ⊢

theorem rowZero_congr_r6b {lr lr' : List (BitVec 64)} {vk o : Nat} (hw : ∀ i ∈ rwds_r6b vk o, wd lr' i = wd lr i)
    (h : RowZero lr vk o) : RowZero lr' vk o := by
  unfold RowZero at *
  unfold rwds_r6b at hw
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

theorem testBit_or_pow_r6b (seen j j' : Nat) :
    (seen ||| 2 ^ j).testBit j' = (seen.testBit j' || decide (j' = j)) := by
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases h : j' = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem oenc_hints_r6b {k j : Nat} {base : BitVec 64} {L : List (BitVec 8)} {wi wi' : LImg}
    {lr lr' : List (BitVec 64)} {st st' : (okind k).σ} {seen : Nat} {fresh : Bool} {hh : HintsRec}
    (h : OEnc k base L wi lr st seen fresh) (hk : IsObjKind k) (hj : j < nrows k) (hsj : seen.testBit j = false)
    (hv : drowVk k j = 6) (hget : (okind k).get st' j = .hints hh)
    (hfr : ∀ j' < nrows k, j' ≠ j → (okind k).get st' j' = (okind k).get st j') (hc : wi'.c = wi.c)
    (hw : ∀ i, i ≠ 7 → i ≠ 8 → wd lr' i = wd lr i) (h7 : PgLine.wn lr' 7 = hCode hh) (h8 : PgLine.wn lr' 8 = hHeight hh) :
    OEnc k base L wi' lr' st' (seen ||| 2 ^ j) false := by
  obtain ⟨hrows, -⟩ := h
  refine ⟨fun j' hj' => ?_, fun _ => ⟨j, hj, by rw [testBit_or_pow_r6b]; simp, hv⟩⟩
  by_cases hjj : j' = j
  · subst hjj
    refine ⟨fun _ => ?_, fun h' => by rw [testBit_or_pow_r6b] at h'; simp at h'⟩
    rw [hv, hget]
    unfold RowAt
    simp only [show (6 = 1) = False by decide, show (6 = 2) = False by decide, show (6 = 3) = False by decide,
      show (6 = 4) = False by decide, show (6 = 5) = False by decide, ite_false, ite_true]
    exact ⟨hh, rfl, h7, h8⟩
  · have hb : (seen ||| 2 ^ j).testBit j' = seen.testBit j' := by rw [testBit_or_pow_r6b]; simp [hjj]
    obtain ⟨hn7, hn8⟩ := hints_words_r6b hk hj hv j' hj' hjj
    have hw' : ∀ i ∈ rwds_r6b (drowVk k j') (drowW k j'), wd lr' i = wd lr i := by
      intro i hi
      rw [← rowWords_eq_r6b] at hi
      exact hw i (fun e => hn7 (e ▸ hi)) (fun e => hn8 (e ▸ hi))
    rw [hb, hfr j' hj' hjj]
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · exact rowAt_congr_r6b hc hw' (fun _ hf => absurd hf (by simp)) ((hrows j' hj').1 hs)
    · obtain ⟨hz, hi⟩ := (hrows j' hj').2 hs
      exact ⟨rowZero_congr_r6b hw' hz, hi⟩

variable {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost]

/-! ## Memory, calls, give-ups -/

omit [XHost] in
theorem lend_split_r6b (a : BitVec 64) (L : List (BitVec 8)) {j : Nat} (hj : j ≤ L.length) :
    (a ↦ᵣ L) = (a ↦ᵣ L.take j) ∗ ((a + BitVec.ofNat 64 j) ↦ᵣ L.drop j) := by
  conv => lhs; rw [← List.take_append_drop j L]
  rw [pointsToBytesRO_append, List.length_take, Nat.min_eq_left hj]

theorem wpS_ent_r6b {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B : SepProp} (hAB : A ⊢ B) (h : wpS p Q E s (Satisfies B)) : wpS p Q E s (Satisfies A) :=
  fun m hm => h m (Satisfies.mono hAB hm)

omit [XHost] in
theorem Wcells_r6b [XHost] (S : BitVec 64) (wi : LImg) :
    (W cap pre).cells S wi = (Decl.DeclCells S wi.d ∗ LCellsC cap S wi) := rfl

/-- A give-up of a callee called at `s` (`r14`, `r15` there as at the entry `t`): `pg_line`'s end. -/
theorem pg_end_r6b' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64}
    {t s st : MachineData} {a : Int64} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hkept : Kept t s) (hends : GiveUpAt s a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1, Kept.trans' hkept hends.2.2.2.2⟩,
    hm⟩

/-- `pg_line`'s own give-up at `cl_reject`. -/
theorem pg_give_r6b' {room : Room} {dc : Nat} {x : RArgs V cap pre} {R : SepProp} {ra : Int64}
    {t st : MachineData} (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgLineRT V cap pre room).Outcome (dc + 80) x R ra t ⟨st, Kraken.Labels.label! "cl_reject"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, hdf, hkept⟩, hm⟩

omit [XHost] in
theorem give_mem_r6b {m : DataMem} {A B : SepProp} (hm : m ⊨ A ∗ B) : m ⊨ anyHeap ∗ B :=
  SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb_r6b {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- Everything in front of the frame `R` dropped into `anyHeap`. -/
macro "r6b_drop " h:ident : tactic =>
  `(tactic| (simp only [sepConj_assoc] at $h:ident; replace $h:ident := give_mem_r6b $h:ident; repeat (first | exact $h:ident | replace $h:ident := any_absorb_r6b $h:ident)))

/-- The callee's stack at a call from a cut (`rsp` = `r`, the entry's `rsp` `r + 72`). -/
theorem stk_call_r6b {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 72#64) (hstk : StackAt (dc + 80) tr)
    (hdc : dc + 88 < 2 ^ 64) : StackAt dc (r - 8) := by
  subst hsp
  have e : r - 8 - BitVec.ofNat 64 dc = r + 72#64 - BitVec.ofNat 64 (dc + 80) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; bv_omega
  refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> omega

omit [XHost] in
theorem lineInv_drop_r6b {L : List (BitVec 8)} {i : Nat} (h : LineAt L) (hno : 0x0A#8 ∉ L.take i) :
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
theorem lf_lt_r6b {L : List (BitVec 8)} {i : Nat} (h : LineAt L) (hno : 0x0A#8 ∉ L.take i) : i + 65 ≤ L.length := by
  obtain ⟨⟨eL, heL, hlen⟩, hL64⟩ := h
  have hi : i ≤ eL := by
    rcases Nat.lt_or_ge eL i with hc | hc
    · exfalso; apply hno
      rw [List.mem_iff_getElem?]
      exact ⟨eL, by rw [List.getElem?_take, if_pos hc, heL]⟩
    · exact hc
  omega

omit [XHost] in
theorem addr_add_r6b (b : BitVec 64) (x c : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 c = b + BitVec.ofNat 64 (x + c) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

omit [XHost] in
theorem byte_eq_r6b {L : List (BitVec 8)} {o : Nat} {b : BitVec 8} (h : o < L.length)
    (hb : wordOfBytes .W8 ((L.drop o).take 1) = b) : L[o]? = some b := by
  rw [take1_of_lt h] at hb
  have := wob8_toNat L[o]
  rw [hb] at this
  rw [List.getElem?_eq_getElem h, BitVec.eq_of_toNat_eq this.symm]

theorem wpS_rd_r6b {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M F : SepProp} {a addr : BitVec 64} {L : List (BitVec 8)} (o : Nat) (w : Width)
    (hM : M ⊢ (a ↦ᵣ L) ∗ F) (hb : o + w.bytes ≤ L.length) (haddr : addr = a + BitVec.ofNat 64 o)
    (h : X86WP.MemRd (Satisfies M) addr w (wordOfBytes w ((L.drop o).take w.bytes)) →
      wpS pr Q E s (Satisfies M)) :
    wpS pr Q E s (Satisfies M) := h (rd_at o w hM hb haddr)

theorem rd_drop_r6b {base : BitVec 64} {L : List (BitVec 8)} {a : Nat} (h : RdOK base L.length)
    (ha : a ≤ L.length) : RdOK (base + BitVec.ofNat 64 a) (L.drop a).length := by
  rw [List.length_drop]; exact h.sub a _ (by omega)

/-! ## The cut invariants kept -/

theorem pm_lt_r6b {x : RArgs V cap pre} {a b r1 r2 : Nat} (hab : a < b) (hb : b ≤ x.L.length + 1)
    (hr : r1 < 2 ^ 29 := by omega) : pm V cap pre x b r1 < pm V cap pre x a r2 := by
  simp only [pm, K]
  have h1 : x.L.length + 1 - b + 1 ≤ x.L.length + 1 - a := by omega
  have h2 := Nat.mul_le_mul_right (x.L.length + 2 ^ 29) h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

theorem linv_wi_r6b {x : RArgs V cap pre} {B S : BitVec 64} {g : LS} {lr' : List (BitVec 64)}
    {sb' : List (BitVec 8)} (h : LInv V cap pre x B S g) (hl : lr'.length = 12) (hs : sb'.length = cap)
    (h1 : wd lr' 1 = wd g.wi.lr 1) :
    LInv V cap pre x B S { g with wi := { g.wi with lr := lr', sbuf := sb' } } := by
  obtain ⟨⟨hi, hv, hd, hok⟩, hacc, hdec, hw1, hc, hnl, hkp⟩ := h
  exact ⟨⟨hi, hv, hd, { hok with lr := hl, sbuf := hs }⟩, hacc, hdec,
    ⟨fun a b => (wn_congr_r6b h1).trans (hw1.1 a b), fun a => h1.trans (hw1.2 a)⟩, hc, hnl, hkp⟩

omit [XHost] in
theorem wd_set_ne_r6b {lr : List (BitVec 64)} {i i' : Nat} {v : BitVec 64} (h : i' ≠ i) :
    wd (lr.set i v) i' = wd lr i' := by
  simp only [wd, List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm h, if_false]

omit [XHost] in
theorem wd_set_eq_r6b {lr : List (BitVec 64)} {i : Nat} {v : BitVec 64} (h : i < lr.length) :
    wd (lr.set i v) i = v := by
  simp [wd, List.getD_eq_getElem?_getD, h]

omit [XHost] in
theorem u32_step_r6b {seen j : Nat} {mask : UInt32} (hm : mask.toNat = 2 ^ j) (hs : seen < 2 ^ 32)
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
theorem dm_row_r6b {o : OS} {j : Nat} {v : Json} {rv : RV} (hk : IsObjKind o.k) (hj : j < nrows o.k)
    (hsj : o.seen.testBit j = false) (hs : o.seen < 2 ^ nrows o.k)
    (hdm : decodeMembers (okind o.k).fields o.okvs 0 (okind o.k).init = .ok (UInt32.ofNat o.seen, o.st))
    (hrv : rvOf (drowVk o.k j) v = some rv) :
    ∃ st', decodeMembers (okind o.k).fields (o.okvs ++ [(descSpell o.k j, v)]) 0 (okind o.k).init =
        .ok (UInt32.ofNat (o.seen ||| 2 ^ j), st') ∧ (okind o.k).get st' j = rv ∧
      ∀ j' < nrows o.k, j' ≠ j → (okind o.k).get st' j' = (okind o.k).get o.st j' := by
  obtain ⟨-, -, -, -, -, f, hf, hm, hfo⟩ := desc_row_pk hk hj
  obtain ⟨st', hr, hg, hfr⟩ := hfo v o.st rv hrv
  have h7 := nrows_le_r6b hk
  have hj32 : 2 ^ j < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hs32 : o.seen < 2 ^ 32 := Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨ha, ho⟩ := u32_step_r6b hm hs32 hj32 hsj
  exact ⟨st', by rw [dm_step_pj hdm hf ha hr, ho], hg, hfr⟩

theorem obase_hints_r6b {x : RArgs V cap pre} {g : LS} {o : OS} {s s' : MachineData} {j e : Nat} {v : Json}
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
    (wn_congr_r6b (hw 0 (by decide) (by decide))).trans h12,
    oenc_hints_r6b h13 h5 hj hsj hvk hget hfr hc hw h7 h8, hdm, ?_, ?_, hrbp ▸ h17⟩
  · exact Nat.or_lt_two_pow h15 (Nat.pow_lt_pow_right (by decide) hj)
  · intro j' hj' hb hv4
    by_cases hjj : j' = j
    · subst hjj; rw [hvk] at hv4; exact absurd hv4 (by decide)
    · rw [testBit_or_pow_r6b] at hb
      simp only [hjj, decide_false, Bool.or_false] at hb
      obtain ⟨sb, str, rest, e1, e2, e3, e4, e5⟩ := h16 j' hj' hb hv4
      exact ⟨sb, str, rest, e1, (hfr j' hj' hjj).trans e2, e3, e4, e5⟩

omit [XHost] in
theorem lrec_mid_r6b (a : BitVec 64) (lr : List (BitVec 64)) (h : lr.length = 12) :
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
theorem lrec_set2_r6b (a : BitVec 64) (lr : List (BitVec 64)) (h : lr.length = 12) (u v : BitVec 64) :
    (a ↦₆₄* (lr.set 7 u).set 8 v) = (a ↦₆₄* lr.take 7) ∗ ((a + 56#64) ↦₆₄ u) ∗ ((a + 64#64) ↦₆₄ v) ∗
      ((a + 72#64) ↦₆₄* lr.drop 9) := by
  rw [lrec_mid_r6b a _ (by simp only [List.length_set]; exact h)]
  have t1 : ((lr.set 7 u).set 8 v).take 7 = lr.take 7 := by
    rw [List.take_set_of_le (by omega), List.take_set_of_le (by omega)]
  have t2 : ((lr.set 7 u).set 8 v).drop 9 = lr.drop 9 := by
    rw [List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega)]
  have t3 : wd ((lr.set 7 u).set 8 v) 7 = u := by
    rw [wd_set_ne_r6b (by decide), wd_set_eq_r6b (by omega)]
  have t4 : wd ((lr.set 7 u).set 8 v) 8 = v := wd_set_eq_r6b (by simp only [List.length_set]; omega)
  rw [t1, t2, t3, t4]

/-! ## The region's common facts and goal -/

/-- The facts of the cut `ohobj` that hold all through its region (the state's registers but rdi, rsi, rdx). -/
def HC_r6b (dc : Nat) (x : RArgs V cap pre) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat)
    (s : MachineData) : Prop :=
  FRegs V cap pre dc x t s ∧ LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V cap pre x g s ∧
  OBase V cap pre x g o s ∧ j < nrows o.k ∧ o.seen.testBit j = false ∧ OMem x.L o.cv o.okvs (descSpell o.k j) cv' ∧
  o.c < cv' ∧ At x.L cv' ∧ g.s16 = PgTables.descAddr + BitVec.ofNat 64 (kdesc o.k + 16 + 32 * j) ∧
  drowVk o.k j = 6 ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 (o.seen ||| 2 ^ j)

theorem hc_mv_r6b {dc : Nat} {x : RArgs V cap pre} {t : MachineData} {g : LS} {o : OS} {j cv' : Nat}
    {s s' : MachineData} (h : HC_r6b dc x t g o j cv' s) (hsp : s'.regs.rsp = s.regs.rsp)
    (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hbp : s'.regs.rbp = s.regs.rbp)
    (h12 : s'.regs.r12 = s.regs.r12) (h13 : s'.regs.r13 = s.regs.r13) (hdf : s'.df = false) (hK : Kept t s') :
    HC_r6b dc x t g o j cv' s' := by
  obtain ⟨⟨hsp0, hal, h140, h150, -, -, hLA, hrL, hstk, hdc⟩, hinv, h120, hob, hj, hsj, hom, hcc, hat, hs16, hvk,
    h130⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := hob
  refine ⟨⟨by rw [hsp]; exact hsp0, by rw [hsp]; exact hal, h14.trans h140, h15.trans h150, hdf, hK, hLA, hrL,
    hstk, hdc⟩, hinv, ?_, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16,
    by rw [hbp]; exact b17⟩, hj, hsj, hom, hcc, hat, hs16, hvk, by rw [h13]; exact h130⟩
  unfold R12 at *; rw [h12]; exact h120

open ConLecheX86.Hand.Prove.F1.PgTmplCode (t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21) in
/-- The region's goal from a point of the block `t21` (`pg_line__ohobj`): the rest `p` of the block, from the
state `s` with the memory `M`, reaches `pg_line`'s end or a cut below the measure of `ohobj` at `cv'`. -/
def G_r6b (k : Nat) (room : Room) (dc : Nat) (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData)
    (cv' : Nat) (p : Program) (s : MachineData) (M : SepProp) : Prop :=
  wpS p (fun s' => Runs (Host.addrOf (k + t1.length + t2.length + t3.length + t4.length + t5.length +
      t6.length + t7.length + t8.length + t9.length + t10.length + t11.length + t12.length + t13.length +
      t14.length + t15.length + t16.length + t17.length + t18.length + t19.length + t20.length + t21.length)) s'
      ((cutsT V cap pre room dc x R ra t).Tgt ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t) (pm V cap pre x cv' 47)))
    (fun a s' => Runs a s'
      ((cutsT V cap pre room dc x R ra t).Tgt ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t) (pm V cap pre x cv' 47)))
    s (Satisfies M)

/-! ## The parts, from the last one back -/

set_option maxHeartbeats 2000000 in
/-- Part 6, after the last `ps_skip_ws` (at `a7`): `}`, the cursor past it, to the cut `oafter`. -/
theorem p6_r6b {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat)
    (s : MachineData) (hc : HC_r6b dc x t g o j cv' s) (cs : List Char) (v a6 a7 : Nat)
    (hreg : Key.ofString (String.ofList cs) = .kRegular)
    (hoa : OContA x.L cv' ([] ++ [(String.ofList cs, .num (v : Int))]) a6) (hv : v < 10 ^ 19)
    (hca : cv' < a6) (ha67 : a6 ≤ a7) (hsk : skipWs (line (x.L.drop a6)) = line (x.L.drop a7))
    (ha7 : a7 < x.L.length) (hno : 0x0A#8 ∉ x.L.take a7)
    (hdx : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 a7) :
    G_r6b k room dc x R ra t cv' ⸨prog|
      cmpb $125, (%rdx)
      jne cl_reject
      addq $1, %rdx⸩ s
      (FMem V cap pre dc x R ra t (qw V cap pre x { g.wi with lr := (g.wi.lr.set 7 2#64).set 8 (BitVec.ofNat 64 v) })
        g.s16 g.s24 s.regs.rsp.toBitVec) := by
  unfold G_r6b
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, h12, hob, hj, hsj, hom, hcc, hat, hs16,
    hvk, h13⟩ := hc
  have hok : LOKc cap x.p g.wi := hinv.1.2.2.2
  have hlr : g.wi.lr.length = 12 := hok.lr
  have hk' : IsObjKind o.k := hob.2.2.2.2.1
  have hrd : RdOK s.regs.rdx.toBitVec 1 := by rw [hdx]; exact hrL.sub a7 1 (by omega)
  simp only [FMem]
  refine wpS_rd_r6b (a := x.base) (L := x.L) a7 .W8 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r7 => ?_)
  xrun hk
  · xend
    exact pg_give_r6b' h14 h15 hdf hkept (by r6b_drop hm)
  rename_i hq7
  have hcl : x.L[a7]? = some 0x7D#8 := byte_eq_r6b ha7 hq7
  have hnl8 : 0x0A#8 ∉ x.L.take (a7 + 1) := nolf_succ_pj hno hcl (by decide)
  have he65 := lf_lt_r6b hLA hnl8
  have hpvo := oconta_close_pj hoa hsk hcl hnl8
  rw [List.nil_append] at hpvo
  have hrv : rvOf (drowVk o.k j) (.obj [(String.ofList cs, .num (v : Int))]) = some (.hints (.regular v)) := by
    have hregs : String.ofList cs = "regular" :=
      Key.ofString_inj (hreg.trans (by decide)) (by rw [hreg]; decide)
    rw [hvk]; simp [rvOf, Json.hints?, hregs, Json.nat?]
  obtain ⟨st', hdm', hget, hfr⟩ := dm_row_r6b hk' hj hsj hob.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hob.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hrv
  xcut (.oafter { g with wi := { g.wi with lr := (g.wi.lr.set 7 2#64).set 8 (BitVec.ofNat 64 v) } }
    ⟨o.k, o.r, o.cv, a7 + 1, o.okvs ++ [(descSpell o.k j, .obj [(String.ofList cs, .num (v : Int))])],
      o.seen ||| 2 ^ j, st', false⟩)
  · have hw : ∀ i, i ≠ 7 → i ≠ 8 →
        wd ((g.wi.lr.set 7 2#64).set 8 (BitVec.ofNat 64 v)) i = wd g.wi.lr i :=
      fun i h7 h8 => (wd_set_ne_r6b h8).trans (wd_set_ne_r6b h7)
    have hw7 : PgLine.wn ((g.wi.lr.set 7 2#64).set 8 (BitVec.ofNat 64 v)) 7 = hCode (.regular v) := by
      show (wd ((g.wi.lr.set 7 2#64).set 8 (BitVec.ofNat 64 v)) 7).toNat = _
      rw [wd_set_ne_r6b (by decide), wd_set_eq_r6b (by omega)]; rfl
    have hw8 : PgLine.wn ((g.wi.lr.set 7 2#64).set 8 (BitVec.ofNat 64 v)) 8 = hHeight (.regular v) := by
      show (wd ((g.wi.lr.set 7 2#64).set 8 (BitVec.ofNat 64 v)) 8).toNat = _
      rw [wd_set_eq_r6b (by simp only [List.length_set]; omega), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans hv (by decide))]; rfl
    have hob' := obase_hints_r6b (s' := s) (e := a7 + 1)
      (wi' := { g.wi with lr := (g.wi.lr.set 7 2#64).set 8 (BitVec.ofNat 64 v) }) hob hj hsj hvk hdm' hget hfr
      rfl hw hw7 hw8 (by omega) (by omega) hnl8 rfl
    refine ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩,
      linv_wi_r6b (sb' := g.wi.sbuf) hinv (by simp only [List.length_set]; exact hlr) hok.sbuf
        ((wd_set_ne_r6b (by decide)).trans (wd_set_ne_r6b (by decide))), h12, hob', h13,
      hom _ _ (by omega) (by omega) hnl8 hpvo, ?_⟩
    rw [hdx, addr_add_r6b]
  · simp only [FMem] at hm ⊢
    exact hm
  · exact pm_lt_r6b (by omega) (by omega)

set_option maxHeartbeats 2000000 in
/-- Part 5, after `ps_nat` (the height `v` read up to `a6`): LREC words 7, 8 written, `ps_skip_ws`. -/
theorem p5_r6b {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat)
    (s : MachineData) (hc : HC_r6b dc x t g o j cv' s) (cs : List Char) (v a6 : Nat)
    (hreg : Key.ofString (String.ofList cs) = .kRegular)
    (hoa : OContA x.L cv' ([] ++ [(String.ofList cs, .num (v : Int))]) a6) (hv : v < 10 ^ 19)
    (hca : cv' < a6) (ha6 : a6 ≤ x.L.length) (hno : 0x0A#8 ∉ x.L.take a6)
    (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 v) (hdx : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 a6) :
    G_r6b k room dc x R ra t cv' ⸨prog|
      leaq 1280(%r14), %rsi
      movq $2, 56(%rsi)
      movq %rax, 64(%rsi)
      movq %rdx, %rdi
      callq ps_skip_ws
      cmpb $125, (%rdx)
      jne cl_reject
      addq $1, %rdx⸩ s (FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec) := by
  unfold G_r6b
  have hc0 := hc
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, -⟩ := hc0
  have hla : LAccC cap t.regs.r14.toBitVec g.wi := hinv.2.1.2.2.2.2
  have hok : LOKc cap x.p g.wi := hinv.1.2.2.2
  have hlr : g.wi.lr.length = 12 := hok.lr
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hla.1
  have hW7 : WrOK (s.regs.r14.toBitVec + 1280#64 + 56#64) 8 := hS.within (by
    rw [show s.regs.r14.toBitVec + 1280#64 + 56#64 - s.regs.r14.toBitVec = 1336#64 by bv_omega]; decide)
  have hW8 : WrOK (s.regs.r14.toBitVec + 1280#64 + 64#64) 8 := hS.within (by
    rw [show s.regs.r14.toBitVec + 1280#64 + 64#64 - s.regs.r14.toBitVec = 1344#64 by bv_omega]; decide)
  simp only [FMem, PCells, Wcells_r6b, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, qw]
  rw [← h14, ← h15, lend_split_r6b x.base x.L (j := a6) ha6,
    lrec_mid_r6b (s.regs.r14.toBitVec + 1280#64) g.wi.lr hlr]
  xrun hk
  xcallHe hws with (⟨x.base + BitVec.ofNat 64 a6, x.L.drop a6⟩ : LineArgs) (frame := F6)
  case hd => omega
  case hmem =>
    simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨hdx, lineInv_drop_r6b hLA hno⟩
  case hacc => exact rd_drop_r6b hrL ha6
  case hstk => exact stk_call_r6b hsp hstk hdc
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s2 hres2
    obtain ⟨k7, hdx7, hk7, hnoK7, hsk7, -⟩ := ws_step_pj ha6 hno hres2
    refine wpS_ent_r6b (B := FMem V cap pre dc x R ra t
      (qw V cap pre x { g.wi with lr := (g.wi.lr.set 7 2#64).set 8 (BitVec.ofNat 64 v) }) g.s16 g.s24
      s.regs.rsp.toBitVec) ?_ ?_
    · simp only [SkipWs.skipWsC, FMem, qw, PCells, Wcells_r6b, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def,
        Reg64s.get64, LImg.xcap]
      rw [← h14, ← h15, lend_split_r6b x.base x.L (j := a6) ha6,
        lrec_set2_r6b (s.regs.r14.toBitVec + 1280#64) g.wi.lr hlr, hax,
        show s.regs.r14.toBitVec + 1280#64 + 56#64 = s.regs.r14.toBitVec + 1336#64 by bv_omega,
        show s.regs.r14.toBitVec + 1280#64 + 64#64 = s.regs.r14.toBitVec + 1344#64 by bv_omega,
        show s.regs.r14.toBitVec + 1280#64 + 72#64 = s.regs.r14.toBitVec + 1352#64 by bv_omega]
      xent
    · apply p6_r6b hk room dc x R ra t g o j cv' (cs := cs) (v := v) (a6 := a6) (a7 := a6 + k7)
      · exact hc_mv_r6b hc rfl rfl rfl rfl rfl rfl rfl hkept
      · exact hreg
      · exact hoa
      · exact hv
      · exact hca
      · omega
      · exact hsk7
      · exact hk7
      · exact hnoK7
      · exact hdx7.trans (addr_add_r6b _ _ _)

set_option maxHeartbeats 2000000 in
/-- Part 4, after the third `ps_skip_ws` (at `a5`, the height's first byte): `ps_nat`. -/
theorem p4_r6b {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat)
    (s : MachineData) (hc : HC_r6b dc x t g o j cv' s) (cs : List Char) (a5 : Nat)
    (hreg : Key.ofString (String.ofList cs) = .kRegular)
    (hom2 : OMem x.L cv' [] (String.ofList cs) a5)
    (hca : cv' < a5) (ha5 : a5 < x.L.length) (hno : 0x0A#8 ∉ x.L.take a5)
    (hdx : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 a5) :
    G_r6b k room dc x R ra t cv' ⸨prog|
      movq %rdx, %rdi
      callq ps_nat
      leaq 1280(%r14), %rsi
      movq $2, 56(%rsi)
      movq %rax, 64(%rsi)
      movq %rdx, %rdi
      callq ps_skip_ws
      cmpb $125, (%rdx)
      jne cl_reject
      addq $1, %rdx⸩ s (FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec) := by
  unfold G_r6b
  have hc0 := hc
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, -⟩ := hc0
  simp only [FMem, PCells, Wcells_r6b, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, qw]
  rw [← h14, ← h15, lend_split_r6b x.base x.L (j := a5) (by omega)]
  xrun hk
  xcallHe hnat with (⟨x.base + BitVec.ofNat 64 a5, x.L.drop a5⟩ : LineArgs) (frame := F5)
  case hd => omega
  case hmem =>
    simp only [PsNat.psNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨hdx, lineInv_drop_r6b hLA hno⟩
  case hacc => exact rd_drop_r6b hrL (by omega)
  case hstk => exact stk_call_r6b hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (pg_end_r6b' h14 h15 hkept hends (by r6b_drop hm')))
  case hret =>
    intro s2 hres2
    obtain ⟨hnr, -, -, -, -, -, -⟩ := hres2
    obtain ⟨n6, v, hdx6, hax6, hv6, hn6, hnL6, hnlf6, hpv6⟩ :=
      nat_step_pj (L := x.L) (a := a5) (by omega) hno hnr
    refine wpS_ent_r6b (B := FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec) ?_ ?_
    · simp only [PsNat.psNatC, FMem, qw, PCells, Wcells_r6b, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def,
        Reg64s.get64]
      rw [← h14, ← h15, lend_split_r6b x.base x.L (j := a5) (by omega)]
      xent
    · apply p5_r6b hk room dc hws x R ra t g o j cv' (cs := cs) (v := v) (a6 := a5 + n6)
      · exact hc_mv_r6b hc rfl rfl rfl rfl rfl rfl rfl hkept
      · exact hreg
      · exact hom2 (.num (v : Int)) _ (by omega) hnL6 hnlf6 hpv6
      · exact hv6
      · omega
      · exact hnL6
      · exact hnlf6
      · exact hax6
      · exact hdx6.trans (addr_add_r6b _ _ _)

set_option maxHeartbeats 2000000 in
/-- Part 3, after the second `ps_skip_ws` (at `a3`): `:`, `ps_skip_ws`. -/
theorem p3_r6b {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat)
    (s : MachineData) (hc : HC_r6b dc x t g o j cv' s) (cs : List Char) (a1 a2 a3 : Nat)
    (hoc : OCont x.L cv' [] a1) (hca : cv' < a1) (hq2 : x.L[a1]? = some 0x22#8)
    (hps2 : parseStringRest (line (x.L.drop (a1 + 1))) = some (String.ofList cs, line (x.L.drop a2)))
    (hreg : Key.ofString (String.ofList cs) = .kRegular) (ha12 : a1 < a2) (ha23 : a2 ≤ a3)
    (hsk3 : skipWs (line (x.L.drop a2)) = line (x.L.drop a3))
    (ha3 : a3 < x.L.length) (hno : 0x0A#8 ∉ x.L.take a3)
    (hdx : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 a3) :
    G_r6b k room dc x R ra t cv' ⸨prog|
      cmpb $58, (%rdx)
      jne cl_reject
      leaq 1(%rdx), %rdi
      callq ps_skip_ws
      movq %rdx, %rdi
      callq ps_nat
      leaq 1280(%r14), %rsi
      movq $2, 56(%rsi)
      movq %rax, 64(%rsi)
      movq %rdx, %rdi
      callq ps_skip_ws
      cmpb $125, (%rdx)
      jne cl_reject
      addq $1, %rdx⸩ s (FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec) := by
  unfold G_r6b
  have hc0 := hc
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, -⟩ := hc0
  have hrd3 : RdOK s.regs.rdx.toBitVec 1 := by rw [hdx]; exact hrL.sub a3 1 (by omega)
  simp only [FMem]
  refine wpS_rd_r6b (a := x.base) (L := x.L) a3 .W8 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r3 => ?_)
  xrun hk
  · xend
    exact pg_give_r6b' h14 h15 hdf hkept (by r6b_drop hm)
  rename_i hq3
  have hcol : x.L[a3]? = some 0x3A#8 := byte_eq_r6b ha3 hq3
  have hnl4 : 0x0A#8 ∉ x.L.take (a3 + 1) := nolf_succ_pj hno hcol (by decide)
  simp only [PCells, Wcells_r6b, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, qw]
  rw [← h14, ← h15, lend_split_r6b x.base x.L (j := a3 + 1) (by omega)]
  xcallHe hws with (⟨x.base + BitVec.ofNat 64 (a3 + 1), x.L.drop (a3 + 1)⟩ : LineArgs) (frame := F4)
  case hd => omega
  case hmem =>
    simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, lineInv_drop_r6b hLA hnl4⟩
    show s.regs.rdx.toBitVec + 1#64 = _
    rw [hdx, addr_add_r6b]
  case hacc => exact rd_drop_r6b hrL (by omega)
  case hstk => exact stk_call_r6b hsp hstk hdc
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s2 hres2
    obtain ⟨k5, hdx5, hk5, hnoK5, hsk5, -⟩ := ws_step_pj (by omega) hnl4 hres2
    have hom2 := (omem_key_pj hoc hps2 hq2 hsk3 hcol hsk5 hk5 hnoK5 ⟨ha12, ha23, by omega⟩).1
    refine wpS_ent_r6b (B := FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec) ?_ ?_
    · simp only [SkipWs.skipWsC, FMem, qw, PCells, Wcells_r6b, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def,
        Reg64s.get64]
      rw [← h14, ← h15, lend_split_r6b x.base x.L (j := a3 + 1) (by omega)]
      xent
    · apply p4_r6b hk room dc hws hnat x R ra t g o j cv' (cs := cs) (a5 := a3 + 1 + k5)
      · exact hc_mv_r6b hc rfl rfl rfl rfl rfl rfl rfl hkept
      · exact hreg
      · exact hom2
      · omega
      · exact hk5
      · exact hnoK5
      · exact hdx5.trans (addr_add_r6b _ _ _)

set_option maxHeartbeats 2000000 in
/-- Part 2, after `pi_key` (the key `regular` read up to `a2`): `ps_skip_ws`. -/
theorem p2_r6b {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat)
    (s : MachineData) (hc : HC_r6b dc x t g o j cv' s) (cs : List Char) (a1 a2 : Nat)
    (hoc : OCont x.L cv' [] a1) (hca : cv' < a1) (hq2 : x.L[a1]? = some 0x22#8)
    (hps2 : parseStringRest (line (x.L.drop (a1 + 1))) = some (String.ofList cs, line (x.L.drop a2)))
    (hreg : Key.ofString (String.ofList cs) = .kRegular) (ha12 : a1 < a2)
    (ha2 : a2 ≤ x.L.length) (hno : 0x0A#8 ∉ x.L.take a2)
    (hdx : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 a2) :
    G_r6b k room dc x R ra t cv' ⸨prog|
      movq %rdx, %rdi
      callq ps_skip_ws
      cmpb $58, (%rdx)
      jne cl_reject
      leaq 1(%rdx), %rdi
      callq ps_skip_ws
      movq %rdx, %rdi
      callq ps_nat
      leaq 1280(%r14), %rsi
      movq $2, 56(%rsi)
      movq %rax, 64(%rsi)
      movq %rdx, %rdi
      callq ps_skip_ws
      cmpb $125, (%rdx)
      jne cl_reject
      addq $1, %rdx⸩ s (FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec) := by
  unfold G_r6b
  have hc0 := hc
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, -⟩ := hc0
  simp only [FMem, PCells, Wcells_r6b, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, qw]
  rw [← h14, ← h15, lend_split_r6b x.base x.L (j := a2) ha2]
  xrun hk
  xcallHe hws with (⟨x.base + BitVec.ofNat 64 a2, x.L.drop a2⟩ : LineArgs) (frame := F3)
  case hd => omega
  case hmem =>
    simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨hdx, lineInv_drop_r6b hLA hno⟩
  case hacc => exact rd_drop_r6b hrL ha2
  case hstk => exact stk_call_r6b hsp hstk hdc
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s2 hres2
    obtain ⟨k3, hdx3, hk3, hnoK3, hsk3, -⟩ := ws_step_pj ha2 hno hres2
    refine wpS_ent_r6b (B := FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec) ?_ ?_
    · simp only [SkipWs.skipWsC, FMem, qw, PCells, Wcells_r6b, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def,
        Reg64s.get64]
      rw [← h14, ← h15, lend_split_r6b x.base x.L (j := a2) ha2]
      xent
    · apply p3_r6b hk room dc hws hnat x R ra t g o j cv' (cs := cs) (a1 := a1) (a2 := a2) (a3 := a2 + k3)
      · exact hc_mv_r6b hc rfl rfl rfl rfl rfl rfl rfl hkept
      · exact hoc
      · exact hca
      · exact hq2
      · exact hps2
      · exact hreg
      · exact ha12
      · omega
      · exact hsk3
      · exact hk3
      · exact hnoK3
      · exact hdx3.trans (addr_add_r6b _ _ _)

set_option maxHeartbeats 2000000 in
/-- Part 1, after the first `ps_skip_ws` (at `a1`, past the `{`): `pi_key` on the HREG table. -/
theorem p1_r6b {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws"))
    (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (hkey : Key.keyC.Meets dc (Kraken.Labels.label! "pi_key"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat)
    (s : MachineData) (hc : HC_r6b dc x t g o j cv' s) (a1 : Nat)
    (hoc : OCont x.L cv' [] a1) (hca : cv' < a1) (ha1 : a1 < x.L.length) (hno : 0x0A#8 ∉ x.L.take a1)
    (hdx : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 a1) :
    G_r6b k room dc x R ra t cv' ⸨prog|
      movq %rdx, %rdi
      leaq pg_line__hreg(%rip), %rsi
      movl $1, %edx
      callq pi_key
      movq %rdx, %rdi
      callq ps_skip_ws
      cmpb $58, (%rdx)
      jne cl_reject
      leaq 1(%rdx), %rdi
      callq ps_skip_ws
      movq %rdx, %rdi
      callq ps_nat
      leaq 1280(%r14), %rsi
      movq $2, 56(%rsi)
      movq %rax, 64(%rsi)
      movq %rdx, %rdi
      callq ps_skip_ws
      cmpb $125, (%rdx)
      jne cl_reject
      addq $1, %rdx⸩ s (FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec) := by
  unfold G_r6b
  have hc0 := hc
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, -⟩ := hc0
  have hla : LAccC cap t.regs.r14.toBitVec g.wi := hinv.2.1.2.2.2.2
  simp only [FMem, PCells, Wcells_r6b, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, qw]
  rw [← h14, ← h15, lend_split_r6b x.base x.L (j := a1) (by omega)]
  xrun hk
  xcallHe hkey with (⟨x.base + BitVec.ofNat 64 a1, x.L.drop a1, PgTables.hregAddr, PgTables.hregW, 1⟩ :
    Key.Args) (frame := F2)
  case hd => omega
  case hmem =>
    simp only [Key.keyC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, PgTables.TabImg_def]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨hdx, lineInv_drop_r6b hLA hno, rfl, rfl, ?_, ?_⟩
    · show (1 : Nat) < 2 ^ 31; decide
    · show 4 * 1 ≤ PgTables.hregW.length; rw [PgTables.hregW_length]; decide
  case hacc =>
    refine ⟨rd_drop_r6b hrL (by omega), ?_⟩
    show RdOK PgTables.hregAddr (8 * PgTables.hregW.length)
    rw [PgTables.hregW_length]; exact hla.2.2.2.2.2.1.2.2.2.2
  case hstk => exact stk_call_r6b hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (pg_end_r6b' h14 h15 hkept hends (by r6b_drop hm')))
  case hret =>
    intro s2 hres2
    obtain ⟨n2, cs, r2, hdx2, -, hr2, hn2, hnl2, hnlf2, hq2, hps2, -, hlet, hl15, hpk⟩ :=
      key_step_pj (L := x.L) (a := a1) rfl (by omega) hno hres2
    have hreg := hreg_pk hr2 hlet hl15 hpk
    refine wpS_ent_r6b (B := FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec) ?_ ?_
    · simp only [Key.keyC, FMem, qw, PCells, Wcells_r6b, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def,
        PgTables.TabImg_def, Reg64s.get64]
      rw [← h14, ← h15, lend_split_r6b x.base x.L (j := a1) (by omega)]
      xent
    · apply p2_r6b hk room dc hws hnat x R ra t g o j cv' (cs := cs) (a1 := a1) (a2 := a1 + n2)
      · exact hc_mv_r6b hc rfl rfl rfl rfl rfl rfl rfl hkept
      · exact hoc
      · exact hca
      · exact hq2
      · exact hps2
      · exact hreg
      · omega
      · exact hnl2
      · exact hnlf2
      · exact hdx2.trans (addr_add_r6b _ _ _)

set_option maxHeartbeats 2000000 in
/-- The region `ohobj` (`pg_line__ohobj`): the hints object `{"regular": n}` of a `def` payload, to `oafter`. -/
theorem r_ohobj' {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.PgTmplCode.tail k) (room : Room) (dc : Nat)
    (hws : SkipWs.skipWsC.Meets dc (Kraken.Labels.label! "ps_skip_ws")) (hnat : PsNat.psNatC.Meets dc (Kraken.Labels.label! "ps_nat"))
    (hkey : Key.keyC.Meets dc (Kraken.Labels.label! "pi_key"))
    (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (g : LS) (o : OS) (j cv' : Nat) :
    (cutsT V cap pre room dc x R ra t).Region ((pgLineRT V cap pre room).Outcome (dc + 80) x R ra t)
      (.ohobj g o j cv') := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, h12, hob, ⟨hj, hsj, hom, hcc, hat, hdi, hsi, hs16⟩,
    hvk, h13⟩ := hpre
  have hc : HC_r6b dc x t g o j cv' s :=
    ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hinv, h12, hob, hj, hsj, hom, hcc, hat, hs16, hvk, h13⟩
  have hcvl : cv' < x.L.length := hat.1
  have hrd : RdOK s.regs.rdi.toBitVec 1 := by
    rw [hdi]; exact hrL.sub cv' 1 (by omega)
  simp only [FMem] at hmem ⊢
  refine wpS_rd_r6b (a := x.base) (L := x.L) cv' .W8 (addr := s.regs.rdi.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdi (fun r0 => ?_)
  xrun hk
  · xend
    exact pg_give_r6b' h14 h15 hdf hkept (by r6b_drop hm)
  rename_i hq
  have hq' : x.L[cv']? = some 0x7B#8 := byte_eq_r6b hcvl hq
  have hnl1 : 0x0A#8 ∉ x.L.take (cv' + 1) := nolf_succ_pj hat.2.1 hq' (by decide)
  simp only [PCells, Wcells_r6b, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def, qw]
  rw [← h14, ← h15, lend_split_r6b x.base x.L (j := cv' + 1) (by omega)]
  xcallHe hws with (⟨x.base + BitVec.ofNat 64 (cv' + 1), x.L.drop (cv' + 1)⟩ : LineArgs) (frame := F1)
  case hd => omega
  case hmem =>
    simp only [SkipWs.skipWsC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, lineInv_drop_r6b hLA hnl1⟩
    show s.regs.rdi.toBitVec + 1#64 = _
    rw [hdi, addr_add_r6b]
  case hacc => exact rd_drop_r6b hrL (by omega)
  case hstk => exact stk_call_r6b hsp hstk hdc
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s1 hres1
    obtain ⟨k1, hdx1, hk1, hnoK1, hsk1, -⟩ := ws_step_pj (by omega) hnl1 hres1
    have hoc := ocont_open_pj hq' hsk1
    refine wpS_ent_r6b (B := FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec) ?_ ?_
    · simp only [SkipWs.skipWsC, FMem, qw, PCells, Wcells_r6b, LCellsC_def, LCells_def, ConLecheX86.F2.Prove.F1.PgView.RestFam.view_ro, lineFcB_ro cap, LRo_def,
        Reg64s.get64]
      rw [← h14, ← h15, lend_split_r6b x.base x.L (j := cv' + 1) (by omega)]
      xent
    · apply p1_r6b hk room dc hws hnat hkey x R ra t g o j cv' (a1 := cv' + 1 + k1)
      · exact hc_mv_r6b hc rfl rfl rfl rfl rfl rfl rfl hkept
      · exact hoc
      · omega
      · exact hk1
      · exact hnoK1
      · exact hdx1.trans (addr_add_r6b _ _ _)

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
