import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16B
import ConLecheX86.Prove.F1.SkipWs
import ConLecheX86.Prove.F1.PsStr
import ConLecheX86.Prove.F1.PsStrC16
import ConLecheX86.Prove.F1.PiKey
import ConLecheX86.Prove.F1.PsNat
import X86WP.Heap.LendContract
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

open ConLecheX86.Prove.F1.PgLine hiding W

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)

set_option maxRecDepth 8192

/-! ## Table facts and `OEnc` kept -/

/-- The LREC kinds of the object loop, as a list. -/
def kindsL_r6b : List Nat := [1, 2, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21]

theorem kinds_mem_r6b {k : Nat} (hk : IsObjKind k) : k ∈ kindsL_r6b := by
  unfold IsObjKind at hk
  simp only [kindsL_r6b, List.mem_cons, List.not_mem_nil, or_false]
  lia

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
  exact (tab_r6b k (kinds_mem_r6b hk)).2 j (List.mem_range.mpr (by lia)) hj hv j'
    (List.mem_range.mpr (by lia)) hj' hne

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

omit [XHost] in
theorem give_mem_r6b {m : DataMem} {A B : SepProp} (hm : m ⊨ A ∗ B) : m ⊨ anyHeap ∗ B :=
  SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb_r6b {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- Everything in front of the frame `R` dropped into `anyHeap`. -/
macro "r6b_drop " h:ident : tactic =>
  `(tactic| (simp only [sepConj_assoc] at $h:ident; replace $h:ident := give_mem_r6b $h:ident; repeat (first | with_reducible exact $h:ident | replace $h:ident := any_absorb_r6b $h:ident)))

/-- The callee's stack at a call from a cut (`rsp` = `r`, the entry's `rsp` `r + 72`). -/
theorem stk_call_r6b {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 72#64) (hstk : StackAt (dc + 80) tr)
    (hdc : dc + 88 < 2 ^ 64) : StackAt dc (r - 8) := by
  subst hsp
  have e : r - 8 - BitVec.ofNat 64 dc = r + 72#64 - BitVec.ofNat 64 (dc + 80) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> lia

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
  · rw [List.getElem?_drop, show i + (eL - i) = eL by lia, heL]
  · rw [List.length_drop]; lia
  · rw [List.length_drop]; lia

omit [XHost] in
theorem lf_lt_r6b {L : List (BitVec 8)} {i : Nat} (h : LineAt L) (hno : 0x0A#8 ∉ L.take i) : i + 65 ≤ L.length := by
  obtain ⟨⟨eL, heL, hlen⟩, hL64⟩ := h
  have hi : i ≤ eL := by
    rcases Nat.lt_or_ge eL i with hc | hc
    · exfalso; apply hno
      rw [List.mem_iff_getElem?]
      exact ⟨eL, by rw [List.getElem?_take, if_pos hc, heL]⟩
    · exact hc
  lia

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
  rw [List.length_drop]; exact h.sub a _ (by lia)

/-! ## The cut invariants kept -/

omit [XHost] in
theorem wd_set_ne_r6b {lr : List (BitVec 64)} {i i' : Nat} {v : BitVec 64} (h : i' ≠ i) :
    wd (lr.set i v) i' = wd lr i' := by
  simp only [wd, List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm h, if_false]

omit [XHost] in
theorem wd_set_eq_r6b {lr : List (BitVec 64)} {i : Nat} {v : BitVec 64} (h : i < lr.length) :
    wd (lr.set i v) i = v := by
  simp [wd, List.getD_eq_getElem?_getD, h]

omit [XHost] in
theorem lrec_mid_r6b (a : BitVec 64) (lr : List (BitVec 64)) (h : lr.length = 12) :
    (a ↦₆₄* lr) = (a ↦₆₄* lr.take 7) ∗ ((a + 56#64) ↦₆₄ wd lr 7) ∗ ((a + 64#64) ↦₆₄ wd lr 8) ∗
      ((a + 72#64) ↦₆₄* lr.drop 9) := by
  rw [ConLecheX86.WordArrays.words_split a lr 7 (by lia), List.drop_eq_getElem_cons (show 8 < lr.length by lia),
    pointsToWords64_cons]
  have e1 : BitVec.ofNat 64 7 * 8#64 = 56#64 := by decide
  have e2 : a + 56#64 + 8#64 = a + 64#64 := by rw [BitVec.add_assoc]; rfl
  have e3 : a + 64#64 + 8#64 = a + 72#64 := by rw [BitVec.add_assoc]; rfl
  rw [e1, e2, e3]
  have e4 : lr[8] = wd lr 8 := by
    simp only [wd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 8 < lr.length by lia),
      Option.getD_some]
  rw [e4]

omit [XHost] in
theorem lrec_set2_r6b (a : BitVec 64) (lr : List (BitVec 64)) (h : lr.length = 12) (u v : BitVec 64) :
    (a ↦₆₄* (lr.set 7 u).set 8 v) = (a ↦₆₄* lr.take 7) ∗ ((a + 56#64) ↦₆₄ u) ∗ ((a + 64#64) ↦₆₄ v) ∗
      ((a + 72#64) ↦₆₄* lr.drop 9) := by
  rw [lrec_mid_r6b a _ (by simp only [List.length_set]; exact h)]
  have t1 : ((lr.set 7 u).set 8 v).take 7 = lr.take 7 := by
    rw [List.take_set_of_le (by lia), List.take_set_of_le (by lia)]
  have t2 : ((lr.set 7 u).set 8 v).drop 9 = lr.drop 9 := by
    rw [List.drop_set_of_lt (by lia), List.drop_set_of_lt (by lia)]
  have t3 : wd ((lr.set 7 u).set 8 v) 7 = u := by
    rw [wd_set_ne_r6b (by decide), wd_set_eq_r6b (by lia)]
  have t4 : wd ((lr.set 7 u).set 8 v) 8 = v := wd_set_eq_r6b (by simp only [List.length_set]; lia)
  rw [t1, t2, t3, t4]

/-! ## The region's common facts and goal -/

/-! ## The parts, from the last one back -/

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
