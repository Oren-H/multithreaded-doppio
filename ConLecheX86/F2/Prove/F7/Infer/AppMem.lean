import ConLecheX86.F2.Prove.F7.Infer.AppModel
import ConLecheX86.M1.LinkBase
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.Frame
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F5.HasLooseBVarLemmas2
import ConLecheX86.Hand.Prove.F7.DomMatch.Sig

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F5.Spine
open_if_ns ConLecheX86.Prove.F7.Infer
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7.Infer

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer.Body

/-! ## u32 cells from stack bytes -/

theorem bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

theorem memRegion_four (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ := bytesW_W32_surj bs hb.1
    refine ⟨v, ?_⟩
    show (a ↦₃₂ v).holds h
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e, hv]; exact hb.2
  · rintro ⟨v, hv⟩
    refine ⟨bytesW .W32 v, ?_⟩
    dsimp only at hv ⊢
    rw [pure_sepConj]
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e] at hv
    exact ⟨bytesW_length .W32 v, hv⟩

/-- `4 n` bytes are `n` u32 cells of some values. -/
theorem region_words32 : ∀ (k : Nat) (a : BitVec 64), 4 * k ≤ 2 ^ 64 →
    memRegion a (4 * k) ⊢ ∃∗ vs : List (BitVec 32), ⌜vs.length = k⌝ ∗ X86WP.Heap.pointsToWords32 a vs
  | 0, a, _ => by
    rw [Nat.mul_zero, memRegion_zero]
    exact Entails.sepExists_right [] (Entails.pure_right rfl (Entails.refl _))
  | k + 1, a, hk => by
    rw [show 4 * (k + 1) = 4 + 4 * k by omega, memRegion_split a 4 (4 * k) (by omega), memRegion_four,
      sepExists_sepConj_left]
    refine Entails.sepExists_elim fun v => ?_
    refine entails_trans (sepConj_mono_right (region_words32 k _ (by omega))) ?_
    rw [sepExists_sepConj_right]
    refine Entails.sepExists_elim fun vs => ?_
    refine Entails.sepExists_right (v :: vs) ?_
    rw [sepConj_left_comm]
    refine Entails.pure_left fun hl => Entails.pure_right (by simp [hl]) ?_
    exact Entails.refl _

/-- `n` u32 cells are `4 n` bytes. -/
theorem words32_region : ∀ (vs : List (BitVec 32)) (a : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
    X86WP.Heap.pointsToWords32 a vs ⊢ memRegion a (4 * vs.length)
  | [], a, _ => by rw [List.length_nil, Nat.mul_zero, memRegion_zero]; exact Entails.refl _
  | v :: vs, a, hk => by
    rw [List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega,
      memRegion_split a 4 (4 * vs.length) (by simp at hk; omega), memRegion_four]
    exact sepConj_mono (Entails.sepExists_intro (P := fun v => a ↦₃₂ v) v)
      (words32_region vs _ (by simp at hk; omega))

theorem arr3 (p r : BitVec 64) (L : List (BitVec 32)) {w i : Nat} (hw : w ≤ i) (hi : i ≤ L.length)
    (hr : r.toNat = i) :
    X86WP.Heap.pointsToWords32 p L = X86WP.Heap.pointsToWords32 p (L.take w) ∗
      (X86WP.Heap.pointsToWords32 (p + r * 4#64 - BitVec.ofNat 64 (4 * (i - w))) ((L.drop w).take (i - w)) ∗
        X86WP.Heap.pointsToWords32 (p + r * 4#64) (L.drop i)) := by
  conv => lhs; rw [← List.take_append_drop w L]
  rw [WordList.words32_append]
  congr 1
  conv => lhs; rw [← List.take_append_drop (i - w) (L.drop w)]
  rw [WordList.words32_append, List.drop_drop, show w + (i - w) = i by omega, List.length_take,
    List.length_take, List.length_drop, Nat.min_eq_left (by omega : w ≤ L.length),
    Nat.min_eq_left (by omega : i - w ≤ L.length - w)]
  have hp := p.isLt
  have e1 : p + BitVec.ofNat 64 (4 * w) = p + r * 4#64 - BitVec.ofNat 64 (4 * (i - w)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, hr]
    omega
  have e2 : p + BitVec.ofNat 64 (4 * w) + BitVec.ofNat 64 (4 * (i - w)) = p + r * 4#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr]
    omega
  rw [e2, e1]

/-! ## Facts of the store image -/

/-- The cells of the reduction state with the arena apart. -/
def KRest [XHost] (V : KView) (S B : BitVec 64) (x : KImg V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs) ∗ V.keptCells S B x.kept

theorem KCells_eq [XHost] (V : KView) (S B : BitVec 64) (x : KImg V) :
    F2.Prove.F7.KCells V S B x = (X86WP.Heap.pointsToWords32 B x.img.us) ∗ KRest V S B x := by
  delta F2.Prove.F7.KCells StoreCells2 KRest
  simp only [sepConj_assoc]

/-- An expression node is live: it is not handle 0 and its first three units lie in the arena. -/
theorem live_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hl : ConLecheX86.Prove.F7.LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have hs := hok.wf.span h ent he
  have hs2 : (h : Nat) + ent.node.words ≤ st.top := hs.2
  have h3 : 3 ≤ ent.node.words := by
    rw [hnode]; cases e <;> simp only [Node.words] <;> (try split) <;> omega
  have := hok.wf.top_le
  have := hok.wf.cap_le
  rw [hok.arena.len]
  refine ⟨?_, by omega, by omega, by omega, by omega⟩
  rintro rfl
  exact absurd hs.1 (by decide)

/-- The zero-extended low byte of a live expression node's header unit is its tag. -/
theorem tag_val {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD h 0)) = BitVec.ofNat 32 (tagOf (.e e)) := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have ht := (har.node h ent hn).1.tag
  rw [he] at ht
  have hlt : tagOf (.e e) < 256 := by cases e <;> (delta tagOf; dsimp only; decide)
  have h0 := (ws.getD h 0).isLt
  have ht' : (ws.getD h 0).toNat % 256 = tagOf (.e e) := by
    have := ht; unfold ConLecheX86.Prove.Store.fld hdrAt at this
    simp only [BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one] at this
    rw [Nat.mod_eq_of_lt (by omega : (ws.getD h 0).toNat < 2 ^ 64)] at this
    exact this
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-! ## The node reads -/

/-- The tag byte as the text compares it (`movzbl 0(%r15,%rbx,4)`, `cmpl $7`). -/
theorem tag_ne7 {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) (h7 : (BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD h 0)) == 7#32) = false) :
    tagOf (.e v) ≠ 7 := by
  rw [tag_val har hv] at h7
  intro he; rw [he] at h7; simp at h7

theorem tag_eq7 {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) (h7 : BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD h 0)) = 7#32) :
    ∃ dom body, v = .forallE dom body := by
  rw [tag_val har hv] at h7
  cases v
  case forallE dom body => exact ⟨dom, body, rfl⟩
  all_goals exact absurd h7 (by delta tagOf; dsimp only; decide)

/-- A `∀` node's domain and body are the units `h + 1` and `h + 2` (a 12-byte node). -/
theorem pi_word {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h dom body : Nat}
    (hv : st.viewE? h = some (.forallE dom body)) :
    ws.getD (h + 1) 0#32 = BitVec.ofNat 32 dom ∧ ws.getD (h + 2) 0#32 = BitVec.ofNat 32 body := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have hf := (har.node h ent hn).2
  rw [he] at hf
  exact hf

/-! ## Live children, argument words, index forms -/

theorem live_of_decode {st : Store} {h : Handle} {E : ConLeche.Expr} (hd : st.decodeE h = some E) :
    ConLecheX86.Prove.F7.LiveE st h := by
  unfold ConLecheX86.Prove.F7.LiveE
  cases hv : st.viewE? h with
  | none => rw [Store.decodeE.eq_def, hv] at hd; exact absurd hd (by simp)
  | some _ => rfl

/-- A `∀` node's domain and body are live. -/
theorem pi_live {st : Store} (hwf : st.WF) {h dom body : Handle} (hv : st.viewE? h = some (.forallE dom body)) :
    ConLecheX86.Prove.F7.LiveE st dom ∧ ConLecheX86.Prove.F7.LiveE st body := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  have hd := ConLecheX86.Link.decodeE_of_view hwf hv
  rw [hE] at hd
  obtain ⟨a, b, ha, hb, -⟩ := ConLecheX86.Link.opt2_eq_some.mp hd.symm
  exact ⟨live_of_decode ha, live_of_decode hb⟩

/-- The `i`-th argument word as the text reads it back (`movl (%rbp,%r13,4)`, zero-extended). -/
theorem argw {args : List Handle} {i : Nat} (hi : i < args.length) (h32 : ∀ a ∈ args, a < 2 ^ 32) :
    BitVec.setWidth 64 ((args.map (BitVec.ofNat 32)).getD i 0#32) = BitVec.ofNat 64 (args.getD i 0) := by
  have hm : (args.map (BitVec.ofNat 32)).getD i 0#32 = BitVec.ofNat 32 args[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
  have hl : @LT.lt Nat _ args[i] (2 ^ 32) := h32 _ (List.getElem_mem hi)
  rw [hm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem argw_toNat {args : List Handle} {i : Nat} (hi : i < args.length) (h32 : ∀ a ∈ args, a < 2 ^ 32) :
    (BitVec.setWidth 64 ((args.map (BitVec.ofNat 32)).getD i 0#32)).toNat = args.getD i 0 := by
  rw [argw hi h32, BitVec.toNat_ofNat]
  have : @LT.lt Nat _ (args.getD i 0) (2 ^ 32) := h32 _ (getD_mem hi)
  omega

/-- A child unit, zero-extended (`movl`), is the child's handle. -/
theorem zx_unit {u : BitVec 32} {x : Nat} (hu : u = BitVec.ofNat 32 x) (hx : x < 2 ^ 32) :
    (BitVec.setWidth 64 u).toNat = x := by
  subst hu; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem arrRR (p r : BitVec 64) (args : List Handle) (e : Handle) {w i : Nat} (hw : w ≤ i) (hi : i ≤ args.length)
    (hr : r.toNat = i) :
    X86WP.Heap.pointsToWords32 p (args.map (BitVec.ofNat 32)) =
      X86WP.Heap.pointsToWords32 p ((args.map (BitVec.ofNat 32)).take w) ∗
        (RR.cells ⟨e, p + r * 4#64, accOf args w i⟩ ∗
          X86WP.Heap.pointsToWords32 (p + r * 4#64) ((args.map (BitVec.ofNat 32)).drop i)) := by
  rw [arr3 p r (args.map (BitVec.ofNat 32)) hw (by simpa using hi) hr]
  delta RR.cells
  dsimp only
  rw [accOf_length hw hi]
  unfold accOf
  rw [List.map_take, List.map_drop]

/-! ## The shared knot form of `inst_rev_range_m` (`instRevRangeK`) over the buffer -/

theorem words32_heap (a : BitVec 64) (vs : List (BitVec 32)) :
    X86WP.Heap.pointsToWords32 a vs = ConLecheX86.Prove.Store.pointsToWords32 a vs := by
  induction vs generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil, ConLecheX86.Prove.Store.pointsToWords32_nil]
  | cons v vs ih =>
    rw [X86WP.Heap.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_cons, ih]

/-- The range cells of the shared form are the ones `arrRR` names. -/
theorem xcells_rr (e : Handle) (top : BitVec 64) (vs : List Handle) (d : Nat) :
    RangeA.xcells ⟨e, top, vs.map (BitVec.ofNat 32), d⟩ = RR.cells ⟨e, top, vs⟩ := by
  delta RangeA.xcells RR.cells
  dsimp only
  simp only [List.length_map, words32_heap]

theorem map_toNat_ofNat32 {vs : List Handle} (h32 : ∀ a ∈ vs, a < 2 ^ 32) :
    (vs.map (BitVec.ofNat 32)).map BitVec.toNat = vs := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id vs]
  apply List.map_congr_left
  intro a ha
  simp only [Function.comp, BitVec.toNat_ofNat, id]
  exact Nat.mod_eq_of_lt (h32 a ha)

/-- The shared form's model (`Red.instRevRange` over the whole range, `d = 0`) is M3b's `instListRevH`: by the
definitions (`instRevW` is `instRevRangeW` from 0 to the array's size). -/
theorem range_model (e : Handle) (top : BitVec 64) {vs : List Handle} (h32 : ∀ a ∈ vs, a < 2 ^ 32) :
    Red.instRevRangeF2 e (RangeA.args ⟨e, top, vs.map (BitVec.ofNat 32), 0⟩) 0
        (vs.map (BitVec.ofNat 32)).length 0 = instListRevHF2 e vs.toArray 0 := by
  delta RangeA.args
  dsimp only
  simp only [map_toNat_ofNat32 h32, List.length_map]
  have : vs.length = vs.toArray.size := (List.size_toArray (as := vs)).symm
  rw [this]
  rfl

theorem dec_of_live {st : Store} {h : Handle} (hwf : st.WF) (hl : ConLecheX86.Prove.F7.LiveE st h) :
    (st.decodeE h).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  exact ConLecheX86.Link.decodeE_isSome_of_view hwf hv

theorem dec_of_live32 {st : Store} (hwf : st.WF) {vs : List Handle} (hl : ∀ a ∈ vs, ConLecheX86.Prove.F7.LiveE st a)
    (h32 : ∀ a ∈ vs, a < 2 ^ 32) : ∀ v ∈ vs.map (BitVec.ofNat 32), (st.decodeE v.toNat).isSome := by
  intro v hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h32 a ha)]
  exact dec_of_live hwf (hl a ha)

theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.isLt)

theorem sub_toNat {a : BitVec 64} {w : Nat} (h : w ≤ a.toNat) : (a - BitVec.ofNat 64 w).toNat = a.toNat - w := by
  have := a.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem add1_toNat {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) : (a + 1#64).toNat = a.toNat + 1 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem area_in [XHost] {lo r q : BitVec 64} (h : StackArea lo r) (h1 : lo.toNat ≤ q.toNat) (h2 : q.toNat ≤ r.toNat) :
    StackArea lo q := by
  obtain ⟨_, hr, hw⟩ := h
  refine ⟨h1, by omega, hw.within ?_⟩
  have := q.isLt; have := lo.isLt
  simp only [BitVec.toNat_sub]; omega

/-! ## The domain match's reads and cases -/

/-- The range field of a live node's header unit is the store's `lbr`. -/
theorem lbr_fldA {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) : ConLecheX86.Prove.Store.fld (hdrAt img.us h) 16 16 = st.lbr h := by
  obtain ⟨ent, hent, hev⟩ := ConLecheX86.Prove.Store.node?_eq_some (ConLecheX86.Prove.F5.Spine.node_of_viewE hv)
  have hH := (hok.arena.node h ent hent).1
  rw [hH.lbr]
  simp only [Store.lbr, Store.hdrD, Store.hdr?, hent, Option.map_some, Option.getD_some]

/-- `movzwl 2(%r15,%rdi,4)` of a live node, as the stepper leaves it: the store's `lbr`. -/
theorem rng_lbr {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) :
    (BitVec.setWidth 32 (BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16))).toNat = st.lbr h := by
  rw [ConLecheX86.F2.Prove.F5.HLB.rng32u]; exact lbr_fldA hok hv

/-- `testl` of the range field found it zero: `lbr = 0`. -/
theorem lbr_zero {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) (hz : BitVec.setWidth 32 (BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16)) = 0#32) :
    st.lbr h = 0 := by
  rw [← rng_lbr hok hv, hz]; rfl

/-- `testl` of the range field found it nonzero: `lbr ≠ 0`. -/
theorem lbr_ne_zero {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v)
    (hz : (BitVec.setWidth 32 (BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16)) == 0#32) = false) :
    st.lbr h ≠ 0 := by
  rw [← rng_lbr hok hv]
  intro h0
  have : BitVec.setWidth 32 (BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16)) = 0#32 :=
    BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
  rw [this] at hz; simp at hz

/-- The tag byte compared with `1` (`cmpb $1, 0(%r15,%rdi,4)`) of a live node: equal iff the node is a bound variable. -/
theorem tag1_bvar {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) (h1 : BitVec.setWidth 8 (img.us.getD h 0#32) = 1#8) : ∃ c, v = .bvar c := by
  have ht := (ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv).1
  have e := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_setWidth] at e
  simp only [ConLecheX86.Prove.Store.fld, hdrAt, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one] at ht
  rw [show (0#32 : BitVec 32) = 0 from rfl] at e
  have hl := (img.us.getD h 0).isLt
  have h1' : tagOf (.e v) = 1 := by
    rw [← ht]; rw [show (1#8 : BitVec 8).toNat = 1 from rfl] at e; omega
  cases v
  case bvar c => exact ⟨c, rfl⟩
  all_goals exact absurd h1' (by simp [tagOf])

theorem tag1_not_bvar {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) (h1 : (BitVec.setWidth 8 (img.us.getD h 0#32) == 1#8) = false) :
    ∀ c, v ≠ .bvar c := by
  have ht := (ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv).1
  intro c hc
  subst hc
  simp only [ConLecheX86.Prove.Store.fld, hdrAt, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one] at ht
  have hl := (img.us.getD h 0).isLt
  have e : BitVec.setWidth 8 (img.us.getD h 0#32) = 1#8 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    rw [show (0#32 : BitVec 32) = 0 from rfl]
    rw [show (1#8 : BitVec 8).toNat = 1 from rfl]
    have : tagOf (Node.e (NodeE.bvar c)) = 1 := rfl
    omega
  rw [e] at h1; simp at h1

/-- A live bound variable: its index word (`movq 8(%r15,%rdi,4)`, units `h + 2`, `h + 3`), the index below `2^16`,
and its six units in the arena. -/
theorem bvar_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h c : Nat}
    (hv : st.viewE? h = some (.bvar c)) :
    u64At img.us (h + 2) = BitVec.ofNat 64 c ∧ c < 2 ^ 16 ∧ h + 6 ≤ img.us.length := by
  obtain ⟨-, hf, -, hu, -⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv
  refine ⟨hf, ?_, by simpa [Node.units, Node.small, Node.words] using hu⟩
  have hn := ConLecheX86.Prove.F5.Spine.node_of_viewE hv
  obtain ⟨ent, hent, hev⟩ := ConLecheX86.Prove.Store.node?_eq_some hn
  have := hok.wf.fits h ent hent
  rw [hev] at this
  simpa [Node.fits] using this

/-- Two handles below `2^32` compared as 32-bit registers (`cmpl %eax, %edi`). -/
theorem eq32_of {u : BitVec 32} {r : BitVec 64} {a b : Nat} (hu : u = BitVec.ofNat 32 a) (ha : a < 2 ^ 32)
    (hr : r.toNat = b) (hb : b < 2 ^ 32) : (u = BitVec.setWidth 32 r) ↔ a = b := by
  subst hu
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, hr] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, hr]
    omega

theorem beq_of_eq32 {u : BitVec 32} {r : BitVec 64} {a b : Nat} (hu : u = BitVec.ofNat 32 a) (ha : a < 2 ^ 32)
    (hr : r.toNat = b) (hb : b < 2 ^ 32) (h : u = BitVec.setWidth 32 r) : (a == b) = true := by
  rw [beq_iff_eq]; exact (eq32_of hu ha hr hb).1 h

theorem bne_of_ne32 {u : BitVec 32} {r : BitVec 64} {a b : Nat} (hu : u = BitVec.ofNat 32 a) (ha : a < 2 ^ 32)
    (hr : r.toNat = b) (hb : b < 2 ^ 32) (h : (u == BitVec.setWidth 32 r) = false) : (a == b) = false := by
  rw [beq_eq_false_iff_ne]
  intro h'
  rw [(eq32_of hu ha hr hb).2 h', beq_self_eq_true] at h
  cases h

theorem pend_entry {args : List Handle} {w i c : Nat} (hw : w ≤ i) (hi : i ≤ args.length) (hc : c < i - w) :
    (accOf args w i).toArray[(accOf args w i).toArray.size - 1 - c]? = some (args.getD (i - 1 - c) 0) := by
  have hl : (accOf args w i).length = i - w := accOf_length hw hi
  rw [List.size_toArray, hl, List.getElem?_toArray]
  unfold accOf
  rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop, show w + (i - w - 1 - c) = i - 1 - c by omega,
    List.getElem?_eq_getElem (by omega), getD_eq (by omega)]

theorem domSl_empty {st : Store} {e t : Handle} {vs : Array Handle} (h : vs.size = 0) :
    domMatchSl st e vs t = (e == t) := by
  unfold domMatchSl; rw [if_pos h]

theorem domSl_closed {st : Store} {e t : Handle} {vs : Array Handle} (h : st.lbr e = 0) :
    domMatchSl st e vs t = (e == t) := by
  unfold domMatchSl
  by_cases h0 : vs.size = 0
  · rw [if_pos h0]
  · rw [if_neg h0, if_pos h]

/-- A bound variable `c` in the range: its entry, compared as it is. -/
theorem domSl_bvar {st : Store} {e t : Handle} {vs : Array Handle} {c x : Nat} (h0 : vs.size ≠ 0)
    (hl : st.lbr e ≠ 0) (hv : st.viewE? e = some (.bvar c)) (hc : c < vs.size) (hx : vs[vs.size - 1 - c]? = some x) :
    domMatchSl st e vs t = (x == t) := by
  obtain ⟨_, hx'⟩ := Array.getElem?_eq_some_iff.1 hx
  unfold domMatchSl
  rw [if_neg h0, if_neg hl]
  simp only [hv]
  rw [dif_pos hc, hx']

/-- A bound variable `c` outside the range: no match. -/
theorem domSl_bvar_out {st : Store} {e t : Handle} {vs : Array Handle} {c : Nat} (h0 : vs.size ≠ 0)
    (hl : st.lbr e ≠ 0) (hv : st.viewE? e = some (.bvar c)) (hc : ¬ c < vs.size) :
    domMatchSl st e vs t = false := by
  unfold domMatchSl
  rw [if_neg h0, if_neg hl]
  simp only [hv]
  rw [dif_neg hc]

/-- A domain that is not a bound variable, with a range and not closed: `dom_match`'s value. -/
theorem domSl_call {st : Store} {e t : Handle} {vs : Array Handle} (h0 : vs.size ≠ 0) (hl : st.lbr e ≠ 0)
    (hnb : ∀ c, st.viewE? e ≠ some (.bvar c)) : domMatchSl st e vs t = domMatchCall st e vs t := by
  unfold domMatchSl
  rw [if_neg h0, if_neg hl]
  split
  · rename_i c hc; exact absurd hc (hnb c)
  · rfl

/-- `dom_match`'s model is a read: the state is unchanged and the value is `domMatchCall` of its store. -/
theorem domMatchCallH_ok (e : Handle) (vs : Array Handle) (t : Handle) (σ : RState) :
    domMatchCallH e vs t σ = .ok (domMatchCall σ.store e vs t, σ) := rfl

/-- The range's cells of `dom_match`'s ghost are the ones `arrRR` names. -/
theorem xcells_dm (e : Handle) (top : BitVec 64) (vs : List Handle) (t : Handle) :
    DMA.xcells ⟨e, top, vs.map (BitVec.ofNat 32), t⟩ = RR.cells ⟨e, top, vs⟩ := by
  delta DMA.xcells RR.cells
  dsimp only
  simp only [List.length_map, words32_heap]

theorem dm_args (e : Handle) (top : BitVec 64) {vs : List Handle} (t : Handle) (h32 : ∀ a ∈ vs, a < 2 ^ 32) :
    DMA.args ⟨e, top, vs.map (BitVec.ofNat 32), t⟩ = vs.toArray := by
  delta DMA.args
  dsimp only
  rw [map_toNat_ofNat32 h32]

/-- `(-4 : Int64)` as a 64-bit word. -/
theorem neg4_word : (-4 : Int64).toBitVec = BitVec.ofNat 64 (2 ^ 64 - 4) := by decide

theorem bvar_off (r13 : BitVec 64) (c : Nat) (hc : c + 1 ≤ r13.toNat) :
    r13 * 4#64 + -BitVec.ofNat 64 c * 4#64 + BitVec.ofNat 64 (2 ^ 64 - 4) = BitVec.ofNat 64 (4 * (r13.toNat - 1 - c)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_neg, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  generalize r13.toNat = i at *
  omega

/-- The address of `movl -4(%rsi,%r8,4)` with `rsi = rbp + 4 i` and `r8 = -c`: the cell `i - 1 - c` of the buffer at
`rbp`. -/
theorem bvar_ea (rbp r13 : BitVec 64) (c : Nat) (hc : c + 1 ≤ r13.toNat) :
    rbp + r13 * 4#64 + -BitVec.ofNat 64 c * BitVec.ofNat 64 _root_.Kraken.X64.Width.W32.bytes + (-4 : Int64).toBitVec =
      rbp + BitVec.ofNat 64 (4 * (r13.toNat - 1 - c)) := by
  rw [show BitVec.ofNat 64 _root_.Kraken.X64.Width.W32.bytes = 4#64 from rfl, neg4_word, BitVec.add_assoc, BitVec.add_assoc,
    ← BitVec.add_assoc (r13 * 4#64), bvar_off r13 c hc]

/-- A cell of the argument buffer, as a 32-bit word. -/
theorem argw32 {args : List Handle} {i : Nat} (hi : i < args.length) :
    (args.map (BitVec.ofNat 32)).getD i 0#32 = BitVec.ofNat 32 (args.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, getD_eq hi]; rfl

/-! ## The two leaf calls -/

section Calls

variable [XHost]

omit [XHost] in
/-- The memory after a call whose post opens one ghost value under a pure fact. -/
theorem sat_open1 {α : Type} {A F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

end Calls

end ConLecheX86.F2.Prove.F7.Infer.Body.App
