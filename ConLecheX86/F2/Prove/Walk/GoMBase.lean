import X86WP.Heap.FldSimp
import ConLecheX86.F2.Prove.Walk.GoMCuts
import ConLecheX86.F2.Prove.Walk.GoPLemmas
import ConLecheX86.F2.Prove.Store.MakerC
import X86WP.Mech.CallRoom
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.GoMemoLemmas
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.GoM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.GoM

open_if_ns ConLecheX86.F2.Prove.Walk

/-! ## The node at a handle -/

/-- A handle that decodes: its view, the tag byte of its header unit (zero-extended, as `movl 0(%r15,%r,4)` leaves
it), its fields in units, its units inside the arena. -/
theorem node_at {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {E : Expr}
    (hd : st.decodeE h = some E) :
    ∃ v, st.viewE? h = some v ∧
      (BitVec.setWidth 64 (img.us.getD h 0#32)).setWidth 8 = BitVec.ofNat 8 (tagOf (.e v)) ∧
      FieldsOK2 img.us h (.e v) ∧ h + (Node.e v).units ≤ img.us.length := by
  obtain ⟨v, hv, ht, hf, hu, -, -⟩ := GoP.node_at hok hd
  refine ⟨v, hv, ?_, hf, hu⟩
  simp only [Store.fld, hdrAt, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one] at ht
  apply BitVec.eq_of_toNat_eq
  have hl := (img.us.getD h 0).isLt
  have hlt : tagOf (.e v) < 256 := by cases v <;> simp [tagOf]
  rw [show (0#32 : BitVec 32) = 0 from rfl, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : (img.us.getD h 0).toNat < 2 ^ 64)] at ht ⊢
  omega

theorem tag_lt (v : NodeE) : tagOf (.e v) < 256 := by cases v <;> simp [tagOf]

/-- The tag byte compared with a literal: equal. -/
theorem tag_of_eq {v : NodeE} {w : BitVec 64} {n : Nat} (hn : n < 256)
    (ht : w.setWidth 8 = BitVec.ofNat 8 (tagOf (.e v))) (h : w.setWidth 8 = BitVec.ofNat 8 n) :
    tagOf (.e v) = n := by
  rw [ht] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at e
  have := tag_lt v
  omega

/-- The tag byte compared with a literal: not equal. -/
theorem tag_of_ne {v : NodeE} {w : BitVec 64} {n : Nat}
    (ht : w.setWidth 8 = BitVec.ofNat 8 (tagOf (.e v))) (h : (w.setWidth 8 == BitVec.ofNat 8 n) = false) :
    tagOf (.e v) ≠ n := by
  intro e
  rw [ht, e] at h
  simp at h

theorem cut_of_jbe {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {c : Nat} {E : Expr}
    (hd : st.decodeE c = some E) {d : Nat} (hdl : d < satLbr) {r : BitVec 64} (hr : r.toNat = d)
    (h : (r.setWidth 16).ult ((img.us.getD c 0#32 >>> 16).setWidth 16) = false) :
    lbrCut st c d = true := GoP.cut_of_jbe hok hd hdl hr h

/-- Not taken (range16 > bp16): the child is walked. -/
theorem nocut_of_jbe {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {c : Nat} {E : Expr}
    (hd : st.decodeE c = some E) {d : Nat} (hdl : d < satLbr) {r : BitVec 64} (hr : r.toNat = d)
    (h : (r.setWidth 16).ult ((img.us.getD c 0#32 >>> 16).setWidth 16) = true) :
    lbrCut st c d = false := GoP.nocut_of_jbe hok hd hdl hr h

theorem cut_of_ne {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {c : Nat} {E : Expr}
    (hd : st.decodeE c = some E) (h : (img.us.getD c 0#32).toNat / 2 ^ 16 % 2 ^ 16 ≠ 65535) :
    lbrCut st c satLbr = true := by
  have hl : (img.us.getD c 0#32).toNat / 2 ^ 16 % 2 ^ 16 = st.lbr c := hdr_lbr hok hd
  have h' : (img.us.getD c 0#32).toNat / 2 ^ 16 % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
  rw [hl] at h h'
  have h1 : st.lbr c < satLbr := by show st.lbr c < 65535; omega
  unfold lbrCut
  rw [decide_eq_true h1, decide_eq_true (Nat.le_of_lt h1)]; rfl

/-- Equal: the range is not known, the child is walked at the saturated depth. -/
theorem nocut_of_eq {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {c : Nat} {E : Expr}
    (hd : st.decodeE c = some E) (h : (img.us.getD c 0#32).toNat / 2 ^ 16 % 2 ^ 16 = 65535) :
    lbrCut st c satLbr = false := by
  have hl : (img.us.getD c 0#32).toNat / 2 ^ 16 % 2 ^ 16 = st.lbr c := hdr_lbr hok hd
  rw [hl] at h
  have h1 : ¬ st.lbr c < satLbr := by show ¬ st.lbr c < 65535; omega
  unfold lbrCut
  rw [decide_eq_false h1]; rfl

/-- The range field of a header unit as `movzwl 2(..), %eax` reads it. -/
theorem range_word (u : BitVec 32) :
    (BitVec.setWidth 32 (BitVec.setWidth 16 (u >>> 16))).toNat = u.toNat / 2 ^ 16 % 2 ^ 16 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem eq_of_range {u : BitVec 32} (h : u.toNat / 2 ^ 16 % 2 ^ 16 = 65535) :
    BitVec.setWidth 32 (BitVec.setWidth 16 (u >>> 16)) = 65535#32 :=
  BitVec.eq_of_toNat_eq (by rw [range_word, h]; rfl)

theorem range_of_eq {u : BitVec 32} (h : BitVec.setWidth 32 (BitVec.setWidth 16 (u >>> 16)) = 65535#32) :
    u.toNat / 2 ^ 16 % 2 ^ 16 = 65535 := by
  rw [← range_word, h]; rfl

/-- The units of a node are the same in every grown image. -/
theorem stage_word {st : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img) (hgr : Grow2 img img')
    {h : Nat} {v : NodeE} (hv : st.viewE? h = some v) {j : Nat} (hj : j < (Node.e v).units) :
    img'.us.getD (h + j) 0#32 = img.us.getD (h + j) 0#32 := by
  have hn := node?_of_viewE hv
  obtain ⟨ent, hent, hentv⟩ := node?_eq_some hn
  have hsp := (hok.wf2.span h ent hent).2
  rw [hentv] at hsp
  (try simp only [Handle] at hsp)
  exact hgr.old (h + j) (by rw [hok.top]; omega)

/-- The node's units lie in the arena. -/
theorem node_span {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) : h + (Node.e v).units ≤ img.us.length := by
  have hn := node?_of_viewE hv
  obtain ⟨ent, hent, hentv⟩ := node?_eq_some hn
  have hsp := (hok.wf2.span h ent hent).2
  have htop := hok.wf2.top_le
  have hlen := hok.arena.len
  rw [hentv] at hsp
  (try simp only [Handle] at hsp ⊢)
  omega

theorem units_pos' (v : NodeE) : 0 < (Node.e v).units := Node.units_pos _

/-- The tag byte of a node's header unit, in any grown image. -/
theorem stage_tag {st : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img) (hgr : Grow2 img img')
    {h : Nat} {v : NodeE} {E : Expr} (hd : st.decodeE h = some E) (hv : st.viewE? h = some v) :
    (BitVec.setWidth 64 (img'.us.getD h 0#32)).setWidth 8 = BitVec.ofNat 8 (tagOf (.e v)) := by
  have e := stage_word hok hgr hv (j := 0) (units_pos' _)
  simp only [Nat.add_zero] at e
  rw [e]
  obtain ⟨v', hv', ht, -, -⟩ := node_at hok hd
  rw [hv] at hv'
  cases hv'
  exact ht

/-! ## The children of the compound nodes -/

theorem kids_app {st : Store} {h f a : Nat} {E : Expr} (hd : st.decodeE h = some E)
    (hv : st.viewE? h = some (.app f a)) :
    f < h ∧ a < h ∧ (∃ e, st.decodeE f = some e) ∧ (∃ e, st.decodeE a = some e) := by
  rw [decodeE.eq_def] at hd
  simp only [hv] at hd
  by_cases hf : f < h
  · by_cases ha : a < h
    · simp only [dif_pos hf, dif_pos ha, opt2_eq_some] at hd
      obtain ⟨x, y, hx, hy, -⟩ := hd
      exact ⟨hf, ha, ⟨x, hx⟩, ⟨y, hy⟩⟩
    · simp [hf, ha] at hd
  · simp [hf] at hd

theorem kids_bin {st : Store} {h ty b : Nat} {E : Expr} {lam : Bool} (hd : st.decodeE h = some E)
    (hv : st.viewE? h = some (binNode lam ty b)) :
    ty < h ∧ b < h ∧ (∃ e, st.decodeE ty = some e) ∧ (∃ e, st.decodeE b = some e) := by
  rw [decodeE.eq_def] at hd
  cases lam <;> simp only [binNode, hv, Bool.false_eq_true, if_false, if_true] at hd <;>
  · by_cases hf : ty < h
    · by_cases ha : b < h
      · simp only [dif_pos hf, dif_pos ha, opt2_eq_some] at hd
        obtain ⟨x, y, hx, hy, -⟩ := hd
        exact ⟨hf, ha, ⟨x, hx⟩, ⟨y, hy⟩⟩
      · simp [hf, ha] at hd
    · simp [hf] at hd

theorem kids_letE {st : Store} {h ty v b : Nat} {E : Expr} (hd : st.decodeE h = some E)
    (hv : st.viewE? h = some (.letE ty v b)) :
    ty < h ∧ v < h ∧ b < h ∧ (∃ e, st.decodeE ty = some e) ∧ (∃ e, st.decodeE v = some e) ∧
      (∃ e, st.decodeE b = some e) := by
  rw [decodeE.eq_def] at hd
  simp only [hv] at hd
  by_cases h1 : ty < h
  · by_cases h2 : v < h
    · by_cases h3 : b < h
      · simp only [dif_pos h1, dif_pos h2, dif_pos h3, opt3_eq_some] at hd
        obtain ⟨x, y, z, hx, hy, hz, -⟩ := hd
        exact ⟨h1, h2, h3, ⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
      · simp [h1, h2, h3] at hd
    · simp [h1, h2] at hd
  · simp [h1] at hd

theorem kids_proj {st : Store} {h sn e : Nat} {i : Nat} {E : Expr} (hd : st.decodeE h = some E)
    (hv : st.viewE? h = some (.proj sn i e)) : e < h ∧ (∃ x, st.decodeE e = some x) := by
  rw [decodeE.eq_def] at hd
  simp only [hv] at hd
  by_cases h1 : e < h
  · simp only [dif_pos h1, opt2_eq_some] at hd
    obtain ⟨x, y, -, hy, -⟩ := hd
    exact ⟨h1, ⟨y, hy⟩⟩
  · simp [h1] at hd

/-- The children of a node that the walk visits. -/
def Kid : NodeE → Nat → Prop
  | .app f a, c => c = f ∨ c = a
  | .lam ty b, c => c = ty ∨ c = b
  | .forallE ty b, c => c = ty ∨ c = b
  | .letE ty v b, c => c = ty ∨ c = v ∨ c = b
  | .proj _ _ e, c => c = e
  | _, _ => False

/-- **A child of a node without level names has none.** -/
theorem kid_noLP {st : Store} {h c : Nat} {v : NodeE} {E Ec : Expr} (hd : st.decodeE h = some E)
    (hv : st.viewE? h = some v) (hk : Kid v c) (hc : st.decodeE c = some Ec) (hE : E.hasLevelParam = false) :
    Ec.hasLevelParam = false := by
  rw [decodeE.eq_def] at hd
  cases v with
  | app f a =>
    simp only [hv] at hd
    by_cases h1 : f < h
    · by_cases h2 : a < h
      · simp only [dif_pos h1, dif_pos h2, opt2_eq_some] at hd
        obtain ⟨x, y, hx, hy, rfl⟩ := hd
        simp only [Expr.hasLevelParam, Bool.or_eq_false_iff] at hE
        rcases hk with rfl | rfl
        · rw [hc] at hx; cases hx; exact hE.1
        · rw [hc] at hy; cases hy; exact hE.2
      · simp [h1, h2] at hd
    · simp [h1] at hd
  | lam ty b =>
    simp only [hv] at hd
    by_cases h1 : ty < h
    · by_cases h2 : b < h
      · simp only [dif_pos h1, dif_pos h2, opt2_eq_some] at hd
        obtain ⟨x, y, hx, hy, rfl⟩ := hd
        simp only [Expr.hasLevelParam, Bool.or_eq_false_iff] at hE
        rcases hk with rfl | rfl
        · rw [hc] at hx; cases hx; exact hE.1
        · rw [hc] at hy; cases hy; exact hE.2
      · simp [h1, h2] at hd
    · simp [h1] at hd
  | forallE ty b =>
    simp only [hv] at hd
    by_cases h1 : ty < h
    · by_cases h2 : b < h
      · simp only [dif_pos h1, dif_pos h2, opt2_eq_some] at hd
        obtain ⟨x, y, hx, hy, rfl⟩ := hd
        simp only [Expr.hasLevelParam, Bool.or_eq_false_iff] at hE
        rcases hk with rfl | rfl
        · rw [hc] at hx; cases hx; exact hE.1
        · rw [hc] at hy; cases hy; exact hE.2
      · simp [h1, h2] at hd
    · simp [h1] at hd
  | letE ty w b =>
    simp only [hv] at hd
    by_cases h1 : ty < h
    · by_cases h2 : w < h
      · by_cases h3 : b < h
        · simp only [dif_pos h1, dif_pos h2, dif_pos h3, opt3_eq_some] at hd
          obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := hd
          simp only [Expr.hasLevelParam, Bool.or_eq_false_iff] at hE
          rcases hk with rfl | rfl | rfl
          · rw [hc] at hx; cases hx; exact hE.1.1
          · rw [hc] at hy; cases hy; exact hE.1.2
          · rw [hc] at hz; cases hz; exact hE.2
        · simp [h1, h2, h3] at hd
      · simp [h1, h2] at hd
    · simp [h1] at hd
  | proj sn i e =>
    simp only [hv] at hd
    by_cases h1 : e < h
    · simp only [dif_pos h1, opt2_eq_some] at hd
      obtain ⟨x, y, -, hy, rfl⟩ := hd
      simp only [Expr.hasLevelParam] at hE
      obtain rfl : c = e := hk
      rw [hc] at hy; cases hy; exact hE
    · simp [h1] at hd
  | _ => exact hk.elim

theorem kid_binL (lam : Bool) (ty b : Nat) : Kid (binNode lam ty b) ty := by cases lam <;> exact Or.inl rfl

theorem kid_binR (lam : Bool) (ty b : Nat) : Kid (binNode lam ty b) b := by cases lam <;> exact Or.inr rfl

/-- A bound variable has no level names. -/
theorem bvar_noLP {st : Store} {h i : Nat} {E : Expr} (hd : st.decodeE h = some E) (hv : st.viewE? h = some (.bvar i)) :
    E.hasLevelParam = false := by
  rw [decodeE.eq_def] at hd
  simp only [hv, Option.some.injEq] at hd
  rw [← hd]; rfl

/-- The cut at depth 0 is the cut at every depth. -/
theorem lbrCut_zero {st : Store} {h : Nat} (d : Nat) (hc : lbrCut st h 0 = true) : lbrCut st h d = true := by
  simp only [lbrCut, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
  exact ⟨hc.1, by omega⟩

/-- What a memo that is shared asks of a call goes with the store and to any node without level names. -/
theorem RestOK.at {q : Rest} {memo : Bool} {st st' : Store} {E E' : Expr} {args : Array Handle} {As : Array Expr}
    (h : RestOK q memo st E args) (ha : ArgsDec st args As) (hx : Ext st st')
    (hE : q.on = true → E'.hasLevelParam = false) : RestOK q true st' E' args := by
  refine ⟨fun h => absurd h (by decide), fun hq => ⟨hE hq, fun j w hj => ?_⟩⟩
  obtain ⟨hs, hd⟩ := ha
  have hj' : j < args.size := by
    rcases Nat.lt_or_ge j args.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hj; cases hj
  have hw : args[j] = w := by rw [Array.getElem?_eq_getElem hj'] at hj; exact Option.some.inj hj
  have hdw : st.decodeE w = some As[j] := hw ▸ hd j hj' (hs ▸ hj')
  rcases (h.2 hq).2 j w hj with hc | hc
  · exact Or.inl (by rw [lbrCut_ext hx hdw]; exact hc)
  · refine Or.inr fun A hA => ?_
    rw [decodeE_ext hx hdw] at hA
    cases hA
    exact hc _ hdw

/-- An argument that a walk visits again has no level names when the memo is shared. -/
theorem RestOK.arg {q : Rest} {memo : Bool} {st : Store} {E A : Expr} {args : Array Handle} {j w d : Nat}
    (h : RestOK q memo st E args) (hj : args[j]? = some w) (hc : lbrCut st w d = false) (hd : st.decodeE w = some A) :
    q.on = true → A.hasLevelParam = false := by
  intro hq
  rcases (h.2 hq).2 j w hj with h0 | h0
  · rw [lbrCut_zero d h0] at hc; cases hc
  · exact h0 A hd

/-- The views of the tags the text dispatches on. -/
theorem view_tag5 {v : NodeE} (ht : tagOf (.e v) = 5) : ∃ f a : Nat, v = .app f a := by
  cases v <;> simp [tagOf] at ht ⊢

theorem view_tag6 {v : NodeE} (ht : tagOf (.e v) = 6) : ∃ ty b : Nat, v = binNode true ty b := by
  cases v <;> simp [tagOf, binNode] at ht ⊢

theorem view_tag7 {v : NodeE} (ht : tagOf (.e v) = 7) : ∃ ty b : Nat, v = binNode false ty b := by
  cases v <;> simp [tagOf, binNode] at ht ⊢

theorem view_tag8 {v : NodeE} (ht : tagOf (.e v) = 8) : ∃ ty x b : Nat, v = .letE ty x b := by
  cases v <;> simp [tagOf] at ht ⊢

theorem view_tag11 {v : NodeE} (ht : tagOf (.e v) = 11) : ∃ sn i e : Nat, v = .proj sn i e := by
  cases v <;> simp [tagOf] at ht ⊢

theorem view_tag1 {v : NodeE} (ht : tagOf (.e v) = 1) : ∃ i : Nat, v = .bvar i := by
  cases v <;> simp [tagOf] at ht ⊢

/-! ## The image grows -/

theorem grow_trans {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c where
  len := h2.len.trans h1.len
  old j hj := (h2.old j (Nat.lt_of_lt_of_le hj h1.top)).trans (h1.old j hj)
  top := Nat.le_trans h1.top h2.top
  tabs := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1.tabs
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2.tabs
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩

/-! ## The walk's post after a recursive call -/

/-! ## The frame folded back into the grant -/

theorem addr_sub {r : BitVec 64} {a b : Nat} (hab : a ≤ b) (hb : b < 2 ^ 64) :
    r - BitVec.ofNat 64 a - BitVec.ofNat 64 (b - a) = r - BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := r.isLt
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b - a < 2 ^ 64),
    Nat.mod_eq_of_lt hb]
  omega

/-- A cell `j` bytes below the top `r` of a grant of `dd` bytes, from the grant's base. -/
theorem top_addr {r : BitVec 64} {dd j : Nat} (hj : j ≤ dd) (hd : dd < 2 ^ 64) :
    r - BitVec.ofNat 64 j = (r - BitVec.ofNat 64 dd) + BitVec.ofNat 64 (dd - j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := r.isLt
  rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : dd - j < 2 ^ 64),
    Nat.mod_eq_of_lt hd]
  omega

/-- A grant of `n` bytes and the cell above it. -/
theorem room_cell {B a v : BitVec 64} {n : Nat} (hn : n + 8 ≤ 2 ^ 64) (ha : a = B + BitVec.ofNat 64 n) :
    memRegion B n ∗ (a ↦₆₄ v) ⊢ memRegion B (n + 8) := by
  rw [memRegion_split B n 8 hn, ha]
  exact sepConj_mono_right (pointsTo64_memRegion _ _)

/-- The cell `j - 8` below the top on the grant up to `j` below the top: the grant up to `j - 8`. -/
theorem room_up {r v : BitVec 64} {dd j : Nat} (h8 : 8 ≤ j) (hj : j ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) (dd - j) ∗ ((r - BitVec.ofNat 64 j) ↦₆₄ v) ⊢
      memRegion (r - BitVec.ofNat 64 dd) (dd - (j - 8)) := by
  have := room_cell (B := r - BitVec.ofNat 64 dd) (v := v) (n := dd - j) (by omega) (top_addr hj hd)
  rwa [show dd - j + 8 = dd - (j - 8) by omega] at this

/-- Two memo words and the rest: the grant. -/
theorem fold2 {r0 a b : BitVec 64} {dd : Nat} (h16 : 16 ≤ dd) (hd : dd < 2 ^ 64) :
    ((r0 - 8#64) ↦₆₄ a) ∗ ((r0 - 16#64) ↦₆₄ b) ∗ memRegion (r0 - 16#64 - BitVec.ofNat 64 (dd - 16)) (dd - 16) ⊢
      memRegion (r0 - BitVec.ofNat 64 dd) dd := by
  rw [addr_sub (a := 16) h16 hd, sepConj_comm ((r0 - 8#64) ↦₆₄ a), sepConj_comm ((r0 - 16#64) ↦₆₄ b)]
  have h1 := room_up (r := r0) (v := b) (j := 16) (by omega) h16 hd
  have h2 := room_up (r := r0) (v := a) (j := 8) (by omega) (by omega) hd
  rw [show dd - (16 - 8) = dd - 8 by omega] at h1
  rw [show dd - (8 - 8) = dd by omega] at h2
  exact entails_trans (sepConj_mono_left h1) h2

/-- The compound frame's five words and the rest: the grant. -/
theorem fold5 {r0 a b c d e : BitVec 64} {dd : Nat} (h40 : 40 ≤ dd) (hd : dd < 2 ^ 64) :
    ((r0 - 8#64) ↦₆₄ a) ∗ ((r0 - 16#64) ↦₆₄ b) ∗ ((r0 - 24#64) ↦₆₄ c) ∗ ((r0 - 32#64) ↦₆₄ d) ∗
      ((r0 - 40#64) ↦₆₄ e) ∗ memRegion (r0 - 40#64 - BitVec.ofNat 64 (dd - 40)) (dd - 40) ⊢
      memRegion (r0 - BitVec.ofNat 64 dd) dd := by
  rw [addr_sub (a := 40) h40 hd]
  have h5 := room_up (r := r0) (v := e) (j := 40) (by omega) h40 hd
  have h4 := room_up (r := r0) (v := d) (j := 32) (by omega) (by omega) hd
  have h3 := room_up (r := r0) (v := c) (j := 24) (by omega) (by omega) hd
  have h2 := room_up (r := r0) (v := b) (j := 16) (by omega) (by omega) hd
  have h1 := room_up (r := r0) (v := a) (j := 8) (by omega) (by omega) hd
  simp only [show (40 : Nat) - 8 = 32 from rfl, show (32 : Nat) - 8 = 24 from rfl, show (24 : Nat) - 8 = 16 from rfl,
    show (16 : Nat) - 8 = 8 from rfl, show (8 : Nat) - 8 = 0 from rfl, Nat.sub_zero] at h1 h2 h3 h4 h5
  have e1 : (((r0 - 8#64) ↦₆₄ a) ∗ ((r0 - 16#64) ↦₆₄ b) ∗ ((r0 - 24#64) ↦₆₄ c) ∗ ((r0 - 32#64) ↦₆₄ d) ∗
      ((r0 - 40#64) ↦₆₄ e) ∗ memRegion (r0 - BitVec.ofNat 64 dd) (dd - 40)) =
      ((((memRegion (r0 - BitVec.ofNat 64 dd) (dd - 40) ∗ ((r0 - 40#64) ↦₆₄ e)) ∗ ((r0 - 32#64) ↦₆₄ d)) ∗
        ((r0 - 24#64) ↦₆₄ c)) ∗ ((r0 - 16#64) ↦₆₄ b)) ∗ ((r0 - 8#64) ↦₆₄ a) := by ac_rfl
  rw [e1]
  exact entails_trans (sepConj_mono_left (sepConj_mono_left (sepConj_mono_left (sepConj_mono_left h5))))
    (entails_trans (sepConj_mono_left (sepConj_mono_left (sepConj_mono_left h4)))
      (entails_trans (sepConj_mono_left (sepConj_mono_left h3)) (entails_trans (sepConj_mono_left h2) h1)))

/-- The app arm's three words and the rest: the grant. -/
theorem fold3 {r0 a b c : BitVec 64} {dd : Nat} (h24 : 24 ≤ dd) (hd : dd < 2 ^ 64) :
    ((r0 - 8#64) ↦₆₄ a) ∗ ((r0 - 16#64) ↦₆₄ b) ∗ ((r0 - 24#64) ↦₆₄ c) ∗
      memRegion (r0 - 24#64 - BitVec.ofNat 64 (dd - 24)) (dd - 24) ⊢
      memRegion (r0 - BitVec.ofNat 64 dd) dd := by
  rw [addr_sub (a := 24) h24 hd]
  have h3 := room_up (r := r0) (v := c) (j := 24) (by omega) h24 hd
  have h2 := room_up (r := r0) (v := b) (j := 16) (by omega) (by omega) hd
  have h1 := room_up (r := r0) (v := a) (j := 8) (by omega) (by omega) hd
  simp only [show (24 : Nat) - 8 = 16 from rfl, show (16 : Nat) - 8 = 8 from rfl, show (8 : Nat) - 8 = 0 from rfl,
    Nat.sub_zero] at h1 h2 h3
  have e1 : (((r0 - 8#64) ↦₆₄ a) ∗ ((r0 - 16#64) ↦₆₄ b) ∗ ((r0 - 24#64) ↦₆₄ c) ∗
      memRegion (r0 - BitVec.ofNat 64 dd) (dd - 24)) =
      ((memRegion (r0 - BitVec.ofNat 64 dd) (dd - 24) ∗ ((r0 - 24#64) ↦₆₄ c)) ∗ ((r0 - 16#64) ↦₆₄ b)) ∗
        ((r0 - 8#64) ↦₆₄ a) := by ac_rfl
  rw [e1]
  exact entails_trans (sepConj_mono_left (sepConj_mono_left h3)) (entails_trans (sepConj_mono_left h2) h1)

/-! ## The two outcomes of the contract -/

/-- The exhausted end (the guard, or a callee's), the caller's frame kept. -/
theorem go_exh [XHost] {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {A : SepProp} (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ A ∗ R) :
    Post V dm dd x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨rfl, h14, h15, hdf, hkept⟩, Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm⟩

/-- A return: the result and the stage reached, the grant whole again. -/
theorem go_ret [XHost] {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hdd : dd < 2 ^ 64) (c : St V) {v : BitVec 64}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hrun : Run x t st.regs.rax.toBitVec.toNat c.st) (hc : StOK x t.regs.r14.toBitVec c)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ v) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R)) :
    Post V dm dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_left ?_))) hm
  exact Entails.sepExists_right c.st (Entails.sepExists_right c.img (Entails.sepExists_right c.vi
    (Entails.sepExists_right x.gen (Entails.sepExists_right c.ws (Entails.sepExists_right x.c48 (SepProp.pure_intro
      ⟨hrun, hc.ok, hc.vok, hc.vacc, hc.grow, hc.wlen, fun _ => hc.memo, hc.stamps, rfl, fun _ => rfl, fun h => absurd h (by decide)⟩))))))

/-! ## The stages -/

theorem args_size {V : Tables2} (x : GoMArgs V) : x.args.size = x.vs.length := by
  simp [ConLecheX86.F2.Prove.Walk.GoArgs.args]

/-- The entry's stage. -/
theorem StOK.init [XHost] {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {t : MachineData} {S : BitVec 64}
    (hx : (goMC V dm true dd).args x t) (hva : V.acc S x.vi) : StOK x S (St.init x) := by
  obtain ⟨hok, hvok, hAD, -, -, -, -, -, -, -, -, hwl, -, hmi1, hmi2, hsl, -, -, -⟩ := hx
  exact ⟨hok, hvok, hva, Grow2.refl _, hwl, hmi2 (hmi1 rfl), hsl, Ext.refl _, hAD⟩

/-- A stage after a recursive call on a walked child: the callee's post gives the next stage, and the child's
model run in the `instRevEnter` form. -/
theorem StOK.kidE {V : Tables2} {x : GoMArgs V} {S : BitVec 64} {c : St V} (hc : StOK x S c) {ch d r : Nat}
    {E : Expr} {st' : Store} {img' : StoreImg2} {vi' : V.Img} {ws' : List (BitVec 64)}
    (hkn : x.k ≤ x.vs.length) (hcut : lbrCut c.st ch d = false) (hdec : c.st.decodeE ch = some E)
    (hrun : instRevGoF2 memoNever x.args x.vs.length x.k ch d { st := c.st } = some (r, { st := st' }))
    (hok' : StoreImgOK2 st' img') (hvok' : V.ok st' img' vi') (hva' : V.acc S vi') (hgr : Grow2 c.img img')
    (hwl' : ws'.length = aWords) (hm' : MemoInv x.q x.args x.vs.length st' x.gen ws') (hsl' : StampsLe x.gen ws') :
    StOK x S ⟨st', img', vi', x.gen, ws'⟩ ∧ Enter x ch d c.st r st' ∧ (∃ E', st'.decodeE r = some E') ∧
      Ext c.st st' := by
  obtain ⟨-, hx, ha', hr⟩ := run_specE (args_size x ▸ Nat.le_refl _) hkn hc.ok.wf hc.args hdec hrun
  exact ⟨⟨hok', hvok', hva', grow_trans hc.grow hgr, hwl', hm', hsl', Ext.trans hc.ext hx, ha'⟩,
    by rw [Enter, enter_go hcut]; exact hrun, ⟨_, hr⟩, hx⟩

/-- The same below the saturation. -/
theorem StOK.kid {V : Tables2} {x : GoMArgs V} {S : BitVec 64} {c : St V} (hc : StOK x S c) {ch d r : Nat}
    {E : Expr} {st' : Store} {img' : StoreImg2} {vi' : V.Img} {ws' : List (BitVec 64)}
    (hkn : x.k ≤ x.vs.length) (_ : d < satLbr) (hcut : lbrCut c.st ch d = false) (hdec : c.st.decodeE ch = some E)
    (hrun : instRevGoF2 memoNever x.args x.vs.length x.k ch d { st := c.st } = some (r, { st := st' }))
    (hok' : StoreImgOK2 st' img') (hvok' : V.ok st' img' vi') (hva' : V.acc S vi') (hgr : Grow2 c.img img')
    (hwl' : ws'.length = aWords) (hm' : MemoInv x.q x.args x.vs.length st' x.gen ws') (hsl' : StampsLe x.gen ws') :
    StOK x S ⟨st', img', vi', x.gen, ws'⟩ ∧ Enter x ch d c.st r st' ∧ (∃ E', st'.decodeE r = some E') ∧
      Ext c.st st' :=
  hc.kidE hkn hcut hdec hrun hok' hvok' hva' hgr hwl' hm' hsl'

/-- A stage after a maker (the store and its image change; the tables' image may change). -/
theorem StOK.maker {V : Tables2} {x : GoMArgs V} {S : BitVec 64} {c : St V} (hc : StOK x S c) {st' : Store}
    {img' : StoreImg2} {vi' : V.Img} (hok' : StoreImgOK2 st' img') (hvok' : V.ok st' img' vi') (hva' : V.acc S vi')
    (hgr : Grow2 c.img img') (hx : Ext c.st st') :
    StOK x S ⟨st', img', vi', c.gen, c.ws⟩ :=
  ⟨hok', hvok', hva', grow_trans hc.grow hgr, hc.wlen,
    memoInv_ext (args_size x ▸ Nat.le_refl _) hc.memo hc.ok.wf2 hc.args hok'.wf2 hx, hc.stamps, Ext.trans hc.ext hx,
    ArgsDec.ext hc.args hx⟩

/-- **A child of the visited node has no level names when the memo is shared**, at any stage. -/
theorem StOK.noLP [XHost] {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {t : MachineData} {S : BitVec 64} {c : St V}
    (hc : StOK x S c) (hx : (goMC V dm true dd).args x t) {v : NodeE}
    (hv : x.st.viewE? t.regs.rdi.toBitVec.toNat = some v) {ch : Nat} (hk : Kid v ch) {e0 E : Expr}
    (h0 : x.st.decodeE ch = some e0) (hE : c.st.decodeE ch = some E) : x.q.on = true → E.hasLevelParam = false := by
  intro hq
  obtain ⟨-, -, -, -, -, -, -, -, hdec, -, -, -, -, -, -, -, -, -, -, hr⟩ := hx
  rw [decodeE_ext hc.ext h0] at hE
  cases hE
  exact kid_noLP hdec hv hk h0 (hr.2 hq).1

/-! ## A recursive call of the walk from the compound frame -/

set_option hygiene false in
macro "kd_rbp" : tactic => `(tactic| first | rfl | exact hbp | exact hbpB | (simp only [callEntry, MachineData.noMem]; exact hbp))

set_option hygiene false in
macro "kd_r13" : tactic => `(tactic| first | assumption | exact h13 | exact hsaved.2.2.2.1 |
  (simp only [callEntry, MachineData.noMem]; assumption))

/-- The callee's arguments at a stage. -/
theorem kid_args [XHost] {V : Tables2} {dm dd dd' : Nat} {x : GoMArgs V} {t t' : MachineData} {S : BitVec 64}
    {c : St V} {E : Expr} (hx : (goMC V dm true dd).args x t) (hc : StOK x S c)
    (hlp : x.q.on = true → E.hasLevelParam = false) (hbp' : t'.regs.rbp = t.regs.rbp) (hdi : t'.regs.rdi.toBitVec.toNat < 2 ^ 32) (hdec : c.st.decodeE t'.regs.rdi.toBitVec.toNat = some E)
    (hsi : t'.regs.rbp.toBitVec.toNat < satLbr)
    (hcut : lbrCut c.st t'.regs.rdi.toBitVec.toNat t'.regs.rbp.toBitVec.toNat = false)
    (hrsp : x.lim.toNat ≤ t'.regs.rsp.toBitVec.toNat → t'.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd' + x.lim.toNat)
    (h13 : t'.regs.r13 = t.regs.r13 := by kd_r13) :
    (goMC V dm true dd').args (kidArgs x c E) t' := by
  obtain ⟨-, -, hAD, hkn, hk16, hc48, htop, -, -, -, -, -, hwb, -, -, -, hlim, -, hr13, hr⟩ := hx
  exact ⟨hc.ok, hc.vok, hc.args, hkn, hk16,
    fun h => by show x.c48 = kd48 x.k t'.regs.rbp.toBitVec.toNat; rw [hbp']; exact hc48 h,
    htop, hdi, hdec, hsi, hcut, hc.wlen, hwb, fun _ => rfl, fun _ => hc.memo, hc.stamps, hlim, hrsp,
    fun h => by rw [h13]; exact hr13 h, RestOK.at hr hAD hc.ext hlp⟩

/-- The callee's access facts at a stage. -/
theorem kid_acc [XHost] {V : Tables2} {dm dd dd' : Nat} {memo : Bool} {x : GoMArgs V} {t t' : MachineData}
    {c : St V} {E : Expr} (hx : (goMC V dm true dd).acc x t) (hc : StOK x t.regs.r14.toBitVec c)
    (h14 : t'.regs.r14 = t.regs.r14) (h15 : t'.regs.r15 = t.regs.r15) :
    (goMC V dm memo dd').acc (kidArgs x c E) t' := by
  obtain ⟨hsa, -, hw, hr⟩ := hx
  refine ⟨?_, ?_, hw, hr⟩
  · show StoreAcc2 t'.regs.r15.toBitVec t'.regs.r14.toBitVec c.img
    rw [h14, h15]; exact hsa.of_grow hc.grow
  · show V.acc t'.regs.r14.toBitVec c.vi
    rw [h14]; exact hc.vacc

/-- The callee's stack: `j` bytes below the entry's return cell, inside the entry's grant. -/
theorem stack_kid [XHost] {dd j : Nat} {r0 r' : BitVec 64} (h : StackAt dd r0) (hj : j ≤ dd) (hd : dd < 2 ^ 64)
    (he : r' = r0 - BitVec.ofNat 64 j) : StackAt (dd - j) r' := by
  subst he
  have e : r0 - BitVec.ofNat 64 j - BitVec.ofNat 64 (dd - j) = r0 - BitVec.ofNat 64 dd := addr_sub hj hd
  refine ⟨h.1.within ?_, h.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> omega

/-- `Kept` through a callee entered at `c`. -/
theorem Kept.trans' {t c s : MachineData} (h1 : Kept t c) (h2 : Kept c s) : Kept t s :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

/-- Six ghosts under one pure fact. -/
theorem sat_open6 {α β γ δ ε ζ : Type} {A F : SepProp} {φ : α → β → γ → δ → ε → ζ → Prop}
    {C : α → β → γ → δ → ε → ζ → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ∃∗ e, ∃∗ f, ⌜φ a b c d e f⌝ ∗ C a b c d e f) ∗ F)) :
    ∃ a b c d e f, φ a b c d e f ∧ m ⊨ A ∗ (C a b c d e f ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, d, e, f, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c d e f⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, d, e, f, hh.1, h, hh.2, hk⟩

theorem wpS_open6 [XHost] {α β γ δ ε ζ : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A F : SepProp} {φ : α → β → γ → δ → ε → ζ → Prop}
    {C : α → β → γ → δ → ε → ζ → SepProp}
    (h : ∀ a b c d e f, φ a b c d e f → wpS p Q E s (Satisfies (A ∗ (C a b c d e f ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ∃∗ e, ∃∗ f, ⌜φ a b c d e f⌝ ∗ C a b c d e f) ∗ F))) :=
  fun m hm => let ⟨a, b, c, d, e, f, hφ, hm'⟩ := sat_open6 hm; h a b c d e f hφ m hm'

/-- **A recursive call of `inst_rev_go_m` on a child, from the compound frame** (five words below the return
cell, the room `dd - 40` in one piece; the callee's reservation `dd - 48`): the callee's post opened into the
next stage. -/
theorem kid_call [XHost] {V : Tables2} {dm dd : Nat} (ih : GoBelow V dm dd)
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {x : GoMArgs V} {c : St V} {E : Expr} {F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr
      (Kraken.Labels.label! "inst_rev_go_m").toBitVec)
    (h48 : 48 ≤ dd) (hdd : dd < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 40)) (dd - 40) ∗
      (cellsAt x s.regs.r15.toBitVec s.regs.r14.toBitVec c ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : (goMC V dm true (dd - 48)).args (kidArgs x c E) (callEntry s 0).noMem)
    (hacc : (goMC V dm true (dd - 48)).acc (kidArgs x c E) (callEntry s 0).noMem)
    (hstk : StackAt (dd - 48) (s.regs.rsp.toBitVec - 8))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), a' = Kraken.Labels.label! "cl_exhausted" →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → Kept s s' →
      (s'.dmem ⊨ anyHeap ∗ F) → Ex a' s')
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32)
      (ws' : List (BitVec 64)),
      instRevGoF2 memoNever x.args x.vs.length x.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat
          { st := c.st } = some (s'.regs.rax.toBitVec.toNat, { st := st' }) →
      StoreImgOK2 st' img' → V.ok st' img' vi' → V.acc s.regs.r14.toBitVec vi' → Grow2 c.img img' →
      ws'.length = aWords → MemoInv x.q x.args x.vs.length st' x.gen ws' → StampsLe x.gen ws' →
      wpS rest Q Ex (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 40)) (dd - 40) ∗
        (cellsAt x s.regs.r15.toBitVec s.regs.r14.toBitVec ⟨st', img', vi', gen', ws'⟩ ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  refine wpS_callR' (x := kidArgs x c E) (D := dd - 40) (F := F) htgt (ih (dd - 48) (by omega)).1 (by omega)
    (by omega) hmem hal hdf hargs ?_ ?_ hacc hstk
  · intro s' _
    refine wpS_open6 (fun st' img' vi' gen' ws' c' hφ => ?_)
    obtain ⟨hrun, hok', hvok', hva', hgr, hwl', hm', hsl', hc', hg'⟩ := hφ
    subst hc'
    obtain rfl : gen' = x.gen := hg'.1 rfl
    exact hret s' st' img' vi' x.gen ws' hrun hok' hvok' hva' hgr hwl' (hm' rfl) hsl'
  · intro ra a' s' hends hm'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hends
    exact hend ra a' s' h1 h2 h3 h4 h5 hm'

/-- **A recursive call of `inst_rev_go_m` on a child, from the app arm's frame** (three words below the return
cell, the room `dd - 24` in one piece; the callee's reservation `dd - 32`): the callee's post opened into the
next stage. -/
theorem kid_call3 [XHost] {V : Tables2} {dm dd : Nat} (ih : GoBelow V dm dd)
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {x : GoMArgs V} {c : St V} {E : Expr} {F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr
      (Kraken.Labels.label! "inst_rev_go_m").toBitVec)
    (h32 : 32 ≤ dd) (hdd : dd < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗
      (cellsAt x s.regs.r15.toBitVec s.regs.r14.toBitVec c ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : (goMC V dm true (dd - 32)).args (kidArgs x c E) (callEntry s 0).noMem)
    (hacc : (goMC V dm true (dd - 32)).acc (kidArgs x c E) (callEntry s 0).noMem)
    (hstk : StackAt (dd - 32) (s.regs.rsp.toBitVec - 8))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), a' = Kraken.Labels.label! "cl_exhausted" →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → Kept s s' →
      (s'.dmem ⊨ anyHeap ∗ F) → Ex a' s')
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32)
      (ws' : List (BitVec 64)),
      instRevGoF2 memoNever x.args x.vs.length x.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat
          { st := c.st } = some (s'.regs.rax.toBitVec.toNat, { st := st' }) →
      StoreImgOK2 st' img' → V.ok st' img' vi' → V.acc s.regs.r14.toBitVec vi' → Grow2 c.img img' →
      ws'.length = aWords → MemoInv x.q x.args x.vs.length st' x.gen ws' → StampsLe x.gen ws' →
      wpS rest Q Ex (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗
        (cellsAt x s.regs.r15.toBitVec s.regs.r14.toBitVec ⟨st', img', vi', gen', ws'⟩ ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  refine wpS_callR' (x := kidArgs x c E) (D := dd - 24) (F := F) htgt (ih (dd - 32) (by omega)).1 (by omega)
    (by omega) hmem hal hdf hargs ?_ ?_ hacc hstk
  · intro s' _
    refine wpS_open6 (fun st' img' vi' gen' ws' c' hφ => ?_)
    obtain ⟨hrun, hok', hvok', hva', hgr, hwl', hm', hsl', hc', hg'⟩ := hφ
    subst hc'
    obtain rfl : gen' = x.gen := hg'.1 rfl
    exact hret s' st' img' vi' x.gen ws' hrun hok' hvok' hva' hgr hwl' (hm' rfl) hsl'
  · intro ra a' s' hends hm'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hends
    exact hend ra a' s' h1 h2 h3 h4 h5 hm'

/-! ## A recursive call on a body child (the cell 3840 holding the next depth's word during the call) -/

/-- The arguments of a recursive call at the stage `c` on a child of value `E`, the cell 3840 holding `cw`. -/
def kidArgsW {V : Tables2} (x : GoMArgs V) (c : St V) (E : Expr) (cw : BitVec 64) : GoMArgs V :=
  { kidArgs x c E with c48 := cw }

/-- The walk's cells at a stage, the cell 3840 holding `cw`. -/
def cellsAtW {V : Tables2} (x : GoMArgs V) (B S : BitVec 64) (c : St V) (cw : BitVec 64) : SepProp :=
  StoreCells2 B S c.img ∗ V.cells S c.vi ∗ WalkCellsM S x.toGoArgs x.gen c.ws cw

/-- The callee's arguments on a body child: the cell holds `kd48 k` of the callee's depth. -/
theorem kid_argsB [XHost] {V : Tables2} {dm dd dd' : Nat} {x : GoMArgs V} {t t' : MachineData} {S : BitVec 64}
    {c : St V} {E : Expr} (hx : (goMC V dm true dd).args x t) (hc : StOK x S c)
    (hlp : x.q.on = true → E.hasLevelParam = false) (hdi : t'.regs.rdi.toBitVec.toNat < 2 ^ 32) (hdec : c.st.decodeE t'.regs.rdi.toBitVec.toNat = some E)
    (hsi : t'.regs.rbp.toBitVec.toNat < satLbr)
    (hcut : lbrCut c.st t'.regs.rdi.toBitVec.toNat t'.regs.rbp.toBitVec.toNat = false)
    (hrsp : x.lim.toNat ≤ t'.regs.rsp.toBitVec.toNat → t'.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd' + x.lim.toNat)
    (h13 : t'.regs.r13 = t.regs.r13 := by kd_r13) :
    (goMC V dm true dd').args (kidArgsW x c E (kd48 x.k t'.regs.rbp.toBitVec.toNat)) t' := by
  obtain ⟨-, -, hAD, hkn, hk16, -, htop, -, -, -, -, -, hwb, -, -, -, hlim, -, hr13, hr⟩ := hx
  exact ⟨hc.ok, hc.vok, hc.args, hkn, hk16, fun _ => rfl, htop, hdi, hdec, hsi, hcut, hc.wlen, hwb, fun _ => rfl,
    fun _ => hc.memo, hc.stamps, hlim, hrsp, fun h => by rw [h13]; exact hr13 h, RestOK.at hr hAD hc.ext hlp⟩

/-- The callee's access facts on a body child (the access facts do not name the cell's value). -/
theorem kid_accW [XHost] {V : Tables2} {dm dd dd' : Nat} {memo : Bool} {x : GoMArgs V} {t t' : MachineData}
    {c : St V} {E : Expr} {cw : BitVec 64} (hx : (goMC V dm true dd).acc x t) (hc : StOK x t.regs.r14.toBitVec c)
    (h14 : t'.regs.r14 = t.regs.r14) (h15 : t'.regs.r15 = t.regs.r15) :
    (goMC V dm memo dd').acc (kidArgsW x c E cw) t' :=
  kid_acc (dd' := dd') (memo := memo) (E := E) hx hc h14 h15

/-- **A recursive call of `inst_rev_go_m` on a body child, from the compound frame**: as `kid_call`, the cell 3840
holding `cw` before and after the call. -/
theorem kid_callB [XHost] {V : Tables2} {dm dd : Nat} (ih : GoBelow V dm dd)
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {x : GoMArgs V} {c : St V} {E : Expr} {cw : BitVec 64} {F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr
      (Kraken.Labels.label! "inst_rev_go_m").toBitVec)
    (h48 : 48 ≤ dd) (hdd : dd < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 40)) (dd - 40) ∗
      (cellsAtW x s.regs.r15.toBitVec s.regs.r14.toBitVec c cw ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : (goMC V dm true (dd - 48)).args (kidArgsW x c E cw) (callEntry s 0).noMem)
    (hacc : (goMC V dm true (dd - 48)).acc (kidArgsW x c E cw) (callEntry s 0).noMem)
    (hstk : StackAt (dd - 48) (s.regs.rsp.toBitVec - 8))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), a' = Kraken.Labels.label! "cl_exhausted" →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → Kept s s' →
      (s'.dmem ⊨ anyHeap ∗ F) → Ex a' s')
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32)
      (ws' : List (BitVec 64)),
      instRevGoF2 memoNever x.args x.vs.length x.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat
          { st := c.st } = some (s'.regs.rax.toBitVec.toNat, { st := st' }) →
      StoreImgOK2 st' img' → V.ok st' img' vi' → V.acc s.regs.r14.toBitVec vi' → Grow2 c.img img' →
      ws'.length = aWords → MemoInv x.q x.args x.vs.length st' x.gen ws' → StampsLe x.gen ws' →
      wpS rest Q Ex (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 40)) (dd - 40) ∗
        (cellsAtW x s.regs.r15.toBitVec s.regs.r14.toBitVec ⟨st', img', vi', gen', ws'⟩ cw ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  refine wpS_callR' (x := kidArgsW x c E cw) (D := dd - 40) (F := F) htgt (ih (dd - 48) (by omega)).1 (by omega)
    (by omega) hmem hal hdf hargs ?_ ?_ hacc hstk
  · intro s' _
    refine wpS_open6 (fun st' img' vi' gen' ws' c' hφ => ?_)
    obtain ⟨hrun, hok', hvok', hva', hgr, hwl', hm', hsl', hc', hg'⟩ := hφ
    subst hc'
    obtain rfl : gen' = x.gen := hg'.1 rfl
    exact hret s' st' img' vi' x.gen ws' hrun hok' hvok' hva' hgr hwl' (hm' rfl) hsl'
  · intro ra a' s' hends hm'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hends
    exact hend ra a' s' h1 h2 h3 h4 h5 hm'

/-- The cell's word `kd48 k d` as a number. -/
theorem kd48_toNat {k d : Nat} (hd : d < 2 ^ 16) :
    (kd48 k d).toNat = kF k * 2 ^ 48 + d * 2 ^ 32 := by
  have hk := kF_lt k
  simp only [kd48, k48, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [Nat.reducePow] at hk hd ⊢
  rw [Nat.mod_eq_of_lt (a := kF k) (by omega), Nat.mod_eq_of_lt (a := d) (by omega),
    Nat.mod_eq_of_lt (a := kF k * 281474976710656) (by omega), Nat.mod_eq_of_lt (a := d * 4294967296) (by omega),
    Nat.or_comm, X86WP.Heap.lor_eq_add 48 (by simp only [Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)]
  omega

/-- `addl $1, 3844(%r14)` on the cell holding `kd48 k d` (the depth's half incremented, below `2^16`). -/
theorem kd48_inc {k d : Nat} (hd : d + 1 < 2 ^ 16) :
    putW (kd48 k d) 4 Width.W32 (BitVec.setWidth 32 (kd48 k d >>> 32) + 1#32) = kd48 k (d + 1) := by
  apply BitVec.eq_of_toNat_eq
  have hk := kF_lt k
  have h1 := kd48_toNat (k := k) (Nat.lt_of_succ_lt hd)
  have h2 := kd48_toNat (k := k) hd
  rw [toNat_putW _ _ _ _ (by decide), h2]
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h1,
    BitVec.toNat_ofNat, show Width.bytes .W32 = 4 from rfl, show Width.bits .W32 = 32 from rfl]
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at hk hd ⊢
  omega

/-- `subl $1, 3844(%r14)` on the cell holding `kd48 k (d + 1)`. -/
theorem kd48_dec {k d : Nat} (hd : d + 1 < 2 ^ 16) :
    putW (kd48 k (d + 1)) 4 Width.W32 (BitVec.setWidth 32 (kd48 k (d + 1) >>> 32) - 1#32) = kd48 k d := by
  apply BitVec.eq_of_toNat_eq
  have hk := kF_lt k
  have h1 := kd48_toNat (k := k) (Nat.lt_of_succ_lt hd)
  have h2 := kd48_toNat (k := k) hd
  rw [toNat_putW _ _ _ _ (by decide), h1]
  simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h2,
    BitVec.toNat_ofNat, show Width.bytes .W32 = 4 from rfl, show Width.bits .W32 = 32 from rfl]
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at hk hd ⊢
  omega

/-! ## A hot maker (`binC`: st_mk_app, st_mk_lam, st_mk_pi) from the compound frame -/

theorem sat_open2' {α β : Type} {A F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F)) : ∃ a b, φ a b ∧ m ⊨ A ∗ (C a b ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, hh.1, h, hh.2, hk⟩

theorem wpS_open2' [XHost] {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → wpS p Q E s (Satisfies (A ∗ (C a b ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) :=
  fun m hm => let ⟨a, b, hφ, hm'⟩ := sat_open2' hm; h a b hφ m hm'

/-- **A call of a hot maker** (`binC mk`, reservation 0) from the compound frame (the room `dd - 40`). -/
theorem hot_call [XHost] {mk : Store → Handle → Handle → Option (Handle × Store)} {e : Int64}
    (hc : (ConLecheX86.F2.Prove.Store.binC mk).Meets 0 e) {dd : Nat}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {st : Store} {img : StoreImg2} {f a : Nat} {F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    (h48 : 48 ≤ dd) (hdd : dd < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 40)) (dd - 40) ∗
      (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : StoreImgOK2 st img ∧ (st.decodeE f).isSome ∧ (st.decodeE a).isSome ∧
      s.regs.rdi.toBitVec.toNat = f ∧ s.regs.rsi.toBitVec.toNat = a)
    (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img)
    (hstk : StackAt 0 (s.regs.rsp.toBitVec - 8))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), a' = Kraken.Labels.label! "cl_exhausted" →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → Kept s s' →
      (s'.dmem ⊨ anyHeap ∗ F) → Ex a' s')
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2),
      mk st f a = some (s'.regs.rax.toBitVec.toNat, st') → StoreImgOK2 st' img' → Grow2 img img' →
      wpS rest Q Ex (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 40)) (dd - 40) ∗
        (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  refine wpS_callR' (x := (⟨st, img, f, a⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)) (D := dd - 40) (F := F) htgt hc (by omega)
    (by omega) hmem hal hdf hargs ?_ ?_ hacc hstk
  · intro s' _
    refine wpS_open2' (fun st' img' hφ => ?_)
    obtain ⟨hrun, hok', hgr⟩ := hφ
    exact hret s' st' img' hrun hok' hgr
  · intro ra a' s' hends hm'
    obtain ⟨h1, -, h2, h3, h4, h5⟩ := hends
    exact hend ra a' s' h1 h2 h3 h4 h5 hm'

/-! ## A bound variable read inline -/

/-- A child past the cutoff that is a bound variable in the live prefix, whose argument is put in as it is (`j = 0`,
or the argument cut at `d`): the child's run is the argument, the store unchanged. -/
theorem enter_bvar_arg {args : Array Handle} {n k : Nat} {st : Store} {ch w : Handle} {i d : Nat}
    (hcut : lbrCut st ch d = false) (hv : st.viewE? ch = some (.bvar i)) (hj : i - d < k) (hkn : k ≤ n)
    (hn : n ≤ args.size) (hw : args[n - 1 - (i - d)]? = some w) (hc : i - d = 0 ∨ lbrCut st w d = true)
    (hdi : d ≤ i := by omega) :
    instRevEnterF2 memoNever args n k ch d { st := st } = some (w, { st := st }) := by
  rw [ConLecheX86.F2.Prove.Walk.enter_go hcut]
  exact ConLecheX86.F2.Prove.Walk.go_bvar_arg hv hj hkn hn hw hc hdi

end ConLecheX86.F2.Prove.Walk.GoM
