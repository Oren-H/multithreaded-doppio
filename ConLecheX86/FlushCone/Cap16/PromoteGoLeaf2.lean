import ConLecheX86.FlushCone.Cap16.PromoteLeafHelp

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Cap16.GoLeaf2

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.GoCuts
open ConLecheX86.Prove.Cap16.GoLeafArms
open ConLecheX86.Prove.Cap16.GoLeaf (arm_fvar arm_const arm_nstr opt2_some some_of_isSome)

variable [XHost]

/-! ## The node at these three arm heads -/

theorem shape_fvar {nd : Node} (h : tagOf nd = 2) : ∃ i ty, nd = .e (.fvar i ty) := by
  cases nd with
  | e v => cases v <;> simp_all [tagOf]
  | l v => cases v <;> simp_all [tagOf]
  | ls us => simp_all [tagOf]
  | n v => cases v <;> simp_all [tagOf]
  | s x => simp_all [tagOf]
  | bs x => simp_all [tagOf]

theorem shape_const {nd : Node} (h : tagOf nd = 4) : ∃ nm us, nd = .e (.const nm us) := by
  cases nd with
  | e v => cases v <;> simp_all [tagOf]
  | l v => cases v <;> simp_all [tagOf]
  | ls us => simp_all [tagOf]
  | n v => cases v <;> simp_all [tagOf]
  | s x => simp_all [tagOf]
  | bs x => simp_all [tagOf]

theorem shape_nstr {nd : Node} (h : tagOf nd = 25) : ∃ p xs, nd = .n (.str p xs) := by
  cases nd with
  | e v => cases v <;> simp_all [tagOf]
  | l v => cases v <;> simp_all [tagOf]
  | ls us => simp_all [tagOf]
  | n v => cases v <;> simp_all [tagOf]
  | s x => simp_all [tagOf]
  | bs x => simp_all [tagOf]

omit [XHost] in
theorem fvar_idx_lt32 {st : Store} (hwf : st.WF) {h : Handle} {i ty : Nat}
    (hn : st.node? h = some (.e (.fvar i ty))) : i < 2 ^ 32 := by
  have h := fits_of_node hwf hn
  simpa [Node.fits] using h

/-! ## What the children of these three nodes are -/

omit [XHost] in
theorem kid_fvar {st : Store} (hwf : st.WF) {h ty : Handle} {i : Nat}
    (hn : st.node? h = some (.e (.fvar i ty))) : (st.decodeE ty).isSome = true := by
  have hold : st.decodeE h = (st.decodeE ty).map (ConLeche.Expr.fvar i) :=
    ConLecheX86.Link.decodeE_view_lt (ConLecheX86.Link.viewE_of_node hn) (hwf.kids_lt hn)
  have hd : (st.decodeE h).isSome = true := hwf.decodes_of_node hn
  rwa [hold, Option.isSome_map] at hd

omit [XHost] in
theorem kids_const {st : Store} (hwf : st.WF) {h nm us : Handle}
    (hn : st.node? h = some (.e (.const nm us))) :
    (∃ a, st.decodeN nm = some a) ∧ (∃ b, st.decodeLs us = some b) := by
  have hold : st.decodeE h =
      ConLecheX86.Model.opt2 ConLeche.Expr.const (st.decodeN nm) (st.decodeLs us) :=
    ConLecheX86.Link.decodeE_view_lt (ConLecheX86.Link.viewE_of_node hn) (hwf.kids_lt hn)
  have hd : (st.decodeE h).isSome = true := hwf.decodes_of_node hn
  rw [hold] at hd
  exact opt2_some hd

omit [XHost] in
theorem kids_nstr {st : Store} (hwf : st.WF) {h p xs : Handle}
    (hn : st.node? h = some (.n (.str p xs))) :
    (∃ a, st.decodeN p = some a) ∧ (∃ b, st.decodeS xs = some b) := by
  have hold : st.decodeN h =
      ConLecheX86.Model.opt2 ConLeche.Name.str (st.decodeN p) (st.decodeS xs) :=
    ConLecheX86.Link.decodeN_view_lt (ConLecheX86.Link.viewN_of_node hn) (hwf.kids_lt hn)
  have hd : (st.decodeN h).isSome = true := hwf.decodes_of_node hn
  rw [hold] at hd
  exact opt2_some hd

omit [XHost] in
theorem sub8_8' (r : BitVec 64) : r - 8#64 - 8#64 = r - 16#64 := by bv_omega

omit [XHost] in
theorem sub16_8'' (r : BitVec 64) : r - 16#64 - 8#64 = r - 24#64 := by bv_omega

omit [XHost] in
/-- The three subtractions as the arm writes them, in one step: `rw [sub8_8']` would rewrite the LAST two. -/
theorem sub24 (r : BitVec 64) : r - 8#64 - 8#64 - 8#64 = r - 24#64 := by bv_omega

omit [XHost] in
/-- A points-to cell of eight bytes, given back as a region (the pushed word, when the frame is handed on). -/
theorem pts_region {P Q : SepProp} {a v : BitVec 64} (h : P ⊢ (a ↦₆₄ v) ∗ Q) :
    P ⊢ memRegion a 8 ∗ Q :=
  Entails.trans h (sepConj_mono_left (pointsTo64_memRegion a v))

/-- The stack area at a pointer `d` bytes below one it holds at. -/
theorem area_at {lo r r' : BitVec 64} {d : Nat} (h : StackArea lo r) (hd : lo.toNat + d ≤ r.toNat)
    (he : r'.toNat + d = r.toNat) : StackArea lo r' := by
  have e : r' = r - BitVec.ofNat 64 d := by
    apply BitVec.eq_of_toNat_eq; have := r.isLt; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e]; exact h.below hd

end ConLecheX86.Prove.Cap16.GoLeaf2
