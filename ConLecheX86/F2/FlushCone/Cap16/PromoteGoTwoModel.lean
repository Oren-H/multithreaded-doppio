import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.FlushCone.Cap16.PartSrcBelow
import ConLecheX86.F2.FlushCone.Cap16.PromoteLeafStep
import ConLecheX86.F2.Roots.FlushCone.Cap16.PromoteLeafHelp
import ConLecheX86.F2.Roots.Prove.View.RBitsIntern
import ConLecheX86.F2.Roots.R5Intern
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Cap16 (denoteAgree)
open ConLecheX86.Prove.Store (LitResOK)

namespace ConLecheX86.F2.Prove.Cap16.GoTwo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16

open ConLecheX86.Prove.Cap16.SrcBelow (decodeE_below decodeL_below SrcAgree.ext)

def KeepsBelowTop (st st' : Store) : Prop :=
  ∀ h : Handle, 1 ≤ h → h < st.top → st'.nodes[h]? = st.nodes[h]?

/-- `KeepsBelowTop` composes along a growing store. -/
theorem KeepsBelowTop.trans {st st1 st2 : Store} (h1 : KeepsBelowTop st st1) (x1 : Ext st st1)
    (h2 : KeepsBelowTop st1 st2) : KeepsBelowTop st st2 :=
  fun k hk1 hk2 => (h2 k hk1 (Nat.lt_of_lt_of_le hk2 x1.top)).trans (h1 k hk1 hk2)

/-- **A maker keeps the nodes below the top.** `intern2` either finds the node (the store unchanged) or adds it
at `placeU top v`, at or above the old top. -/
theorem intern_keepsTop {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st')) :
    KeepsBelowTop st st' :=
  fun _ _ hk => ConLecheX86.F2.Roots.Prove.Cap16.GoLeaf.intern_keeps2 hi hk

/-- **What one handle word's promotion gives the makers' store**, in either case of `PromotedW`. -/
theorem kid_facts {src st st1 : Store} {sb c c' : Handle} (hwf : st.WF2)
    (hp : PromotedW src st st1 sb c c') : st1.WF2 ∧ Ext st st1 ∧ KeepsBelowTop st st1 := by
  by_cases hlow : c < sb
  · obtain ⟨rfl, rfl⟩ := hp.1 hlow
    exact ⟨hwf, Ext.refl _, fun _ _ _ => rfl⟩
  · have hq := hp.2 (Nat.not_lt.mp hlow)
    exact ⟨hq.wf, hq.ext, hq.keeps⟩

/-- **The expression a child decodes to in `src`, at its promotion in a later store.** -/
theorem kid_decodeE {src st st1 st2 : Store} {sb c c' : Handle} {e : Expr} (hag : SrcAgree src st sb)
    (hp : PromotedW src st st1 sb c c') (hx : Ext st1 st2) (hd : src.decodeE c = some e) :
    st2.decodeE c' = some e := by
  by_cases hlow : c < sb
  · obtain ⟨rfl, rfl⟩ := hp.1 hlow
    exact decodeE_ext hx (decodeE_below hag hlow hd)
  · have hq := hp.2 (Nat.not_lt.mp hlow)
    exact decodeE_ext hx (by rw [hq.agree.1]; exact hd)

/-- **The level a child decodes to in `src`, at its promotion in a later store.** -/
theorem kid_decodeL {src st st1 st2 : Store} {sb c c' : Handle} {u : Level} (hag : SrcAgree src st sb)
    (hp : PromotedW src st st1 sb c c') (hx : Ext st1 st2) (hd : src.decodeL c = some u) :
    st2.decodeL c' = some u := by
  by_cases hlow : c < sb
  · obtain ⟨rfl, rfl⟩ := hp.1 hlow
    exact decodeL_ext hx (decodeL_below hag hlow hd)
  · have hq := hp.2 (Nat.not_lt.mp hlow)
    exact decodeL_ext hx (by rw [hq.agree.2.1]; exact hd)

/-- **The step of a node**, from what the children's promotions left (`st2` well-formed, grown from `st`, kept
below the top) and the maker's `intern2`. -/
theorem promoted_of_chain {src st st2 st3 : Store} {sb h r : Handle} {v3 : Node}
    (w2 : st2.WF2) (x2 : Ext st st2) (k2 : KeepsBelowTop st st2) (pk2 : PackedKeep st st2)
    (gr2 : ConLecheX86.Link.Kept.Grows st st2)
    (hi : st2.intern2 v3 = some (r, st3)) (hk : st2.KidsOK v3)
    (hag : denoteAgree src st3 h r) : Promoted src st st3 sb h r := by
  obtain ⟨w3, x3, hn3, -⟩ := intern2_spec_WF2 w2 hk hi
  exact { wf := w3, ext := x2.trans x3, keeps := KeepsBelowTop.trans k2 x2 (intern_keepsTop hi),
          packed := pk2.trans (PackedKeep.intern w2 hi),
          grows := gr2.trans (ConLecheX86.F2.Prove.View.intern2_grows w2.toWF hk hi),
          live := ConLecheX86.F2.Prove.Cap16.GoLeaf.lt_top_of_node w3.toWF hn3, agree := hag }

/-- **The step of a node with two children**: the two promotions in turn, then the maker. -/
theorem promoted_of_mk {src st st1 st2 st3 : Store} {sb h r : Handle} {c1 c1' c2 c2' : Handle} {v3 : Node}
    (hwf : st.WF2) (p1 : PromotedW src st st1 sb c1 c1') (p2 : PromotedW src st1 st2 sb c2 c2')
    (hi : st2.intern2 v3 = some (r, st3)) (hk : st2.KidsOK v3)
    (hag : denoteAgree src st3 h r) : Promoted src st st3 sb h r := by
  obtain ⟨w1, x1, k1⟩ := kid_facts hwf p1
  obtain ⟨w2, x2, k2⟩ := kid_facts w1 p2
  exact promoted_of_chain w2 (x1.trans x2) (KeepsBelowTop.trans k1 x1 k2) (p1.packed.trans p2.packed)
    (p1.grows.trans p2.grows) hi hk hag

/-! ## The six arms -/

variable {src st st1 st2 st3 : Store} {sb h r f a f' a' : Handle}

theorem promoted_app (hsrc : src.WF) (hv : src.viewE? h = some (.app f a)) (hwf : st.WF2)
    (hag : SrcAgree src st sb)
    (p1 : PromotedW src st st1 sb f f') (p2 : PromotedW src st1 st2 sb a a')
    (hmk : st2.mkApp2 f' a' = some (r, st3)) : Promoted src st st3 sb h r := by
  have hdv : src.decodeE h = opt2 Expr.app (src.decodeE f) (src.decodeE a) := decodeE_of_view hsrc hv
  obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.1 (decodeE_isSome_of_view hsrc hv)
  rw [hdv] at he0
  obtain ⟨ef, ea, hef, hea, -⟩ := opt2_eq_some.1 he0
  obtain ⟨w1, x1, -⟩ := kid_facts hwf p1
  obtain ⟨w2, x2, -⟩ := kid_facts w1 p2
  have hf2 : st2.decodeE f' = some ef := kid_decodeE hag p1 x2 hef
  have ha2 : st2.decodeE a' = some ea := kid_decodeE (SrcAgree.ext hag x1) p2 (Ext.refl _) hea
  have hk : st2.KidsOK (.e (.app f' a')) := by
    simp only [KidsOK, hf2, ha2, Option.isSome_some, and_self]
  obtain ⟨-, -, hd3⟩ := mkApp2_spec w2.toWF hf2 ha2 hmk
  obtain ⟨-, -, hn3, -⟩ := intern2_spec (v := .e (.app f' a')) w2.toWF hk hmk
  refine promoted_of_mk (v3 := .e (.app f' a')) hwf p1 p2 hmk hk ?_
  refine ConLecheX86.Model.Cap16.agree_e (node?_of_viewE hv) hn3 ?_
  rw [hd3, hdv, hef, hea]; rfl

theorem promoted_lam (hsrc : src.WF) (hv : src.viewE? h = some (.lam f a)) (hwf : st.WF2)
    (hag : SrcAgree src st sb)
    (p1 : PromotedW src st st1 sb f f') (p2 : PromotedW src st1 st2 sb a a')
    (hmk : st2.mkLam2 f' a' = some (r, st3)) : Promoted src st st3 sb h r := by
  have hdv : src.decodeE h = opt2 Expr.lam (src.decodeE f) (src.decodeE a) := decodeE_of_view hsrc hv
  obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.1 (decodeE_isSome_of_view hsrc hv)
  rw [hdv] at he0
  obtain ⟨ef, ea, hef, hea, -⟩ := opt2_eq_some.1 he0
  obtain ⟨w1, x1, -⟩ := kid_facts hwf p1
  obtain ⟨w2, x2, -⟩ := kid_facts w1 p2
  have hf2 : st2.decodeE f' = some ef := kid_decodeE hag p1 x2 hef
  have ha2 : st2.decodeE a' = some ea := kid_decodeE (SrcAgree.ext hag x1) p2 (Ext.refl _) hea
  have hk : st2.KidsOK (.e (.lam f' a')) := by
    simp only [KidsOK, hf2, ha2, Option.isSome_some, and_self]
  obtain ⟨-, -, hd3⟩ := mkLam2_spec w2.toWF hf2 ha2 hmk
  obtain ⟨-, -, hn3, -⟩ := intern2_spec (v := .e (.lam f' a')) w2.toWF hk hmk
  refine promoted_of_mk (v3 := .e (.lam f' a')) hwf p1 p2 hmk hk ?_
  refine ConLecheX86.Model.Cap16.agree_e (node?_of_viewE hv) hn3 ?_
  rw [hd3, hdv, hef, hea]; rfl

theorem promoted_pi (hsrc : src.WF) (hv : src.viewE? h = some (.forallE f a)) (hwf : st.WF2)
    (hag : SrcAgree src st sb)
    (p1 : PromotedW src st st1 sb f f') (p2 : PromotedW src st1 st2 sb a a')
    (hmk : st2.mkForallE2 f' a' = some (r, st3)) : Promoted src st st3 sb h r := by
  have hdv : src.decodeE h = opt2 Expr.forallE (src.decodeE f) (src.decodeE a) := decodeE_of_view hsrc hv
  obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.1 (decodeE_isSome_of_view hsrc hv)
  rw [hdv] at he0
  obtain ⟨ef, ea, hef, hea, -⟩ := opt2_eq_some.1 he0
  obtain ⟨w1, x1, -⟩ := kid_facts hwf p1
  obtain ⟨w2, x2, -⟩ := kid_facts w1 p2
  have hf2 : st2.decodeE f' = some ef := kid_decodeE hag p1 x2 hef
  have ha2 : st2.decodeE a' = some ea := kid_decodeE (SrcAgree.ext hag x1) p2 (Ext.refl _) hea
  have hk : st2.KidsOK (.e (.forallE f' a')) := by
    simp only [KidsOK, hf2, ha2, Option.isSome_some, and_self]
  obtain ⟨-, -, hd3⟩ := mkForallE2_spec w2.toWF hf2 ha2 hmk
  obtain ⟨-, -, hn3, -⟩ := intern2_spec (v := .e (.forallE f' a')) w2.toWF hk hmk
  refine promoted_of_mk (v3 := .e (.forallE f' a')) hwf p1 p2 hmk hk ?_
  refine ConLecheX86.Model.Cap16.agree_e (node?_of_viewE hv) hn3 ?_
  rw [hd3, hdv, hef, hea]; rfl

/-- `let` has three children, promoted in the order type, value, body. -/
theorem promoted_let {st4 : Store} {b b' : Handle} (hsrc : src.WF) (hv : src.viewE? h = some (.letE f a b))
    (hwf : st.WF2) (hag : SrcAgree src st sb)
    (p1 : PromotedW src st st1 sb f f') (p2 : PromotedW src st1 st2 sb a a')
    (p3 : PromotedW src st2 st3 sb b b')
    (hmk : st3.mkLetE2 f' a' b' = some (r, st4)) : Promoted src st st4 sb h r := by
  have hdv : src.decodeE h = opt3 Expr.letE (src.decodeE f) (src.decodeE a) (src.decodeE b) :=
    decodeE_of_view hsrc hv
  obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.1 (decodeE_isSome_of_view hsrc hv)
  rw [hdv] at he0
  obtain ⟨ef, ea, eb, hef, hea, heb, -⟩ := opt3_eq_some.1 he0
  obtain ⟨w1, x1, k1⟩ := kid_facts hwf p1
  obtain ⟨w2, x2, k2⟩ := kid_facts w1 p2
  obtain ⟨w3, x3, k3⟩ := kid_facts w2 p3
  have hf3 : st3.decodeE f' = some ef := kid_decodeE hag p1 (x2.trans x3) hef
  have ha3 : st3.decodeE a' = some ea := kid_decodeE (SrcAgree.ext hag x1) p2 x3 hea
  have hb3 : st3.decodeE b' = some eb := kid_decodeE (SrcAgree.ext (SrcAgree.ext hag x1) x2) p3 (Ext.refl _) heb
  have hk : st3.KidsOK (.e (.letE f' a' b')) := by
    simp only [KidsOK, hf3, ha3, hb3, Option.isSome_some, and_self]
  obtain ⟨-, -, hd4⟩ := mkLetE2_spec w3.toWF hf3 ha3 hb3 hmk
  obtain ⟨-, -, hn4, -⟩ := intern2_spec (v := .e (.letE f' a' b')) w3.toWF hk hmk
  refine promoted_of_chain (v3 := .e (.letE f' a' b')) w3 ((x1.trans x2).trans x3)
    (KeepsBelowTop.trans (KeepsBelowTop.trans k1 x1 k2) (x1.trans x2) k3)
    ((p1.packed.trans p2.packed).trans p3.packed)
    ((p1.grows.trans p2.grows).trans p3.grows) hmk hk ?_
  refine ConLecheX86.Model.Cap16.agree_e (node?_of_viewE hv) hn4 ?_
  rw [hd4, hdv, hef, hea, heb]; rfl

/-- The decode of a level node with two children, from the view. -/
theorem decodeL_of_view2 {st : Store} (hwf : st.WF) {h : Handle} {w : NodeL} (hv : st.viewL? h = some w) :
    st.decodeL h = match (generalizing := false) w with
      | .zero => some .zero
      | .succ u => (st.decodeL u).map .succ
      | .max u v => opt2 Level.max (st.decodeL u) (st.decodeL v)
      | .imax u v => opt2 Level.imax (st.decodeL u) (st.decodeL v)
      | .param n => (st.decodeN n).map .param :=
  decodeL_view_lt hv (hwf.kids_lt (node?_of_viewL hv))

theorem promoted_lmax (hsrc : src.WF) (hv : src.viewL? h = some (.max f a)) (hwf : st.WF2)
    (hag : SrcAgree src st sb)
    (p1 : PromotedW src st st1 sb f f') (p2 : PromotedW src st1 st2 sb a a')
    (hmk : st2.mkLMax2 f' a' = some (r, st3)) : Promoted src st st3 sb h r := by
  have hdv : src.decodeL h = opt2 Level.max (src.decodeL f) (src.decodeL a) := decodeL_of_view2 hsrc hv
  obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.1 (decodeL_isSome_of_view hsrc hv)
  rw [hdv] at he0
  obtain ⟨ef, ea, hef, hea, -⟩ := opt2_eq_some.1 he0
  obtain ⟨w1, x1, -⟩ := kid_facts hwf p1
  obtain ⟨w2, x2, -⟩ := kid_facts w1 p2
  have hf2 : st2.decodeL f' = some ef := kid_decodeL hag p1 x2 hef
  have ha2 : st2.decodeL a' = some ea := kid_decodeL (SrcAgree.ext hag x1) p2 (Ext.refl _) hea
  have hk : st2.KidsOK (.l (.max f' a')) := by
    simp only [KidsOK, hf2, ha2, Option.isSome_some, and_self]
  obtain ⟨-, -, hd3⟩ := mkLMax2_spec w2.toWF hf2 ha2 hmk
  obtain ⟨-, -, hn3, -⟩ := intern2_spec (v := .l (.max f' a')) w2.toWF hk hmk
  refine promoted_of_mk (v3 := .l (.max f' a')) hwf p1 p2 hmk hk ?_
  refine ConLecheX86.Model.Cap16.agree_l (node?_of_viewL hv) hn3 ?_
  rw [hd3, hdv, hef, hea]; rfl

theorem promoted_limax (hsrc : src.WF) (hv : src.viewL? h = some (.imax f a)) (hwf : st.WF2)
    (hag : SrcAgree src st sb)
    (p1 : PromotedW src st st1 sb f f') (p2 : PromotedW src st1 st2 sb a a')
    (hmk : st2.mkLIMax2 f' a' = some (r, st3)) : Promoted src st st3 sb h r := by
  have hdv : src.decodeL h = opt2 Level.imax (src.decodeL f) (src.decodeL a) := decodeL_of_view2 hsrc hv
  obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.1 (decodeL_isSome_of_view hsrc hv)
  rw [hdv] at he0
  obtain ⟨ef, ea, hef, hea, -⟩ := opt2_eq_some.1 he0
  obtain ⟨w1, x1, -⟩ := kid_facts hwf p1
  obtain ⟨w2, x2, -⟩ := kid_facts w1 p2
  have hf2 : st2.decodeL f' = some ef := kid_decodeL hag p1 x2 hef
  have ha2 : st2.decodeL a' = some ea := kid_decodeL (SrcAgree.ext hag x1) p2 (Ext.refl _) hea
  have hk : st2.KidsOK (.l (.imax f' a')) := by
    simp only [KidsOK, hf2, ha2, Option.isSome_some, and_self]
  obtain ⟨-, -, hd3⟩ := mkLIMax2_spec w2.toWF hf2 ha2 hmk
  obtain ⟨-, -, hn3, -⟩ := intern2_spec (v := .l (.imax f' a')) w2.toWF hk hmk
  refine promoted_of_mk (v3 := .l (.imax f' a')) hwf p1 p2 hmk hk ?_
  refine ConLecheX86.Model.Cap16.agree_l (node?_of_viewL hv) hn3 ?_
  rw [hd3, hdv, hef, hea]; rfl

end ConLecheX86.F2.Prove.Cap16.GoTwo
