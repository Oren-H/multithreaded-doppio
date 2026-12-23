import ConLecheX86.FlushCone.Cap16.PromoteGo
import ConLecheX86.M1.LinkLit
import ConLecheX86.M1.LinkIntern

open Kraken.X64

open X86WP
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Cap16 (denoteAgree)
open ConLecheX86.Model.Cap16 (agree_e agree_l agree_n)

namespace ConLecheX86.Prove.Cap16.GoLeaf

variable [XHost]

/-! ## Store facts -/

omit [XHost] in
/-- A successful intern leaves every slot below the old top as it was. -/
theorem intern_keeps {st st' : Store} {v : Node} {h : Handle} (hi : st.intern v = some (h, st'))
    {k : Handle} (hk : k < st.top) : st'.nodes[k]? = st.nodes[k]? := by
  rcases intern_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · rfl
  · rw [addNode_nodes, if_neg (Nat.ne_of_gt hk)]

omit [XHost] in
/-- A node's handle is below the top. -/
theorem lt_top_of_node {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hn : st.node? h = some v) :
    h < st.top := by
  unfold Store.node? at hn
  obtain ⟨ent, he, -⟩ := Option.map_eq_some_iff.mp hn
  exact hwf.lt_top he

/-- Keeping the nodes below the makers' top composes along a growth. -/
theorem keeps_trans {st s1 s2 : Store} {sb : Nat} (hX : Ext st s1) (h1 : KeepsBelow st s1 sb)
    (h2 : KeepsBelow s1 s2 sb) : KeepsBelow st s2 sb :=
  fun k hk1 hk2 => by rw [h2 k hk1 (Nat.lt_of_lt_of_le hk2 hX.top), h1 k hk1 hk2]

/-- **The last step of every leaf arm.** The kid calls left `sM` (grown over `st`, the persistent part kept);
the maker interns `v'` there. If the new node denotes what the old one did, `h'` is a promotion of `h`. -/
theorem promoted_intern {src st sM s' : Store} {sb h h' : Handle} {v' : Node}
    (hext : Ext st sM) (hwfM : sM.WF) (hkeep : KeepsBelow st sM sb) (hpk : PackedKeep st sM)
    (hgr : ConLecheX86.Link.Kept.Grows st sM) (hkok : sM.KidsOK v') (hi : sM.intern v' = some (h', s'))
    (hag : s'.WF → Ext sM s' → s'.node? h' = some v' → denoteAgree src s' h h') :
    Promoted src st s' sb h h' := by
  obtain ⟨hwf', hX, hN, -⟩ := intern_spec hwfM hkok hi
  refine { wf := hwf', ext := hext.trans hX, keeps := ?_, packed := hpk.trans (PackedKeep.intern hwfM hi),
           grows := hgr.trans (ConLecheX86.Link.Kept.intern_grows hwfM hkok hi), live := lt_top_of_node hwf' hN, agree := hag hwf' hX hN }
  intro k hk1 hk2
  rw [intern_keeps hi (k := k) (Nat.lt_of_lt_of_le hk2 hext.top), hkeep k hk1 hk2]

omit [XHost] in
theorem pdecodeN_ext {src st s1 s2 : Store} {sb u u' : Handle} (hk : Promoted src st s1 sb u u')
    (hX : Ext s1 s2) {n : ConLeche.Name} (hd : src.decodeN u = some n) : s2.decodeN u' = some n :=
  ConLecheX86.Link.decodeN_ext hX (hk.agree.2.2.2.1.trans hd)

omit [XHost] in
theorem some_of_isSome {α : Type} {o : Option α} (h : o.isSome = true) : ∃ a, o = some a :=
  Option.isSome_iff_exists.mp h

omit [XHost] in
theorem opt2_some {α β γ : Type} {f : α → β → γ} {a : Option α} {b : Option β}
    (h : (opt2 f a b).isSome = true) : (∃ x, a = some x) ∧ (∃ y, b = some y) := by
  rw [opt2_isSome, Bool.and_eq_true] at h
  exact ⟨some_of_isSome h.1, some_of_isSome h.2⟩

/-! ## Expression arms -/

theorem arm_const {src st s1 s2 s3 : Store} {sb h n n' us us' h' : Handle}
    (hwf : src.WF) (hn : src.node? h = some (.e (.const n us))) (hsb : sb ≤ h)
    (hk1 : Promoted src st s1 sb n n') (hk2 : Promoted src s1 s2 sb us us')
    (hm : s2.mkConst n' us' = some (h', s3)) :
    Promoted src st s3 sb h h' := by
  have hold : src.decodeE h = opt2 ConLeche.Expr.const (src.decodeN n) (src.decodeLs us) :=
    decodeE_view_lt (viewE_of_node hn) (hwf.kids_lt hn)
  have hd : (src.decodeE h).isSome = true := hwf.decodes_of_node hn
  rw [hold] at hd
  obtain ⟨⟨nn, hnn⟩, ⟨lus, hlus⟩⟩ := opt2_some hd
  have hX1 := hk1.ext
  have hnn2 : s2.decodeN n' = some nn := pdecodeN_ext hk1 hk2.ext hnn
  have hlus2 : s2.decodeLs us' = some lus := hk2.agree.2.2.1.trans hlus
  refine promoted_intern (v' := .e (.const n' us')) (hX1.trans hk2.ext) hk2.wf
    (keeps_trans hX1 hk1.keeps hk2.keeps) (hk1.packed.trans hk2.packed) (hk1.grows.trans hk2.grows)
    (by simp only [Store.KidsOK, hnn2, hlus2, Option.isSome_some, and_self]) hm ?_
  intro hwf3 hX hN
  refine agree_e hn hN ?_
  have hnew : s3.decodeE h' = opt2 ConLeche.Expr.const (s3.decodeN n') (s3.decodeLs us') :=
    decodeE_view_lt (viewE_of_node hN) (hwf3.kids_lt hN)
  rw [hnew, hold, ConLecheX86.Link.decodeN_ext hX hnn2, ConLecheX86.Link.decodeLs_ext hX hlus2, hnn, hlus]

theorem arm_fvar {src st s1 s2 : Store} {sb h ty ty' h' : Handle} {idx : Nat}
    (hwf : src.WF) (hn : src.node? h = some (.e (.fvar idx ty))) (hsb : sb ≤ h)
    (hk : Promoted src st s1 sb ty ty') (hm : s1.mkFVar idx ty' = some (h', s2)) :
    Promoted src st s2 sb h h' := by
  have hold : src.decodeE h = (src.decodeE ty).map (ConLeche.Expr.fvar idx) :=
    decodeE_view_lt (viewE_of_node hn) (hwf.kids_lt hn)
  have hd : (src.decodeE h).isSome = true := hwf.decodes_of_node hn
  rw [hold, Option.isSome_map] at hd
  obtain ⟨et, het⟩ := some_of_isSome hd
  have het1 : s1.decodeE ty' = some et := hk.agree.1.trans het
  refine promoted_intern (v' := .e (.fvar idx ty')) hk.ext hk.wf hk.keeps hk.packed hk.grows
    (by simp only [Store.KidsOK, het1, Option.isSome_some]) hm ?_
  intro hwf2 hX hN
  refine agree_e hn hN ?_
  have hnew : s2.decodeE h' = (s2.decodeE ty').map (ConLeche.Expr.fvar idx) :=
    decodeE_view_lt (viewE_of_node hN) (hwf2.kids_lt hN)
  rw [hnew, hold, decodeE_ext hX het1, het]

theorem arm_bvar {src st s1 : Store} {sb h h' : Handle} {i : Nat}
    (hwf : st.WF) (hwfS : src.WF) (hn : src.node? h = some (.e (.bvar i))) (hsb : sb ≤ h)
    (hm : st.mkBVar i = some (h', s1)) :
    Promoted src st s1 sb h h' := by
  refine promoted_intern (v' := .e (.bvar i)) (Ext.refl _) hwf (fun _ _ _ => rfl) (PackedKeep.refl _) (ConLecheX86.Link.Kept.Grows.refl _) trivial hm ?_
  intro hwf1 hX hN
  refine agree_e hn hN ?_
  have hnew : s1.decodeE h' = some (ConLeche.Expr.bvar i) :=
    decodeE_view_lt (viewE_of_node hN) (hwf1.kids_lt hN)
  have hold : src.decodeE h = some (ConLeche.Expr.bvar i) :=
    decodeE_view_lt (viewE_of_node hn) (hwfS.kids_lt hn)
  rw [hnew, hold]

/-! ## Level arms -/

/-! ## Name arms -/

theorem arm_nstr {src st s1 s2 s3 : Store} {sb h p p' x x' h' : Handle}
    (hwf : src.WF) (hn : src.node? h = some (.n (.str p x))) (hsb : sb ≤ h)
    (hk1 : Promoted src st s1 sb p p') (hk2 : Promoted src s1 s2 sb x x')
    (hm : s2.mkNStr p' x' = some (h', s3)) :
    Promoted src st s3 sb h h' := by
  have hold : src.decodeN h = opt2 ConLeche.Name.str (src.decodeN p) (src.decodeS x) :=
    decodeN_view_lt (viewN_of_node hn) (hwf.kids_lt hn)
  have hd : (src.decodeN h).isSome = true := hwf.decodes_of_node hn
  rw [hold] at hd
  obtain ⟨⟨np, hnp⟩, ⟨sx, hsx⟩⟩ := opt2_some hd
  have hX1 := hk1.ext
  have hnp2 : s2.decodeN p' = some np := pdecodeN_ext hk1 hk2.ext hnp
  have hsx2 : s2.decodeS x' = some sx := hk2.agree.2.2.2.2.1.trans hsx
  refine promoted_intern (v' := .n (.str p' x')) (hX1.trans hk2.ext) hk2.wf
    (keeps_trans hX1 hk1.keeps hk2.keeps) (hk1.packed.trans hk2.packed) (hk1.grows.trans hk2.grows)
    (by simp only [Store.KidsOK, hnp2, hsx2, Option.isSome_some, and_self]) hm ?_
  intro hwf3 hX hN
  refine agree_n hn hN ?_
  have hnew : s3.decodeN h' = opt2 ConLeche.Name.str (s3.decodeN p') (s3.decodeS x') :=
    decodeN_view_lt (viewN_of_node hN) (hwf3.kids_lt hN)
  rw [hnew, hold, ConLecheX86.Link.decodeN_ext hX hnp2, ConLecheX86.Link.decodeS_ext hX hsx2, hnp, hsx]

end ConLecheX86.Prove.Cap16.GoLeaf
