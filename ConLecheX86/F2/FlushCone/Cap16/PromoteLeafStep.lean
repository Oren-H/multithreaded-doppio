import ConLecheX86.FlushCone.Cap16.PromoteGo
import ConLecheX86.M1.LinkLit
import ConLecheX86.M1.LinkIntern
import ConLecheX86.F2.Flush.PromoteGo2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.RepairResOK
import ConLecheX86.F2.Roots.Prove.View.RBitsIntern
import ConLecheX86.F2.Roots.R5Intern
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Cap16 (denoteAgree)
open ConLecheX86.Model.Cap16 (agree_e agree_l agree_n)

namespace ConLecheX86.F2.Prove.Cap16.GoLeaf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.GoLeaf

variable [XHost]

/-! ## Store facts -/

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

/-- **A kid's word, lifted.** Below the scratch base the handle and the store stay, and the caller's low case
(`Promoted.of_low` with the agreement below the scratch base) is a promotion; at or above it `PromotedW` is a
promotion already. -/
theorem PromotedW.lift {src st st' : Store} {sb u u' : Handle} (hw : PromotedW src st st' sb u u')
    (hlow : u < sb → Promoted src st st sb u u) : Promoted src st st' sb u u' := by
  by_cases hlo : u < sb
  · obtain ⟨rfl, rfl⟩ := hw.1 hlo
    exact hlow hlo
  · exact hw.2 (Nat.not_lt.mp hlo)

/-- **The last step of every leaf arm.** The kid calls left `sM` (grown over `st`, the persistent part kept);
the maker interns `v'` there. If the new node denotes what the old one did, `h'` is a promotion of `h`. -/
theorem promoted_intern {src st sM s' : Store} {sb h h' : Handle} {v' : Node}
    (hext : Ext st sM) (hwfM : sM.WF2) (hkeep : KeepsBelow st sM sb) (hpk : PackedKeep st sM)
    (hgr : ConLecheX86.Link.Kept.Grows st sM) (hkok : sM.KidsOK v') (hi : sM.intern2 v' = some (h', s'))
    (hag : s'.WF → Ext sM s' → s'.node? h' = some v' → denoteAgree src s' h h') :
    Promoted src st s' sb h h' := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec_WF2 hwfM hkok hi
  refine { wf := hwf', ext := hext.trans hX, keeps := ?_, packed := hpk.trans (ConLecheX86.F2.Prove.Cap16.PackedKeep.intern hwfM hi),
           grows := hgr.trans (ConLecheX86.F2.Prove.View.intern2_grows hwfM.toWF hkok hi), live := lt_top_of_node hwf'.toWF hN, agree := hag hwf'.toWF hX hN }
  intro k hk1 hk2
  rw [ConLecheX86.F2.Roots.Prove.Cap16.GoLeaf.intern_keeps2 hi (k := k) (Nat.lt_of_lt_of_le hk2 hext.top), hkeep k hk1 hk2]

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

theorem arm_sort {src st s1 s2 : Store} {sb h u u' h' : Handle}
    (hwf : src.WF) (hn : src.node? h = some (.e (.sort u))) (hsb : sb ≤ h)
    (hk : Promoted src st s1 sb u u') (hm : s1.mkSort2 u' = some (h', s2)) :
    Promoted src st s2 sb h h' := by
  have hold : src.decodeE h = (src.decodeL u).map ConLeche.Expr.sort :=
    decodeE_view_lt (viewE_of_node hn) (hwf.kids_lt hn)
  have hd : (src.decodeE h).isSome = true := hwf.decodes_of_node hn
  rw [hold, Option.isSome_map] at hd
  obtain ⟨lu, hlu⟩ := some_of_isSome hd
  have hlu1 : s1.decodeL u' = some lu := hk.agree.2.1.trans hlu
  refine promoted_intern (v' := .e (.sort u')) hk.ext hk.wf hk.keeps hk.packed hk.grows
    (by simp only [Store.KidsOK, hlu1, Option.isSome_some]) hm ?_
  intro hwf2 hX hN
  refine agree_e hn hN ?_
  have hnew : s2.decodeE h' = (s2.decodeL u').map ConLeche.Expr.sort :=
    decodeE_view_lt (viewE_of_node hN) (hwf2.kids_lt hN)
  rw [hnew, hold, decodeL_ext hX hlu1, hlu]

theorem arm_const {src st s1 s2 s3 : Store} {sb h n n' us us' h' : Handle}
    (hwf : src.WF) (hn : src.node? h = some (.e (.const n us))) (hsb : sb ≤ h)
    (hk1 : Promoted src st s1 sb n n') (hk2 : Promoted src s1 s2 sb us us')
    (hm : s2.mkConst2 n' us' = some (h', s3)) :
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
    (hc : s1.ctx = src.ctx) (hk : Promoted src st s1 sb ty ty') (hm : s1.mkFVar2 idx ty' = some (h', s2)) :
    Promoted src st s2 sb h h' := by
  obtain ⟨hlow, hm⟩ := ConLecheX86.Link.mkFVar2_ok hm
  have hold : src.decodeE h = (src.decodeE ty).map (ConLeche.Expr.fvar (Store.numIn src.ctx h idx)) :=
    decodeE_view_lt (viewE_of_node hn) (hwf.kids_lt hn)
  have hd : (src.decodeE h).isSome = true := hwf.decodes_of_node hn
  rw [hold, Option.isSome_map] at hd
  obtain ⟨et, het⟩ := some_of_isSome hd
  have het1 : s1.decodeE ty' = some et := hk.agree.1.trans het
  refine promoted_intern (v' := .e (.fvar idx ty')) hk.ext hk.wf hk.keeps hk.packed hk.grows
    (by simp only [Store.KidsOK, het1, Option.isSome_some]) hm ?_
  intro hwf2 hX hN
  refine agree_e hn hN ?_
  have hnew : s2.decodeE h' = (s2.decodeE ty').map (ConLeche.Expr.fvar (Store.numIn s2.ctx h' idx)) :=
    decodeE_view_lt (viewE_of_node hN) (hwf2.kids_lt hN)
  rw [hnew, hold, decodeE_ext hX het1, het, hX.ctx, hc, Store.numIn_plain hlow]

theorem arm_bvar {src st s1 : Store} {sb h h' : Handle} {i : Nat}
    (hwf : st.WF2) (hwfS : src.WF) (hn : src.node? h = some (.e (.bvar i))) (hsb : sb ≤ h)
    (hm : st.mkBVar2 i = some (h', s1)) :
    Promoted src st s1 sb h h' := by
  refine promoted_intern (v' := .e (.bvar i)) (Ext.refl _) hwf (fun _ _ _ => rfl) (ConLecheX86.F2.Prove.Cap16.PackedKeep.refl _) (ConLecheX86.Link.Kept.Grows.refl _) trivial hm ?_
  intro hwf1 hX hN
  refine agree_e hn hN ?_
  have hnew : s1.decodeE h' = some (ConLeche.Expr.bvar i) :=
    decodeE_view_lt (viewE_of_node hN) (hwf1.kids_lt hN)
  have hold : src.decodeE h = some (ConLeche.Expr.bvar i) :=
    decodeE_view_lt (viewE_of_node hn) (hwfS.kids_lt hn)
  rw [hnew, hold]

theorem arm_natLit {src st s1 : Store} {sb h h' : Handle} {v : Nat}
    (hwf : st.WF2) (hwfS : src.WF) (hn : src.node? h = some (.e (.natLit v))) (hsb : sb ≤ h)
    (hm : st.mkNatLit2 v = some (h', s1)) :
    Promoted src st s1 sb h h' := by
  refine promoted_intern (v' := .e (.natLit v)) (Ext.refl _) hwf (fun _ _ _ => rfl) (ConLecheX86.F2.Prove.Cap16.PackedKeep.refl _) (ConLecheX86.Link.Kept.Grows.refl _) trivial hm ?_
  intro hwf1 hX hN
  refine agree_e hn hN ?_
  have hnew : s1.decodeE h' = some (ConLeche.Expr.lit (.natVal v)) :=
    decodeE_view_lt (viewE_of_node hN) (hwf1.kids_lt hN)
  have hold : src.decodeE h = some (ConLeche.Expr.lit (.natVal v)) :=
    decodeE_view_lt (viewE_of_node hn) (hwfS.kids_lt hn)
  rw [hnew, hold]

theorem arm_strLit {src st s1 s2 : Store} {sb h x x' h' : Handle}
    (hwf : src.WF) (hn : src.node? h = some (.e (.strLit x))) (hx : x < byteMark) (hsb : sb ≤ h)
    (hk : Promoted src st s1 sb x x') (hm : s1.mkStrLit2 x' = some (h', s2)) :
    Promoted src st s2 sb h h' := by
  have hold : src.decodeE h = (src.decodeS x).map (fun s => ConLeche.Expr.lit (.strVal s)) :=
    (decodeE_of_view hwf (viewE_of_node hn)).trans (ite_eq_left hx)
  have hd : (src.decodeE h).isSome = true := hwf.decodes_of_node hn
  rw [hold, Option.isSome_map] at hd
  obtain ⟨sx, hsx⟩ := some_of_isSome hd
  have hsx1 : s1.decodeS x' = some sx := hk.agree.2.2.2.2.1.trans hsx
  refine promoted_intern (v' := .e (.strLit x')) hk.ext hk.wf hk.keeps hk.packed hk.grows
    (ConLecheX86.Link.kidsOK_strLit hk.wf.toWF hsx1) hm ?_
  intro hwf2 hX hN
  exact agree_e hn hN (by rw [ConLecheX86.Link.decodeE_strLit_node hk.wf.toWF hX hwf2 hsx1 hN, hold, hsx]; rfl)

theorem arm_byteLit {src st s1 s2 : Store} {sb h x x' h' : Handle}
    (hwf : src.WF) (hn : src.node? h = some (.e (.strLit (x + byteMark)))) (hsb : sb ≤ h)
    (hk : Promoted src st s1 sb x x') (hm : s1.mkByteLit2 x' = some (h', s2)) :
    Promoted src st s2 sb h h' := by
  have hold : src.decodeE h = (src.decodeB x).map (fun s => ConLeche.Expr.lit (.byteArrayVal s)) := by
    rw [(decodeE_of_view hwf (viewE_of_node hn)).trans (ite_eq_right (Nat.not_lt.2 (Nat.le_add_left ..))),
      Nat.add_sub_cancel]
  have hd : (src.decodeE h).isSome = true := hwf.decodes_of_node hn
  rw [hold, Option.isSome_map] at hd
  obtain ⟨bx, hbx⟩ := some_of_isSome hd
  have hbx1 : s1.decodeB x' = some bx := hk.agree.2.2.2.2.2.trans hbx
  refine promoted_intern (v' := .e (.strLit (x' + byteMark))) hk.ext hk.wf hk.keeps hk.packed hk.grows
    (ConLecheX86.Link.kidsOK_byteLit hbx1) hm ?_
  intro hwf2 hX hN
  exact agree_e hn hN (by rw [ConLecheX86.Link.decodeE_byteLit_node hX hwf2 hbx1 hN, hold, hbx]; rfl)

theorem arm_proj {src st s1 s2 s3 : Store} {sb h sn sn' e e' h' : Handle} {i : Nat}
    (hwf : src.WF) (hn : src.node? h = some (.e (.proj sn i e))) (hsb : sb ≤ h)
    (hk1 : Promoted src st s1 sb sn sn') (hk2 : Promoted src s1 s2 sb e e')
    (hm : s2.mkProj2 sn' i e' = some (h', s3)) :
    Promoted src st s3 sb h h' := by
  have hold : src.decodeE h =
      opt2 (fun n x => ConLeche.Expr.proj n i x) (src.decodeN sn) (src.decodeE e) :=
    decodeE_view_lt (viewE_of_node hn) (hwf.kids_lt hn)
  have hd : (src.decodeE h).isSome = true := hwf.decodes_of_node hn
  rw [hold] at hd
  obtain ⟨⟨nn, hnn⟩, ⟨ee, hee⟩⟩ := opt2_some hd
  have hX1 := hk1.ext
  have hnn2 : s2.decodeN sn' = some nn := pdecodeN_ext hk1 hk2.ext hnn
  have hee2 : s2.decodeE e' = some ee := hk2.agree.1.trans hee
  refine promoted_intern (v' := .e (.proj sn' i e')) (hX1.trans hk2.ext) hk2.wf
    (keeps_trans hX1 hk1.keeps hk2.keeps) (hk1.packed.trans hk2.packed) (hk1.grows.trans hk2.grows)
    (by simp only [Store.KidsOK, hnn2, hee2, Option.isSome_some, and_self]) hm ?_
  intro hwf3 hX hN
  refine agree_e hn hN ?_
  have hnew : s3.decodeE h' =
      opt2 (fun n x => ConLeche.Expr.proj n i x) (s3.decodeN sn') (s3.decodeE e') :=
    decodeE_view_lt (viewE_of_node hN) (hwf3.kids_lt hN)
  rw [hnew, hold, ConLecheX86.Link.decodeN_ext hX hnn2, decodeE_ext hX hee2, hnn, hee]

/-! ## Level arms -/

theorem arm_lzero {src st s1 : Store} {sb h h' : Handle}
    (hwf : st.WF2) (hwfS : src.WF) (hn : src.node? h = some (.l .zero)) (hsb : sb ≤ h)
    (hm : st.mkLZero2 = some (h', s1)) :
    Promoted src st s1 sb h h' := by
  refine promoted_intern (v' := .l .zero) (Ext.refl _) hwf (fun _ _ _ => rfl) (ConLecheX86.F2.Prove.Cap16.PackedKeep.refl _) (ConLecheX86.Link.Kept.Grows.refl _) trivial hm ?_
  intro hwf1 hX hN
  refine agree_l hn hN ?_
  have hnew : s1.decodeL h' = some ConLeche.Level.zero :=
    decodeL_view_lt (viewL_of_node hN) (hwf1.kids_lt hN)
  have hold : src.decodeL h = some ConLeche.Level.zero :=
    decodeL_view_lt (viewL_of_node hn) (hwfS.kids_lt hn)
  rw [hnew, hold]

theorem arm_lsucc {src st s1 s2 : Store} {sb h u u' h' : Handle}
    (hwf : src.WF) (hn : src.node? h = some (.l (.succ u))) (hsb : sb ≤ h)
    (hk : Promoted src st s1 sb u u') (hm : s1.mkLSucc2 u' = some (h', s2)) :
    Promoted src st s2 sb h h' := by
  have hold : src.decodeL h = (src.decodeL u).map ConLeche.Level.succ :=
    decodeL_view_lt (viewL_of_node hn) (hwf.kids_lt hn)
  have hd : (src.decodeL h).isSome = true := hwf.decodes_of_node hn
  rw [hold, Option.isSome_map] at hd
  obtain ⟨lu, hlu⟩ := some_of_isSome hd
  have hlu1 : s1.decodeL u' = some lu := hk.agree.2.1.trans hlu
  refine promoted_intern (v' := .l (.succ u')) hk.ext hk.wf hk.keeps hk.packed hk.grows
    (by simp only [Store.KidsOK, hlu1, Option.isSome_some]) hm ?_
  intro hwf2 hX hN
  refine agree_l hn hN ?_
  have hnew : s2.decodeL h' = (s2.decodeL u').map ConLeche.Level.succ :=
    decodeL_view_lt (viewL_of_node hN) (hwf2.kids_lt hN)
  rw [hnew, hold, decodeL_ext hX hlu1, hlu]

theorem arm_lparam {src st s1 s2 : Store} {sb h n n' h' : Handle}
    (hwf : src.WF) (hn : src.node? h = some (.l (.param n))) (hsb : sb ≤ h)
    (hk : Promoted src st s1 sb n n') (hm : s1.mkLParam2 n' = some (h', s2)) :
    Promoted src st s2 sb h h' := by
  have hold : src.decodeL h = (src.decodeN n).map ConLeche.Level.param :=
    decodeL_view_lt (viewL_of_node hn) (hwf.kids_lt hn)
  have hd : (src.decodeL h).isSome = true := hwf.decodes_of_node hn
  rw [hold, Option.isSome_map] at hd
  obtain ⟨nn, hnn⟩ := some_of_isSome hd
  have hnn1 : s1.decodeN n' = some nn := hk.agree.2.2.2.1.trans hnn
  refine promoted_intern (v' := .l (.param n')) hk.ext hk.wf hk.keeps hk.packed hk.grows
    (by simp only [Store.KidsOK, hnn1, Option.isSome_some]) hm ?_
  intro hwf2 hX hN
  refine agree_l hn hN ?_
  have hnew : s2.decodeL h' = (s2.decodeN n').map ConLeche.Level.param :=
    decodeL_view_lt (viewL_of_node hN) (hwf2.kids_lt hN)
  rw [hnew, hold, ConLecheX86.Link.decodeN_ext hX hnn1, hnn]

/-! ## Name arms -/

theorem arm_nanon {src st s1 : Store} {sb h h' : Handle}
    (hwf : st.WF2) (hwfS : src.WF) (hn : src.node? h = some (.n .anonymous)) (hsb : sb ≤ h)
    (hm : st.mkNAnon2 = some (h', s1)) :
    Promoted src st s1 sb h h' := by
  refine promoted_intern (v' := .n .anonymous) (Ext.refl _) hwf (fun _ _ _ => rfl) (ConLecheX86.F2.Prove.Cap16.PackedKeep.refl _) (ConLecheX86.Link.Kept.Grows.refl _) trivial hm ?_
  intro hwf1 hX hN
  refine agree_n hn hN ?_
  have hnew : s1.decodeN h' = some ConLeche.Name.anonymous :=
    decodeN_view_lt (viewN_of_node hN) (hwf1.kids_lt hN)
  have hold : src.decodeN h = some ConLeche.Name.anonymous :=
    decodeN_view_lt (viewN_of_node hn) (hwfS.kids_lt hn)
  rw [hnew, hold]

theorem arm_nstr {src st s1 s2 s3 : Store} {sb h p p' x x' h' : Handle}
    (hwf : src.WF) (hn : src.node? h = some (.n (.str p x))) (hsb : sb ≤ h)
    (hk1 : Promoted src st s1 sb p p') (hk2 : Promoted src s1 s2 sb x x')
    (hm : s2.mkNStr2 p' x' = some (h', s3)) :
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

theorem arm_nnum {src st s1 s2 : Store} {sb h p p' h' : Handle} {k : Nat}
    (hwf : src.WF) (hn : src.node? h = some (.n (.num p k))) (hsb : sb ≤ h)
    (hk : Promoted src st s1 sb p p') (hm : s1.mkNNum2 p' k = some (h', s2)) :
    Promoted src st s2 sb h h' := by
  have hold : src.decodeN h = (src.decodeN p).map (ConLeche.Name.num · k) :=
    decodeN_view_lt (viewN_of_node hn) (hwf.kids_lt hn)
  have hd : (src.decodeN h).isSome = true := hwf.decodes_of_node hn
  rw [hold, Option.isSome_map] at hd
  obtain ⟨np, hnp⟩ := some_of_isSome hd
  have hnp1 : s1.decodeN p' = some np := hk.agree.2.2.2.1.trans hnp
  refine promoted_intern (v' := .n (.num p' k)) hk.ext hk.wf hk.keeps hk.packed hk.grows
    (by simp only [Store.KidsOK, hnp1, Option.isSome_some]) hm ?_
  intro hwf2 hX hN
  refine agree_n hn hN ?_
  have hnew : s2.decodeN h' = (s2.decodeN p').map (ConLeche.Name.num · k) :=
    decodeN_view_lt (viewN_of_node hN) (hwf2.kids_lt hN)
  rw [hnew, hold, ConLecheX86.Link.decodeN_ext hX hnp1, hnp]

end ConLecheX86.F2.Prove.Cap16.GoLeaf
