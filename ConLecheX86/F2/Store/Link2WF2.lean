import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.GenMade2

open Kraken.X64

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

theorem mkApp2_spec_WF2 {st st' : Store} {f a h : Handle} {ef ea : Expr} (hwf : st.WF2)
    (hf : st.decodeE f = some ef) (ha : st.decodeE a = some ea)
    (hi : st.mkApp2 f a = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeE h = some (.app ef ea) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec_WF2 (v := .e (.app f a)) hwf
    (by simp only [KidsOK, hf, ha, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.toWF.kids_lt hN)]
  simp only [decodeE_ext hX hf, decodeE_ext hX ha, opt2]

theorem mkLam2_spec_WF2 {st st' : Store} {ty b h : Handle} {et eb : Expr} (hwf : st.WF2)
    (ht : st.decodeE ty = some et) (hb : st.decodeE b = some eb)
    (hi : st.mkLam2 ty b = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeE h = some (.lam et eb) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec_WF2 (v := .e (.lam ty b)) hwf
    (by simp only [KidsOK, ht, hb, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.toWF.kids_lt hN)]
  simp only [decodeE_ext hX ht, decodeE_ext hX hb, opt2]

theorem mkForallE2_spec_WF2 {st st' : Store} {ty b h : Handle} {et eb : Expr} (hwf : st.WF2)
    (ht : st.decodeE ty = some et) (hb : st.decodeE b = some eb)
    (hi : st.mkForallE2 ty b = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeE h = some (.forallE et eb) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec_WF2 (v := .e (.forallE ty b)) hwf
    (by simp only [KidsOK, ht, hb, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.toWF.kids_lt hN)]
  simp only [decodeE_ext hX ht, decodeE_ext hX hb, opt2]

theorem mkLetE2_spec_WF2 {st st' : Store} {ty v b h : Handle} {et ev eb : Expr} (hwf : st.WF2)
    (ht : st.decodeE ty = some et) (hv : st.decodeE v = some ev) (hb : st.decodeE b = some eb)
    (hi : st.mkLetE2 ty v b = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeE h = some (.letE et ev eb) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec_WF2 (v := .e (.letE ty v b)) hwf
    (by simp only [KidsOK, ht, hv, hb, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.toWF.kids_lt hN)]
  simp only [decodeE_ext hX ht, decodeE_ext hX hv, decodeE_ext hX hb, opt3]

theorem mkBVar2_spec_WF2 {st st' : Store} {i h : Nat} (hwf : st.WF2)
    (hi : st.mkBVar2 i = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeE h = some (.bvar i) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec_WF2 (v := .e (.bvar i)) hwf
    trivial hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.toWF.kids_lt hN)]

theorem internFVar2_spec_WF2 {st st' : Store} {idx : Nat} {ty h : Handle} {et : Expr} (hwf : st.WF2)
    (ht : st.decodeE ty = some et) (hi : st.internE2 (.fvar idx ty) = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeE h = some (.fvar (Store.numIn st.ctx h idx) et) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec_WF2 (v := .e (.fvar idx ty)) hwf
    (by simp only [KidsOK, ht, Option.isSome_some]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.toWF.kids_lt hN)]
  simp only [decodeE_ext hX ht, Option.map_some, hX.ctx]

theorem mkSort2_spec_WF2 {st st' : Store} {u h : Handle} {lu : Level} (hwf : st.WF2)
    (hu : st.decodeL u = some lu) (hi : st.mkSort2 u = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeE h = some (.sort lu) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec_WF2 (v := .e (.sort u)) hwf
    (by simp only [KidsOK, hu, Option.isSome_some]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.toWF.kids_lt hN)]
  simp only [decodeL_ext hX hu, Option.map_some]

theorem mkConst2_spec_WF2 {st st' : Store} {n us h : Handle} {nn : Name} {lus : List Level}
    (hwf : st.WF2) (hn : st.decodeN n = some nn) (hus : st.decodeLs us = some lus)
    (hi : st.mkConst2 n us = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeE h = some (.const nn lus) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec_WF2 (v := .e (.const n us)) hwf
    (by simp only [KidsOK, hn, hus, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.toWF.kids_lt hN)]
  simp only [decodeN_ext hX hn, decodeLs_ext hX hus, opt2]

theorem mkNatLit2_spec_WF2 {st st' : Store} {v h : Nat} (hwf : st.WF2)
    (hi : st.mkNatLit2 v = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeE h = some (.lit (.natVal v)) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec_WF2 (v := .e (.natLit v)) hwf
    trivial hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.toWF.kids_lt hN)]

theorem mkStrLit2_spec_WF2 {st st' : Store} {sh h : Handle} {x : String} (hwf : st.WF2)
    (hs : st.decodeS sh = some x) (hi : st.mkStrLit2 sh = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeE h = some (.lit (.strVal x)) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec_WF2 (v := .e (.strLit sh)) hwf
    (kidsOK_strLit hwf.toWF hs) hi
  exact ⟨hwf', hX, decodeE_strLit_node hwf.toWF hX hwf'.toWF hs hN⟩

theorem mkByteLit2_spec_WF2 {st st' : Store} {bh h : Handle} {b : ByteArray} (hwf : st.WF2)
    (hb : st.decodeB bh = some b) (hi : st.mkByteLit2 bh = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeE h = some (.lit (.byteArrayVal b)) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec_WF2 (v := .e (.strLit (bh + byteMark))) hwf (kidsOK_byteLit hb) hi
  exact ⟨hwf', hX, decodeE_byteLit_node hX hwf'.toWF hb hN⟩

theorem mkProj2_spec_WF2 {st st' : Store} {sn e h : Handle} {i : Nat} {nn : Name} {ee : Expr}
    (hwf : st.WF2) (hn : st.decodeN sn = some nn) (he : st.decodeE e = some ee)
    (hi : st.mkProj2 sn i e = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeE h = some (.proj nn i ee) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec_WF2 (v := .e (.proj sn i e)) hwf
    (by simp only [KidsOK, hn, he, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.toWF.kids_lt hN)]
  simp only [decodeN_ext hX hn, decodeE_ext hX he, opt2]

theorem mkLZero2_spec_WF2 {st st' : Store} {h : Handle} (hwf : st.WF2)
    (hi : st.mkLZero2 = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeL h = some .zero := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec_WF2 (v := .l .zero) hwf
    trivial hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeL_view_lt (viewL_of_node hN) (hwf'.toWF.kids_lt hN)]

theorem mkLSucc2_spec_WF2 {st st' : Store} {u h : Handle} {lu : Level} (hwf : st.WF2)
    (hu : st.decodeL u = some lu) (hi : st.mkLSucc2 u = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeL h = some (.succ lu) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec_WF2 (v := .l (.succ u)) hwf
    (by simp only [KidsOK, hu, Option.isSome_some]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeL_view_lt (viewL_of_node hN) (hwf'.toWF.kids_lt hN)]
  simp only [decodeL_ext hX hu, Option.map_some]

theorem mkLMax2_spec_WF2 {st st' : Store} {u v h : Handle} {lu lv : Level} (hwf : st.WF2)
    (hu : st.decodeL u = some lu) (hv : st.decodeL v = some lv)
    (hi : st.mkLMax2 u v = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeL h = some (.max lu lv) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec_WF2 (v := .l (.max u v)) hwf
    (by simp only [KidsOK, hu, hv, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeL_view_lt (viewL_of_node hN) (hwf'.toWF.kids_lt hN)]
  simp only [decodeL_ext hX hu, decodeL_ext hX hv, opt2]

theorem mkLIMax2_spec_WF2 {st st' : Store} {u v h : Handle} {lu lv : Level} (hwf : st.WF2)
    (hu : st.decodeL u = some lu) (hv : st.decodeL v = some lv)
    (hi : st.mkLIMax2 u v = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeL h = some (.imax lu lv) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec_WF2 (v := .l (.imax u v)) hwf
    (by simp only [KidsOK, hu, hv, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeL_view_lt (viewL_of_node hN) (hwf'.toWF.kids_lt hN)]
  simp only [decodeL_ext hX hu, decodeL_ext hX hv, opt2]

theorem mkLParam2_spec_WF2 {st st' : Store} {n h : Handle} {nn : Name} (hwf : st.WF2)
    (hn : st.decodeN n = some nn) (hi : st.mkLParam2 n = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeL h = some (.param nn) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec_WF2 (v := .l (.param n)) hwf
    (by simp only [KidsOK, hn, Option.isSome_some]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeL_view_lt (viewL_of_node hN) (hwf'.toWF.kids_lt hN)]
  simp only [decodeN_ext hX hn, Option.map_some]

theorem internLs2_spec_WF2 {st st' : Store} {hs : List Handle} {h : Handle} {lus : List Level}
    (hwf : st.WF2) (hd : st.decodeLList hs = some lus) (hi : st.internLs2 hs = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeLs h = some lus := by
  have hk : st.KidsOK (.ls hs) := by
    have h0 := decodeLList_isSome st hs
    rw [hd] at h0
    exact List.all_eq_true.mp h0.symm
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec_WF2 (v := .ls hs) hwf hk hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeLs_view_lt (viewLs_of_node hN) (hwf'.toWF.kids_lt hN)]
  exact decodeLList_ext hX hd

theorem mkNAnon2_spec_WF2 {st st' : Store} {h : Handle} (hwf : st.WF2)
    (hi : st.mkNAnon2 = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeN h = some .anonymous := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec_WF2 (v := .n .anonymous) hwf
    trivial hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeN_view_lt (viewN_of_node hN) (hwf'.toWF.kids_lt hN)]

theorem mkNStr2_spec_WF2 {st st' : Store} {p x h : Handle} {np : Name} {sx : String} (hwf : st.WF2)
    (hp : st.decodeN p = some np) (hx : st.decodeS x = some sx)
    (hi : st.mkNStr2 p x = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeN h = some (.str np sx) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec_WF2 (v := .n (.str p x)) hwf
    (by simp only [KidsOK, hp, hx, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeN_view_lt (viewN_of_node hN) (hwf'.toWF.kids_lt hN)]
  simp only [decodeN_ext hX hp, decodeS_ext hX hx, opt2]

theorem mkNNum2_spec_WF2 {st st' : Store} {p h : Handle} {k : Nat} {np : Name} (hwf : st.WF2)
    (hp : st.decodeN p = some np) (hi : st.mkNNum2 p k = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeN h = some (.num np k) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec_WF2 (v := .n (.num p k)) hwf
    (by simp only [KidsOK, hp, Option.isSome_some]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeN_view_lt (viewN_of_node hN) (hwf'.toWF.kids_lt hN)]
  simp only [decodeN_ext hX hp, Option.map_some]

theorem internS2_spec_WF2 {st st' : Store} {x : String} {h : Handle} (hwf : st.WF2)
    (hi : st.internS2 x = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeS h = some x := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec_WF2 (v := .s x) hwf trivial hi
  exact ⟨hwf', hX, viewS_of_node hN⟩

theorem internB2_spec_WF2 {st st' : Store} {b : ByteArray} {h : Handle} (hwf : st.WF2)
    (hi : st.internB2 b = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeB h = some b := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec_WF2 hwf (kidsOK_bytes st b) hi
  exact ⟨hwf', hX, viewB_of_node hN⟩

end ConLecheX86.Link
