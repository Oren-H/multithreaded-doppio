import ConLecheX86.Prove.F11.G4.LitShapeHit
import ConLecheX86.F2.Prove.F11.G4.LitShapeHitList

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.View
open X86WP X86WP.Heap

namespace ConLecheX86.F2.Prove.F11.G4.LitShapeHit

open ConLecheX86.Prove.F11.G4.LitShapeHit (natIndOk_shape natZeroOk_shape natSuccOk_shape stringTyOk_shape
  byteArrayTyOk_shape uint8TyOk_shape uint8OfNatTyOk_shape stringOfByteArrayTyOk_shape decNs_nil)

variable (T : ConLecheX86.F2.Prove.F11.TierI)

/-- **A well-known name is interned as a hit, at the handle the environment's table holds.** `PinLaws.wkPin`
gives the H slot; `HOKW.wk` says the slot IS `fe.wk.get k`, which is the form the chain's comparisons want. -/
theorem wk_hit {fe : EnvV} {st : Store} {hs : List (BitVec 32)} (h : HOKW fe st hs) (k : WkN)
    {s : RState} (hx : st.Ext s.store) (hwf : s.store.WF) :
    (@internNameF2 RState T.I k.name) s = .ok (fe.wk.get k, s) := by
  have hp := (ConLecheX86.F2.Compose.Bridge.PinLaws.wkPin T h k).2 s hx hwf
  rw [hp, (h.wk k).2]

/-! ## The fourteen names of `litShapeOk`, in the order the chain reaches them -/

section Names
variable {fe : EnvV} {st : Store} {hs : List (BitVec 32)} {s : RState}

/-- 1. `Nat` (slot 3). -/
theorem nat_hit (h : HOKW fe st hs) (hx : st.Ext s.store) (hwf : s.store.WF) : (@internNameF2 RState T.I ConLeche.natName) s = .ok (fe.wk.get .natName, s) :=
  wk_hit T h .natName hx hwf

/-- 2. `Nat.zero` (slot 4). -/
theorem natZero_hit (h : HOKW fe st hs) (hx : st.Ext s.store) (hwf : s.store.WF) : (@internNameF2 RState T.I ConLeche.natZeroName) s = .ok (fe.wk.get .natZeroName, s) :=
  wk_hit T h .natZeroName hx hwf

/-- 3. `Nat.succ` (slot 5). -/
theorem natSucc_hit (h : HOKW fe st hs) (hx : st.Ext s.store) (hwf : s.store.WF) : (@internNameF2 RState T.I ConLeche.natSuccName) s = .ok (fe.wk.get .natSuccName, s) :=
  wk_hit T h .natSuccName hx hwf

/-- 4. `String`. -/
theorem string_hit (h : HOKW fe st hs) (hx : st.Ext s.store) (hwf : s.store.WF) : (@internNameF2 RState T.I ConLeche.stringName) s = .ok (fe.wk.get .stringName, s) :=
  wk_hit T h .stringName hx hwf

/-- 5. `String.ofByteArray`, through `pinStringOfByteArrayF2`. -/
theorem stringOfByteArray_hit (h : HOKW fe st hs) (hx : st.Ext s.store) (hwf : s.store.WF) :
    (@pinStringOfByteArrayF2 RState T.I) s = .ok (fe.wk.get .stringOfByteArrayName, s) :=
  wk_hit T h .stringOfByteArrayName hx hwf

/-- 6. `List`. -/
theorem list_hit (h : HOKW fe st hs) (hx : st.Ext s.store) (hwf : s.store.WF) : (@internNameF2 RState T.I ConLeche.listName) s = .ok (fe.wk.get .listName, s) :=
  wk_hit T h .listName hx hwf

/-- 7. `List.nil`, through `pinListNilF2`. -/
theorem listNil_hit (h : HOKW fe st hs) (hx : st.Ext s.store) (hwf : s.store.WF) : (@pinListNilF2 RState T.I) s = .ok (fe.wk.get .listNilName, s) :=
  wk_hit T h .listNilName hx hwf

/-- 8. `List.cons`, through `pinListConsF2`. -/
theorem listCons_hit (h : HOKW fe st hs) (hx : st.Ext s.store) (hwf : s.store.WF) : (@pinListConsF2 RState T.I) s = .ok (fe.wk.get .listConsName, s) :=
  wk_hit T h .listConsName hx hwf

/-- 9. `ByteArray`. -/
theorem byteArray_hit (h : HOKW fe st hs) (hx : st.Ext s.store) (hwf : s.store.WF) :
    (@internNameF2 RState T.I ConLeche.byteArrayName) s = .ok (fe.wk.get .byteArrayName, s) :=
  wk_hit T h .byteArrayName hx hwf

/-- 10. `ByteArray.mk`, through `pinByteArrayMkF2`. -/
theorem byteArrayMk_hit (h : HOKW fe st hs) (hx : st.Ext s.store) (hwf : s.store.WF) :
    (@pinByteArrayMkF2 RState T.I) s = .ok (fe.wk.get .byteArrayMkName, s) :=
  wk_hit T h .byteArrayMkName hx hwf

/-- 11. `Array`. -/
theorem array_hit (h : HOKW fe st hs) (hx : st.Ext s.store) (hwf : s.store.WF) :
    (@internNameF2 RState T.I ConLeche.arrayName) s = .ok (fe.wk.get .arrayName, s) :=
  wk_hit T h .arrayName hx hwf

/-- 12. `Array.mk`, through `pinArrayMkF2`. -/
theorem arrayMk_hit (h : HOKW fe st hs) (hx : st.Ext s.store) (hwf : s.store.WF) :
    (@pinArrayMkF2 RState T.I) s = .ok (fe.wk.get .arrayMkName, s) :=
  wk_hit T h .arrayMkName hx hwf

/-- 13. `UInt8`. -/
theorem uint8_hit (h : HOKW fe st hs) (hx : st.Ext s.store) (hwf : s.store.WF) :
    (@internNameF2 RState T.I ConLeche.uint8Name) s = .ok (fe.wk.get .uint8Name, s) :=
  wk_hit T h .uint8Name hx hwf

/-- 14. `UInt8.ofNat`, through `pinUInt8OfNatF2`. -/
theorem uint8OfNat_hit (h : HOKW fe st hs) (hx : st.Ext s.store) (hwf : s.store.WF) :
    (@pinUInt8OfNatF2 RState T.I) s = .ok (fe.wk.get .uint8OfNatName, s) :=
  wk_hit T h .uint8OfNatName hx hwf

end Names

/-- `sortOneShF2` unfolded. -/
theorem sortOneSh_eq : (@sortOneShF2 RState T.I) = (do
    let z ← @internLNodeF2 RState T.I .zero
    let u ← @internLNodeF2 RState T.I (.succ z)
    @internSortEF2 RState T.I u) := rfl

/-- `constEShF2` unfolded. -/
theorem constESh_eq (n : Handle) : (@constEShF2 RState T.I n) = (do
    let us ← @pinEmptyLevelsF2 RState T.I
    @internEF2 RState T.I (.const n us)) := rfl

/-- **`Sort 1` is interned as a hit at any handle that decodes to it.** The three nodes of the term - the zero
level, its successor and the sort expression - are interned child first, and each is present because the
handle's own decode contains it. -/
theorem sortOne_hit {s : RState} {h : Handle} (hwf : s.store.WF)
    (hd : s.store.decodeE h = some (.sort (.succ .zero))) :
    (@sortOneShF2 RState T.I) s = .ok (h, s) := by
  obtain ⟨uh, hvu, -, hdu⟩ := ConLecheX86.Link.decodeE_sort_inv hd
  obtain ⟨zh, hvz, -, hdz⟩ := ConLecheX86.Link.decodeL_inv hdu
  have hv0 := ConLecheX86.Link.decodeL_inv hdz
  simp only at hv0
  have e1 : (@internLNodeF2 RState T.I .zero) s = .ok (zh, s) :=
    ConLecheX86.F2.Compose.Bridge.PinLaws.internF2_hit T hwf (ConLecheX86.Link.node?_of_viewL hv0)
  have e2 : (@internLNodeF2 RState T.I (.succ zh)) s = .ok (uh, s) :=
    ConLecheX86.F2.Compose.Bridge.PinLaws.internF2_hit T hwf (ConLecheX86.Link.node?_of_viewL hvz)
  have e3 : (@internSortEF2 RState T.I uh) s = .ok (h, s) :=
    ConLecheX86.F2.Compose.Bridge.PinLaws.internF2_hit T hwf (ConLecheX86.Link.node?_of_viewE hvu)
  rw [sortOneSh_eq, RM.bind_ok e1, RM.bind_ok e2, e3]

/-- **A level-monomorphic constant is interned as a hit** at any handle that decodes to `.const n []`, with the
name handle the decode gives. -/
theorem constE_hit {s : RState} {h : Handle} {n : ConLeche.Name} (hwf : s.store.WF)
    (hd : s.store.decodeE h = some (.const n [])) :
    ∃ nh, s.store.decodeN nh = some n ∧ (@constEShF2 RState T.I nh) s = .ok (h, s) := by
  obtain ⟨nh, ush, hvc, -, -, hdn, hdl⟩ := ConLecheX86.Link.decodeE_const_inv hd
  obtain ⟨hs0, hvls, -, hdll⟩ := ConLecheX86.Link.decodeLs_inv hdl
  have hnil : hs0 = [] := by
    cases hs0 with
    | nil => rfl
    | cons a as =>
      have hdll' : opt2 List.cons (s.store.decodeL a) (s.store.decodeLList as) = some [] := hdll
      obtain ⟨x, y, -, -, he⟩ := ConLecheX86.Link.opt2_eq_some.mp hdll'
      exact absurd he (by simp)
  subst hnil
  refine ⟨nh, hdn, ?_⟩
  have e1 : (@pinEmptyLevelsF2 RState T.I) s = .ok (ush, s) :=
    ConLecheX86.F2.Compose.Bridge.PinLaws.internF2_hit T hwf (ConLecheX86.Link.node?_of_viewLs hvls)
  have e2 : (@internEF2 RState T.I (.const nh ush)) s = .ok (h, s) :=
    ConLecheX86.F2.Compose.Bridge.PinLaws.internF2_hit T hwf (ConLecheX86.Link.node?_of_viewE hvc)
  rw [constESh_eq, RM.bind_ok e1, e2]

/-- An expression that decodes as a bound variable holds that node. -/
theorem bvar_hit {s : RState} {h : Handle} {i : Nat} (hwf : s.store.WF)
    (hd : s.store.decodeE h = some (.bvar i)) : (@internEF2 RState T.I (.bvar i)) s = .ok (h, s) :=
  ConLecheX86.F2.Compose.Bridge.PinLaws.internF2_hit T hwf (ConLecheX86.Link.node?_of_viewE (ConLecheX86.Link.decodeE_bvar_inv hd))

section Arms
variable {s : RState} {cv : CValH} {v : ConLeche.ConstantVal}

/-- **`Nat`**: `Nat : Type`. -/
theorem natIndOkSh_hit {caps : IndCapsH} (hwf : s.store.WF) (hcv : s.store.decCV cv = some v)
    (ht : ConLeche.natIndOk (some (.indInfo v {})) = true) :
    (@natIndOkShF2 RState T.I (some (.indInfo cv caps))) s = .ok (true, s) := by
  obtain ⟨hlv, htv⟩ := natIndOk_shape ht
  obtain ⟨-, hns, hty⟩ := ConLecheX86.Link.decCV_iff.mp hcv
  rw [hlv] at hns
  rw [htv] at hty
  have hl0 : cv.lps = [] := decNs_nil hns
  have h1 := sortOne_hit T hwf hty
  simp only [natIndOkShF2, CValH.levelParams, bind, StateT.bind, Except.bind, h1, hl0,
    List.isEmpty_nil, beq_self_eq_true, Bool.and_self, pure, StateT.pure, Except.pure]

/-- **`Nat.zero`**: `Nat.zero : Nat`. -/
theorem natZeroOkSh_hit {ih : Handle} (hwf : s.store.WF) (hcv : s.store.decCV cv = some v)
    (ht : ConLeche.natZeroOk (some (.ctorInfo v 0 0 ConLeche.natName)) = true) :
    (@natZeroOkShF2 RState T.I (some (.ctorInfo cv 0 0 ih))) s = .ok (true, s) := by
  obtain ⟨hlv, htv⟩ := natZeroOk_shape ht
  obtain ⟨-, hns, hty⟩ := ConLecheX86.Link.decCV_iff.mp hcv
  rw [hlv] at hns
  rw [htv] at hty
  have hl0 : cv.lps = [] := decNs_nil hns
  obtain ⟨nh, hnh, hc⟩ := constE_hit T hwf hty
  have hn := ConLecheX86.F2.Compose.Bridge.PinLaws.internNameF2_hit T hwf ConLeche.natName hnh
  simp only [natZeroOkShF2, CValH.levelParams, bind, StateT.bind, Except.bind, hn, hc, hl0,
    List.isEmpty_nil, beq_self_eq_true, Bool.and_self, pure, StateT.pure, Except.pure]

/-- **`Nat.succ`**: `Nat.succ : Nat → Nat`. -/
theorem natSuccOkSh_hit {ih : Handle} (hwf : s.store.WF) (hcv : s.store.decCV cv = some v)
    (ht : ConLeche.natSuccOk (some (.ctorInfo v 0 1 ConLeche.natName)) = true) :
    (@natSuccOkShF2 RState T.I (some (.ctorInfo cv 0 1 ih))) s = .ok (true, s) := by
  obtain ⟨hlv, htv⟩ := natSuccOk_shape ht
  obtain ⟨-, hns, hty⟩ := ConLecheX86.Link.decCV_iff.mp hcv
  rw [hlv] at hns
  rw [htv] at hty
  have hl0 : cv.lps = [] := decNs_nil hns
  obtain ⟨d, b, hvt, -, -, hd, hb⟩ := ConLecheX86.Link.decodeE_forallE_inv hty
  have hbd : b = d := ConLecheX86.Link.decodeE_inj hwf hb hd
  obtain ⟨nh, hnh, hc⟩ := constE_hit T hwf hd
  have hn := ConLecheX86.F2.Compose.Bridge.PinLaws.internNameF2_hit T hwf ConLeche.natName hnh
  have h4 := LitShapeHitList.tagOf_pi T hvt
  have h5 := LitShapeHitList.view_ok T hvt
  simp only [natSuccOkShF2]
  split
  · rename_i hne
    exact absurd hne (by simp [CValH.levelParams, hl0])
  · simp only [bind, StateT.bind, Except.bind, hn, hc, h4, h5, hbd, beq_self_eq_true,
      Bool.and_self, ↓reduceIte, pure, StateT.pure, Except.pure]

/-- **`String`**: `String : Type`. -/
theorem stringTyOkSh_hit (hwf : s.store.WF) (hcv : s.store.decCV cv = some v)
    (ht : ConLeche.stringTyOk (some (.axiomInfo v)) = true) :
    (@stringTyOkShF2 RState T.I (some (.axiomInfo cv))) s = .ok (true, s) := by
  obtain ⟨hlv, htv⟩ := stringTyOk_shape ht
  obtain ⟨-, hns, hty⟩ := ConLecheX86.Link.decCV_iff.mp hcv
  rw [hlv] at hns
  rw [htv] at hty
  have hl0 : cv.lps = [] := decNs_nil hns
  have h1 := sortOne_hit T hwf hty
  simp only [stringTyOkShF2, CInfoH.toConstantVal, CInfoH.cv, CValH.levelParams, bind, StateT.bind,
    Except.bind, h1, hl0, List.isEmpty_nil, beq_self_eq_true, Bool.and_self, pure, StateT.pure,
    Except.pure]

/-- **`ByteArray`**: `ByteArray : Type`. -/
theorem byteArrayTyOkSh_hit (hwf : s.store.WF) (hcv : s.store.decCV cv = some v)
    (ht : ConLeche.byteArrayTyOk (some (.axiomInfo v)) = true) :
    (@byteArrayTyOkShF2 RState T.I (some (.axiomInfo cv))) s = .ok (true, s) := by
  obtain ⟨hlv, htv⟩ := byteArrayTyOk_shape ht
  obtain ⟨-, hns, hty⟩ := ConLecheX86.Link.decCV_iff.mp hcv
  rw [hlv] at hns
  rw [htv] at hty
  have hl0 : cv.lps = [] := decNs_nil hns
  have h1 := sortOne_hit T hwf hty
  simp only [byteArrayTyOkShF2, CInfoH.toConstantVal, CInfoH.cv, CValH.levelParams, bind, StateT.bind,
    Except.bind, h1, hl0, List.isEmpty_nil, beq_self_eq_true, Bool.and_self, pure, StateT.pure,
    Except.pure]

/-- **`UInt8`**: `UInt8 : Type`. -/
theorem uint8TyOkSh_hit (hwf : s.store.WF) (hcv : s.store.decCV cv = some v)
    (ht : ConLeche.uint8TyOk (some (.axiomInfo v)) = true) :
    (@uint8TyOkShF2 RState T.I (some (.axiomInfo cv))) s = .ok (true, s) := by
  obtain ⟨hlv, htv⟩ := uint8TyOk_shape ht
  obtain ⟨-, hns, hty⟩ := ConLecheX86.Link.decCV_iff.mp hcv
  rw [hlv] at hns
  rw [htv] at hty
  have hl0 : cv.lps = [] := decNs_nil hns
  have h1 := sortOne_hit T hwf hty
  simp only [uint8TyOkShF2, CInfoH.toConstantVal, CInfoH.cv, CValH.levelParams, bind, StateT.bind,
    Except.bind, h1, hl0, List.isEmpty_nil, beq_self_eq_true, Bool.and_self, pure, StateT.pure,
    Except.pure]

/-- **`UInt8.ofNat`**: `UInt8.ofNat : Nat → UInt8`. -/
theorem uint8OfNatTyOkSh_hit (hwf : s.store.WF) (hcv : s.store.decCV cv = some v)
    (ht : ConLeche.uint8OfNatTyOk (some (.axiomInfo v)) = true) :
    (@uint8OfNatTyOkShF2 RState T.I (some (.axiomInfo cv))) s = .ok (true, s) := by
  obtain ⟨hlv, htv⟩ := uint8OfNatTyOk_shape ht
  obtain ⟨-, hns, hty⟩ := ConLecheX86.Link.decCV_iff.mp hcv
  rw [hlv] at hns
  rw [htv] at hty
  have hl0 : cv.lps = [] := decNs_nil hns
  obtain ⟨d, b, hvt, -, -, hd, hb⟩ := ConLecheX86.Link.decodeE_forallE_inv hty
  obtain ⟨nh, hnh, hcn⟩ := constE_hit T hwf hd
  obtain ⟨ch, hch, hcc⟩ := constE_hit T hwf hb
  have hn := ConLecheX86.F2.Compose.Bridge.PinLaws.internNameF2_hit T hwf ConLeche.natName hnh
  have hc := ConLecheX86.F2.Compose.Bridge.PinLaws.internNameF2_hit T hwf ConLeche.uint8Name hch
  have h4 : (@internEF2 RState T.I (.forallE d b)) s = .ok (cv.type, s) :=
    ConLecheX86.F2.Compose.Bridge.PinLaws.internF2_hit T hwf (ConLecheX86.Link.node?_of_viewE hvt)
  simp only [uint8OfNatTyOkShF2, CInfoH.toConstantVal, CInfoH.cv, CValH.levelParams, bind, StateT.bind,
    Except.bind, hn, hc, hcn, hcc, h4, hl0, List.isEmpty_nil, beq_self_eq_true, Bool.and_self, pure,
    StateT.pure, Except.pure]

/-- **`String.ofByteArray`**: `String.ofByteArray : (b : ByteArray) → ByteArray.IsValidUTF8 b → String`. -/
theorem stringOfByteArrayTyOkSh_hit (hwf : s.store.WF) (hcv : s.store.decCV cv = some v)
    (ht : ConLeche.stringOfByteArrayTyOk (some (.axiomInfo v)) = true) :
    (@stringOfByteArrayTyOkShF2 RState T.I (some (.axiomInfo cv))) s = .ok (true, s) := by
  obtain ⟨hlv, htv⟩ := stringOfByteArrayTyOk_shape ht
  obtain ⟨-, hns, hty⟩ := ConLecheX86.Link.decCV_iff.mp hcv
  rw [hlv] at hns
  rw [htv] at hty
  have hl0 : cv.lps = [] := decNs_nil hns
  obtain ⟨bc, r, hvt, -, -, hbc, hr⟩ := ConLecheX86.Link.decodeE_forallE_inv hty
  obtain ⟨ap, sc, hvr, -, -, hap, hsc⟩ := ConLecheX86.Link.decodeE_forallE_inv hr
  obtain ⟨ic, b0, hvap, -, -, hic, hb0⟩ := ConLecheX86.Link.decodeE_app_inv hap
  obtain ⟨n1, hn1, c1⟩ := constE_hit T hwf hbc
  obtain ⟨n2, hn2, c2⟩ := constE_hit T hwf hic
  obtain ⟨n3, hn3, c3⟩ := constE_hit T hwf hsc
  have e1 := ConLecheX86.F2.Compose.Bridge.PinLaws.internNameF2_hit T hwf ConLeche.byteArrayName hn1
  have e2 := ConLecheX86.F2.Compose.Bridge.PinLaws.internNameF2_hit T hwf ConLeche.byteArrayIsValidUTF8Name hn2
  have e3 := ConLecheX86.F2.Compose.Bridge.PinLaws.internNameF2_hit T hwf ConLeche.stringName hn3
  have h1 := bvar_hit T hwf hb0
  have h2 : (@internEF2 RState T.I (.app ic b0)) s = .ok (ap, s) :=
    ConLecheX86.F2.Compose.Bridge.PinLaws.internF2_hit T hwf (ConLecheX86.Link.node?_of_viewE hvap)
  have h3 : (@internEF2 RState T.I (.forallE ap sc)) s = .ok (r, s) :=
    ConLecheX86.F2.Compose.Bridge.PinLaws.internF2_hit T hwf (ConLecheX86.Link.node?_of_viewE hvr)
  have h4 : (@internEF2 RState T.I (.forallE bc r)) s = .ok (cv.type, s) :=
    ConLecheX86.F2.Compose.Bridge.PinLaws.internF2_hit T hwf (ConLecheX86.Link.node?_of_viewE hvt)
  simp only [stringOfByteArrayTyOkShF2, CInfoH.toConstantVal, CInfoH.cv, CValH.levelParams, bind, StateT.bind,
    Except.bind, e1, e2, e3, c1, c2, c3, h1, h2, h3, h4, hl0, List.isEmpty_nil, beq_self_eq_true, Bool.and_self,
    pure, StateT.pure, Except.pure]

end Arms

end ConLecheX86.F2.Prove.F11.G4.LitShapeHit
