import ConLecheX86.Prove.F11.G4.LitShapeChain
import ConLecheX86.F2.Prove.F11.G4.LitShapeHit

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.View
open X86WP X86WP.Heap

namespace ConLecheX86.F2.Prove.F11.G4.LitShapeChain

open ConLecheX86.Prove.F11.G4.LitShapeChain (name_iff)

variable (T : ConLecheX86.F2.Prove.F11.TierI)

theorem litShapeOk_hit {fe : EnvV} {st : Store} {hs : List (BitVec 32)} {s : RState}
    {cv : CValH} {v : ConLeche.ConstantVal}
    (h : HOKW fe st hs) (hx : st.Ext s.store) (hwf : s.store.WF)
    (hcv : s.store.decCV cv = some v)
    (ht : ConLeche.litShapeOk (.axiomInfo v) = true) :
    (@litShapeOkF2 RState T.I (.axiomInfo cv)) s = .ok (true, s) := by
  have hn : s.store.decodeN cv.name = some v.name := (ConLecheX86.Link.decCV_iff.mp hcv).1
  have key : ∀ k : WkN, cv.name = fe.wk.get k ↔ v.name = k.name := name_iff h hx hwf hn
  have e1 := LitShapeHit.nat_hit T h hx hwf
  have e2 := LitShapeHit.natZero_hit T h hx hwf
  have e3 := LitShapeHit.natSucc_hit T h hx hwf
  have e4 := LitShapeHit.string_hit T h hx hwf
  have e5 := LitShapeHit.stringOfByteArray_hit T h hx hwf
  have e6 := LitShapeHit.list_hit T h hx hwf
  have e7 := LitShapeHit.listNil_hit T h hx hwf
  have e8 := LitShapeHit.listCons_hit T h hx hwf
  have e9 := LitShapeHit.byteArray_hit T h hx hwf
  have e10 := LitShapeHit.byteArrayMk_hit T h hx hwf
  have e11 := LitShapeHit.array_hit T h hx hwf
  have e12 := LitShapeHit.arrayMk_hit T h hx hwf
  have e13 := LitShapeHit.uint8_hit T h hx hwf
  have e14 := LitShapeHit.uint8OfNat_hit T h hx hwf
  simp only [ConLeche.litShapeOk, ConLeche.ConstantInfo.name, ConLeche.ConstantInfo.toConstantVal] at ht
  by_cases c1 : cv.name = fe.wk.get WkN.natName
  · have b1 : (cv.name == fe.wk.get WkN.natName) = true := beq_iff_eq.mpr c1
    have hv1 : v.name = ConLeche.natName := (key WkN.natName).mp c1
    simp only [hv1, ↓reduceIte] at ht
    simp only [litShapeOkF2, CInfoH.name, CInfoH.cv, CInfoH.toConstantVal, bind, StateT.bind,
      Except.bind, e1, b1, ↓reduceIte]
    exact LitShapeHit.natIndOkSh_hit T hwf hcv ht
  have f1 : ¬ ((cv.name == fe.wk.get WkN.natName) = true) := fun hb => c1 (beq_iff_eq.mp hb)
  have d1 : ¬ (v.name = ConLeche.natName) := fun hv => c1 ((key WkN.natName).mpr hv)
  simp only [d1, ↓reduceIte] at ht
  by_cases c2 : cv.name = fe.wk.get WkN.natZeroName
  · have b2 : (cv.name == fe.wk.get WkN.natZeroName) = true := beq_iff_eq.mpr c2
    have hv2 : v.name = ConLeche.natZeroName := (key WkN.natZeroName).mp c2
    simp only [hv2, ↓reduceIte] at ht
    simp only [litShapeOkF2, CInfoH.name, CInfoH.cv, CInfoH.toConstantVal, bind, StateT.bind,
      Except.bind, e1, e2, eq_false f1, b2, ↓reduceIte]
    exact LitShapeHit.natZeroOkSh_hit T hwf hcv ht
  have f2 : ¬ ((cv.name == fe.wk.get WkN.natZeroName) = true) := fun hb => c2 (beq_iff_eq.mp hb)
  have d2 : ¬ (v.name = ConLeche.natZeroName) := fun hv => c2 ((key WkN.natZeroName).mpr hv)
  simp only [d2, ↓reduceIte] at ht
  by_cases c3 : cv.name = fe.wk.get WkN.natSuccName
  · have b3 : (cv.name == fe.wk.get WkN.natSuccName) = true := beq_iff_eq.mpr c3
    have hv3 : v.name = ConLeche.natSuccName := (key WkN.natSuccName).mp c3
    simp only [hv3, ↓reduceIte] at ht
    simp only [litShapeOkF2, CInfoH.name, CInfoH.cv, CInfoH.toConstantVal, bind, StateT.bind,
      Except.bind, e1, e2, e3, eq_false f1, eq_false f2, b3, ↓reduceIte]
    exact LitShapeHit.natSuccOkSh_hit T hwf hcv ht
  have f3 : ¬ ((cv.name == fe.wk.get WkN.natSuccName) = true) := fun hb => c3 (beq_iff_eq.mp hb)
  have d3 : ¬ (v.name = ConLeche.natSuccName) := fun hv => c3 ((key WkN.natSuccName).mpr hv)
  simp only [d3, ↓reduceIte] at ht
  by_cases c4 : cv.name = fe.wk.get WkN.stringName
  · have b4 : (cv.name == fe.wk.get WkN.stringName) = true := beq_iff_eq.mpr c4
    have hv4 : v.name = ConLeche.stringName := (key WkN.stringName).mp c4
    simp only [hv4, ↓reduceIte] at ht
    simp only [litShapeOkF2, CInfoH.name, CInfoH.cv, CInfoH.toConstantVal, bind, StateT.bind,
      Except.bind, e1, e2, e3, e4, eq_false f1, eq_false f2, eq_false f3, b4, ↓reduceIte]
    exact LitShapeHit.stringTyOkSh_hit T hwf hcv ht
  have f4 : ¬ ((cv.name == fe.wk.get WkN.stringName) = true) := fun hb => c4 (beq_iff_eq.mp hb)
  have d4 : ¬ (v.name = ConLeche.stringName) := fun hv => c4 ((key WkN.stringName).mpr hv)
  simp only [d4, ↓reduceIte] at ht
  by_cases c5 : cv.name = fe.wk.get WkN.stringOfByteArrayName
  · have b5 : (cv.name == fe.wk.get WkN.stringOfByteArrayName) = true := beq_iff_eq.mpr c5
    have hv5 : v.name = ConLeche.stringOfByteArrayName := (key WkN.stringOfByteArrayName).mp c5
    simp only [hv5, ↓reduceIte] at ht
    simp only [litShapeOkF2, CInfoH.name, CInfoH.cv, CInfoH.toConstantVal, bind, StateT.bind,
      Except.bind, e1, e2, e3, e4, e5, eq_false f1, eq_false f2, eq_false f3, eq_false f4, b5, ↓reduceIte]
    exact LitShapeHit.stringOfByteArrayTyOkSh_hit T hwf hcv ht
  have f5 : ¬ ((cv.name == fe.wk.get WkN.stringOfByteArrayName) = true) := fun hb => c5 (beq_iff_eq.mp hb)
  have d5 : ¬ (v.name = ConLeche.stringOfByteArrayName) := fun hv => c5 ((key WkN.stringOfByteArrayName).mpr hv)
  simp only [d5, ↓reduceIte] at ht
  by_cases c6 : cv.name = fe.wk.get WkN.listName
  · have b6 : (cv.name == fe.wk.get WkN.listName) = true := beq_iff_eq.mpr c6
    have hv6 : v.name = ConLeche.listName := (key WkN.listName).mp c6
    simp only [hv6, ↓reduceIte] at ht
    simp only [litShapeOkF2, CInfoH.name, CInfoH.cv, CInfoH.toConstantVal, bind, StateT.bind,
      Except.bind, e1, e2, e3, e4, e5, e6, eq_false f1, eq_false f2, eq_false f3, eq_false f4, eq_false f5, b6, ↓reduceIte]
    exact LitShapeHitList.listTyOkSh_hit T hwf hcv ht
  have f6 : ¬ ((cv.name == fe.wk.get WkN.listName) = true) := fun hb => c6 (beq_iff_eq.mp hb)
  have d6 : ¬ (v.name = ConLeche.listName) := fun hv => c6 ((key WkN.listName).mpr hv)
  simp only [d6, ↓reduceIte] at ht
  by_cases c7 : cv.name = fe.wk.get WkN.listNilName
  · have b7 : (cv.name == fe.wk.get WkN.listNilName) = true := beq_iff_eq.mpr c7
    have hv7 : v.name = ConLeche.listNilName := (key WkN.listNilName).mp c7
    simp only [hv7, ↓reduceIte] at ht
    simp only [litShapeOkF2, CInfoH.name, CInfoH.cv, CInfoH.toConstantVal, bind, StateT.bind,
      Except.bind, e1, e2, e3, e4, e5, e6, e7, eq_false f1, eq_false f2, eq_false f3, eq_false f4, eq_false f5, eq_false f6, b7, ↓reduceIte]
    exact LitShapeHitList.listNilTyOkSh_hit T hwf hcv ht
  have f7 : ¬ ((cv.name == fe.wk.get WkN.listNilName) = true) := fun hb => c7 (beq_iff_eq.mp hb)
  have d7 : ¬ (v.name = ConLeche.listNilName) := fun hv => c7 ((key WkN.listNilName).mpr hv)
  simp only [d7, ↓reduceIte] at ht
  by_cases c8 : cv.name = fe.wk.get WkN.listConsName
  · have b8 : (cv.name == fe.wk.get WkN.listConsName) = true := beq_iff_eq.mpr c8
    have hv8 : v.name = ConLeche.listConsName := (key WkN.listConsName).mp c8
    simp only [hv8, ↓reduceIte] at ht
    simp only [litShapeOkF2, CInfoH.name, CInfoH.cv, CInfoH.toConstantVal, bind, StateT.bind,
      Except.bind, e1, e2, e3, e4, e5, e6, e7, e8, eq_false f1, eq_false f2, eq_false f3, eq_false f4, eq_false f5, eq_false f6, eq_false f7, b8, ↓reduceIte]
    exact LitShapeHitList.listConsTyOkSh_hit T hwf hcv ht
  have f8 : ¬ ((cv.name == fe.wk.get WkN.listConsName) = true) := fun hb => c8 (beq_iff_eq.mp hb)
  have d8 : ¬ (v.name = ConLeche.listConsName) := fun hv => c8 ((key WkN.listConsName).mpr hv)
  simp only [d8, ↓reduceIte] at ht
  by_cases c9 : cv.name = fe.wk.get WkN.byteArrayName
  · have b9 : (cv.name == fe.wk.get WkN.byteArrayName) = true := beq_iff_eq.mpr c9
    have hv9 : v.name = ConLeche.byteArrayName := (key WkN.byteArrayName).mp c9
    simp only [hv9, ↓reduceIte] at ht
    simp only [litShapeOkF2, CInfoH.name, CInfoH.cv, CInfoH.toConstantVal, bind, StateT.bind,
      Except.bind, e1, e2, e3, e4, e5, e6, e7, e8, e9, eq_false f1, eq_false f2, eq_false f3, eq_false f4, eq_false f5, eq_false f6, eq_false f7, eq_false f8, b9, ↓reduceIte]
    exact LitShapeHit.byteArrayTyOkSh_hit T hwf hcv ht
  have f9 : ¬ ((cv.name == fe.wk.get WkN.byteArrayName) = true) := fun hb => c9 (beq_iff_eq.mp hb)
  have d9 : ¬ (v.name = ConLeche.byteArrayName) := fun hv => c9 ((key WkN.byteArrayName).mpr hv)
  simp only [d9, ↓reduceIte] at ht
  by_cases c10 : cv.name = fe.wk.get WkN.byteArrayMkName
  · have b10 : (cv.name == fe.wk.get WkN.byteArrayMkName) = true := beq_iff_eq.mpr c10
    have hv10 : v.name = ConLeche.byteArrayMkName := (key WkN.byteArrayMkName).mp c10
    simp only [hv10, ↓reduceIte] at ht
    simp only [litShapeOkF2, CInfoH.name, CInfoH.cv, CInfoH.toConstantVal, bind, StateT.bind,
      Except.bind, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, eq_false f1, eq_false f2, eq_false f3, eq_false f4, eq_false f5, eq_false f6, eq_false f7, eq_false f8, eq_false f9, b10, ↓reduceIte]
    exact LitShapeHitList.byteArrayMkTyOkSh_hit T hwf hcv ht
  have f10 : ¬ ((cv.name == fe.wk.get WkN.byteArrayMkName) = true) := fun hb => c10 (beq_iff_eq.mp hb)
  have d10 : ¬ (v.name = ConLeche.byteArrayMkName) := fun hv => c10 ((key WkN.byteArrayMkName).mpr hv)
  simp only [d10, ↓reduceIte] at ht
  by_cases c11 : cv.name = fe.wk.get WkN.arrayName
  · have b11 : (cv.name == fe.wk.get WkN.arrayName) = true := beq_iff_eq.mpr c11
    have hv11 : v.name = ConLeche.arrayName := (key WkN.arrayName).mp c11
    simp only [hv11, ↓reduceIte] at ht
    simp only [litShapeOkF2, CInfoH.name, CInfoH.cv, CInfoH.toConstantVal, bind, StateT.bind,
      Except.bind, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, eq_false f1, eq_false f2, eq_false f3, eq_false f4, eq_false f5, eq_false f6, eq_false f7, eq_false f8, eq_false f9, eq_false f10, b11, ↓reduceIte]
    exact LitShapeHitList.arrayTyOkSh_hit T hwf hcv ht
  have f11 : ¬ ((cv.name == fe.wk.get WkN.arrayName) = true) := fun hb => c11 (beq_iff_eq.mp hb)
  have d11 : ¬ (v.name = ConLeche.arrayName) := fun hv => c11 ((key WkN.arrayName).mpr hv)
  simp only [d11, ↓reduceIte] at ht
  by_cases c12 : cv.name = fe.wk.get WkN.arrayMkName
  · have b12 : (cv.name == fe.wk.get WkN.arrayMkName) = true := beq_iff_eq.mpr c12
    have hv12 : v.name = ConLeche.arrayMkName := (key WkN.arrayMkName).mp c12
    simp only [hv12, ↓reduceIte] at ht
    simp only [litShapeOkF2, CInfoH.name, CInfoH.cv, CInfoH.toConstantVal, bind, StateT.bind,
      Except.bind, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, eq_false f1, eq_false f2, eq_false f3, eq_false f4, eq_false f5, eq_false f6, eq_false f7, eq_false f8, eq_false f9, eq_false f10, eq_false f11, b12, ↓reduceIte]
    exact LitShapeHitList.arrayMkTyOkSh_hit T hwf hcv ht
  have f12 : ¬ ((cv.name == fe.wk.get WkN.arrayMkName) = true) := fun hb => c12 (beq_iff_eq.mp hb)
  have d12 : ¬ (v.name = ConLeche.arrayMkName) := fun hv => c12 ((key WkN.arrayMkName).mpr hv)
  simp only [d12, ↓reduceIte] at ht
  by_cases c13 : cv.name = fe.wk.get WkN.uint8Name
  · have b13 : (cv.name == fe.wk.get WkN.uint8Name) = true := beq_iff_eq.mpr c13
    have hv13 : v.name = ConLeche.uint8Name := (key WkN.uint8Name).mp c13
    simp only [hv13, ↓reduceIte] at ht
    simp only [litShapeOkF2, CInfoH.name, CInfoH.cv, CInfoH.toConstantVal, bind, StateT.bind,
      Except.bind, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, eq_false f1, eq_false f2, eq_false f3, eq_false f4, eq_false f5, eq_false f6, eq_false f7, eq_false f8, eq_false f9, eq_false f10, eq_false f11, eq_false f12, b13, ↓reduceIte]
    exact LitShapeHit.uint8TyOkSh_hit T hwf hcv ht
  have f13 : ¬ ((cv.name == fe.wk.get WkN.uint8Name) = true) := fun hb => c13 (beq_iff_eq.mp hb)
  have d13 : ¬ (v.name = ConLeche.uint8Name) := fun hv => c13 ((key WkN.uint8Name).mpr hv)
  simp only [d13, ↓reduceIte] at ht
  by_cases c14 : cv.name = fe.wk.get WkN.uint8OfNatName
  · have b14 : (cv.name == fe.wk.get WkN.uint8OfNatName) = true := beq_iff_eq.mpr c14
    have hv14 : v.name = ConLeche.uint8OfNatName := (key WkN.uint8OfNatName).mp c14
    simp only [hv14, ↓reduceIte] at ht
    simp only [litShapeOkF2, CInfoH.name, CInfoH.cv, CInfoH.toConstantVal, bind, StateT.bind,
      Except.bind, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, eq_false f1, eq_false f2, eq_false f3, eq_false f4, eq_false f5, eq_false f6, eq_false f7, eq_false f8, eq_false f9, eq_false f10, eq_false f11, eq_false f12, eq_false f13, b14, ↓reduceIte]
    exact LitShapeHit.uint8OfNatTyOkSh_hit T hwf hcv ht
  have f14 : ¬ ((cv.name == fe.wk.get WkN.uint8OfNatName) = true) := fun hb => c14 (beq_iff_eq.mp hb)
  have d14 : ¬ (v.name = ConLeche.uint8OfNatName) := fun hv => c14 ((key WkN.uint8OfNatName).mpr hv)
  simp only [d14, ↓reduceIte] at ht
  simp only [litShapeOkF2, CInfoH.name, CInfoH.cv, CInfoH.toConstantVal, bind, StateT.bind,
    Except.bind, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, eq_false f1, eq_false f2, eq_false f3, eq_false f4, eq_false f5, eq_false f6, eq_false f7, eq_false f8, eq_false f9, eq_false f10, eq_false f11, eq_false f12, eq_false f13, eq_false f14,
    ↓reduceIte, pure, StateT.pure, Except.pure]

theorem lsTop_form (T : ConLecheX86.F2.Prove.F11.TierI) : ∀ {fe : EnvV} {st : Store} {hs : List (BitVec 32)} {s : RState}
    {cv : CValH} {v : ConLeche.ConstantVal}, s.store.WF → HOKW fe st hs → st.Ext s.store →
    s.store.decCV cv = some v → ConLeche.litShapeOk (.axiomInfo v) = true →
    (@litShapeOkF2 RState T.I (.axiomInfo cv)) s = .ok (true, s) :=
  fun hwf h hx hcv ht => litShapeOk_hit T h hx hwf hcv ht

end ConLecheX86.F2.Prove.F11.G4.LitShapeChain
