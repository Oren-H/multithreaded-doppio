import ConLecheX86.F2.Prove.F11.Iota.ParamsOkICuts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.ParamsOkI

open_if_ns ConLecheX86.Prove.F11 ConLecheX86.Prove.F1.Decl
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Blk

theorem drop_cons {l : List CInfoH} {i : Nat} {c : CInfoH} (h : l[i]? = some c) :
    l.drop i = c :: l.drop (i + 1) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.drop_eq_getElem_cons hi

variable (T : TierI)

theorem MAt.ty_some {a : IArgs T RbA} {i : Nat} {cv : CValH} {caps : IndCapsH} {n : Nat} (hm : MAt T a i)
    (hc : a.a.block[i]? = some (.indInfo cv caps))
    (hr : (@piSortTeleLen? RState T.I coreWalkFuel cv.type) a.σ = .ok (some n, a.σ)) (hle : a.a.nPd ≤ n) :
    MAt T a (i + 1) := by
  unfold MAt at hm ⊢
  rw [hm, drop_cons hc, ipo_ind_go T hr (by simp [hle])]

theorem MAt.ty_none {a : IArgs T RbA} {i : Nat} {cv : CValH} {caps : IndCapsH} (hm : MAt T a i)
    (hc : a.a.block[i]? = some (.indInfo cv caps))
    (hr : (@piSortTeleLen? RState T.I coreWalkFuel cv.type) a.σ = .ok (none, a.σ)) : MAt T a (i + 1) := by
  unfold MAt at hm ⊢
  rw [hm, drop_cons hc, ipo_ind_go T hr rfl]

theorem MAt.ty_no {a : IArgs T RbA} {i : Nat} {cv : CValH} {caps : IndCapsH} {n : Nat} (hm : MAt T a i)
    (hc : a.a.block[i]? = some (.indInfo cv caps))
    (hr : (@piSortTeleLen? RState T.I coreWalkFuel cv.type) a.σ = .ok (some n, a.σ)) (hlt : n < a.a.nPd) :
    (@indParamsOk RState T.I a.a.nPd a.a.block) a.σ = .ok (false, a.σ) := by
  unfold MAt at hm
  rw [hm, drop_cons hc, ipo_ind_no T hr hlt]

theorem MAt.ct_go {a : IArgs T RbA} {i : Nat} {cv : CValH} {nPc nF : Nat} {Ty : Handle} (hm : MAt T a i)
    (hc : a.a.block[i]? = some (.ctorInfo cv nPc nF Ty)) (he : nPc = a.a.nPd) : MAt T a (i + 1) := by
  unfold MAt at hm ⊢
  rw [hm, drop_cons hc, ipo_ctor_go T he]

theorem MAt.ct_no {a : IArgs T RbA} {i : Nat} {cv : CValH} {nPc nF : Nat} {Ty : Handle} (hm : MAt T a i)
    (hc : a.a.block[i]? = some (.ctorInfo cv nPc nF Ty)) (he : nPc ≠ a.a.nPd) :
    (@indParamsOk RState T.I a.a.nPd a.a.block) a.σ = .ok (false, a.σ) := by
  unfold MAt at hm
  rw [hm, drop_cons hc, ipo_ctor_no T he]

theorem MAt.recs {a : IArgs T RbA} (hm : MAt T a (a.a.nT + a.a.nC)) (hb : BF a.a) :
    (@indParamsOk RState T.I a.a.nPd a.a.block) a.σ = .ok (true, a.σ) := by
  unfold MAt at hm
  rw [hm]; exact ipo_recs T _ hb.recs

/-- The telescope one Π further. -/
theorem TDone.pi {a : IArgs T RbA} {n cur F : Nat} {ty t1 b : Handle} (hd : TDone T a n cur (F + 1) ty)
    (hv : a.σ.store.viewE? cur = some (.forallE t1 b)) : TDone T a (n + 1) b F ty := by
  intro r h
  have h2 := hd _ (pstl_pi T hv h)
  rw [h2]
  rcases r with _ | x
  · rfl
  · show Except.ok (some (x + 1 + n), a.σ) = Except.ok (some (x + (n + 1)), a.σ)
    rw [show x + 1 + n = x + (n + 1) by omega]

/-- The telescope at its sort: `some n`. -/
theorem TDone.sort {a : IArgs T RbA} {n cur F : Nat} {ty u : Handle} (hd : TDone T a n cur (F + 1) ty)
    (hv : a.σ.store.viewE? cur = some (.sort u)) :
    (@piSortTeleLen? RState T.I coreWalkFuel ty) a.σ = .ok (some n, a.σ) := by
  have := hd _ (pstl_sort T hv)
  simpa using this

/-- The telescope at another node: `none`. -/
theorem TDone.other {a : IArgs T RbA} {n cur F : Nat} {ty : Handle} {v : NodeE} (hd : TDone T a n cur (F + 1) ty)
    (hv : a.σ.store.viewE? cur = some v) (h7 : ConLecheX86.Prove.Store.tagOf (.e v) ≠ 7)
    (h3 : ConLecheX86.Prove.Store.tagOf (.e v) ≠ 3) :
    (@piSortTeleLen? RState T.I coreWalkFuel ty) a.σ = .ok (none, a.σ) := by
  have := hd _ (pstl_other T hv h7 h3)
  simpa using this

variable [XHost] (nd : Nat)

/-- **The return** of `ib_params_ok` with the answer `v`: the state, the image, the fuel word and the room
unchanged. -/
theorem ret_ok {a : IArgs T RbA} {R : SepProp} {ra : Int64} {t st : MachineData} (v : Bool)
    (hmod : (@indParamsOk RState T.I a.a.nPd a.a.block) a.σ = .ok (v, a.σ))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hrax : st.regs.rax.toBitVec.toNat = v.toNat) (hrep : KRep T.V a.fe a.x a.σ) (hka : KAcc T.V a.S a.B a.x)
    (hroom : IbRoomOK a.rb a.rt a.rl)
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      ((KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
        ((a.a.b.bb ↦₆₄ᵣ* a.a.b.bw) ∗ ((a.a.S + 1112#64) ↦₆₄ᵣ a.a.b.bb)) ∗
        memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R)) :
    (paramsOkIC32 T nd).Outcome 0 a R ra t ⟨st, ra⟩ := by
  refine ibC.out_ret T v a.σ a.x a.φ a.rt hrsp hdf hsaved hkept
    ⟨hmod, hrax, hrep, IGeom.of_kgeom T (ConLecheX86.F2.Prove.F7.KGeom.refl _), hka, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _,
      hroom⟩ ?_
  show st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      ((KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
        ((a.a.b.bb ↦₆₄ᵣ* a.a.b.bw) ∗ ((a.a.S + 1112#64) ↦₆₄ᵣ a.a.b.bb)) ∗ ⌜a.rt = a.rt⌝ ∗
        memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R)
  simp only [pure_true_sepConj]
  exact hm

end ConLecheX86.F2.Prove.F11.Iota.ParamsOkI
