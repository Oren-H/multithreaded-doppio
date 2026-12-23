import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

variable {args : Array Handle} {n k : Nat}

/-! ## `enter`: the cutoff before the walk -/

theorem enter_cut {c : Handle} {d : Nat} {st : Store} (hc : lbrCut st c d = true) :
    instRevEnterF2 memoNever args n k c d { st := st } = some (c, { st := st }) := by
  rw [instRevEnterF2]; simp [hc]

theorem enter_go {c : Handle} {d : Nat} {st : Store} (hc : lbrCut st c d = false) :
    instRevEnterF2 memoNever args n k c d { st := st } = instRevGoF2 memoNever args n k c d { st := st } := by
  rw [instRevEnterF2]; simp [hc]

/-! ## The arms -/

/-- A leaf (fvar, sort, const, natLit, strLit: no tag 1, 5, 6, 7, 8, 11) is its own answer. -/
theorem go_leaf {st : Store} {h : Handle} {d : Nat} {v : NodeE} (hv : st.viewE? h = some v)
    (h1 : tagOf (.e v) ≠ 1) (h5 : tagOf (.e v) ≠ 5) (h6 : tagOf (.e v) ≠ 6) (h7 : tagOf (.e v) ≠ 7)
    (h8 : tagOf (.e v) ≠ 8) (h11 : tagOf (.e v) ≠ 11) :
    instRevGoF2 memoNever args n k h d { st := st } = some (h, { st := st }) := by
  rw [instRevGoF2]
  cases v <;> simp_all [tagOf]

theorem go_app_run {st st1 st2 st3 : Store} {h f a f' a' r : Handle} {d : Nat}
    (hv : st.viewE? h = some (.app f a)) (hf : f < h) (ha : a < h)
    (h1 : instRevEnterF2 memoNever args n k f d { st := st } = some (f', { st := st1 }))
    (h2 : instRevEnterF2 memoNever args n k a d { st := st1 } = some (a', { st := st2 }))
    (hm : st2.mkApp2 f' a' = some (r, st3)) :
    instRevGoF2 memoNever args n k h d { st := st } = some (r, { st := st3 }) := by
  rw [instRevGoF2]
  simp only [hv, dif_pos hf, dif_pos ha, withMemo, memoNever, Bool.false_eq_true, if_false, h1, h2]
  simp only [Store.mkApp2] at hm
  simp only [Store.internE2] at hm
  simp only [WS.internF2, Store.internEC2, Store.internE2]
  try rw [Store.internC2_fixed rfl]
  simp only [hm]

theorem go_lam_runE {st st1 st2 st3 : Store} {h ty b ty' b' r : Handle} {d : Nat}
    (hv : st.viewE? h = some (.lam ty b)) (ht : ty < h) (hb : b < h) (hdl : d < satLbr)
    (h1 : instRevEnterF2 memoNever args n k ty d { st := st } = some (ty', { st := st1 }))
    (h2 : instRevEnterF2 memoNever args n k b (d + 1) { st := st1 } = some (b', { st := st2 }))
    (hm : st2.mkLam2 ty' b' = some (r, st3)) :
    instRevGoF2 memoNever args n k h d { st := st } = some (r, { st := st3 }) := by
  rw [instRevGoF2]
  simp only [hv, dif_pos ht, dif_pos hb, if_pos hdl, withMemo, memoNever, Bool.false_eq_true, if_false, h1, h2]
  simp only [Store.mkLam2] at hm
  simp only [Store.internE2] at hm
  simp only [WS.internF2, Store.internEC2, Store.internE2]
  try rw [Store.internC2_fixed rfl]
  simp only [hm]

/-- The same where the body's depth is below the saturation. -/
theorem go_lam_run {st st1 st2 st3 : Store} {h ty b ty' b' r : Handle} {d : Nat}
    (hv : st.viewE? h = some (.lam ty b)) (ht : ty < h) (hb : b < h) (hd1 : d + 1 < satLbr)
    (h1 : instRevEnterF2 memoNever args n k ty d { st := st } = some (ty', { st := st1 }))
    (h2 : instRevEnterF2 memoNever args n k b (d + 1) { st := st1 } = some (b', { st := st2 }))
    (hm : st2.mkLam2 ty' b' = some (r, st3)) :
    instRevGoF2 memoNever args n k h d { st := st } = some (r, { st := st3 }) :=
  go_lam_runE hv ht hb (by omega) h1 h2 hm

theorem go_forallE_runE {st st1 st2 st3 : Store} {h ty b ty' b' r : Handle} {d : Nat}
    (hv : st.viewE? h = some (.forallE ty b)) (ht : ty < h) (hb : b < h) (hdl : d < satLbr)
    (h1 : instRevEnterF2 memoNever args n k ty d { st := st } = some (ty', { st := st1 }))
    (h2 : instRevEnterF2 memoNever args n k b (d + 1) { st := st1 } = some (b', { st := st2 }))
    (hm : st2.mkForallE2 ty' b' = some (r, st3)) :
    instRevGoF2 memoNever args n k h d { st := st } = some (r, { st := st3 }) := by
  rw [instRevGoF2]
  simp only [hv, dif_pos ht, dif_pos hb, if_pos hdl, withMemo, memoNever, Bool.false_eq_true, if_false, h1, h2]
  simp only [Store.mkForallE2] at hm
  simp only [Store.internE2] at hm
  simp only [WS.internF2, Store.internEC2, Store.internE2]
  try rw [Store.internC2_fixed rfl]
  simp only [hm]

/-- The same where the body's depth is below the saturation. -/
theorem go_forallE_run {st st1 st2 st3 : Store} {h ty b ty' b' r : Handle} {d : Nat}
    (hv : st.viewE? h = some (.forallE ty b)) (ht : ty < h) (hb : b < h) (hd1 : d + 1 < satLbr)
    (h1 : instRevEnterF2 memoNever args n k ty d { st := st } = some (ty', { st := st1 }))
    (h2 : instRevEnterF2 memoNever args n k b (d + 1) { st := st1 } = some (b', { st := st2 }))
    (hm : st2.mkForallE2 ty' b' = some (r, st3)) :
    instRevGoF2 memoNever args n k h d { st := st } = some (r, { st := st3 }) :=
  go_forallE_runE hv ht hb (by omega) h1 h2 hm

theorem go_letE_runE {st st1 st2 st3 st4 : Store} {h ty x b ty' x' b' r : Handle} {d : Nat}
    (hv : st.viewE? h = some (.letE ty x b)) (ht : ty < h) (hx : x < h) (hb : b < h) (hdl : d < satLbr)
    (h1 : instRevEnterF2 memoNever args n k ty d { st := st } = some (ty', { st := st1 }))
    (h2 : instRevEnterF2 memoNever args n k x d { st := st1 } = some (x', { st := st2 }))
    (h3 : instRevEnterF2 memoNever args n k b (d + 1) { st := st2 } = some (b', { st := st3 }))
    (hm : st3.mkLetE2 ty' x' b' = some (r, st4)) :
    instRevGoF2 memoNever args n k h d { st := st } = some (r, { st := st4 }) := by
  rw [instRevGoF2]
  simp only [hv, dif_pos ht, dif_pos hx, dif_pos hb, if_pos hdl, withMemo, memoNever, Bool.false_eq_true,
    if_false, h1, h2, h3]
  simp only [Store.mkLetE2] at hm
  simp only [Store.internE2] at hm
  simp only [WS.internF2, Store.internEC2, Store.internE2]
  try rw [Store.internC2_fixed rfl]
  simp only [hm]

/-- The same where the body's depth is below the saturation. -/
theorem go_letE_run {st st1 st2 st3 st4 : Store} {h ty x b ty' x' b' r : Handle} {d : Nat}
    (hv : st.viewE? h = some (.letE ty x b)) (ht : ty < h) (hx : x < h) (hb : b < h) (hd1 : d + 1 < satLbr)
    (h1 : instRevEnterF2 memoNever args n k ty d { st := st } = some (ty', { st := st1 }))
    (h2 : instRevEnterF2 memoNever args n k x d { st := st1 } = some (x', { st := st2 }))
    (h3 : instRevEnterF2 memoNever args n k b (d + 1) { st := st2 } = some (b', { st := st3 }))
    (hm : st3.mkLetE2 ty' x' b' = some (r, st4)) :
    instRevGoF2 memoNever args n k h d { st := st } = some (r, { st := st4 }) :=
  go_letE_runE hv ht hx hb (by omega) h1 h2 h3 hm

theorem go_proj_run {st st1 st2 : Store} {h sn e e' r : Handle} {i d : Nat}
    (hv : st.viewE? h = some (.proj sn i e)) (he : e < h)
    (h1 : instRevEnterF2 memoNever args n k e d { st := st } = some (e', { st := st1 }))
    (hm : st1.mkProj2 sn i e' = some (r, st2)) :
    instRevGoF2 memoNever args n k h d { st := st } = some (r, { st := st2 }) := by
  rw [instRevGoF2]
  simp only [hv, dif_pos he, withMemo, memoNever, Bool.false_eq_true, if_false, h1]
  simp only [Store.mkProj2] at hm
  simp only [Store.internE2] at hm
  simp only [WS.internF2, Store.internEC2, Store.internE2]
  try rw [Store.internC2_fixed rfl]
  simp only [hm]

/-- A bound variable below the depth (met only at the saturated depth, where the range field does not tell): itself. -/
theorem go_bvar_below {st : Store} {h : Handle} {i d : Nat} (hv : st.viewE? h = some (.bvar i)) (hdi : i < d) :
    instRevGoF2 memoNever args n k h d { st := st } = some (h, { st := st }) := by
  rw [instRevGoF2]
  simp only [hv, if_pos hdi]

/-- A bound variable at or above the live prefix: lowered by `k` (`st_mk_bvar(i - k)`). -/
theorem go_bvar_lower {st st' : Store} {h r : Handle} {i d : Nat}
    (hv : st.viewE? h = some (.bvar i)) (hj : ¬ i - d < k) (hm : st.mkBVar2 (i - k) = some (r, st'))
    (hdi : d ≤ i := by omega) :
    instRevGoF2 memoNever args n k h d { st := st } = some (r, { st := st' }) := by
  rw [instRevGoF2]
  simp only [hv, if_neg (Nat.not_lt.mpr hdi), dif_neg hj]
  simp only [Store.mkBVar2] at hm
  simp only [Store.internE2] at hm
  simp only [WS.internF2, Store.internEC2, Store.internE2]
  try rw [Store.internC2_fixed rfl]
  simp only [hm]

/-- A bound variable in the live prefix whose argument is put in as it is (`j = 0`, or cut at `d`). -/
theorem go_bvar_arg {st : Store} {h w : Handle} {i d : Nat}
    (hv : st.viewE? h = some (.bvar i)) (hj : i - d < k) (hkn : k ≤ n) (hn : n ≤ args.size)
    (hw : args[n - 1 - (i - d)]? = some w) (hc : i - d = 0 ∨ lbrCut st w d = true)
    (hdi : d ≤ i := by omega) :
    instRevGoF2 memoNever args n k h d { st := st } = some (w, { st := st }) := by
  have hlt : i - d < n ∧ n ≤ args.size := ⟨by omega, hn⟩
  have hw' : args[n - 1 - (i - d)]'(by omega) = w := by
    rw [Array.getElem?_eq_getElem (by omega)] at hw; exact Option.some.inj hw
  rw [instRevGoF2]
  simp only [hv, if_neg (Nat.not_lt.mpr hdi), dif_pos hj, dif_pos hlt, hw']
  rcases hc with h0 | hc
  · simp [h0]
  · simp [hc]

/-- A bound variable in the live prefix whose argument is walked again at the shorter prefix `j = i - d`. -/
theorem go_bvar_reent {st st' : Store} {h w r : Handle} {i d : Nat}
    (hv : st.viewE? h = some (.bvar i)) (hj : i - d < k) (hkn : k ≤ n) (hn : n ≤ args.size)
    (hw : args[n - 1 - (i - d)]? = some w) (h0 : i - d ≠ 0) (hc : lbrCut st w d = false)
    (hr : instRevGoF2 memoNever args n (i - d) w d { st := st } = some (r, { st := st' }))
    (hdi : d ≤ i := by omega) :
    instRevGoF2 memoNever args n k h d { st := st } = some (r, { st := st' }) := by
  have hlt : i - d < n ∧ n ≤ args.size := ⟨by omega, hn⟩
  have hw' : args[n - 1 - (i - d)]'(by omega) = w := by
    rw [Array.getElem?_eq_getElem (by omega)] at hw; exact Option.some.inj hw
  rw [instRevGoF2]
  simp only [hv, if_neg (Nat.not_lt.mpr hdi), dif_pos hj, dif_pos hlt, hw']
  have hb : (decide (i - d = 0) || lbrCut st w d) = false := by simp [h0, hc]
  rw [if_neg (by rw [hb]; decide)]
  have e1 : ({ ({ st := st } : WS) with memo := {} } : WS) = { st := st } := rfl
  rw [e1, hr]

/-! ## Facts of the store the text reads -/

/-- The header word's range field (`movzwl 2(node)`, bits 16..31) is the store's `lbr`. -/
theorem hdr_lbr {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {c : Handle} {E : Expr}
    (hd : st.decodeE c = some E) : (img.us.getD c 0).toNat / 2 ^ 16 % 2 ^ 16 = st.lbr c := by
  obtain ⟨ent, hent⟩ := nodes_of_decodeE hd
  have hh := (hok.arena.node c ent hent).1.lbr
  simp only [fld, hdrAt, BitVec.toNat_setWidth] at hh
  have hl := (img.us.getD c 0).isLt
  rw [Nat.mod_eq_of_lt (by omega : (img.us.getD c 0).toNat < 2 ^ 64)] at hh
  rw [hh]
  simp only [Store.lbr, Store.hdrD, Store.hdr?, hent, Option.map_some, Option.getD_some]

/-- A projection's range is its structure's. -/
theorem lbr_proj {st : Store} (hwf : st.WF) {h sn e : Handle} {i : Nat} (hv : st.viewE? h = some (.proj sn i e)) :
    st.lbr h = st.lbr e := by
  simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf]

/-- So a projection past the cutoff has its structure past the cutoff. -/
theorem lbrCut_proj {st : Store} (hwf : st.WF) {h sn e : Handle} {i d : Nat}
    (hv : st.viewE? h = some (.proj sn i e)) : lbrCut st e d = lbrCut st h d := by
  simp only [lbrCut, lbr_proj hwf hv]

/-- A bound variable past the cutoff, at a cursor below the saturation: `d ≤ i < 2^16`. -/
theorem bvar_facts {st : Store} (hwf : st.WF) {h : Handle} {i d : Nat} (hv : st.viewE? h = some (.bvar i))
    (hcut : lbrCut st h d = false) (hdl : d < satLbr) : d ≤ i ∧ i < 2 ^ 16 := by
  refine ⟨not_cut_bvar hwf hv hcut hdl, ?_⟩
  have hn := node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hent⟩ := hn
  have hf := hwf.fits h ent he
  rw [hent] at hf
  simpa [Node.fits] using hf

/-- A handle that decodes in a well-formed store is below `2^32`. -/
theorem handle_lt32 {st : Store} (hwf : st.WF) {h : Handle} {E : Expr} (hd : st.decodeE h = some E) :
    h < 2 ^ 32 := by
  obtain ⟨ent, hent⟩ := nodes_of_decodeE hd
  exact Nat.lt_of_lt_of_le (lt_top_of_nodes hwf hent) (Nat.le_trans hwf.top_le hwf.cap_le)

theorem run_specE {As : Array Expr} (hn : n ≤ args.size) (hkn : k ≤ n) {h : Handle} {d : Nat} {st st' : Store}
    {E : Expr} {r : Handle} (hwf : st.WF) (ha : ArgsDec st args As) (hd : st.decodeE h = some E)
    (hrun : instRevGoF2 memoNever args n k h d { st := st } = some (r, { st := st' })) :
    st'.WF ∧ Ext st st' ∧ ArgsDec st' args As ∧
      st'.decodeE r = some (E.instantiateList (vsOf As n k) d) := by
  obtain ⟨hi, hx, hr⟩ := instRevGo_specF2 hn k hkn h d { st := st } E r { st := st' }
    ⟨hwf, ha, MemoOK.empty _ _⟩ hd hrun
  exact ⟨hi.wf, hx.ext, hi.args, hr⟩

/-- The same at a node past the cutoff, below the saturation. -/
theorem run_spec {As : Array Expr} (hn : n ≤ args.size) (hkn : k ≤ n) {h : Handle} {d : Nat} {st st' : Store}
    {E : Expr} {r : Handle} (_ : d < satLbr) (_ : lbrCut st h d = false) (hwf : st.WF)
    (ha : ArgsDec st args As) (hd : st.decodeE h = some E)
    (hrun : instRevGoF2 memoNever args n k h d { st := st } = some (r, { st := st' })) :
    st'.WF ∧ Ext st st' ∧ ArgsDec st' args As ∧
      st'.decodeE r = some (E.instantiateList (vsOf As n k) d) :=
  run_specE hn hkn hwf ha hd hrun

/-- The same for `enter` (a cut child is its own answer), at every depth. -/
theorem enter_specE {As : Array Expr} (hn : n ≤ args.size) (hkn : k ≤ n) {c : Handle} {d : Nat}
    {st st' : Store} {E : Expr} {r : Handle} (hwf : st.WF) (ha : ArgsDec st args As)
    (hd : st.decodeE c = some E)
    (hrun : instRevEnterF2 memoNever args n k c d { st := st } = some (r, { st := st' })) :
    st'.WF ∧ Ext st st' ∧ ArgsDec st' args As ∧ ∃ E', st'.decodeE r = some E' := by
  by_cases hc : lbrCut st c d = true
  · rw [enter_cut hc] at hrun
    simp only [Option.some.injEq, Prod.mk.injEq, WS.mk.injEq] at hrun
    obtain ⟨rfl, rfl, -⟩ := hrun
    exact ⟨hwf, Ext.refl _, ha, E, hd⟩
  · rw [enter_go (by simpa using hc)] at hrun
    obtain ⟨h1, h2, h3, h4⟩ := run_specE hn hkn hwf ha hd hrun
    exact ⟨h1, h2, h3, _, h4⟩

theorem enter_spec' {As : Array Expr} (hn : n ≤ args.size) (hkn : k ≤ n) {c : Handle} {d : Nat}
    {st st' : Store} {E : Expr} {r : Handle} (_ : d < satLbr) (hwf : st.WF) (ha : ArgsDec st args As)
    (hd : st.decodeE c = some E)
    (hrun : instRevEnterF2 memoNever args n k c d { st := st } = some (r, { st := st' })) :
    st'.WF ∧ Ext st st' ∧ ArgsDec st' args As ∧ ∃ E', st'.decodeE r = some E' :=
  enter_specE hn hkn hwf ha hd hrun

end ConLecheX86.F2.Prove.Walk
