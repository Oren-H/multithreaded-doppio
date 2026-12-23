import ConLecheX86.Prove.F11.G4.LitShapeHitList
import ConLecheX86.F2.Compose.Bridge.PinLaws

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.LitShapeHitList

open ConLecheX86.Prove.F11.G4.LitShapeHitList (listTyOk_shape listNilTyOk_shape listConsTyOk_shape
  arrayTyOk_eq arrayMkTyOk_shape byteArrayMkTyOk_shape decNs_single decodeLList_single decNs_nil decodeLList_nil)

/-! ## 3. The model's reads at `T.I` -/

variable (T : ConLecheX86.F2.Prove.F11.TierI)

theorem tagOf_pi {s : RState} {h d b : Handle} (hv : s.store.viewE? h = some (.forallE d b)) :
    @tagOf RState T.I h s = .ok (.forallE, s) := by
  simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure]

theorem tagOf_app {s : RState} {h f a : Handle} (hv : s.store.viewE? h = some (.app f a)) :
    @tagOf RState T.I h s = .ok (.app, s) := by
  simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure]

theorem tagOf_const {s : RState} {h n us : Handle} (hv : s.store.viewE? h = some (.const n us)) :
    @tagOf RState T.I h s = .ok (.const, s) := by
  simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure]

theorem tagOf_bvar {s : RState} {h : Handle} {i : Nat} (hv : s.store.viewE? h = some (.bvar i)) :
    @tagOf RState T.I h s = .ok (.bvar, s) := by
  simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure]

theorem view_ok {s : RState} {h : Handle} {v : NodeE} (hv : s.store.viewE? h = some v) :
    @view RState T.I h s = .ok (v, s) := by
  simp only [view, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure]

theorem internL_hit {s : RState} {h : Handle} {v : NodeL} (hwf : s.store.WF) (hv : s.store.viewL? h = some v) :
    @internLNodeF2 RState T.I v s = .ok (h, s) :=
  ConLecheX86.F2.Compose.Bridge.PinLaws.internF2_hit T hwf (ConLecheX86.Link.node?_of_viewL hv)

theorem internE_hit {s : RState} {h : Handle} {v : NodeE} (hwf : s.store.WF) (hv : s.store.viewE? h = some v) :
    @internEF2 RState T.I v s = .ok (h, s) :=
  ConLecheX86.F2.Compose.Bridge.PinLaws.internF2_hit T hwf (ConLecheX86.Link.node?_of_viewE hv)

theorem internLs_hit {s : RState} {h : Handle} {hs : List Handle} (hwf : s.store.WF)
    (hv : s.store.viewLs? h = some hs) : @internLsNodeF2 RState T.I hs s = .ok (h, s) :=
  ConLecheX86.F2.Compose.Bridge.PinLaws.internF2_hit T hwf (ConLecheX86.Link.node?_of_viewLs hv)

theorem sortP_hits {s : RState} (hwf : s.store.WF) {p d : Handle} {P : Name}
    (hp : s.store.decodeN p = some P) (hd : s.store.decodeE d = some (.sort (.succ (.param P)))) :
    ∃ a uh, @internLNodeF2 RState T.I (.param p) s = .ok (a, s) ∧
      @internLNodeF2 RState T.I (.succ a) s = .ok (uh, s) ∧ @internEF2 RState T.I (.sort uh) s = .ok (d, s) ∧
      s.store.decodeL a = some (.param P) ∧ s.store.viewL? a = some (.param p) := by
  obtain ⟨uh, hvd, -, hu⟩ := ConLecheX86.Link.decodeE_sort_inv hd
  obtain ⟨a, hvu, -, ha⟩ := (ConLecheX86.Link.decodeL_inv hu :
    ∃ a, s.store.viewL? uh = some (.succ a) ∧ a < uh ∧ s.store.decodeL a = some (.param P))
  obtain ⟨nh, hva, -, hnh⟩ := (ConLecheX86.Link.decodeL_inv ha :
    ∃ nh, s.store.viewL? a = some (.param nh) ∧ nh < a ∧ s.store.decodeN nh = some P)
  have hnp : nh = p := ConLecheX86.Link.decodeN_inj hwf hnh hp
  rw [hnp] at hva
  exact ⟨a, uh, internL_hit T hwf hva, internL_hit T hwf hvu, internE_hit T hwf hvd, ha, hva⟩

/-- A handle that decodes to `List.{P}` (the constant `listName` at `[param P]`), with `a` the level `param P`: the
guards' interns `[a]` and `listName` hit its two parts. -/
theorem listConst_hits {s : RState} (hwf : s.store.WF) {f a : Handle} {P : Name}
    (ha : s.store.decodeL a = some (.param P))
    (hf : s.store.decodeE f = some (.const listName [.param P])) :
    ∃ lh ush, s.store.viewE? f = some (.const lh ush) ∧ @internLsNodeF2 RState T.I [a] s = .ok (ush, s) ∧
      @internNameF2 RState T.I listName s = .ok (lh, s) := by
  obtain ⟨lh, ush, hvf, -, -, hlh, hush⟩ := ConLecheX86.Link.decodeE_const_inv hf
  obtain ⟨hs, hvs, -, hhs⟩ := ConLecheX86.Link.decodeLs_inv hush
  obtain ⟨h0, rfl, hh0⟩ := decodeLList_single hhs
  have h0a : h0 = a := ConLecheX86.Link.decodeL_inj hwf hh0 ha
  rw [h0a] at hvs
  exact ⟨lh, ush, hvf, internLs_hit T hwf hvs, ConLecheX86.F2.Compose.Bridge.PinLaws.internNameF2_hit T hwf listName hlh⟩

/-- A handle that decodes to the constant `n` at `[param P]`, with `a` the level `param P`: the interns of `[a]` and of
the name `n` hit its two parts. -/
theorem paramConst_hits {s : RState} (hwf : s.store.WF) {f a : Handle} {P n : Name}
    (ha : s.store.decodeL a = some (.param P))
    (hf : s.store.decodeE f = some (.const n [.param P])) :
    ∃ nh ush, s.store.viewE? f = some (.const nh ush) ∧ @internLsNodeF2 RState T.I [a] s = .ok (ush, s) ∧
      @internNameF2 RState T.I n s = .ok (nh, s) := by
  obtain ⟨lh, ush, hvf, -, -, hlh, hush⟩ := ConLecheX86.Link.decodeE_const_inv hf
  obtain ⟨hs, hvs, -, hhs⟩ := ConLecheX86.Link.decodeLs_inv hush
  obtain ⟨h0, rfl, hh0⟩ := decodeLList_single hhs
  have h0a : h0 = a := ConLecheX86.Link.decodeL_inj hwf hh0 ha
  rw [h0a] at hvs
  exact ⟨lh, ush, hvf, internLs_hit T hwf hvs, ConLecheX86.F2.Compose.Bridge.PinLaws.internNameF2_hit T hwf n hlh⟩

/-! ## 5. The guards of `List`, `Array` and `ByteArray.mk` -/

/-- **`List`**: `List.{p} : Type p → Type p`. -/
theorem listTyOkSh_hit {s : RState} {cv : CValH} {v : ConstantVal}
    (hwf : s.store.WF) (hcv : s.store.decCV cv = some v)
    (ht : ConLeche.listTyOk (some (.axiomInfo v)) = true) :
    (@listTyOkShF2 RState T.I (some (.axiomInfo cv))) s = .ok (true, s) := by
  obtain ⟨P, hlv, htv⟩ := listTyOk_shape ht
  obtain ⟨-, hns, hty⟩ := ConLecheX86.Link.decCV_iff.mp hcv
  rw [hlv] at hns
  rw [htv] at hty
  obtain ⟨p, hl, hp⟩ := decNs_single hns
  obtain ⟨cn, clps, cty⟩ := cv
  try simp only at hl hty
  subst hl
  obtain ⟨d, b, hvt, -, -, hd, hb⟩ := ConLecheX86.Link.decodeE_forallE_inv hty
  have hbd : b = d := ConLecheX86.Link.decodeE_inj hwf hb hd
  obtain ⟨a, uh, h1, h2, h3, -, -⟩ := sortP_hits T hwf hp hd
  have h4 := tagOf_pi T hvt
  have h5 := view_ok T hvt
  simp only [listTyOkShF2, CInfoH.toConstantVal, CInfoH.cv, CValH.levelParams, bind, StateT.bind, Except.bind,
    h1, h2, h3, h4, h5, hbd, beq_self_eq_true, Bool.and_self, ↓reduceIte, pure, StateT.pure, Except.pure]

/-- **`List.nil`**: `List.nil.{p} : ∀ (α : Type p), List.{p} α`. -/
theorem listNilTyOkSh_hit {s : RState} {cv : CValH} {v : ConstantVal}
    (hwf : s.store.WF) (hcv : s.store.decCV cv = some v)
    (ht : ConLeche.listNilTyOk (some (.axiomInfo v)) = true) :
    (@listNilTyOkShF2 RState T.I (some (.axiomInfo cv))) s = .ok (true, s) := by
  obtain ⟨P, hlv, htv⟩ := listNilTyOk_shape ht
  obtain ⟨-, hns, hty⟩ := ConLecheX86.Link.decCV_iff.mp hcv
  rw [hlv] at hns
  rw [htv] at hty
  obtain ⟨p, hl, hp⟩ := decNs_single hns
  obtain ⟨cn, clps, cty⟩ := cv
  try simp only at hl hty
  subst hl
  obtain ⟨d, b, hvt, -, -, hd, hb⟩ := ConLecheX86.Link.decodeE_forallE_inv hty
  obtain ⟨a, uh, h1, h2, h3, ha, -⟩ := sortP_hits T hwf hp hd
  obtain ⟨f, x, hvb, -, -, hf, hx⟩ := ConLecheX86.Link.decodeE_app_inv hb
  have hvx := ConLecheX86.Link.decodeE_bvar_inv hx
  obtain ⟨lh, ush, hvf, h4, h5⟩ := listConst_hits T hwf ha hf
  have t1 := tagOf_pi T hvt
  have w1 := view_ok T hvt
  have t2 := tagOf_app T hvb
  have w2 := view_ok T hvb
  have t3 := tagOf_const T hvf
  have w3 := view_ok T hvf
  have t4 := tagOf_bvar T hvx
  have w4 := view_ok T hvx
  simp only [listNilTyOkShF2, CInfoH.toConstantVal, CInfoH.cv, CValH.levelParams, bind, StateT.bind, Except.bind,
    h1, h2, h3, h4, h5, t1, w1, t2, w2, t3, w3, t4, w4, bne_self_eq_false, beq_self_eq_true, Bool.and_self,
    Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure]

/-- **`List.cons`**: `List.cons.{p} : ∀ (α : Type p) (head : α) (tail : List.{p} α), List.{p} α`. -/
theorem listConsTyOkSh_hit {s : RState} {cv : CValH} {v : ConstantVal}
    (hwf : s.store.WF) (hcv : s.store.decCV cv = some v)
    (ht : ConLeche.listConsTyOk (some (.axiomInfo v)) = true) :
    (@listConsTyOkShF2 RState T.I (some (.axiomInfo cv))) s = .ok (true, s) := by
  obtain ⟨P, hlv, htv⟩ := listConsTyOk_shape ht
  obtain ⟨-, hns, hty⟩ := ConLecheX86.Link.decCV_iff.mp hcv
  rw [hlv] at hns
  rw [htv] at hty
  obtain ⟨p, hl, hp⟩ := decNs_single hns
  obtain ⟨cn, clps, cty⟩ := cv
  try simp only at hl hty
  subst hl
  obtain ⟨d1, r1, hvt, -, -, hd1, hr1⟩ := ConLecheX86.Link.decodeE_forallE_inv hty
  obtain ⟨a, uh, h1, h2, h3, ha, -⟩ := sortP_hits T hwf hp hd1
  obtain ⟨d2, r2, hvr1, -, -, hd2, hr2⟩ := ConLecheX86.Link.decodeE_forallE_inv hr1
  have hvd2 := ConLecheX86.Link.decodeE_bvar_inv hd2
  obtain ⟨d3, c3, hvr2, -, -, hd3, hc3⟩ := ConLecheX86.Link.decodeE_forallE_inv hr2
  obtain ⟨f1, x1, hvd3, -, -, hf1, hx1⟩ := ConLecheX86.Link.decodeE_app_inv hd3
  obtain ⟨f2, x2, hvc3, -, -, hf2, hx2⟩ := ConLecheX86.Link.decodeE_app_inv hc3
  have hf21 : f2 = f1 := ConLecheX86.Link.decodeE_inj hwf hf2 hf1
  rw [hf21] at hvc3
  have hvx1 := ConLecheX86.Link.decodeE_bvar_inv hx1
  have hvx2 := ConLecheX86.Link.decodeE_bvar_inv hx2
  obtain ⟨lh, ush, hvf1, h4, h5⟩ := listConst_hits T hwf ha hf1
  have h6 := internE_hit T hwf hvd2
  have h7 := internE_hit T hwf hvx1
  have h8 := internE_hit T hwf hvx2
  have h9 := internE_hit T hwf hvf1
  have h10 := internE_hit T hwf hvd3
  have h11 := internE_hit T hwf hvc3
  have t1 := tagOf_pi T hvt
  have w1 := view_ok T hvt
  have t2 := tagOf_pi T hvr1
  have w2 := view_ok T hvr1
  have t3 := tagOf_pi T hvr2
  have w3 := view_ok T hvr2
  simp only [listConsTyOkShF2, CInfoH.toConstantVal, CInfoH.cv, CValH.levelParams, bind, StateT.bind, Except.bind,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, t1, w1, t2, w2, t3, w3, bne_self_eq_false, beq_self_eq_true,
    Bool.and_self, Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure]

/-- **`Array`**: `Array.{p} : Type p → Type p`, `List`'s guard. -/
theorem arrayTyOkSh_hit {s : RState} {cv : CValH} {v : ConstantVal}
    (hwf : s.store.WF) (hcv : s.store.decCV cv = some v)
    (ht : ConLeche.arrayTyOk (some (.axiomInfo v)) = true) :
    (@arrayTyOkShF2 RState T.I (some (.axiomInfo cv))) s = .ok (true, s) :=
  listTyOkSh_hit T hwf hcv ((arrayTyOk_eq _).symm.trans ht)

/-- **`Array.mk`**: `Array.mk.{p} : ∀ (α : Type p) (toList : List.{p} α), Array.{p} α`. The guard interns the whole
expected type, each node a hit, and compares one handle. -/
theorem arrayMkTyOkSh_hit {s : RState} {cv : CValH} {v : ConstantVal}
    (hwf : s.store.WF) (hcv : s.store.decCV cv = some v)
    (ht : ConLeche.arrayMkTyOk (some (.axiomInfo v)) = true) :
    (@arrayMkTyOkShF2 RState T.I (some (.axiomInfo cv))) s = .ok (true, s) := by
  obtain ⟨P, hlv, htv⟩ := arrayMkTyOk_shape ht
  obtain ⟨-, hns, hty⟩ := ConLecheX86.Link.decCV_iff.mp hcv
  rw [hlv] at hns
  rw [htv] at hty
  obtain ⟨p, hl, hp⟩ := decNs_single hns
  obtain ⟨cn, clps, cty⟩ := cv
  try simp only at hl hty
  subst hl
  obtain ⟨d, r, hvt, -, -, hd, hr⟩ := ConLecheX86.Link.decodeE_forallE_inv hty
  obtain ⟨a, uh, h1, h2, h3, ha, -⟩ := sortP_hits T hwf hp hd
  obtain ⟨dom, cod, hvr, -, -, hdom, hcod⟩ := ConLecheX86.Link.decodeE_forallE_inv hr
  obtain ⟨f1, x1, hvdom, -, -, hf1, hx1⟩ := ConLecheX86.Link.decodeE_app_inv hdom
  obtain ⟨f2, x2, hvcod, -, -, hf2, hx2⟩ := ConLecheX86.Link.decodeE_app_inv hcod
  obtain ⟨lh, ush, hvf1, h4, h5⟩ := paramConst_hits T hwf ha hf1
  obtain ⟨ah, ush2, hvf2, h4', h9⟩ := paramConst_hits T hwf ha hf2
  have hu : ush2 = ush := by
    rw [h4] at h4'
    exact ((Prod.mk.inj (Except.ok.inj h4')).1).symm
  rw [hu] at hvf2
  have h6 := internE_hit T hwf hvf1
  have h7 := internE_hit T hwf (ConLecheX86.Link.decodeE_bvar_inv hx1)
  have h8 := internE_hit T hwf hvdom
  have h10 := internE_hit T hwf hvf2
  have h11 := internE_hit T hwf (ConLecheX86.Link.decodeE_bvar_inv hx2)
  have h12 := internE_hit T hwf hvcod
  have h13 := internE_hit T hwf hvr
  have h14 := internE_hit T hwf hvt
  simp only [arrayMkTyOkShF2, CInfoH.toConstantVal, CInfoH.cv, CValH.levelParams, bind, StateT.bind, Except.bind,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, beq_self_eq_true, pure, StateT.pure, Except.pure]

/-- **`ByteArray.mk`**: `ByteArray.mk : Array.{0} UInt8 → ByteArray` (no level parameters; the guard interns `0`, `[0]`,
`Array`, `Array.{0}`, `UInt8`, `[]`, `UInt8`'s constant, the domain, `ByteArray` and its constant, and the arrow). -/
theorem byteArrayMkTyOkSh_hit {s : RState} {cv : CValH} {v : ConstantVal}
    (hwf : s.store.WF) (hcv : s.store.decCV cv = some v)
    (ht : ConLeche.byteArrayMkTyOk (some (.axiomInfo v)) = true) :
    (@byteArrayMkTyOkShF2 RState T.I (some (.axiomInfo cv))) s = .ok (true, s) := by
  obtain ⟨hlv, htv⟩ := byteArrayMkTyOk_shape ht
  obtain ⟨-, hns, hty⟩ := ConLecheX86.Link.decCV_iff.mp hcv
  rw [hlv] at hns
  rw [htv] at hty
  have hl := decNs_nil hns
  obtain ⟨cn, clps, cty⟩ := cv
  try simp only at hl hty
  subst hl
  obtain ⟨d, b, hvt, -, -, hd, hb⟩ := ConLecheX86.Link.decodeE_forallE_inv hty
  obtain ⟨f, x, hvd, -, -, hf, hx⟩ := ConLecheX86.Link.decodeE_app_inv hd
  obtain ⟨lh, zsh, hvf, -, -, hlh, hzs⟩ := ConLecheX86.Link.decodeE_const_inv hf
  obtain ⟨hs, hvzs, -, hhs⟩ := ConLecheX86.Link.decodeLs_inv hzs
  obtain ⟨h0, rfl, hh0⟩ := decodeLList_single hhs
  have hv0 : s.store.viewL? h0 = some .zero := ConLecheX86.Link.decodeL_inv hh0
  obtain ⟨chh, us0, hvx, -, -, hch, hus0⟩ := ConLecheX86.Link.decodeE_const_inv hx
  obtain ⟨hs0, hvus0, -, hhs0⟩ := ConLecheX86.Link.decodeLs_inv hus0
  have e0 := decodeLList_nil hhs0
  rw [e0] at hvus0
  obtain ⟨sh, us1, hvb, -, -, hsh, hus1⟩ := ConLecheX86.Link.decodeE_const_inv hb
  have e1 : us1 = us0 := ConLecheX86.Link.decodeLs_inj hwf hus1 hus0
  rw [e1] at hvb
  have h1 := internL_hit T hwf hv0
  have h2 := internLs_hit T hwf hvzs
  have h3 := ConLecheX86.F2.Compose.Bridge.PinLaws.internNameF2_hit T hwf arrayName hlh
  have h4 := internE_hit T hwf hvf
  have h5 := ConLecheX86.F2.Compose.Bridge.PinLaws.internNameF2_hit T hwf uint8Name hch
  have h6 := internLs_hit T hwf hvus0
  have h7 := internE_hit T hwf hvx
  have h8 := internE_hit T hwf hvd
  have h9 := ConLecheX86.F2.Compose.Bridge.PinLaws.internNameF2_hit T hwf byteArrayName hsh
  have h10 := internE_hit T hwf hvb
  have h11 := internE_hit T hwf hvt
  simp only [byteArrayMkTyOkShF2, zeroLevelF2, constEShF2, pinEmptyLevelsF2, CInfoH.toConstantVal, CInfoH.cv,
    CValH.levelParams, List.isEmpty_nil, bind, StateT.bind, Except.bind, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, beq_self_eq_true, Bool.and_self, pure, StateT.pure, Except.pure]

end ConLecheX86.F2.Prove.F11.G4.LitShapeHitList
