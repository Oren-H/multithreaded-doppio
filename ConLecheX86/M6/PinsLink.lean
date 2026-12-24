-- Follows con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE) in part.
-- Holds text of con-agua (https://github.com/leanprover/con-agua, commit 1dece27ea7fc; Apache License 2.0: LICENSES/con-agua-LICENSE), changed.
module
public import ConLecheX86.M6.Pins
public import ConLecheX86.M1.Link

public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Pins

/-- **The pin invariant**: the view from the cursor on is the rest of the pin view after the parsed
variants; every parsed variant decodes, in the store, to the element of the pin view at its index (so there
are at most as many as the view has). -/
def PinInv (st : Store) (ps : PinSt) : Prop :=
  pinsFrom ps.buf ps.next = (pinsOfBuf ps.buf).drop ps.parsed.size ∧
    ps.parsed.size ≤ (pinsOfBuf ps.buf).length ∧
    ∀ (i : Nat) (hi : i < ps.parsed.size), decSet st ps.parsed[i] = (pinsOfBuf ps.buf)[i]?

/-- The pin state of `pnInit` meets the invariant at every store. -/
theorem pnInit_inv (st : Store) (buf : ByteArray) : PinInv st (pnInit buf) := by
  refine ⟨by simp [pnInit, pinsOfBuf], Nat.zero_le _, fun i hi => ?_⟩
  exact absurd hi (Nat.not_lt_zero _)

/-- A list of decodes is kept when the store grows. -/
theorem mapM_decodeE_ext {st st' : Store} (hx : Ext st st') :
    ∀ {hs : List Handle} {es : List Expr}, hs.mapM st.decodeE = some es → hs.mapM st'.decodeE = some es
  | [], es, h => by simpa using h
  | h :: hs, es, hm => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hm ⊢
    obtain ⟨e, he, es', hes, rfl⟩ := hm
    exact ⟨e, decodeE_ext hx he, es', mapM_decodeE_ext hx hes, rfl⟩

/-- A `mapM` in `Option` is kept when every element's result is kept. -/
theorem mapM_some_mono {α β : Type} {f g : α → Option β} (hfg : ∀ a b, f a = some b → g a = some b) :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → l.mapM g = some r
  | [], r, h => by simpa using h
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨b, hb, r', hr, rfl⟩ := h
    exact ⟨b, hfg _ _ hb, r', mapM_some_mono hfg hr, rfl⟩

/-- A `mapM` in `Option` keeps the length. -/
theorem pins_mapM_some_length {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → r.length = l.length
  | [], r, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, -, r', hr, rfl⟩ := h
    simp only [List.length_cons, pins_mapM_some_length hr]

/-- The decode of a type pin is kept when the store grows. -/
theorem decTP_ext {st st' : Store} (hx : Ext st st') :
    ∀ (ne : Handle × Handle) (c : Name × Expr),
      (match ne with | (n, e) => opt2 Prod.mk (st.decodeN n) (st.decodeE e)) = some c →
      (match ne with | (n, e) => opt2 Prod.mk (st'.decodeN n) (st'.decodeE e)) = some c
  | (n, e), c, hc => by
    obtain ⟨a, b, ha, hb, rfl⟩ := opt2_eq_some.1 hc
    exact opt2_eq_some.2 ⟨a, b, decodeN_ext hx ha, decodeE_ext hx hb, rfl⟩

/-- **The decode of a variant is kept when the store grows.** -/
theorem decSet_ext {st st' : Store} (hx : Ext st st') {p : PinSetH} {x : NatOpPinSet}
    (h : decSet st p = some x) : decSet st' p = some x := by
  unfold decSet at h ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨tc, htc, pins, hpins, proofs, hproofs, tps, htps, hm⟩ := h
  exact ⟨tc, decodeS_ext hx htc, pins, mapM_decodeE_ext hx hpins, proofs,
    mapM_some_mono (fun _ _ => mapM_decodeE_ext hx) hproofs, tps,
    mapM_some_mono (fun _ _ => mapM_some_mono (decTP_ext hx)) htps, hm⟩

/-- **The invariant is kept when the store grows** (every step of the checker other than `pnVariant`). -/
theorem pinInv_ext {st st' : Store} (hx : Ext st st') {ps : PinSt} (h : PinInv st ps) : PinInv st' ps := by
  obtain ⟨hs, hle, hd⟩ := h
  refine ⟨hs, hle, fun i hi => ?_⟩
  have hd' := hd i hi
  have hlt : i < (pinsOfBuf ps.buf).length := Nat.lt_of_lt_of_le hi hle
  obtain ⟨x, hx'⟩ : ∃ x, (pinsOfBuf ps.buf)[i]? = some x := ⟨_, List.getElem?_eq_getElem hlt⟩
  rw [hx'] at hd' ⊢
  exact decSet_ext hx hd'

/-- **`pnVariant` keeps the buffer.** -/
theorem pnVariant_buf {anonH lzH k : Nat} {st st' : Store} {ps ps' : PinSt} {r : Option PinSetH}
    (h : pnVariant anonH lzH k st ps = .ok (r, st', ps')) : ps'.buf = ps.buf := by
  unfold pnVariant at h
  repeat' (first | (cases h; done) | (cases h; rfl) | split at h)

/-- The hypotheses on the two inline handles (from `bi_init`'s `WKOK`). -/
structure InlineOK (st : Store) (anonH lzH : Handle) : Prop where
  anon : st.decodeN anonH = some .anonymous
  lzero : st.decodeL lzH = some .zero
  /-- no variable of the core is open -/
  ctx : st.ctx = []

/-- `InlineOK` is kept when the store grows. -/
theorem InlineOK.ext {st st' : Store} (hx : Ext st st') {a l : Handle} (h : InlineOK st a l) :
    InlineOK st' a l :=
  ⟨decodeN_ext hx h.anon, decodeL_ext hx h.lzero, hx.ctx.trans h.ctx⟩

/-! ### The build monad `SB` (a state over the store, with a give-up) -/

theorem sb_bind_eq_some {α β : Type} {x : SB α} {f : α → SB β} {st st' : Store} {b : β} :
    (x >>= f) st = some (b, st') ↔ ∃ a st1, x st = some (a, st1) ∧ f a st1 = some (b, st') := by
  change StateT.bind x f st = _ ↔ _
  unfold StateT.bind
  cases hx : x st with
  | none => simp
  | some p =>
    obtain ⟨a, s⟩ := p
    simp only
    exact ⟨fun h => ⟨a, s, rfl, h⟩, fun ⟨a1, s1, he, h⟩ => by cases he; exact h⟩

theorem sb_pure_eq_some {α : Type} {a b : α} {st st' : Store} :
    (pure a : SB α) st = some (b, st') ↔ a = b ∧ st = st' := by
  change some (a, st) = some (b, st') ↔ _
  simp

theorem need_eq_some {α : Type} {o : Option α} {a : α} {st st' : Store} :
    need o st = some (a, st') ↔ o = some a ∧ st' = st := by
  cases o with
  | none => simp [need]
  | some x =>
    simp only [need, Option.some.injEq]
    rw [sb_pure_eq_some]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩

theorem lift_apply {α : Type} (f : Store → Option (α × Store)) (st : Store) : lift f st = f st := rfl

/-- `mapM` in `SB`: elementwise specs give the `mapM` of the value side and a decode of the results that
holds in the final store. `I`: an invariant of the store (kept by each step); `D`: a decode, kept when the
store grows. -/
theorem sb_mapM_spec {α β γ : Type} {I : Store → Prop} {D : Store → β → Option γ}
    {f : α → SB β} {g : α → Option γ}
    (hD : ∀ {st st' : Store} {b : β} {c : γ}, Ext st st' → D st b = some c → D st' b = some c)
    (hf : ∀ {a : α} {st st' : Store} {b : β}, I st → f a st = some (b, st') →
      I st' ∧ Ext st st' ∧ ∃ c, g a = some c ∧ D st' b = some c) :
    ∀ {l : List α} {st st' : Store} {bs : List β}, I st → l.mapM f st = some (bs, st') →
      I st' ∧ Ext st st' ∧ ∃ cs, l.mapM g = some cs ∧ bs.mapM (D st') = some cs
  | [], st, st', bs, hI, h => by
    rw [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := sb_pure_eq_some.1 h
    exact ⟨hI, Ext.refl _, [], rfl, rfl⟩
  | a :: l, st, st', bs, hI, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, st1, h1, h2⟩ := sb_bind_eq_some.1 h
    obtain ⟨bs', st2, h3, h4⟩ := sb_bind_eq_some.1 h2
    obtain ⟨rfl, rfl⟩ := sb_pure_eq_some.1 h4
    obtain ⟨hI1, hx1, c, hc, hd1⟩ := hf hI h1
    obtain ⟨hI2, hx2, cs, hcs, hd2⟩ := sb_mapM_spec (I := I) (D := D) (f := f) (g := g) hD hf hI1 h3
    refine ⟨hI2, hx1.trans hx2, c :: cs, ?_, ?_⟩
    · simp only [List.mapM_cons, hc, hcs, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    · simp only [List.mapM_cons, hD hx2 hd1, hd2, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]

/-! ### The handle table and the value table -/

/-- A handle entry and a value entry agree in a store: same sort, and the handle decodes to the value. -/
def VRel (st : Store) : HVal → PVal → Prop
  | .n h, .n x => st.decodeN h = some x
  | .l h, .l x => st.decodeL h = some x
  | .e h, .e x => st.decodeE h = some x
  | _, _ => False

theorem vrel_ext {st st' : Store} (hx : Ext st st') {v : HVal} {w : PVal} (h : VRel st v w) :
    VRel st' v w := by
  cases v <;> cases w <;> simp only [VRel] at h ⊢
  · exact decodeN_ext hx h
  · exact decodeL_ext hx h
  · exact decodeE_ext hx h

/-- The handle table and the value table agree entry by entry. -/
def TRel (st : Store) (tH : Array HVal) (tE : Array PVal) : Prop :=
  tH.size = tE.size ∧ ∀ (i : Nat) (v : HVal), tH[i]? = some v → ∃ w, tE[i]? = some w ∧ VRel st v w

theorem trel_empty (st : Store) : TRel st #[] #[] :=
  ⟨rfl, fun i v h => by simp at h⟩

theorem trel_ext {st st' : Store} (hx : Ext st st') {tH : Array HVal} {tE : Array PVal}
    (h : TRel st tH tE) : TRel st' tH tE :=
  ⟨h.1, fun i v hv => (h.2 i v hv).elim fun w ⟨hw, hr⟩ => ⟨w, hw, vrel_ext hx hr⟩⟩

theorem trel_push {st : Store} {tH : Array HVal} {tE : Array PVal} {v : HVal} {w : PVal}
    (h : TRel st tH tE) (hr : VRel st v w) : TRel st (tH.push v) (tE.push w) := by
  refine ⟨by simp only [Array.size_push, h.1], fun i u hu => ?_⟩
  rw [Array.getElem?_push] at hu
  rw [Array.getElem?_push]
  split at hu <;> split
  · cases hu; exact ⟨w, rfl, hr⟩
  · next hi hi' => exact absurd (hi.trans h.1) hi'
  · next hi hi' => exact absurd (hi'.trans h.1.symm) hi
  · exact h.2 i u hu

theorem getNH_rel {st : Store} {anonH lzH : Handle} {tH : Array HVal} {tE : Array PVal}
    (hT : TRel st tH tE) (hin : InlineOK st anonH lzH) {p : PRef} {h : Handle}
    (hg : getNH anonH tH p = some h) : ∃ x, getN tE p = some x ∧ st.decodeN h = some x := by
  cases p with
  | anon => simp only [getNH, Option.some.injEq] at hg; subst hg; exact ⟨_, rfl, hin.anon⟩
  | lzero => simp [getNH] at hg
  | idx i =>
    simp only [getNH] at hg
    split at hg
    · next x hx =>
      cases hg
      obtain ⟨w, hw, hr⟩ := hT.2 i _ hx
      cases w <;> simp only [VRel] at hr
      exact ⟨_, by simp [getN, hw], hr⟩
    · cases hg

theorem getLH_rel {st : Store} {anonH lzH : Handle} {tH : Array HVal} {tE : Array PVal}
    (hT : TRel st tH tE) (hin : InlineOK st anonH lzH) {p : PRef} {h : Handle}
    (hg : getLH lzH tH p = some h) : ∃ x, getL tE p = some x ∧ st.decodeL h = some x := by
  cases p with
  | lzero => simp only [getLH, Option.some.injEq] at hg; subst hg; exact ⟨_, rfl, hin.lzero⟩
  | anon => simp [getLH] at hg
  | idx i =>
    simp only [getLH] at hg
    split at hg
    · next x hx =>
      cases hg
      obtain ⟨w, hw, hr⟩ := hT.2 i _ hx
      cases w <;> simp only [VRel] at hr
      exact ⟨_, by simp [getL, hw], hr⟩
    · cases hg

theorem getEH_rel {st : Store} {tH : Array HVal} {tE : Array PVal}
    (hT : TRel st tH tE) {p : PRef} {h : Handle}
    (hg : getEH tH p = some h) : ∃ x, getE tE p = some x ∧ st.decodeE h = some x := by
  cases p with
  | lzero => simp [getEH] at hg
  | anon => simp [getEH] at hg
  | idx i =>
    simp only [getEH] at hg
    split at hg
    · next x hx =>
      cases hg
      obtain ⟨w, hw, hr⟩ := hT.2 i _ hx
      cases w <;> simp only [VRel] at hr
      exact ⟨_, by simp [getE, hw], hr⟩
    · cases hg

theorem mapM_getLH_rel {st : Store} {anonH lzH : Handle} {tH : Array HVal} {tE : Array PVal}
    (hT : TRel st tH tE) (hin : InlineOK st anonH lzH) :
    ∀ {us : List PRef} {hus : List Handle}, us.mapM (getLH lzH tH) = some hus →
      ∃ ls, us.mapM (getL tE) = some ls ∧ st.decodeLList hus = some ls
  | [], hus, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, rfl⟩
  | u :: us, hus, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨hu, hhu, hus', hhus, rfl⟩ := h
    obtain ⟨l, hl, hdl⟩ := getLH_rel hT hin hhu
    obtain ⟨ls, hls, hdls⟩ := mapM_getLH_rel hT hin hhus
    refine ⟨l :: ls, ?_, ?_⟩
    · simp only [List.mapM_cons, hl, hls, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    · simp only [decodeLList, hdl, hdls, opt2]

/-- **One entry interned** agrees with the entry's value. -/
theorem entH_spec {anonH lzH : Handle} {st st' : Store} {tH : Array HVal} {tE : Array PVal}
    {en : PEnt} {v : HVal}
    (hwf : st.WF) (hin : InlineOK st anonH lzH) (hT : TRel st tH tE)
    (h : entH anonH lzH tH en st = some (v, st')) :
    st'.WF ∧ Ext st st' ∧ ∃ w, entE tE en = some w ∧ VRel st' v w := by
  cases en with
  | ns p s =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hp, _, ⟨hgp, rfl⟩, hs, st2, h2, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dp⟩ := getNH_rel hT hin hgp
    obtain ⟨w2, x2, ds⟩ := internS_spec hwf h2
    obtain ⟨w3, x3, d3⟩ := mkNStr_spec w2 (decodeN_ext x2 dp) ds h3
    exact ⟨w3, x2.trans x3, .n (.str x s), by simp only [entE, hx, Option.map_some], d3⟩
  | nn p i =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hp, _, ⟨hgp, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dp⟩ := getNH_rel hT hin hgp
    obtain ⟨w3, x3, d3⟩ := mkNNum_spec hwf dp h3
    exact ⟨w3, x3, .n (.num x i), by simp only [entE, hx, Option.map_some], d3⟩
  | ls u =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hu, _, ⟨hgu, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, du⟩ := getLH_rel hT hin hgu
    obtain ⟨w3, x3, d3⟩ := mkLSucc_spec hwf du h3
    exact ⟨w3, x3, .l (.succ x), by simp only [entE, hx, Option.map_some], d3⟩
  | lM u v =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hu, _, ⟨hgu, rfl⟩, hv, _, ⟨hgv, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, du⟩ := getLH_rel hT hin hgu
    obtain ⟨y, hy, dv⟩ := getLH_rel hT hin hgv
    obtain ⟨w3, x3, d3⟩ := mkLMax_spec hwf du dv h3
    exact ⟨w3, x3, .l (.max x y), by simp only [entE, hx, hy, opt2], d3⟩
  | lI u v =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hu, _, ⟨hgu, rfl⟩, hv, _, ⟨hgv, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, du⟩ := getLH_rel hT hin hgu
    obtain ⟨y, hy, dv⟩ := getLH_rel hT hin hgv
    obtain ⟨w3, x3, d3⟩ := mkLIMax_spec hwf du dv h3
    exact ⟨w3, x3, .l (.imax x y), by simp only [entE, hx, hy, opt2], d3⟩
  | lp n =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hn', _, ⟨hgn, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dn⟩ := getNH_rel hT hin hgn
    obtain ⟨w3, x3, d3⟩ := mkLParam_spec hwf dn h3
    exact ⟨w3, x3, .l (.param x), by simp only [entE, hx, Option.map_some], d3⟩
  | b i =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, lift_apply] at h
    obtain ⟨hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨w3, x3, d3⟩ := mkBVar_spec hwf h3
    exact ⟨w3, x3, .e (.bvar i), rfl, d3⟩
  | f i ty =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨ht, _, ⟨hgt, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dt⟩ := getEH_rel hT hgt
    obtain ⟨w3, x3, d3⟩ := mkFVar_spec hin.ctx hwf dt h3
    exact ⟨w3, x3, .e (.fvar i x), by simp only [entE, hx, Option.map_some], d3⟩
  | s u =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hu, _, ⟨hgu, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, du⟩ := getLH_rel hT hin hgu
    obtain ⟨w3, x3, d3⟩ := mkSort_spec hwf du h3
    exact ⟨w3, x3, .e (.sort x), by simp only [entE, hx, Option.map_some], d3⟩
  | c n us =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hn', _, ⟨hgn, rfl⟩, hus, _, ⟨hgus, rfl⟩, hl, st2, h2, hc, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dn⟩ := getNH_rel hT hin hgn
    obtain ⟨ls, hls, dls⟩ := mapM_getLH_rel hT hin hgus
    obtain ⟨w2, x2, d2⟩ := internLs_spec hwf dls h2
    obtain ⟨w3, x3, d3⟩ := mkConst_spec w2 (decodeN_ext x2 dn) d2 h3
    exact ⟨w3, x2.trans x3, .e (.const x ls), by simp only [entE, hx, hls, opt2], d3⟩
  | a f a' =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hf, _, ⟨hgf, rfl⟩, ha, _, ⟨hga, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, df⟩ := getEH_rel hT hgf
    obtain ⟨y, hy, da⟩ := getEH_rel hT hga
    obtain ⟨w3, x3, d3⟩ := mkApp_spec hwf df da h3
    exact ⟨w3, x3, .e (.app x y), by simp only [entE, hx, hy, opt2], d3⟩
  | lam ty b =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨ht, _, ⟨hgt, rfl⟩, hb, _, ⟨hgb, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dt⟩ := getEH_rel hT hgt
    obtain ⟨y, hy, db⟩ := getEH_rel hT hgb
    obtain ⟨w3, x3, d3⟩ := mkLam_spec hwf dt db h3
    exact ⟨w3, x3, .e (.lam x y), by simp only [entE, hx, hy, opt2], d3⟩
  | fa ty b =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨ht, _, ⟨hgt, rfl⟩, hb, _, ⟨hgb, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dt⟩ := getEH_rel hT hgt
    obtain ⟨y, hy, db⟩ := getEH_rel hT hgb
    obtain ⟨w3, x3, d3⟩ := mkForallE_spec hwf dt db h3
    exact ⟨w3, x3, .e (.forallE x y), by simp only [entE, hx, hy, opt2], d3⟩
  | le ty v b =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨ht, _, ⟨hgt, rfl⟩, hv, _, ⟨hgv, rfl⟩, hb, _, ⟨hgb, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dt⟩ := getEH_rel hT hgt
    obtain ⟨y, hy, dv⟩ := getEH_rel hT hgv
    obtain ⟨z, hz, db⟩ := getEH_rel hT hgb
    obtain ⟨w3, x3, d3⟩ := mkLetE_spec hwf dt dv db h3
    exact ⟨w3, x3, .e (.letE x y z), by simp only [entE, hx, hy, hz, opt3], d3⟩
  | ln v =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, lift_apply] at h
    obtain ⟨hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨w3, x3, d3⟩ := mkNatLit_spec hwf h3
    exact ⟨w3, x3, .e (.lit (.natVal v)), rfl, d3⟩
  | lstr s =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, lift_apply] at h
    obtain ⟨hs, st2, h2, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨w2, x2, ds⟩ := internS_spec hwf h2
    obtain ⟨w3, x3, d3⟩ := mkStrLit_spec w2 ds h3
    exact ⟨w3, x2.trans x3, .e (.lit (.strVal s)), rfl, d3⟩
  | p sn i e =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hs, _, ⟨hgs, rfl⟩, he, _, ⟨hge, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, ds⟩ := getNH_rel hT hin hgs
    obtain ⟨y, hy, de⟩ := getEH_rel hT hge
    obtain ⟨w3, x3, d3⟩ := mkProj_spec hwf ds de h3
    exact ⟨w3, x3, .e (.proj x i y), by simp only [entE, hx, hy, opt2], d3⟩

/-- The table of a blob's handles agrees with the table of its values. -/
theorem tabH_spec {anonH lzH : Handle} :
    ∀ {es : List PEnt} {tH : Array HVal} {tE : Array PVal} {st st' : Store} {tH' : Array HVal},
      st.WF → InlineOK st anonH lzH → TRel st tH tE → tabH anonH lzH tH es st = some (tH', st') →
      st'.WF ∧ Ext st st' ∧ ∃ tE', tabE tE es = some tE' ∧ TRel st' tH' tE'
  | [], tH, tE, st, st', tH', hwf, _, hT, h => by
    rw [tabH] at h
    obtain ⟨rfl, rfl⟩ := sb_pure_eq_some.1 h
    exact ⟨hwf, Ext.refl _, tE, rfl, hT⟩
  | en :: es, tH, tE, st, st', tH', hwf, hin, hT, h => by
    rw [tabH] at h
    obtain ⟨v, st1, h1, h2⟩ := sb_bind_eq_some.1 h
    obtain ⟨w1, x1, w, hw, hv⟩ := entH_spec hwf hin hT h1
    obtain ⟨w2, x2, tE', htE, hT'⟩ := tabH_spec w1 (hin.ext x1) (trel_push (trel_ext x1 hT) hv) h2
    refine ⟨w2, x1.trans x2, tE', ?_, hT'⟩
    rw [tabE]
    simp only [hw, Option.bind_eq_bind, Option.bind_some, htE]

/-- **A blob interned decodes to the blob's value.** -/
theorem blobH_spec {anonH lzH : Handle} {st st' : Store} {bl : PBlob} {h : Handle}
    (hwf : st.WF) (hin : InlineOK st anonH lzH) (hb : blobH anonH lzH bl st = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ ∃ e, blobE bl = some e ∧ st'.decodeE h = some e := by
  unfold blobH at hb
  obtain ⟨tH, st1, h1, h2⟩ := sb_bind_eq_some.1 hb
  obtain ⟨hg, rfl⟩ := need_eq_some.1 h2
  obtain ⟨w1, x1, tE, htE, hT⟩ := tabH_spec hwf hin (trel_empty st) h1
  obtain ⟨e, he, hd⟩ := getEH_rel hT hg
  refine ⟨w1, x1, e, ?_, hd⟩
  unfold blobE
  simp only [htE, he, Option.bind_eq_bind, Option.bind_some]

/-- `blobH_spec` in the form of `sb_mapM_spec`'s invariant (`WF` and the two inline handles). -/
theorem blobH_specI {anonH lzH : Handle} {st st' : Store} {bl : PBlob} {h : Handle}
    (hI : st.WF ∧ InlineOK st anonH lzH) (hb : blobH anonH lzH bl st = some (h, st')) :
    (st'.WF ∧ InlineOK st' anonH lzH) ∧ Ext st st' ∧
      ∃ e, blobE bl = some e ∧ st'.decodeE h = some e := by
  obtain ⟨w, x, e, he, hd⟩ := blobH_spec hI.1 hI.2 hb
  exact ⟨⟨w, hI.2.ext x⟩, x, e, he, hd⟩

/-- A list of exactly eleven elements. -/
theorem length_eq_eleven {α : Type} {l : List α} (h : l.length = 11) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10, l = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] := by
  match l, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10], _ =>
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, rfl⟩

/-- `mkSet` builds a pin set from lists of eleven. -/
theorem mkSet_some {tc : String} {pins : List Expr} {proofs : List (List Expr)}
    {tps : List (List (Name × Expr))} (h1 : pins.length = 11) (h2 : proofs.length = 11)
    (h3 : tps.length = 11) : ∃ x, mkSet tc pins proofs tps = some x := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := length_eq_eleven h1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := length_eq_eleven h2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := length_eq_eleven h3
  exact ⟨_, rfl⟩

/-! ### One operation, then the variant (file order, then the fields picked) -/

/-- An operation object's values (proof side): its pin, its proofs, its type pins. -/
def opE (o : POp) : Option (Expr × List Expr × List (Name × Expr)) := do
  let pin ← blobE o.pin
  let proofs ← o.proofs.mapM blobE
  let tps ← o.typePins.mapM fun (sb : String × PBlob) => match sb with
    | (s, bl) => opt2 Prod.mk (nameOfStr s) (blobE bl)
  pure (pin, proofs, tps)

/-- An operation object on handles, decoded (proof side). -/
def decOp (st : Store) (r : OpH) : Option (Expr × List Expr × List (Name × Expr)) := do
  let pin ← st.decodeE r.pin
  let proofs ← r.proofs.mapM st.decodeE
  let tps ← r.typePins.mapM fun (ne : Handle × Handle) => match ne with
    | (n, e) => opt2 Prod.mk (st.decodeN n) (st.decodeE e)
  pure (pin, proofs, tps)

theorem decOp_ext {st st' : Store} (hx : Ext st st') {r : OpH} {v : Expr × List Expr × List (Name × Expr)}
    (h : decOp st r = some v) : decOp st' r = some v := by
  unfold decOp at h ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨a, ha, b, hb, c, hc, hv⟩ := h
  exact ⟨a, decodeE_ext hx ha, b, mapM_decodeE_ext hx hb, c, mapM_some_mono (decTP_ext hx) hc, hv⟩

/-- **One operation interned decodes to its values**, keeps its name (in the form `sb_mapM_spec` takes). -/
theorem opH_specI {anonH lzH : Handle} {o : POp} {st st' : Store} {r : OpH}
    (hI : st.WF ∧ InlineOK st anonH lzH) (hr : opH anonH lzH o st = some (r, st')) :
    (st'.WF ∧ InlineOK st' anonH lzH) ∧ Ext st st' ∧
      ∃ c, (opE o).map (o.op, ·) = some c ∧ (decOp st' r).map (r.op, ·) = some c := by
  unfold opH at hr
  obtain ⟨u, st0, h0, hr1⟩ := sb_bind_eq_some.1 hr
  obtain ⟨-, rfl⟩ := need_eq_some.1 h0
  obtain ⟨pin, st1, h1, hr2⟩ := sb_bind_eq_some.1 hr1
  obtain ⟨proofs, st2, h2, hr3⟩ := sb_bind_eq_some.1 hr2
  obtain ⟨tps, st3, h3, hr4⟩ := sb_bind_eq_some.1 hr3
  obtain ⟨rfl, rfl⟩ := sb_pure_eq_some.1 hr4
  obtain ⟨⟨w1, hin1⟩, x1, pinE, hpinE, d1⟩ := blobH_specI hI h1
  obtain ⟨⟨w2, hin2⟩, x2, proofsE, hproofsE, d2⟩ :=
    sb_mapM_spec (I := fun s => s.WF ∧ InlineOK s anonH lzH) (D := Store.decodeE)
      (f := blobH anonH lzH) (g := blobE)
      (fun hx hd => decodeE_ext hx hd) (fun hI' hb' => blobH_specI hI' hb') ⟨w1, hin1⟩ h2
  obtain ⟨⟨w3, hin3⟩, x3, tpsE, htpsE, d3⟩ :=
    sb_mapM_spec (I := fun s => s.WF ∧ InlineOK s anonH lzH)
      (D := fun (s : Store) (ne : Handle × Handle) => match ne with
        | (n, e) => opt2 Prod.mk (s.decodeN n) (s.decodeE e))
      (g := fun (sb : String × PBlob) => match sb with | (s, bl) => opt2 Prod.mk (nameOfStr s) (blobE bl))
      (fun hx hd => decTP_ext hx _ _ hd)
      (by
        intro sb s1 s2 r1 hI1 hr1
        obtain ⟨str, bl⟩ := sb
        simp only [sb_bind_eq_some, sb_pure_eq_some, need_eq_some, nameH, lift_apply] at hr1
        obtain ⟨n, _, ⟨hn, rfl⟩, hnh, s3, h5, hb, s4, h6, rfl, rfl⟩ := hr1
        obtain ⟨w5, x5, d5⟩ := encodeN_spec hI1.1 h5
        obtain ⟨⟨w6, hin6⟩, x6, e, he, d6⟩ := blobH_specI ⟨w5, hI1.2.ext x5⟩ h6
        exact ⟨⟨w6, hin6⟩, x5.trans x6, (n, e), by simp only [hn, he, opt2],
          by simp only [decodeN_ext x6 d5, d6, opt2]⟩)
      ⟨w2, hin2⟩ h3
  refine ⟨⟨w3, hin3⟩, x1.trans (x2.trans x3), (o.op, (pinE, proofsE, tpsE)), ?_, ?_⟩
  · unfold opE
    simp only [hpinE, hproofsE, htpsE, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.map_some]
  · unfold decOp
    simp only [decodeE_ext (x2.trans x3) d1, mapM_decodeE_ext x3 d2, d3, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def, Option.map_some]

/-- A `mapM` in `Option` gives a result for every member. -/
theorem mapM_some_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β} {a : α}, l.mapM f = some r → a ∈ l → ∃ b, f a = some b
  | [], r, a, _, ha => by cases ha
  | x :: l, r, a, h, ha => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, r', hr, rfl⟩ := h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b, hb⟩
    · exact mapM_some_mem hr ha

/-- **`find?` by a key through a `mapM` that keeps the key.** -/
theorem mapM_find? {α γ : Type} {f : α → Option (String × γ)} {key : α → String}
    (hk : ∀ a c, f a = some c → c.1 = key a) (n : String) :
    ∀ {l : List α} {cs : List (String × γ)}, l.mapM f = some cs →
      (l.find? (fun a => key a == n)).bind f = cs.find? (fun c => c.1 == n)
  | [], cs, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | a :: l, cs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨c, hc, cs', hcs, rfl⟩ := h
    have hca := hk a c hc
    simp only [List.find?_cons, hca]
    split
    · simp [hc]
    · exact mapM_find? hk n hcs

/-- The picked operation of a field name: the dump's first operation of that name, with the same values. -/
theorem pick_spec {anonH lzH : Handle} {d : PDump} {hs : List OpH} {st : Store}
    {cs : List (String × (Expr × List Expr × List (Name × Expr)))}
    (hE : d.ops.mapM (fun o => (opE o).map (o.op, ·)) = some cs)
    (hD : hs.mapM (fun r => (decOp st r).map (r.op, ·)) = some cs) {n : String} {r : OpH}
    (hr : hs.find? (·.op == n) = some r) :
    ∃ o v, findOp d n = some o ∧ opE o = some v ∧ decOp st r = some v := by
  have e1 := mapM_find? (f := fun o => (opE o).map (o.op, ·)) (key := POp.op)
    (fun a c h => by
      cases hh : opE a with
      | none => rw [hh] at h; cases h
      | some v => rw [hh] at h; cases h; rfl) n hE
  have e2 := mapM_find? (f := fun r => (decOp st r).map (r.op, ·)) (key := OpH.op)
    (fun a c h => by
      cases hh : decOp st a with
      | none => rw [hh] at h; cases h
      | some v => rw [hh] at h; cases h; rfl) n hD
  rw [← e1] at e2
  have hrm : r ∈ hs := List.mem_of_find?_eq_some hr
  obtain ⟨c, hc⟩ := mapM_some_mem hD hrm
  have hfind : (hs.find? (fun a => a.op == n)) = some r := hr
  rw [hfind, Option.bind_some, hc] at e2
  cases ho : d.ops.find? (fun a => a.op == n) with
  | none => rw [ho] at e2; cases e2
  | some o =>
    rw [ho, Option.bind_some] at e2
    cases hv : opE o with
    | none => rw [hv] at e2; cases e2
    | some v =>
      rw [hv] at e2
      cases hw : decOp st r with
      | none => rw [hw] at hc; cases hc
      | some w =>
        rw [hw] at hc
        simp only [Option.map_some, Option.some.injEq] at hc e2
        subst hc
        refine ⟨o, v, ho, hv, ?_⟩
        have := congrArg Prod.snd e2
        simp only at this
        rw [this]

/-- The fields picked, by names: the dump's operations and their values. -/
theorem picks_spec {anonH lzH : Handle} {d : PDump} {hs : List OpH} {st : Store}
    {cs : List (String × (Expr × List Expr × List (Name × Expr)))}
    (hE : d.ops.mapM (fun o => (opE o).map (o.op, ·)) = some cs)
    (hD : hs.mapM (fun r => (decOp st r).map (r.op, ·)) = some cs) :
    ∀ {ns : List String} {sel : List OpH}, ns.mapM (fun n => hs.find? (·.op == n)) = some sel →
      ∃ ops vs, ns.mapM (findOp d) = some ops ∧ ops.mapM opE = some vs ∧ sel.mapM (decOp st) = some vs
  | [], sel, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h
    exact ⟨[], [], rfl, rfl, rfl⟩
  | n :: ns, sel, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨r, hr, sel', hsel, rfl⟩ := h
    obtain ⟨o, v, ho, hv, hw⟩ := pick_spec (anonH := anonH) (lzH := lzH) hE hD hr
    obtain ⟨ops, vs, h1, h2, h3⟩ := picks_spec (anonH := anonH) (lzH := lzH) hE hD hsel
    refine ⟨o :: ops, v :: vs, ?_, ?_, ?_⟩ <;>
      simp only [List.mapM_cons, ho, hv, hw, h1, h2, h3, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]

/-- A `mapM` in `Option` followed by a projection. -/
theorem mapM_proj {α β γ : Type} {f : α → Option β} {g : α → Option γ} {π : β → γ}
    (hfg : ∀ a b, f a = some b → g a = some (π b)) :
    ∀ {l : List α} {vs : List β}, l.mapM f = some vs → l.mapM g = some (vs.map π)
  | [], vs, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | a :: l, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, vs', hvs, rfl⟩ := h
    simp only [List.mapM_cons, hfg a b hb, mapM_proj hfg hvs, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, List.map_cons]

/-- `mapM` over a mapped list. -/
theorem mapM_map' {α β γ : Type} {h : α → β} {f : β → Option γ} :
    ∀ (l : List α), (l.map h).mapM f = l.mapM (f ∘ h)
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.mapM_cons, mapM_map' l, Function.comp]

/-- **A variant interned decodes to the variant's value.** -/
theorem setH_spec {anonH lzH : Handle} {st st' : Store} {d : PDump} {p : PinSetH}
    (hwf : st.WF) (hin : InlineOK st anonH lzH) (hs : setH anonH lzH d st = some (p, st')) :
    st'.WF ∧ Ext st st' ∧ ∃ x, setE d = some x ∧ decSet st' p = some x := by
  unfold setH at hs
  obtain ⟨tc, st1, h1, hs1⟩ := sb_bind_eq_some.1 hs
  obtain ⟨hops, st2, h2, hs2⟩ := sb_bind_eq_some.1 hs1
  obtain ⟨sel, st3, h3, hs3⟩ := sb_bind_eq_some.1 hs2
  obtain ⟨hsel, rfl⟩ := need_eq_some.1 h3
  obtain ⟨rfl, rfl⟩ := sb_pure_eq_some.1 hs3
  rw [lift_apply] at h1
  obtain ⟨w1, x1, d1⟩ := internS_spec hwf h1
  obtain ⟨⟨w2, _⟩, x2, cs, hE, hD⟩ :=
    sb_mapM_spec (I := fun s => s.WF ∧ InlineOK s anonH lzH)
      (D := fun (s : Store) (r : OpH) => (decOp s r).map (r.op, ·))
      (f := opH anonH lzH) (g := fun (o : POp) => (opE o).map (o.op, ·))
      (fun hx hd => by
        rename_i s s' r c
        cases hh : decOp s r with
        | none => rw [hh] at hd; cases hd
        | some v => rw [hh] at hd; rw [decOp_ext hx hh]; exact hd)
      (fun hI hb => opH_specI hI hb) ⟨w1, hin.ext x1⟩ h2
  obtain ⟨ops, vs, hops', hvs, hsel'⟩ := picks_spec (anonH := anonH) (lzH := lzH) hE hD hsel
  have hlen : vs.length = 11 := (pins_mapM_some_length hvs).trans (pins_mapM_some_length hops')
  obtain ⟨x, hx⟩ := mkSet_some (tc := d.toolchain) (pins := vs.map (·.1))
    (proofs := vs.map (·.2.1)) (tps := vs.map (·.2.2)) (by simp [hlen]) (by simp [hlen]) (by simp [hlen])
  refine ⟨w2, x1.trans x2, x, ?_, ?_⟩
  · unfold setE
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
    refine ⟨ops, hops', vs.map (·.1), ?_, vs.map (·.2.1), ?_, vs.map (·.2.2), ?_, hx⟩
    · refine mapM_proj (f := opE) (fun o v hv => ?_) hvs
      unfold opE at hv
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
      obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hv
      exact ha
    · refine mapM_proj (f := opE) (fun o v hv => ?_) hvs
      unfold opE at hv
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
      obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hv
      exact hb
    · refine mapM_proj (f := opE) (fun o v hv => ?_) hvs
      unfold opE at hv
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
      obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hv
      exact hc
  · unfold decSet
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
    refine ⟨d.toolchain, decodeS_ext x2 d1, vs.map (·.1), ?_, vs.map (·.2.1), ?_, vs.map (·.2.2), ?_, hx⟩
    · rw [mapM_map']
      refine mapM_proj (f := decOp _) (fun r v hv => ?_) hsel'
      unfold decOp at hv
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
      obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hv
      exact ha
    · rw [mapM_map']
      refine mapM_proj (f := decOp _) (fun r v hv => ?_) hsel'
      unfold decOp at hv
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
      obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hv
      exact hb
    · rw [mapM_map']
      refine mapM_proj (f := decOp _) (fun r v hv => ?_) hsel'
      unfold decOp at hv
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
      obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hv
      exact hc

/-- The view from a slice that fits and builds to `x`: `x`, then the view after it. -/
theorem pinsFrom_cons {buf : ByteArray} {o L : Nat} {x : NatOpPinSet} (hs : sliceAt buf o = some L)
    (hv : variantE buf (o + 8) L = some x) : pinsFrom buf o = x :: pinsFrom buf (o + 8 + L) := by
  rw [pinsFrom]
  split
  · next h => rw [hs] at h; cases h
  · next L' h =>
    rw [hs] at h; cases h
    rw [hv]

/-- A list whose suffix at `n` is `x :: r`: its element `n` is `x`, its suffix at `n + 1` is `r`. -/
theorem drop_eq_cons {α : Type} {l r : List α} {n : Nat} {x : α} (h : l.drop n = x :: r) :
    l[n]? = some x ∧ l.drop (n + 1) = r ∧ n < l.length := by
  have h1 := congrArg List.head? h
  have h2 := congrArg List.tail h
  rw [List.head?_drop] at h1
  rw [List.tail_drop] at h2
  refine ⟨by simpa using h1, by simpa using h2, ?_⟩
  rcases Nat.lt_or_ge n l.length with hn | hn
  · exact hn
  · rw [List.drop_eq_nil_of_le hn] at h; cases h

theorem pnVariant_spec {anonH lzH k : Nat} {st st' : Store} {ps ps' : PinSt} {p : PinSetH}
    (hwf : st.WF) (hin : InlineOK st anonH lzH) (hI : PinInv st ps)
    (h : pnVariant anonH lzH k st ps = .ok (some p, st', ps')) :
    st'.WF ∧ Ext st st' ∧ PinInv st' ps' ∧ ps'.buf = ps.buf ∧
      ∃ x, (pinsOfBuf ps.buf)[k]? = some x ∧ decSet st' p = some x := by
  obtain ⟨hI1, hle, hd⟩ := hI
  unfold pnVariant at h
  split at h
  · next hk =>
    simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hlt : k < (pinsOfBuf ps.buf).length := Nat.lt_of_lt_of_le hk hle
    refine ⟨hwf, Ext.refl _, ⟨hI1, hle, hd⟩, rfl, (pinsOfBuf ps.buf)[k], List.getElem?_eq_getElem hlt, ?_⟩
    rw [hd k hk, List.getElem?_eq_getElem hlt]
  · next hk =>
    split at h
    · next hkN =>
      subst hkN
      split at h
      · cases h
      · next L hsl =>
        split at h
        · cases h
        · split at h
          · cases h
          · next d hscan =>
            split at h
            · cases h
            · next p0 st0 hset =>
              simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              obtain ⟨w, x, xv, hsetE, hdec⟩ := setH_spec hwf hin hset
              have hvar : variantE ps.buf (ps.next + 8) L = some xv := by
                unfold variantE; simp only [hscan, hsetE, Option.bind_eq_bind, Option.bind_some]
              have hcons := pinsFrom_cons hsl hvar
              rw [hI1] at hcons
              obtain ⟨hget, hdrop, hlt⟩ := drop_eq_cons hcons
              refine ⟨w, x, ⟨?_, ?_, ?_⟩, rfl, xv, hget, hdec⟩
              · simp only [Array.size_push]; exact hdrop.symm
              · simp only [Array.size_push]; omega
              · intro i hi
                simp only [Array.size_push] at hi
                rcases Nat.lt_or_ge i ps.parsed.size with hi' | hi'
                · rw [Array.getElem_push_lt hi']
                  have hlt' : i < (pinsOfBuf ps.buf).length := Nat.lt_of_lt_of_le hi' hle
                  have hdi := hd i hi'
                  rw [List.getElem?_eq_getElem hlt'] at hdi ⊢
                  exact decSet_ext x hdi
                · have hiN : i = ps.parsed.size := by omega
                  subst hiN
                  rw [Array.getElem_push_eq, hget]
                  exact hdec
    · cases h

/-- The pure loop's list at index `k`: con-leche's `checkDivModPinLoop` over `pins.drop k` meets `x` first. -/
theorem drop_eq_cons_of_getElem? {α : Type} {l : List α} {k : Nat} {x : α} (h : l[k]? = some x) :
    l.drop k = x :: l.drop (k + 1) := by
  induction l generalizing k with
  | nil => simp at h
  | cons y ys ih =>
    cases k with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; rfl
    | succ k => simp only [List.getElem?_cons_succ] at h; simpa using ih h

/-- The converse of `pinsFrom_cons`: a view that begins at `o` with `x` comes from a slice that fits and
builds to `x`. -/
theorem pinsFrom_eq_cons {buf : ByteArray} {o : Nat} {x : NatOpPinSet} {r : List NatOpPinSet}
    (h : pinsFrom buf o = x :: r) :
    ∃ L, sliceAt buf o = some L ∧ variantE buf (o + 8) L = some x := by
  rw [pinsFrom] at h
  split at h
  · cases h
  · next L hsl =>
    split at h
    · next y hv =>
      simp only [List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨L, hsl, hv⟩
    · cases h

/-- A view that ends at `o`: either the slice does not fit, or it does not scan and build. -/
theorem pinsFrom_eq_nil {buf : ByteArray} {o : Nat} (h : pinsFrom buf o = []) :
    sliceAt buf o = none ∨ ∃ L, sliceAt buf o = some L ∧ variantE buf (o + 8) L = none := by
  rw [pinsFrom] at h
  split at h
  · next hsl => exact Or.inl hsl
  · next L hsl =>
    split at h
    · cases h
    · next hv => exact Or.inr ⟨L, hsl, hv⟩

/-- A slice that scans: `variantE` is the build of the dump it scans to. -/
theorem variantE_of_scan {buf : ByteArray} {lo len : Nat} {d : PDump}
    (hscan : scanDump buf lo len = some d) : variantE buf lo len = setE d := by
  unfold variantE
  simp only [hscan, Option.bind_eq_bind, Option.bind_some]

/-- **THE RE-PARSE, at an index already parsed**: BELOW the cursor the model answers from `ps.parsed`
without touching the store, and that variant decodes to the pin view's element at its index. Together with
`pnVariant_reparse` this covers every `k ≤ ps.parsed.size`; the two conclusions differ, which is why they
are two lemmas: here the state does not move, so there is no `parsed.size = k + 1` to carry. -/
theorem pnVariant_parsed {anonH lzH : Handle} {k : Nat} {st : Store} {ps : PinSt}
    (hI : PinInv st ps) (hk : k < ps.parsed.size) :
    pnVariant anonH lzH k st ps = .ok (some ps.parsed[k], st, ps) ∧
      decSet st ps.parsed[k] = (pinsOfBuf ps.buf)[k]? := by
  refine ⟨?_, hI.2.2 k hk⟩
  simp only [pnVariant, hk, dite_true]

/-- **THE RE-PARSE, at an index the pin view HAS** (N9, the flush's reset): asked at the cursor for an
index the pin view has, the model answers either with a variant that decodes to the view's element there,
or with `exhausted`; it never declines. -/
theorem pnVariant_reparse {anonH lzH : Handle} {k : Nat} {st : Store} {ps : PinSt} {x : NatOpPinSet}
    (hwf : st.WF) (hin : InlineOK st anonH lzH) (hI : PinInv st ps)
    (hk : ps.parsed.size = k) (hx : (pinsOfBuf ps.buf)[k]? = some x) :
    pnVariant anonH lzH k st ps = .error .exhausted ∨
      ∃ p st' ps', pnVariant anonH lzH k st ps = .ok (some p, st', ps') ∧
        decSet st' p = some x ∧ ps'.buf = ps.buf ∧ ps'.parsed.size = k + 1 ∧
        st'.WF ∧ Ext st st' ∧ PinInv st' ps' := by
  subst hk
  obtain ⟨L, hsl, hvar⟩ := pinsFrom_eq_cons (hI.1.trans (drop_eq_cons_of_getElem? hx))
  obtain ⟨d, hscan, hsetE⟩ : ∃ d, scanDump ps.buf (ps.next + 8) L = some d ∧ setE d = some x := by
    unfold variantE at hvar
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hvar
    exact hvar
  by_cases hmax : maxVariants ≤ ps.parsed.size
  · left
    simp only [pnVariant, Nat.lt_irrefl, dite_false, ite_true, hsl, hscan, hmax]
  · cases hset : setH anonH lzH d st with
    | none =>
      left
      simp only [pnVariant, Nat.lt_irrefl, dite_false, ite_true, ite_false, hsl, hscan, hset, hmax]
    | some r =>
      obtain ⟨p, st'⟩ := r
      have heq : pnVariant anonH lzH ps.parsed.size st ps =
          .ok (some p, st', ⟨ps.buf, ps.next + 8 + L, ps.parsed.push p⟩) := by
        simp only [pnVariant, Nat.lt_irrefl, dite_false, ite_true, ite_false, hsl, hscan, hset, hmax]
      obtain ⟨-, -, y, hy, hdec⟩ := setH_spec hwf hin hset
      rw [hsetE] at hy
      obtain rfl : y = x := (Option.some.inj hy).symm
      obtain ⟨hw2, hext2, hI2, hbuf2, -⟩ := pnVariant_spec hwf hin hI heq
      exact Or.inr ⟨p, st', _, heq, hdec, rfl, by simp only [Array.size_push], hw2, hext2, hI2⟩

/-- **THE RE-PARSE, at an index the pin view does NOT have**: asked at the cursor past the view's end, the
model declines with `none`, keeping the store and the pin state, or exits `exhausted`; it never returns a
variant. -/
theorem pnVariant_reparse_none {anonH lzH : Handle} {k : Nat} {st : Store} {ps : PinSt}
    (hwf : st.WF) (hin : InlineOK st anonH lzH) (hI : PinInv st ps)
    (hk : ps.parsed.size = k) (hx : (pinsOfBuf ps.buf)[k]? = none) :
    pnVariant anonH lzH k st ps = .ok (none, st, ps) ∨
      pnVariant anonH lzH k st ps = .error .exhausted := by
  subst hk
  have hnil : pinsFrom ps.buf ps.next = [] := by
    rw [hI.1]
    exact List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 hx)
  rcases pinsFrom_eq_nil hnil with hsl | ⟨L, hsl, hvar⟩
  · left
    simp only [pnVariant, Nat.lt_irrefl, dite_false, ite_true, hsl]
  · right
    by_cases hmax : maxVariants ≤ ps.parsed.size
    · simp only [pnVariant, Nat.lt_irrefl, dite_false, ite_true, hsl, hmax]
    · cases hscan : scanDump ps.buf (ps.next + 8) L with
      | none =>
        simp only [pnVariant, Nat.lt_irrefl, dite_false, ite_true, ite_false, hsl, hscan, hmax]
      | some d =>
        have hsetE : setE d = none := by rw [← variantE_of_scan hscan]; exact hvar
        cases hset : setH anonH lzH d st with
        | none =>
          simp only [pnVariant, Nat.lt_irrefl, dite_false, ite_true, ite_false, hsl, hscan, hset, hmax]
        | some r =>
          obtain ⟨p, st'⟩ := r
          obtain ⟨-, -, y, hy, -⟩ := setH_spec hwf hin hset
          rw [hsetE] at hy
          cases hy

end ConLecheX86.Link
