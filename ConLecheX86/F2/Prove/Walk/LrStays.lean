import ConLecheX86.F2.Prove.Walk.LrTopF
import ConLecheX86.Hand.Kept.KeptTblRetop
import ConLecheX86.Hand.Lx.ReplayN

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Hand.Kept (ExtN decodeE_someN)
open ConLecheX86.F2.Prove.Kept.MemoTable (instRevGo_stableN enter_stableN lbrCut_extN)
open ConLecheX86.Prove.F5c (LvOK lvOK_ext)
open ConLecheX86.Hand.Lx (NodesKept hasLP_keptN walk_growN internE2_replayN)
open ConLecheX86.F2.Prove.F5c

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

/-! ## The substitution walk keeps the store's invariant -/

/-- A made node, its children decoding: the invariant is kept. -/
theorem intern_wf2 {s s' : WS} {v : NodeE} {r : Handle} (hwf : s.st.WF2) (hk : s.st.KidsOK (.e v))
    (hi : s.internF2 v = some (r, s')) (hg : (Node.e v).chunk2 = false) : s'.st.WF2 := by
  obtain ⟨st', hin, rfl⟩ := WS.intern_eq2 hi hg
  exact (intern2_spec_WF2 (v := .e v) hwf hk hin).1

/-- The invariant is kept by the runs at `(k, h)`. -/
def GoWf2At (As : Array Expr) (args : Array Handle) (n k : Nat) (h : Handle) : Prop :=
  ∀ (d : Nat) (s : WS) (E : Expr) (r : Handle) (s' : WS),
    RevInv As args (vsOf As n k) s → s.st.WF2 → s.st.decodeE h = some E →
    instRevGoF2 memoNever args n k h d s = some (r, s') → s'.st.WF2

theorem enter_wf2 {As : Array Expr} {args : Array Handle} {n k : Nat} {c : Handle} (hgo : GoWf2At As args n k c) {d : Nat} {s : WS}
    {C : Expr} {r : Handle} {s' : WS} (hi : RevInv As args (vsOf As n k) s) (hw : s.st.WF2) (hc : s.st.decodeE c = some C)
    (hrun : instRevEnterF2 memoNever args n k c d s = some (r, s')) : s'.st.WF2 := by
  rw [instRevEnterF2] at hrun
  split at hrun
  · cases hrun; exact hw
  · exact hgo d s C r s' hi hw hc hrun

theorem body_wf2 {As : Array Expr} {args : Array Handle} {n k : Nat} {c : Handle} (hgo : GoWf2At As args n k c) {d : Nat} {s : WS}
    {C : Expr} {r : Handle} {s' : WS} (hi : RevInv As args (vsOf As n k) s) (hw : s.st.WF2) (hc : s.st.decodeE c = some C)
    (hrun : (if d < satLbr then instRevEnterF2 memoNever args n k c (d + 1) s else some (c, s)) = some (r, s')) : s'.st.WF2 := by
  split at hrun
  · exact enter_wf2 hgo hi hw hc hrun
  · cases hrun; exact hw

/-- **The substitution walk keeps the store's invariant.** -/
theorem rev_wf2 {As : Array Expr} {args : Array Handle} {n : Nat} (hn : n ≤ args.size) :
    ∀ k, k ≤ n → ∀ h, GoWf2At As args n k h := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihk =>
  intro hkn h
  induction h using Nat.strongRecOn with
  | _ h ihh =>
  intro d s E r s' hi hw hd hrun
  have hnA : n ≤ As.size := hi.args.1 ▸ hn
  have hsp : ∀ c, GoSpecAtF2 memoNever As args n k c := instRevGo_specF2 hn k hkn
  rw [instRevGoF2] at hrun
  cases E with
  | bvar i =>
    have hv := decodeE_bvar_inv hd
    simp only [hv] at hrun
    by_cases hid : i < d
    · rw [ite_eq_left hid] at hrun
      cases hrun; exact hw
    rw [ite_eq_right hid] at hrun
    by_cases hj : i - d < k
    · have hlt : i - d < n ∧ n ≤ args.size := ⟨by omega, hn⟩
      rw [dite_eq_left hj, dite_eq_left hlt] at hrun
      have hwd := hi.args.2 (n - 1 - (i - d)) (by omega) (by omega)
      split at hrun
      · cases hrun; exact hw
      · split at hrun
        · cases hrun
        · rename_i r₁ s₁ hr₁
          cases hrun
          exact (ihk (i - d) hj (by omega) _ d { s with memo := {} } _ _ s₁ ⟨hi.wf, hi.args, MemoOK.empty _ _⟩ hw hwd hr₁ :)
    · rw [dite_eq_right hj] at hrun
      exact intern_wf2 (v := .bvar (i - k)) hw trivial hrun rfl
  | fvar idx T =>
    obtain ⟨_, ty, -, hv, -, -⟩ := decodeE_fvar_inv hd
    simp only [hv] at hrun
    cases hrun; exact hw
  | sort u =>
    obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hd
    simp only [hv] at hrun
    cases hrun; exact hw
  | const nm us =>
    obtain ⟨nh, ush, hv, -, -, -, -⟩ := decodeE_const_inv hd
    simp only [hv] at hrun
    cases hrun; exact hw
  | lit l =>
    cases l with
    | natVal v =>
      have hv := decodeE_natLit_inv hd
      simp only [hv] at hrun
      cases hrun; exact hw
    | strVal x =>
      obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hd
      simp only [hv] at hrun
      cases hrun; exact hw
    | byteArrayVal x =>
      obtain ⟨sh, hv, -, -, -⟩ := decodeE_byteLit_inv hd
      simp only [hv] at hrun
      cases hrun; exact hw
  | app F A =>
    obtain ⟨f, a, hv, hfl, hal, hf, ha⟩ := decodeE_app_inv hd
    simp only [hv, dite_eq_left hfl, dite_eq_left hal, withMemo_never] at hrun
    split at hrun
    · cases hrun
    rename_i f' s₁ hr₁
    have hw₁ := enter_wf2 (ihh f hfl) hi hw hf hr₁
    obtain ⟨hi₁, hx₁, hf'⟩ := enter_specF2 (hsp f) hi hf hr₁
    split at hrun
    · cases hrun
    rename_i a' s₂ hr₂
    have hw₂ := enter_wf2 (ihh a hal) hi₁ hw₁ (decodeE_ext hx₁.ext ha) hr₂
    obtain ⟨hi₂, hx₂, ha'⟩ := enter_specF2 (hsp a) hi₁ (decodeE_ext hx₁.ext ha) hr₂
    exact intern_wf2 hw₂ (by simp only [KidsOK, decodeE_ext hx₂.ext hf', ha', Option.isSome_some, and_self]) hrun rfl
  | lam T B =>
    obtain ⟨ty, b, hv, htl, hbl, ht, hb⟩ := decodeE_lam_inv hd
    simp only [hv, dite_eq_left htl, dite_eq_left hbl, withMemo_never] at hrun
    split at hrun
    · cases hrun
    rename_i ty' s₁ hr₁
    have hw₁ := enter_wf2 (ihh ty htl) hi hw ht hr₁
    obtain ⟨hi₁, hx₁, ht'⟩ := enter_specF2 (hsp ty) hi ht hr₁
    split at hrun
    · cases hrun
    rename_i b' s₂ hr₂
    have hw₂ := body_wf2 (ihh b hbl) hi₁ hw₁ (decodeE_ext hx₁.ext hb) hr₂
    obtain ⟨hi₂, hx₂, hb'⟩ := body_specF2 (hsp b) hi₁ (decodeE_ext hx₁.ext hb) hr₂
    exact intern_wf2 hw₂ (by simp only [KidsOK, decodeE_ext hx₂.ext ht', hb', Option.isSome_some, and_self]) hrun rfl
  | forallE T B =>
    obtain ⟨ty, b, hv, htl, hbl, ht, hb⟩ := decodeE_forallE_inv hd
    simp only [hv, dite_eq_left htl, dite_eq_left hbl, withMemo_never] at hrun
    split at hrun
    · cases hrun
    rename_i ty' s₁ hr₁
    have hw₁ := enter_wf2 (ihh ty htl) hi hw ht hr₁
    obtain ⟨hi₁, hx₁, ht'⟩ := enter_specF2 (hsp ty) hi ht hr₁
    split at hrun
    · cases hrun
    rename_i b' s₂ hr₂
    have hw₂ := body_wf2 (ihh b hbl) hi₁ hw₁ (decodeE_ext hx₁.ext hb) hr₂
    obtain ⟨hi₂, hx₂, hb'⟩ := body_specF2 (hsp b) hi₁ (decodeE_ext hx₁.ext hb) hr₂
    exact intern_wf2 hw₂ (by simp only [KidsOK, decodeE_ext hx₂.ext ht', hb', Option.isSome_some, and_self]) hrun rfl
  | letE T X B =>
    obtain ⟨ty, x, b, hv, htl, hxl, hbl, ht, hxx, hb⟩ := decodeE_letE_inv hd
    simp only [hv, dite_eq_left htl, dite_eq_left hxl, dite_eq_left hbl, withMemo_never] at hrun
    split at hrun
    · cases hrun
    rename_i ty' s₁ hr₁
    have hw₁ := enter_wf2 (ihh ty htl) hi hw ht hr₁
    obtain ⟨hi₁, hx₁, ht'⟩ := enter_specF2 (hsp ty) hi ht hr₁
    split at hrun
    · cases hrun
    rename_i x' s₂ hr₂
    have hw₂ := enter_wf2 (ihh x hxl) hi₁ hw₁ (decodeE_ext hx₁.ext hxx) hr₂
    obtain ⟨hi₂, hx₂, hxx'⟩ := enter_specF2 (hsp x) hi₁ (decodeE_ext hx₁.ext hxx) hr₂
    split at hrun
    · cases hrun
    rename_i b' s₃ hr₃
    have hb2 := decodeE_ext (Kept.Grows.trans hx₁ hx₂).ext hb
    have hw₃ := body_wf2 (ihh b hbl) hi₂ hw₂ hb2 hr₃
    obtain ⟨hi₃, hx₃, hb'⟩ := body_specF2 (hsp b) hi₂ hb2 hr₃
    exact intern_wf2 hw₃ (by simp only [KidsOK, decodeE_ext (Kept.Grows.trans hx₂ hx₃).ext ht', decodeE_ext hx₃.ext hxx', hb',
      Option.isSome_some, and_self]) hrun rfl
  | proj N i X =>
    obtain ⟨nh, eh, hv, -, hel, hn', he⟩ := decodeE_proj_inv hd
    simp only [hv, dite_eq_left hel, withMemo_never] at hrun
    split at hrun
    · cases hrun
    rename_i e' s₁ hr₁
    have hw₁ := enter_wf2 (ihh eh hel) hi hw he hr₁
    obtain ⟨hi₁, hx₁, he'⟩ := enter_specF2 (hsp eh) hi he hr₁
    exact intern_wf2 hw₁ (by simp only [KidsOK, decodeN_ext hx₁.ext hn', he', Option.isSome_some, and_self]) hrun rfl

/-! ## What a run leaves, and that it stays -/

/-- **A run of `f` from `st` that answered `r` and left `st'`**: the store grew, the answer decodes, and `f` gives it again, the store
unchanged, in every well-formed store that keeps the entries of `st'`. -/
structure RunStays (f : Store → Option (Handle × Store)) (st : Store) (r : Handle) (st' : Store) : Prop where
  wf : st'.WF2
  ext : Ext st st'
  dec : (st'.decodeE r).isSome
  again : ∀ t : Store, t.WF2 → ExtN st' t → f t = some (r, t)

variable {ks us : List Handle} {args : Array Handle} {n k : Nat} {As : Array Expr}

theorem revEnter_stays (hn : n ≤ args.size) (hkn : k ≤ n) {c r : Handle} {d : Nat} {st st' : Store} {C : Expr} (hwf : st.WF2)
    (ha : ArgsDec st args As) (hd : st.decodeE c = some C) (h : revEnter args n k c d st = some (r, st')) :
    RunStays (revEnter args n k c d) st r st' := by
  unfold revEnter at h
  split at h
  · rename_i r0 s hs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hi : RevInv As args (vsOf As n k) { st := st } := ⟨hwf.toWF, ha, MemoOK.empty _ _⟩
    obtain ⟨⟨-, hx, hr⟩, hst⟩ := enter_stableN (instRevGo_stableN (As := As) hn k hkn c) (instRevGo_specF2 hn k hkn c) hi hd hs
    refine ⟨enter_wf2 (rev_wf2 (As := As) hn k hkn c) hi hwf hd hs, hx.ext, by rw [hr]; rfl, fun t hw ht => ?_⟩
    unfold revEnter
    rw [hst { st := t } hw.toWF ht]
  · cases h

theorem lpGo_stays {c r : Handle} {st st' : Store} (hwf : st.WF2) (hl : LvOK ks us st = true) (hd : (st.decodeE c).isSome)
    (h : lpGo ks us c st = some (r, st')) : RunStays (lpGo ks us c) st r st' := by
  unfold lpGo at h
  split at h
  · rename_i r0 s hs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hw, hx, hr, -⟩ := instLPGoTF2_grows c { st := st } r0 s hwf hl hd (LPTabDec.empty st) hs
    refine ⟨hw, hx, hr, fun t ht hxt => ?_⟩
    unfold lpGo
    rw [show ({ st := t } : ILPS) = { st := t, tab := ({ st := st } : ILPS).tab } from rfl,
      walk_growN c { st := st } r0 s hwf hl (LPTabDec.empty st) hs t hw ht hxt]
  · cases h

/-- The walk's runs at the node `h` stay. -/
def GoStays (ks us : List Handle) (args : Array Handle) (n k : Nat) (As : Array Expr) (h : Handle) : Prop :=
  ∀ (d : Nat) (st : Store) (r : Handle) (st' : Store), st.WF2 → ArgsDec st args As → LvOK ks us st = true →
    (st.decodeE h).isSome → go ks us args n k h d st = some (r, st') → RunStays (go ks us args n k h d) st r st'

/-- **A child's run stays**, on each of its three ways. -/
theorem kid_stays (hn : n ≤ args.size) (hkn : k ≤ n) {c r : Handle} (hgo : GoStays ks us args n k As c) {d : Nat} {st st' : Store}
    (hwf : st.WF2) (ha : ArgsDec st args As) (hl : LvOK ks us st = true) (hd : (st.decodeE c).isSome)
    (h : kid ks us args n k c d st = some (r, st')) : RunStays (kid ks us args n k c d) st r st' := by
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hd
  have hlp : ∀ {t : Store}, ExtN st t → t.hasLP c = st.hasLP c := fun ht => hasLP_keptN ht hd
  have hcut : ∀ {t : Store}, ExtN st t → lbrCut t c d = lbrCut st c d := fun ht => lbrCut_extN ht hC d
  cases hp : st.hasLP c with
  | false =>
    rw [kid_free hp] at h
    have R := revEnter_stays hn hkn hwf ha hC h
    exact ⟨R.wf, R.ext, R.dec, fun t ht hxt => by
      rw [kid_free ((hlp (ExtN.trans_left R.ext hxt)).trans hp)]; exact R.again t ht hxt⟩
  | true =>
    cases hq : lbrCut st c d with
    | true =>
      rw [kid_closed hp hq] at h
      have R := lpGo_stays hwf hl hd h
      exact ⟨R.wf, R.ext, R.dec, fun t ht hxt => by
        rw [kid_closed ((hlp (ExtN.trans_left R.ext hxt)).trans hp) ((hcut (ExtN.trans_left R.ext hxt)).trans hq)]
        exact R.again t ht hxt⟩
    | false =>
      rw [kid_open hp hq] at h
      have R := hgo d st r st' hwf ha hl hd h
      exact ⟨R.wf, R.ext, R.dec, fun t ht hxt => by
        rw [kid_open ((hlp (ExtN.trans_left R.ext hxt)).trans hp) ((hcut (ExtN.trans_left R.ext hxt)).trans hq)]
        exact R.again t ht hxt⟩

/-- A node made: the store grew, the node decodes, and it is found again. -/
theorem make_stays {st st' : Store} {v : NodeE} {r : Handle} (hwf : st.WF2) (hk : st.KidsOK (.e v))
    (h : st.internE2 v = some (r, st')) : RunStays (fun s => s.internE2 v) st r st' := by
  obtain ⟨w, x, hn, -⟩ := intern2_spec_WF2 (v := .e v) hwf hk h
  exact ⟨w, x, decodeE_isSome_view w.toWF (viewE_of_nodeE hn), fun t ht hxt => internE2_replayN hwf h w ht hxt⟩

/-! ## The walk of a node, taken apart -/

theorem go_app_inv {st st' : Store} {h f a r : Handle} {d : Nat} (hv : st.viewE? h = some (.app f a)) (hf : f < h) (ha : a < h)
    (hrun : go ks us args n k h d st = some (r, st')) :
    ∃ f' st1 a' st2, kid ks us args n k f d st = some (f', st1) ∧ kid ks us args n k a d st1 = some (a', st2) ∧
      st2.mkApp2 f' a' = some (r, st') := by
  rw [go.eq_def] at hrun
  simp only [hv, dite_eq_left hf, dite_eq_left ha] at hrun
  split at hrun
  · cases hrun
  rename_i f' st1 h1
  split at hrun
  · cases hrun
  rename_i a' st2 h2
  exact ⟨f', st1, a', st2, h1, h2, hrun⟩

theorem go_lam_inv {st st' : Store} {h ty b r : Handle} {d : Nat} (hv : st.viewE? h = some (.lam ty b)) (ht : ty < h) (hb : b < h)
    (hrun : go ks us args n k h d st = some (r, st')) :
    ∃ ty' st1 b' st2, kid ks us args n k ty d st = some (ty', st1) ∧ kid ks us args n k b (d + 1) st1 = some (b', st2) ∧
      st2.mkLam2 ty' b' = some (r, st') := by
  rw [go.eq_def] at hrun
  simp only [hv, dite_eq_left ht, dite_eq_left hb] at hrun
  split at hrun
  · cases hrun
  rename_i ty' st1 h1
  split at hrun
  · cases hrun
  rename_i b' st2 h2
  exact ⟨ty', st1, b', st2, h1, h2, hrun⟩

theorem go_pi_inv {st st' : Store} {h ty b r : Handle} {d : Nat} (hv : st.viewE? h = some (.forallE ty b)) (ht : ty < h) (hb : b < h)
    (hrun : go ks us args n k h d st = some (r, st')) :
    ∃ ty' st1 b' st2, kid ks us args n k ty d st = some (ty', st1) ∧ kid ks us args n k b (d + 1) st1 = some (b', st2) ∧
      st2.mkForallE2 ty' b' = some (r, st') := by
  rw [go.eq_def] at hrun
  simp only [hv, dite_eq_left ht, dite_eq_left hb] at hrun
  split at hrun
  · cases hrun
  rename_i ty' st1 h1
  split at hrun
  · cases hrun
  rename_i b' st2 h2
  exact ⟨ty', st1, b', st2, h1, h2, hrun⟩

theorem go_letE_inv {st st' : Store} {h ty x b r : Handle} {d : Nat} (hv : st.viewE? h = some (.letE ty x b)) (ht : ty < h)
    (hx : x < h) (hb : b < h) (hrun : go ks us args n k h d st = some (r, st')) :
    ∃ ty' st1 x' st2 b' st3, kid ks us args n k ty d st = some (ty', st1) ∧ kid ks us args n k x d st1 = some (x', st2) ∧
      kid ks us args n k b (d + 1) st2 = some (b', st3) ∧ st3.mkLetE2 ty' x' b' = some (r, st') := by
  rw [go.eq_def] at hrun
  simp only [hv, dite_eq_left ht, dite_eq_left hx, dite_eq_left hb] at hrun
  split at hrun
  · cases hrun
  rename_i ty' st1 h1
  split at hrun
  · cases hrun
  rename_i x' st2 h2
  split at hrun
  · cases hrun
  rename_i b' st3 h3
  exact ⟨ty', st1, x', st2, b', st3, h1, h2, h3, hrun⟩

theorem go_proj_inv {st st' : Store} {h sn e r : Handle} {i d : Nat} (hv : st.viewE? h = some (.proj sn i e)) (he : e < h)
    (hrun : go ks us args n k h d st = some (r, st')) :
    ∃ e' st1, kid ks us args n k e d st = some (e', st1) ∧ st1.mkProj2 sn i e' = some (r, st') := by
  rw [go.eq_def] at hrun
  simp only [hv, dite_eq_left he] at hrun
  split at hrun
  · cases hrun
  rename_i e' st1 h1
  exact ⟨e', st1, h1, hrun⟩

/-! ## The walk -/

theorem isSome_ext {st st' : Store} (hx : Ext st st') {c : Handle} (h : (st.decodeE c).isSome) : (st'.decodeE c).isSome := by
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp h
  rw [decodeE_ext hx hC]; rfl

theorem go_stays_at (hn : n ≤ args.size) (hkn : k ≤ n) : ∀ h, GoStays ks us args n k As h := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro d st r st' hwf ha hl hd hrun
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  have leaf : ∀ v, st.viewE? h = some v → (∀ x y, v ≠ .app x y) → (∀ x y, v ≠ .lam x y) → (∀ x y, v ≠ .forallE x y) →
      (∀ x y z, v ≠ .letE x y z) → (∀ x y z, v ≠ .proj x y z) → False := by
    intro v hv h1 h2 h3 h4 h5
    rw [go.eq_def] at hrun
    simp only [hv] at hrun
    cases v <;> first
      | exact absurd rfl (h1 _ _)
      | exact absurd rfl (h2 _ _)
      | exact absurd rfl (h3 _ _)
      | exact absurd rfl (h4 _ _ _)
      | exact absurd rfl (h5 _ _ _)
      | cases hrun
  cases E with
  | bvar i => exact (leaf _ (decodeE_bvar_inv hE) (by simp) (by simp) (by simp) (by simp) (by simp)).elim
  | fvar idx T =>
    obtain ⟨_, ty, -, hv, -, -⟩ := decodeE_fvar_inv hE
    exact (leaf _ hv (by simp) (by simp) (by simp) (by simp) (by simp)).elim
  | sort u =>
    obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hE
    exact (leaf _ hv (by simp) (by simp) (by simp) (by simp) (by simp)).elim
  | const nm us =>
    obtain ⟨nh, ush, hv, -, -, -, -⟩ := decodeE_const_inv hE
    exact (leaf _ hv (by simp) (by simp) (by simp) (by simp) (by simp)).elim
  | lit l =>
    cases l with
    | natVal v => exact (leaf _ (decodeE_natLit_inv hE) (by simp) (by simp) (by simp) (by simp) (by simp)).elim
    | strVal x =>
      obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hE
      exact (leaf _ hv (by simp) (by simp) (by simp) (by simp) (by simp)).elim
    | byteArrayVal x =>
      obtain ⟨sh, hv, -, -, -⟩ := decodeE_byteLit_inv hE
      exact (leaf _ hv (by simp) (by simp) (by simp) (by simp) (by simp)).elim
  | app F A =>
    obtain ⟨f, a, hv, hfl, hal, hf, haa⟩ := decodeE_app_inv hE
    obtain ⟨f', st1, a', st2, h1, h2, h3⟩ := go_app_inv hv hfl hal hrun
    have R1 := kid_stays hn hkn (ih f hfl) hwf ha hl (by rw [hf]; rfl) h1
    have R2 := kid_stays hn hkn (ih a hal) R1.wf (ha.ext R1.ext) (lvOK_ext R1.ext hl) (by rw [decodeE_ext R1.ext haa]; rfl) h2
    have R3 := make_stays (v := .app f' a') R2.wf ⟨isSome_ext R2.ext R1.dec, R2.dec⟩ h3
    refine ⟨R3.wf, (R1.ext.trans R2.ext).trans R3.ext, R3.dec, fun t ht hxt => ?_⟩
    have x2 : ExtN st2 t := ExtN.trans_left R3.ext hxt
    have x1 : ExtN st1 t := ExtN.trans_left R2.ext x2
    rw [go_app ((ExtN.trans_left R1.ext x1).viewE? hv) hfl hal (R1.again t ht x1) (R2.again t ht x2)]
    exact R3.again t ht hxt
  | lam T B =>
    obtain ⟨ty, b, hv, htl, hbl, hty, hb⟩ := decodeE_lam_inv hE
    obtain ⟨ty', st1, b', st2, h1, h2, h3⟩ := go_lam_inv hv htl hbl hrun
    have R1 := kid_stays hn hkn (ih ty htl) hwf ha hl (by rw [hty]; rfl) h1
    have R2 := kid_stays hn hkn (ih b hbl) R1.wf (ha.ext R1.ext) (lvOK_ext R1.ext hl) (by rw [decodeE_ext R1.ext hb]; rfl) h2
    have R3 := make_stays (v := .lam ty' b') R2.wf ⟨isSome_ext R2.ext R1.dec, R2.dec⟩ h3
    refine ⟨R3.wf, (R1.ext.trans R2.ext).trans R3.ext, R3.dec, fun t ht hxt => ?_⟩
    have x2 : ExtN st2 t := ExtN.trans_left R3.ext hxt
    have x1 : ExtN st1 t := ExtN.trans_left R2.ext x2
    rw [go_lam ((ExtN.trans_left R1.ext x1).viewE? hv) htl hbl (R1.again t ht x1) (R2.again t ht x2)]
    exact R3.again t ht hxt
  | forallE T B =>
    obtain ⟨ty, b, hv, htl, hbl, hty, hb⟩ := decodeE_forallE_inv hE
    obtain ⟨ty', st1, b', st2, h1, h2, h3⟩ := go_pi_inv hv htl hbl hrun
    have R1 := kid_stays hn hkn (ih ty htl) hwf ha hl (by rw [hty]; rfl) h1
    have R2 := kid_stays hn hkn (ih b hbl) R1.wf (ha.ext R1.ext) (lvOK_ext R1.ext hl) (by rw [decodeE_ext R1.ext hb]; rfl) h2
    have R3 := make_stays (v := .forallE ty' b') R2.wf ⟨isSome_ext R2.ext R1.dec, R2.dec⟩ h3
    refine ⟨R3.wf, (R1.ext.trans R2.ext).trans R3.ext, R3.dec, fun t ht hxt => ?_⟩
    have x2 : ExtN st2 t := ExtN.trans_left R3.ext hxt
    have x1 : ExtN st1 t := ExtN.trans_left R2.ext x2
    rw [go_pi ((ExtN.trans_left R1.ext x1).viewE? hv) htl hbl (R1.again t ht x1) (R2.again t ht x2)]
    exact R3.again t ht hxt
  | letE T X B =>
    obtain ⟨ty, x, b, hv, htl, hxl, hbl, hty, hxx, hb⟩ := decodeE_letE_inv hE
    obtain ⟨ty', st1, x', st2, b', st3, h1, h2, h3, h4⟩ := go_letE_inv hv htl hxl hbl hrun
    have R1 := kid_stays hn hkn (ih ty htl) hwf ha hl (by rw [hty]; rfl) h1
    have R2 := kid_stays hn hkn (ih x hxl) R1.wf (ha.ext R1.ext) (lvOK_ext R1.ext hl) (by rw [decodeE_ext R1.ext hxx]; rfl) h2
    have e2 := R1.ext.trans R2.ext
    have R3 := kid_stays hn hkn (ih b hbl) R2.wf (ha.ext e2) (lvOK_ext e2 hl) (by rw [decodeE_ext e2 hb]; rfl) h3
    have R4 := make_stays (v := .letE ty' x' b') R3.wf
      ⟨isSome_ext (R2.ext.trans R3.ext) R1.dec, isSome_ext R3.ext R2.dec, R3.dec⟩ h4
    refine ⟨R4.wf, (e2.trans R3.ext).trans R4.ext, R4.dec, fun t ht hxt => ?_⟩
    have x3 : ExtN st3 t := ExtN.trans_left R4.ext hxt
    have x2 : ExtN st2 t := ExtN.trans_left R3.ext x3
    have x1 : ExtN st1 t := ExtN.trans_left R2.ext x2
    rw [go_letE ((ExtN.trans_left R1.ext x1).viewE? hv) htl hxl hbl (R1.again t ht x1) (R2.again t ht x2) (R3.again t ht x3)]
    exact R4.again t ht hxt
  | proj N i X =>
    obtain ⟨nh, eh, hv, -, hel, hn', he⟩ := decodeE_proj_inv hE
    obtain ⟨e', st1, h1, h2⟩ := go_proj_inv hv hel hrun
    have R1 := kid_stays hn hkn (ih eh hel) hwf ha hl (by rw [he]; rfl) h1
    have R2 := make_stays (v := .proj nh i e') R1.wf ⟨by rw [decodeN_ext R1.ext hn']; rfl, R1.dec⟩ h2
    refine ⟨R2.wf, R1.ext.trans R2.ext, R2.dec, fun t ht hxt => ?_⟩
    have x1 : ExtN st1 t := ExtN.trans_left R2.ext hxt
    rw [go_proj ((ExtN.trans_left R1.ext x1).viewE? hv) hel (R1.again t ht x1)]
    exact R2.again t ht hxt

/-- **The one walk's answer stays.** -/
theorem go_stays {h r : Handle} {d : Nat} {st st' : Store} (hwf : st.WF2) (ha : ArgsDec st args As) (hl : LvOK ks us st = true)
    (hn : n ≤ args.size) (hkn : k ≤ n) (hd : (st.decodeE h).isSome) (hrun : go ks us args n k h d st = some (r, st')) :
    st'.WF2 ∧ Ext st st' ∧ (st'.decodeE r).isSome ∧ ∀ t : Store, t.WF2 → ExtN st' t → go ks us args n k h d t = some (r, t) :=
  have R := go_stays_at hn hkn h d st r st' hwf ha hl hd hrun
  ⟨R.wf, R.ext, R.dec, R.again⟩

/-! ## At the top -/

/-- Whether every name stands for itself is the same in every store that keeps the entries, when the levels decode. -/
theorem idle_extN {st t : Store} (hl : LvOK ks us st = true) (hx : ExtN st t) : idle ks us t = idle ks us st := by
  have hu : ∀ p ∈ ks.zip us, t.viewL? p.2 = st.viewL? p.2 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    rw [List.length_zip] at hi
    rw [List.getElem_zip]
    simp only
    have hu : us[i]'(by omega) ∈ us.take (min ks.length us.length) := List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩
    generalize us[i]'(by omega) = u at hu ⊢
    have hd : (st.decodeL u).isSome := by
      unfold LvOK at hl
      rw [List.all_eq_true] at hl
      exact hl u hu
    cases hv : st.viewL? u with
    | none => rw [decodeL.eq_def, hv] at hd; cases hd
    | some v => exact hx.lift.viewL? hv
  unfold idle
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor <;> intro h p hp <;> have := h p hp <;>
    simpa only [hu p hp] using this

/-- **The answer of `inst_lr`, when it was the one walk's, stays**: it may be kept across calls. -/
theorem topF_stays {h r : Handle} {st st' : Store} (hwf : st.WF2) (ha : ArgsDec st args As) (hl : LvOK ks us st = true)
    (hd : (st.decodeE h).isSome) (hlp : st.hasLP h = true) (hc : lbrCut st h 0 = false) (hs : args.size ≤ 65534) (hrg : lbrCut st h args.size = true) (hks : ks ≠ [])
    (hid : idle ks us st = false) (hrun : go ks us args args.size args.size h 0 st = some (r, st')) :
    Stays (topF false ks us args h) st' r := by
  obtain ⟨hw, hx, hr, hag⟩ := go_stays hwf ha hl (Nat.le_refl _) (Nat.le_refl _) hd hrun
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hr
  intro t ht hxt
  have hx0 : ExtN st t := ExtN.trans_left hx hxt
  obtain ⟨R', hR'⟩ := decodeE_someN ht.toWF hxt hR
  refine ⟨?_, by rw [hR']; rfl⟩
  have e1 : t.hasLP h = true := (hasLP_keptN hx0 hd).trans hlp
  have e2 : lbrCut t h 0 = false := (lbrCut_extN hx0 hE 0).trans hc
  have e3 : idle ks us t = false := (idle_extN hl hx0).trans hid
  have e5 : lbrCut t h args.size = true := (lbrCut_extN hx0 hE args.size).trans hrg
  have e4 : ¬ (false = true ∨ 65534 < args.size ∨ lbrCut t h args.size = false ∨ ks = []) := by
    rintro (h | h | h | h)
    · cases h
    · omega
    · rw [e5] at h; cases h
    · exact hks h
  unfold topF
  rw [e1, e2, e3, ite_eq_right e4]
  simp only [Bool.true_eq_false, Bool.false_eq_true, ite_false]
  exact hag t ht hxt

end ConLecheX86.F2.Prove.Walk.Lr
