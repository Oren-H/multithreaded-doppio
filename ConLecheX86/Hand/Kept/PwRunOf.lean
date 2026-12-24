import ConLecheX86.Hand.Kept.PwRun
import ConLecheX86.Prove.View.RBitsDef
import ConLecheX86.Prove.View.RBitsCtx
import ConLecheX86.F2.Prove.F11.ExtKeep.PropPW
import ConLecheX86.F2.Prove.F11.ExtKeep.Levels
import ConLecheX86.M1.LinkRestrict

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.Hand.Kept.PwRun

open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot

set_option autoImplicit false

/-- Every node of `a`, with its entry, is a node of `b` at the same handle. -/
def Incl (a b : Store) : Prop := ∀ (h : Handle) (ent : Entry), a.nodes[h]? = some ent → b.nodes[h]? = some ent

theorem Incl.refl (a : Store) : Incl a a := fun _ _ h => h

theorem Incl.trans {a b c : Store} (h₁ : Incl a b) (h₂ : Incl b c) : Incl a c := fun h e he => h₂ h e (h₁ h e he)

theorem Incl.of_ext {a b : Store} (hx : Store.Ext a b) : Incl a b := hx.nodes

theorem Incl.node? {a b : Store} (hi : Incl a b) {h : Handle} {v : Node} (hv : a.node? h = some v) :
    b.node? h = some v := by
  unfold Store.node? at hv ⊢
  cases he : a.nodes[h]? with
  | none => rw [he] at hv; cases hv
  | some ent => rw [he] at hv; rw [hi h ent he]; exact hv

theorem Incl.viewE? {a b : Store} (hi : Incl a b) {h : Handle} {v : NodeE} (hv : a.viewE? h = some v) :
    b.viewE? h = some v := by
  unfold Store.viewE? at hv ⊢
  cases hn : a.node? h with
  | none => rw [hn] at hv; cases hv
  | some w => rw [hn] at hv; rw [hi.node? hn]; exact hv

theorem Incl.viewL? {a b : Store} (hi : Incl a b) {h : Handle} {v : NodeL} (hv : a.viewL? h = some v) :
    b.viewL? h = some v := by
  unfold Store.viewL? at hv ⊢
  cases hn : a.node? h with
  | none => rw [hn] at hv; cases hv
  | some w => rw [hn] at hv; rw [hi.node? hn]; exact hv

theorem Incl.viewLs? {a b : Store} (hi : Incl a b) {h : Handle} {v : List Handle} (hv : a.viewLs? h = some v) :
    b.viewLs? h = some v := by
  unfold Store.viewLs? at hv ⊢
  cases hn : a.node? h with
  | none => rw [hn] at hv; cases hv
  | some w => rw [hn] at hv; rw [hi.node? hn]; exact hv

theorem Incl.viewN? {a b : Store} (hi : Incl a b) {h : Handle} {v : NodeN} (hv : a.viewN? h = some v) :
    b.viewN? h = some v := by
  unfold Store.viewN? at hv ⊢
  cases hn : a.node? h with
  | none => rw [hn] at hv; cases hv
  | some w => rw [hn] at hv; rw [hi.node? hn]; exact hv

theorem Incl.viewS? {a b : Store} (hi : Incl a b) {h : Handle} {v : String} (hv : a.viewS? h = some v) :
    b.viewS? h = some v := by
  unfold Store.viewS? at hv ⊢
  cases hn : a.node? h with
  | none => rw [hn] at hv; cases hv
  | some w => rw [hn] at hv; rw [hi.node? hn]; exact hv

theorem Incl.hdrD {a b : Store} (hi : Incl a b) {h : Handle} (hn : (a.node? h).isSome = true) :
    b.hdrD h = a.hdrD h := by
  unfold Store.hdrD Store.hdr?
  unfold Store.node? at hn
  cases he : a.nodes[h]? with
  | none => rw [he] at hn; cases hn
  | some ent => rw [hi h ent he]

theorem Incl.hasLP {a b : Store} (hi : Incl a b) {h : Handle} (hn : (a.node? h).isSome = true) :
    b.hasLP h = a.hasLP h := by
  unfold Store.hasLP; rw [hi.hdrD hn]

theorem Incl.lsLen? {a b : Store} (hi : Incl a b) {h : Handle} {n : Nat} (hv : a.lsLen? h = some n) :
    b.lsLen? h = some n := by
  unfold Store.lsLen? at hv ⊢
  cases hl : a.viewLs? h with
  | none => rw [hl] at hv; cases hv
  | some l => rw [hl] at hv; rw [hi.viewLs? hl]; exact hv

open ConLecheX86.Link in
theorem Incl.decodeN {a b : Store} (hx : Incl a b) {h : Handle} {n : Name}
    (hd : a.decodeN h = some n) : b.decodeN h = some n := by
  induction n generalizing h with
  | anonymous => exact (decodeN_intro (v := .anonymous) (hx.viewN? (decodeN_inv hd)))
  | str p x ih =>
    obtain ⟨ph, xh, hv, h1, h2, hp, hs⟩ := decodeN_inv hd
    exact decodeN_intro (hx.viewN? hv) h1 h2 (ih hp) (hx.viewS? hs)
  | num p k ih =>
    obtain ⟨ph, hv, h1, hp⟩ := decodeN_inv hd
    exact decodeN_intro (hx.viewN? hv) h1 (ih hp)

open ConLecheX86.Link in
theorem Incl.decodeL {a b : Store} (hx : Incl a b) {h : Handle} {u : Level}
    (hd : a.decodeL h = some u) : b.decodeL h = some u := by
  induction u generalizing h with
  | zero => exact (decodeL_intro (v := .zero) (hx.viewL? (decodeL_inv hd)))
  | succ u ih =>
    obtain ⟨a, hv, h1, ha⟩ := decodeL_inv hd
    exact decodeL_intro (hx.viewL? hv) h1 (ih ha)
  | max u w ihu ihw =>
    obtain ⟨a, b, hv, h1, h2, ha, hb⟩ := decodeL_inv hd
    exact decodeL_intro (hx.viewL? hv) h1 h2 (ihu ha) (ihw hb)
  | imax u w ihu ihw =>
    obtain ⟨a, b, hv, h1, h2, ha, hb⟩ := decodeL_inv hd
    exact decodeL_intro (hx.viewL? hv) h1 h2 (ihu ha) (ihw hb)
  | param n =>
    obtain ⟨nh, hv, h1, hn⟩ := decodeL_inv hd
    exact decodeL_intro (hx.viewL? hv) h1 (hx.decodeN hn)

/-! ## The replay of a run that leaves the state as it is -/

/-- **Replay**: every ok run of `m` at a state with store `st` that leaves the state as it is answers the same
in `m'` at every state with store `st'`, and leaves that state as it is. -/
def Rep {α : Type} (st st' : Store) (m m' : RM α) : Prop :=
  ∀ (σ σ' : RState) (a : α), σ.store = st → σ'.store = st' → m σ = .ok (a, σ) → m' σ' = .ok (a, σ')

theorem bind_of_ok {α β : Type} {x : RM α} {f : α → RM β} {s s₁ : RState} {a : α}
    (h : x s = .ok (a, s₁)) : (x >>= f) s = f a s₁ := by
  show (x s >>= fun p => f p.1 p.2) = _
  rw [h]; rfl

theorem Rep.pure {α : Type} (st st' : Store) (a : α) : Rep st st' (pure a) (pure a) := by
  intro σ σ' b _ _ h
  obtain ⟨rfl, -⟩ := gen_pure_ok h
  rfl

theorem Rep.throw {α : Type} (st st' : Store) (e : Stop) : Rep st st' (throw e : RM α) (throw e) := by
  intro σ σ' b _ _ h
  exact (gen_throw_ok h).elim

/-- The bind: the continuation is replayed at every answer the first part gives at a state of store `st`. -/
theorem Rep.bind {α β : Type} {st st' : Store} {m m' : RM α} {f f' : α → RM β} (hs : KStateSame m)
    (hm : Rep st st' m m')
    (hf : ∀ (a : α) (σ : RState), σ.store = st → m σ = .ok (a, σ) → Rep st st' (f a) (f' a)) :
    Rep st st' (m >>= f) (m' >>= f') := by
  intro σ σ' b hσ hσ' h
  obtain ⟨a, s₁, h1, h2⟩ := gen_bind_ok h
  have hs1 : s₁ = σ := hs σ s₁ a h1
  subst hs1
  rw [bind_of_ok (hm _ σ' a hσ hσ' h1)]
  exact hf a _ hσ h1 _ σ' b hσ hσ' h2

/-- What `get` and a pure step on the store answer. -/
theorem get_bind_run {α : Type} (k : RState → RM α) (s : RState) : ((get : RM RState) >>= k) s = k s s := rfl

/-- A read of the store: `viewE`. -/
theorem viewE_ok {h : H} {s s' : RState} {v : NodeE} (hr : viewE h s = .ok (v, s')) :
    s.store.viewE? h = some v ∧ s' = s := by
  unfold viewE at hr
  rw [get_bind_run] at hr
  cases hv : s.store.viewE? h with
  | none => simp only [hv] at hr; exact (gen_throw_ok hr).elim
  | some w => simp only [hv] at hr; obtain ⟨rfl, rfl⟩ := gen_pure_ok hr; exact ⟨rfl, rfl⟩

theorem viewE_of {h : H} {s : RState} {v : NodeE} (hv : s.store.viewE? h = some v) :
    viewE h s = .ok (v, s) := by
  unfold viewE; rw [get_bind_run]; simp only [hv]; rfl

theorem Rep.viewE {st st' : Store} (hi : Incl st st') (h : H) :
    Rep st st' (ConLecheX86.Model.viewE h) (ConLecheX86.Model.viewE h) := by
  intro σ σ' v hσ hσ' hr
  obtain ⟨hv, -⟩ := viewE_ok hr
  rw [hσ] at hv
  exact viewE_of (by rw [hσ']; exact hi.viewE? hv)

theorem readS_ok {α : Type} {f : Store → Option α} {s s' : RState} {a : α} (hr : Red.readS f s = .ok (a, s')) :
    f s.store = some a ∧ s' = s := by
  unfold Red.readS at hr
  rw [get_bind_run] at hr
  cases hv : f s.store with
  | none => simp only [hv] at hr; exact (gen_throw_ok hr).elim
  | some w => simp only [hv] at hr; obtain ⟨rfl, rfl⟩ := gen_pure_ok hr; exact ⟨rfl, rfl⟩

theorem readS_of {α : Type} {f : Store → Option α} {s : RState} {a : α} (hv : f s.store = some a) :
    Red.readS f s = .ok (a, s) := by
  unfold Red.readS; rw [get_bind_run]; simp only [hv]; rfl

/-- A read `readS f` replays when `f` answers alike on the larger store. -/
theorem Rep.readS {α : Type} {st st' : Store} {f : Store → Option α}
    (hf : ∀ a, f st = some a → f st' = some a) : Rep st st' (Red.readS f) (Red.readS f) := by
  intro σ σ' a hσ hσ' hr
  obtain ⟨hv, -⟩ := readS_ok hr
  rw [hσ] at hv
  exact readS_of (by rw [hσ']; exact hf a hv)

theorem lsLen_ok {h : H} {s s' : RState} {n : Nat} (hr : lsLen h s = .ok (n, s')) :
    s.store.lsLen? h = some n ∧ s' = s := by
  unfold lsLen at hr
  rw [get_bind_run] at hr
  cases hv : s.store.lsLen? h with
  | none => simp only [hv] at hr; exact (gen_throw_ok hr).elim
  | some w => simp only [hv] at hr; obtain ⟨rfl, rfl⟩ := gen_pure_ok hr; exact ⟨rfl, rfl⟩

theorem Rep.lsLen {st st' : Store} (hi : Incl st st') (h : H) :
    Rep st st' (ConLecheX86.Model.lsLen h) (ConLecheX86.Model.lsLen h) := by
  intro σ σ' n hσ hσ' hr
  obtain ⟨hv, -⟩ := lsLen_ok hr
  rw [hσ] at hv
  have hv' : σ'.store.lsLen? h = some n := by rw [hσ']; exact hi.lsLen? hv
  unfold ConLecheX86.Model.lsLen; rw [get_bind_run]; simp only [hv']; rfl

theorem findC_ok {fe : EnvV} {n : H} {s s' : RState} {r : Option CInfoH} (hr : findC fe n s = .ok (r, s')) :
    r = fe.findV s.store n ∧ s' = s := by
  unfold findC at hr
  rw [get_bind_run] at hr
  obtain ⟨h1, h2⟩ := gen_pure_ok hr
  exact ⟨h1, h2⟩

theorem Rep.findC {st st' : Store} {fe fe' : EnvV} {n : H} (hn : fe'.findV st' n = fe.findV st n) :
    Rep st st' (ConLecheX86.Model.findC fe n) (ConLecheX86.Model.findC fe' n) := by
  intro σ σ' r hσ hσ' hr
  obtain ⟨hv, -⟩ := findC_ok hr
  unfold ConLecheX86.Model.findC; rw [get_bind_run, hσ', hn, ← hσ, ← hv]; rfl

end ConLecheX86.Hand.Kept.PwRun

/-! Part B: the spine reads on a larger store, and their replays. -/

namespace ConLecheX86.Hand.Kept.PwRun

open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.KnotKeepM3c ConLecheX86.Prove.F11.KnotKeepInfer

set_option autoImplicit false

theorem Incl.appFnS {a b : Store} (hi : Incl a b) :
    ∀ (h : Handle) {r : Handle}, Red.appFnS a h = some r → Red.appFnS b h = some r := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro r hr
    rw [Red.appFnS] at hr ⊢
    cases hv : a.viewE? h with
    | none => rw [hv] at hr; cases hr
    | some v =>
      rw [hi.viewE? hv]; rw [hv] at hr
      cases v with
      | app f x =>
        dsimp only at hr ⊢
        by_cases hf : f < h
        · rw [if_pos hf] at hr ⊢; exact ih _ hf hr
        · rw [if_neg hf] at hr; cases hr
      | _ => exact hr

theorem Incl.appArgsAccS {a b : Store} (hi : Incl a b) :
    ∀ (h : Handle) {acc r : List Handle}, Red.appArgsAccS a h acc = some r → Red.appArgsAccS b h acc = some r := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc r hr
    rw [Red.appArgsAccS] at hr ⊢
    cases hv : a.viewE? h with
    | none => rw [hv] at hr; cases hr
    | some v =>
      rw [hi.viewE? hv]; rw [hv] at hr
      cases v with
      | app f x =>
        dsimp only at hr ⊢
        by_cases hf : f < h
        · rw [if_pos hf] at hr ⊢; exact ih _ hf hr
        · rw [if_neg hf] at hr; cases hr
      | _ => exact hr

theorem Incl.numArgsS {a b : Store} (hi : Incl a b) :
    ∀ (h : Handle) {n r : Nat}, Red.numArgsS a h n = some r → Red.numArgsS b h n = some r := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro n r hr
    rw [Red.numArgsS] at hr ⊢
    cases hv : a.viewE? h with
    | none => rw [hv] at hr; cases hr
    | some v =>
      rw [hi.viewE? hv]; rw [hv] at hr
      cases v with
      | app f x =>
        dsimp only at hr ⊢
        by_cases hf : f < h
        · rw [if_pos hf] at hr ⊢; exact ih _ hf hr
        · rw [if_neg hf] at hr; cases hr
      | _ => exact hr

theorem Rep.appFn {st st' : Store} (hi : Incl st st') (h : Handle) : Rep st st' (Red.appFn h) (Red.appFn h) :=
  Rep.readS (fun _ hr => hi.appFnS h hr)

theorem Rep.appArgs {st st' : Store} (hi : Incl st st') (h : Handle) :
    Rep st st' (Red.appArgs h) (Red.appArgs h) :=
  Rep.readS (fun _ hr => hi.appArgsAccS h hr)

theorem Rep.numArgs {st st' : Store} (hi : Incl st st') (h : Handle) :
    Rep st st' (Red.numArgs h) (Red.numArgs h) :=
  Rep.readS (fun _ hr => hi.numArgsS h hr)

theorem Rep.lsView {st st' : Store} (hi : Incl st st') (h : Handle) :
    Rep st st' (Red.lsView h) (Red.lsView h) :=
  Rep.readS (fun _ hr => hi.viewLs? hr)

theorem appFn_ok {h : Handle} {s s' : RState} {r : Handle} (hr : Red.appFn h s = .ok (r, s')) :
    Red.appFnS s.store h = some r ∧ s' = s := readS_ok hr

theorem appArgs_ok {h : Handle} {s s' : RState} {r : List Handle} (hr : Red.appArgs h s = .ok (r, s')) :
    Red.appArgsAccS s.store h [] = some r ∧ s' = s := readS_ok hr

/-- `lamProjH?` reads only `λ` and `bvar` nodes: it replays on every larger store. -/
theorem rep_lamProjH {st st' : Store} (hi : Incl st st') :
    ∀ (h : H) (k : Nat), Rep st st' (M3c.lamProjH? k h) (M3c.lamProjH? k h) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro k
    rw [M3c.lamProjH?]
    refine Rep.bind (kStateSame_viewE h) (Rep.viewE hi h) (fun v σ hσ hv => ?_)
    cases v with
    | lam ty b =>
      dsimp only
      by_cases hb : b < h
      · rw [if_pos hb]; exact ih _ hb _
      · rw [if_neg hb]; exact Rep.throw _ _ _
    | bvar j => exact Rep.pure _ _ _
    | _ => exact Rep.pure _ _ _

end ConLecheX86.Hand.Kept.PwRun

/-! Part C: the resolution of a handle at an environment, and the replay with a property of the answer. -/

namespace ConLecheX86.Hand.Kept.PwRun

open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.KnotKeepM3c ConLecheX86.Prove.F11.KnotKeepInfer

set_option autoImplicit false

/-- What the decode of an expression node is, by the node's kind (the kinds the walk descends into). -/
def DecRel (st : Store) : NodeE → Expr → Prop
  | .app f a, e => ∃ ef ea, e = .app ef ea ∧ st.decodeE f = some ef ∧ st.decodeE a = some ea
  | .lam t b, e => ∃ et eb, e = .lam et eb ∧ st.decodeE t = some et ∧ st.decodeE b = some eb
  | .forallE t b, e => ∃ et eb, e = .forallE et eb ∧ st.decodeE t = some et ∧ st.decodeE b = some eb
  | .letE t v b, e => ∃ et ev eb, e = .letE et ev eb ∧ st.decodeE t = some et ∧ st.decodeE v = some ev ∧
      st.decodeE b = some eb
  | .fvar _ t, e => ∃ i et, e = .fvar i et ∧ st.decodeE t = some et
  | .const n _, e => ∃ N Us, e = .const N Us ∧ st.decodeN n = some N
  | _, _ => True

open ConLecheX86.Link in
theorem decRel {st : Store} {h : Handle} {e : Expr} {v : NodeE} (hd : st.decodeE h = some e)
    (hv : st.viewE? h = some v) : DecRel st v e := by
  cases e with
  | bvar i =>
    have h' := decodeE_bvar_inv hd; rw [hv] at h'; cases h'; trivial
  | fvar idx ty =>
    obtain ⟨i, t, -, h', -, ht⟩ := decodeE_fvar_inv hd; rw [hv] at h'; cases h'; exact ⟨_, _, rfl, ht⟩
  | sort u =>
    obtain ⟨uh, h', -⟩ := decodeE_sort_inv hd; rw [hv] at h'; cases h'; trivial
  | const n us =>
    obtain ⟨nh, ush, h', -, -, hn, -⟩ := decodeE_const_inv hd; rw [hv] at h'; cases h'; exact ⟨_, _, rfl, hn⟩
  | app f a =>
    obtain ⟨fh, ah, h', -, -, hf, ha⟩ := decodeE_app_inv hd; rw [hv] at h'; cases h'; exact ⟨_, _, rfl, hf, ha⟩
  | lam t b =>
    obtain ⟨th, bh, h', -, -, ht, hb⟩ := decodeE_lam_inv hd; rw [hv] at h'; cases h'; exact ⟨_, _, rfl, ht, hb⟩
  | forallE t b =>
    obtain ⟨th, bh, h', -, -, ht, hb⟩ := decodeE_forallE_inv hd; rw [hv] at h'; cases h'
    exact ⟨_, _, rfl, ht, hb⟩
  | letE t x b =>
    obtain ⟨th, xh, bh, h', -, -, -, ht, hx, hb⟩ := decodeE_letE_inv hd; rw [hv] at h'; cases h'
    exact ⟨_, _, _, rfl, ht, hx, hb⟩
  | lit l =>
    cases l with
    | natVal k => have h' := decodeE_natLit_inv hd; rw [hv] at h'; cases h'; trivial
    | strVal s => obtain ⟨sh, h', -⟩ := decodeE_strLit_inv hd; rw [hv] at h'; cases h'; trivial
    | byteArrayVal s => obtain ⟨sh, h', -⟩ := decodeE_byteLit_inv hd; rw [hv] at h'; cases h'; trivial
  | proj s i x =>
    obtain ⟨sh, xh, h', -⟩ := decodeE_proj_inv hd; rw [hv] at h'; cases h'; trivial

/-- **The node at `h` decodes to an expression whose constants resolve at `env`** (what a set R bit gives,
`Store.ResOK`). -/
def RH (st : Store) (env : Env) (h : Handle) : Prop := ∃ e, st.decodeE h = some e ∧ ConLecheX86.Model.ResT env e

theorem RH.app {st : Store} {env : Env} {h f a : Handle} (hr : RH st env h) (hv : st.viewE? h = some (.app f a)) :
    RH st env f ∧ RH st env a := by
  obtain ⟨e, hd, hres⟩ := hr
  obtain ⟨ef, ea, rfl, hf, ha⟩ := decRel hd hv
  simp only [ResT, resolves, Bool.and_eq_true] at hres
  exact ⟨⟨ef, hf, hres.1⟩, ⟨ea, ha, hres.2⟩⟩

theorem RH.forallE {st : Store} {env : Env} {h t b : Handle} (hr : RH st env h)
    (hv : st.viewE? h = some (.forallE t b)) : RH st env t ∧ RH st env b := by
  obtain ⟨e, hd, hres⟩ := hr
  obtain ⟨et, eb, rfl, ht, hb⟩ := decRel hd hv
  simp only [ResT, resolves, Bool.and_eq_true] at hres
  exact ⟨⟨et, ht, hres.1⟩, ⟨eb, hb, hres.2⟩⟩

theorem RH.fvar {st : Store} {env : Env} {h t : Handle} {i : Nat} (hr : RH st env h)
    (hv : st.viewE? h = some (.fvar i t)) : RH st env t := by
  obtain ⟨e, hd, hres⟩ := hr
  obtain ⟨_, et, rfl, ht⟩ := decRel hd hv
  simp only [ResT, resolves] at hres
  exact ⟨et, ht, hres⟩

theorem RH.const {st : Store} {env : Env} {h n us : Handle} (hr : RH st env h)
    (hv : st.viewE? h = some (.const n us)) : ∃ N, st.decodeN n = some N ∧ (env.find? N).isSome = true := by
  obtain ⟨e, hd, hres⟩ := hr
  obtain ⟨N, Us, rfl, hn⟩ := decRel hd hv
  simp only [ResT, resolves] at hres
  exact ⟨N, hn, hres⟩

theorem RH.appFnS {st : Store} {env : Env} :
    ∀ (h : Handle) {r : Handle}, RH st env h → Red.appFnS st h = some r → RH st env r := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro r hr hs
    rw [Red.appFnS] at hs
    cases hv : st.viewE? h with
    | none => rw [hv] at hs; cases hs
    | some v =>
      rw [hv] at hs
      cases v with
      | app f x =>
        dsimp only at hs
        by_cases hf : f < h
        · rw [if_pos hf] at hs; exact ih _ hf (hr.app hv).1 hs
        · rw [if_neg hf] at hs; cases hs
      | _ => cases hs; exact hr

theorem RH.appArgsAccS {st : Store} {env : Env} :
    ∀ (h : Handle) {acc r : List Handle}, RH st env h → (∀ x ∈ acc, RH st env x) →
      Red.appArgsAccS st h acc = some r → ∀ x ∈ r, RH st env x := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc r hr hacc hs
    rw [Red.appArgsAccS] at hs
    cases hv : st.viewE? h with
    | none => rw [hv] at hs; cases hs
    | some v =>
      rw [hv] at hs
      cases v with
      | app f x =>
        dsimp only at hs
        by_cases hf : f < h
        · rw [if_pos hf] at hs
          refine ih _ hf (hr.app hv).1 ?_ hs
          intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact (hr.app hv).2
          · exact hacc y hy
        · rw [if_neg hf] at hs; cases hs
      | _ => cases hs; exact hacc

theorem RH.getD {st : Store} {env : Env} {l : List Handle} {d : Handle} (i : Nat) (hl : ∀ x ∈ l, RH st env x)
    (hd : RH st env d) : RH st env (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simpa using hd
  | some x => simpa using hl x (List.mem_of_getElem? h)

/-! ## Replay with a property of the answer -/

def RepP {α : Type} (st st' : Store) (m m' : RM α) (P : α → Prop) : Prop :=
  ∀ (σ σ' : RState) (a : α), σ.store = st → σ'.store = st' → m σ = .ok (a, σ) → m' σ' = .ok (a, σ') ∧ P a

theorem RepP.of_rep {α : Type} {st st' : Store} {m m' : RM α} {P : α → Prop} (hm : Rep st st' m m')
    (hP : ∀ (σ : RState) (a : α), σ.store = st → m σ = .ok (a, σ) → P a) : RepP st st' m m' P :=
  fun σ σ' a hσ hσ' h => ⟨hm σ σ' a hσ hσ' h, hP σ a hσ h⟩

theorem RepP.pure {α : Type} {st st' : Store} {P : α → Prop} {a : α} (hP : P a) :
    RepP st st' (pure a) (pure a) P := by
  intro σ σ' b _ _ h
  obtain ⟨rfl, -⟩ := gen_pure_ok h
  exact ⟨rfl, hP⟩

theorem RepP.throw {α : Type} {st st' : Store} {P : α → Prop} (e : Stop) :
    RepP st st' (throw e : RM α) (throw e) P := by
  intro σ σ' b _ _ h
  exact (gen_throw_ok h).elim

theorem RepP.bind {α β : Type} {st st' : Store} {m m' : RM α} {f f' : α → RM β} {P : α → Prop} {Q : β → Prop}
    (hs : KStateSame m) (hm : RepP st st' m m' P)
    (hf : ∀ (a : α) (σ : RState), σ.store = st → m σ = .ok (a, σ) → P a → RepP st st' (f a) (f' a) Q) :
    RepP st st' (m >>= f) (m' >>= f') Q := by
  intro σ σ' b hσ hσ' h
  obtain ⟨a, s₁, h1, h2⟩ := gen_bind_ok h
  have hs1 : s₁ = σ := hs σ s₁ a h1
  subst hs1
  obtain ⟨h1', hPa⟩ := hm _ σ' a hσ hσ' h1
  rw [bind_of_ok h1']
  exact hf a _ hσ h1 hPa _ σ' b hσ hσ' h2

theorem RepP.viewE {st st' : Store} (hi : Incl st st') (h : H) :
    RepP st st' (ConLecheX86.Model.viewE h) (ConLecheX86.Model.viewE h) (fun v => st.viewE? h = some v) :=
  RepP.of_rep (Rep.viewE hi h) (fun σ v hσ hr => by rw [← hσ]; exact (viewE_ok hr).1)

theorem RepP.appFn {st st' : Store} (hi : Incl st st') (h : Handle) :
    RepP st st' (Red.appFn h) (Red.appFn h) (fun r => Red.appFnS st h = some r) :=
  RepP.of_rep (Rep.appFn hi h) (fun σ r hσ hr => by rw [← hσ]; exact (appFn_ok hr).1)

theorem RepP.appArgs {st st' : Store} (hi : Incl st st') (h : Handle) :
    RepP st st' (Red.appArgs h) (Red.appArgs h) (fun r => Red.appArgsAccS st h [] = some r) :=
  RepP.of_rep (Rep.appArgs hi h) (fun σ r hσ hr => by rw [← hσ]; exact (appArgs_ok hr).1)

theorem RepP.findC {st st' : Store} {fe fe' : EnvV} {n : H} (hn : fe'.findV st' n = fe.findV st n) :
    RepP st st' (ConLecheX86.Model.findC fe n) (ConLecheX86.Model.findC fe' n) (fun r => r = fe.findV st n) :=
  RepP.of_rep (Rep.findC hn) (fun σ r hσ hr => by rw [← hσ]; exact (findC_ok hr).1)

theorem RepP.triv {α : Type} {st st' : Store} {m m' : RM α} (hm : Rep st st' m m') :
    RepP st st' m m' (fun _ => True) := RepP.of_rep hm (fun _ _ _ _ => trivial)

end ConLecheX86.Hand.Kept.PwRun

/-! Part D: the walk of `proofPWLH` replays on a larger store and a later view, at resolved handles. -/

namespace ConLecheX86.Hand.Kept.PwRun

open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.KnotKeepM3c ConLecheX86.Prove.F11.KnotKeepInfer
open ConLecheX86.Prove.F11.ExtKeep.PropPW

set_option autoImplicit false

/-- **The finds of the later view at resolved names are the finds of the first** (at `st`, `fe`). -/
def FindOK (env : Env) (fe fe' : EnvV) (st st' : Store) : Prop :=
  ∀ (n : Handle) (N : Name), st.decodeN n = some N → (env.find? N).isSome = true → fe'.findV st' n = fe.findV st n

theorem FindOK.const {env : Env} {fe fe' : EnvV} {st st' : Store} (hF : FindOK env fe fe' st st') {h n us : Handle}
    (hr : RH st env h) (hv : st.viewE? h = some (.const n us)) : fe'.findV st' n = fe.findV st n := by
  obtain ⟨N, hN, hs⟩ := hr.const hv
  exact hF n N hN hs

/-- **The datum's level arguments decode**: every level handle of every substitution. -/
def DOK (st : Store) : M3c.PWDatum → Prop
  | .never => True
  | .lvl _ subs => ∀ p ∈ subs, ∀ x ∈ p.2, (st.decodeL x).isSome = true

/-- The answers of a datum walk: every datum it gives has decoding level arguments. -/
def DQ (st : Store) (o : Option M3c.PWDatum) : Prop := ∀ dt, o = some dt → DOK st dt

/-- The answers of a proof walk. -/
def DP (st : Store) (o : Option (M3c.PWDatum × Bool)) : Prop := ∀ dt b, o = some (dt, b) → DOK st dt

theorem DQ.none (st : Store) : DQ st none := fun _ h => by cases h
theorem DP.none (st : Store) : DP st none := fun _ _ h => by cases h
theorem DQ.lvl_nil (st : Store) (u : H) : DQ st (some (.lvl u [])) := fun _ h => by
  cases h; intro p hp; cases hp
theorem DQ.never (st : Store) : DQ st (some .never) := fun _ h => by cases h; trivial

open ConLecheX86.Link in
theorem decodeLList_mem {st : Store} : ∀ {hs : List Handle} {ls : List Level}, st.decodeLList hs = some ls →
    ∀ x ∈ hs, (st.decodeL x).isSome = true
  | [], _, _, x, hx => by cases hx
  | u :: us, ls, h, x, hx => by
    rw [Store.decodeLList] at h
    obtain ⟨a, b, ha, hb, -⟩ := opt2_eq_some.1 h
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [ha]; rfl
    · exact decodeLList_mem hb x hx

open ConLecheX86.Link in
theorem lsView_dok {st : Store} (hwf : st.WF) {us : Handle} {hs : List Handle} (hv : st.viewLs? us = some hs) :
    ∀ x ∈ hs, (st.decodeL x).isSome = true := by
  obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.1 (decodeLs_isSome_of_view hwf hv)
  obtain ⟨hs', hv', -, hdl⟩ := decodeLs_inv hls
  rw [hv] at hv'
  cases hv'
  exact decodeLList_mem hdl

theorem dok_addSub {st : Store} {dt : M3c.PWDatum} (hd : DOK st dt) {ks hs : List H}
    (hh : ∀ x ∈ hs, (st.decodeL x).isSome = true) : DOK st (dt.addSub (ks, hs)) := by
  cases dt with
  | never => trivial
  | lvl u subs =>
    intro p hp x hx
    rcases List.mem_append.1 hp with hp | hp
    · exact hd p hp x hx
    · rw [List.mem_singleton] at hp; subst hp; exact hh x hx

theorem RepP.lsView {st st' : Store} (hi : Incl st st') (us : H) :
    RepP st st' (Red.lsView us) (Red.lsView us) (fun hs => st.viewLs? us = some hs) :=
  RepP.of_rep (Rep.lsView hi us) (fun σ hs hσ hr => by rw [← hσ]; unfold Red.lsView at hr; exact (readS_ok hr).1)

section Walk

variable {env : Env} {fe fe' : EnvV} {st st' : Store}

theorem rep_unwrap (hi : Incl st st') (hF : FindOK env fe fe' st st') :
    ∀ (fuel : Nat) (e : H), RH st env e →
      RepP st st' (M3c.unwrapIdDefsH fe fuel e) (M3c.unwrapIdDefsH fe' fuel e) (RH st env) := by
  intro fuel
  induction fuel with
  | zero => intro e he; rw [M3c.unwrapIdDefsH, M3c.unwrapIdDefsH]; exact RepP.pure he
  | succ fuel ih =>
    intro e he
    rw [M3c.unwrapIdDefsH, M3c.unwrapIdDefsH]
    refine RepP.bind (kStateSame_Red_appFn e) (RepP.appFn hi e) (fun hd σ _ _ hhd => ?_)
    have hrd : RH st env hd := RH.appFnS e he hhd
    refine RepP.bind (kStateSame_viewE hd) (RepP.viewE hi hd) (fun v σ₁ _ _ hv => ?_)
    cases v with
    | const c us =>
      dsimp only
      refine RepP.bind (kStateSame_findC fe c) (RepP.findC (hF.const hrd hv)) (fun ci σ₂ _ _ _ => ?_)
      rcases ci with _ | ci
      · exact RepP.pure he
      · cases ci with
        | defnInfo cv v hint =>
          dsimp only
          refine RepP.bind (kStateSame_lamProjH v 0) (RepP.triv (rep_lamProjH hi v 0)) (fun o σ₃ _ _ _ => ?_)
          rcases o with _ | ⟨k, j⟩
          · exact RepP.pure he
          · dsimp only
            refine RepP.bind (kStateSame_Red_appArgs e) (RepP.appArgs hi e) (fun args σ₄ _ _ hargs => ?_)
            have hall : ∀ x ∈ args, RH st env x := RH.appArgsAccS e he (fun _ h => by cases h) hargs
            split
            · exact ih _ (RH.getD _ hall he)
            · exact RepP.pure he
        | _ => exact RepP.pure he
    | _ => exact RepP.pure he

theorem rep_peel (hi : Incl st st') (hF : FindOK env fe fe' st st') :
    ∀ (k : Nat) (e : H), RH st env e →
      RepP st st' (M3c.peelPisWH fe k e) (M3c.peelPisWH fe' k e) (fun _ => True) := by
  intro k
  induction k with
  | zero =>
    intro e he
    rw [M3c.peelPisWH, M3c.peelPisWH]
    exact RepP.bind (kStateSame_unwrapIdDefsH fe 4 e) (rep_unwrap hi hF 4 e he)
      (fun _ _ _ _ _ => RepP.pure trivial)
  | succ k ih =>
    intro e he
    rw [M3c.peelPisWH, M3c.peelPisWH]
    refine RepP.bind (kStateSame_viewE e) (RepP.viewE hi e) (fun v σ _ _ hv => ?_)
    cases v with
    | forallE t b => exact ih b (he.forallE hv).2
    | _ =>
      refine RepP.bind (kStateSame_unwrapIdDefsH fe 4 e) (rep_unwrap hi hF 4 e he) (fun e' σ₁ _ _ he' => ?_)
      refine RepP.bind (kStateSame_viewE e') (RepP.viewE hi e') (fun v' σ₂ _ _ hv' => ?_)
      cases v' with
      | forallE t b => exact ih b (he'.forallE hv').2
      | _ => exact RepP.pure trivial

theorem rep_binderDom (hi : Incl st st') :
    ∀ (k : Nat) (e : H), RH st env e →
      RepP st st' (M3c.binderDomH k e) (M3c.binderDomH k e) (fun o => ∀ D, o = some D → RH st env D) := by
  intro k
  induction k with
  | zero =>
    intro e he
    rw [M3c.binderDomH]
    refine RepP.bind (kStateSame_viewE e) (RepP.viewE hi e) (fun v σ _ _ hv => ?_)
    cases v with
    | forallE t b => exact RepP.pure (fun D hD => by cases hD; exact (he.forallE hv).1)
    | _ => exact RepP.pure (fun D hD => by cases hD)
  | succ k ih =>
    intro e he
    rw [M3c.binderDomH]
    refine RepP.bind (kStateSame_viewE e) (RepP.viewE hi e) (fun v σ _ _ hv => ?_)
    cases v with
    | forallE t b => exact ih b (he.forallE hv).2
    | _ => exact RepP.pure (fun D hD => by cases hD)

theorem rep_residual (hi : Incl st st') (o : Option H) :
    RepP st st' (M3c.residualLH o) (M3c.residualLH o) (fun _ => True) := by
  cases o with
  | none => rw [M3c.residualLH]; exact RepP.pure trivial
  | some h =>
    rw [M3c.residualLH]
    refine RepP.bind (kStateSame_viewE h) (RepP.viewE hi h) (fun v _ _ _ _ => ?_)
    cases v <;> exact RepP.pure trivial

def GI (env : Env) (fe : EnvV) (st : Store) (hd : Handle) : Prop :=
  ∀ (I us : Handle) (ci : CInfoH), st.viewE? hd = some (.const I us) → fe.findV st I = some ci →
    RH st env ci.cv.type

theorem rep_headType (hwf : st.WF) (hi : Incl st st') (hF : FindOK env fe fe' st st') {root : H}
    (hroot : RH st env root) (d : Nat) {hd : H} (hhd : RH st env hd) (hg : GI env fe st hd) (n : Nat) :
    RepP st st' (M3c.headTypePWLH fe root d hd n) (M3c.headTypePWLH fe' root d hd n) (DQ st) := by
  rw [M3c.headTypePWLH, M3c.headTypePWLH]
  refine RepP.bind (kStateSame_viewE hd) (RepP.viewE hi hd) (fun v σ _ _ hv => ?_)
  cases v with
  | const I us =>
    dsimp only
    refine RepP.bind (kStateSame_findC fe I) (RepP.findC (hF.const hhd hv)) (fun ci σ₁ _ _ hci => ?_)
    rcases ci with _ | ci
    · exact RepP.pure (DQ.none st)
    · dsimp only
      have hT : RH st env ci.cv.type := hg I us ci hv hci.symm
      refine RepP.bind (kStateSame_lsLen us) (RepP.triv (Rep.lsLen hi us)) (fun l σ₂ _ _ _ => ?_)
      by_cases hl : l = ci.cv.lps.length
      · rw [if_pos hl, if_pos hl]
        refine RepP.bind (kStateSame_peelPisWH fe n ci.cv.type) (rep_peel hi hF n _ hT) (fun o σ₃ _ _ _ => ?_)
        refine RepP.bind (kStateSame_residualLH o) (rep_residual hi o) (fun r σ₄ _ _ _ => ?_)
        rcases r with _ | u
        · exact RepP.pure (DQ.none st)
        · dsimp only
          exact RepP.bind (kStateSame_Red_lsView us) (RepP.lsView hi us)
            (fun hs _ _ _ hv => RepP.pure (fun dt h => by
              cases h
              intro p hp x hx
              rw [List.mem_singleton] at hp; subst hp
              exact lsView_dok hwf hv x hx))
      · rw [if_neg hl, if_neg hl]; exact RepP.pure (DQ.none st)
  | fvar i ty =>
    dsimp only
    refine RepP.bind (kStateSame_peelPisWH fe n ty) (rep_peel hi hF n _ (hhd.fvar hv)) (fun o σ₃ _ _ _ => ?_)
    refine RepP.bind (kStateSame_residualLH o) (rep_residual hi o) (fun r _ _ _ _ => ?_)
    rcases r with _ | u
    · exact RepP.pure (DQ.none st)
    · exact RepP.pure (DQ.lvl_nil st u)
  | bvar i =>
    dsimp only
    by_cases hid : i < d
    · rw [if_pos hid, if_pos hid]
      refine RepP.bind (kStateSame_binderDomH _ root) (rep_binderDom hi _ root hroot) (fun o σ _ _ ho => ?_)
      rcases o with _ | D
      · exact RepP.pure (DQ.none st)
      · dsimp only
        refine RepP.bind (kStateSame_peelPisWH fe n D) (rep_peel hi hF n _ (ho D rfl)) (fun o' _ _ _ _ => ?_)
        refine RepP.bind (kStateSame_residualLH o') (rep_residual hi o') (fun r _ _ _ _ => ?_)
        rcases r with _ | u
        · exact RepP.pure (DQ.none st)
        · exact RepP.pure (DQ.lvl_nil st u)
    · rw [if_neg hid, if_neg hid]; exact RepP.pure (DQ.none st)
  | _ => exact RepP.pure (DQ.none st)

end Walk

/-- The end of the `∀` chain of a type (the node `typeSortPWGoLH` leaves its `∀` walk at). -/
def piEnd (st : Store) (h : Handle) : Handle :=
  match st.viewE? h with
  | some (.forallE _ b) => if hb : b < h then piEnd st b else h
  | _ => h
termination_by h

section Walk2

variable {env : Env} {fe fe' : EnvV} {st st' : Store}

theorem rep_typeSortGo (hwf : st.WF) (hi : Incl st st') (hF : FindOK env fe fe' st st') {root : H}
    (hroot : RH st env root) :
    ∀ (h : H) (d : Nat), RH st env h → (∀ hd, Red.appFnS st (piEnd st h) = some hd → GI env fe st hd) →
      RepP st st' (M3c.typeSortPWGoLH fe root h d) (M3c.typeSortPWGoLH fe' root h d) (DQ st) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro d hh hg
    rw [M3c.typeSortPWGoLH, M3c.typeSortPWGoLH]
    refine RepP.bind (kStateSame_viewE h) (RepP.viewE hi h) (fun v σ _ _ hv => ?_)
    cases v with
    | forallE t b =>
      dsimp only
      by_cases hb : b < h
      · rw [if_pos hb, if_pos hb]
        refine ih b hb (d + 1) (hh.forallE hv).2 (fun hd hd' => hg hd ?_)
        rw [piEnd, hv]; simp only [hb, ↓reduceDIte]; exact hd'
      · rw [if_neg hb, if_neg hb]; exact RepP.throw _
    | sort u => exact RepP.pure (DQ.never st)
    | _ =>
      refine RepP.bind (kStateSame_Red_appFn h) (RepP.appFn hi h) (fun hd σ₁ _ _ hhd => ?_)
      refine RepP.bind (kStateSame_Red_numArgs h) (RepP.triv (Rep.numArgs hi h)) (fun na σ₂ _ _ _ => ?_)
      have hpe : piEnd st h = h := by rw [piEnd, hv]
      exact rep_headType hwf hi hF hroot d (RH.appFnS h hh hhd) (hg hd (by rw [hpe]; exact hhd)) na

theorem rep_headProof_const (hwf : st.WF) (hi : Incl st st') (hF : FindOK env fe fe' st st') {hd c us : H}
    (hv : st.viewE? hd = some (.const c us)) (hc : fe'.findV st' c = fe.findV st c)
    (hT : ∀ ci, fe.findV st c = some ci → RH st env ci.cv.type ∧
      ∀ hd', Red.appFnS st (piEnd st ci.cv.type) = some hd' → GI env fe st hd') :
    RepP st st' (M3c.headProofPWLH fe hd) (M3c.headProofPWLH fe' hd) (DP st) := by
  rw [M3c.headProofPWLH, M3c.headProofPWLH]
  refine RepP.bind (kStateSame_viewE hd) (RepP.viewE hi hd) (fun v σ _ _ hv' => ?_)
  rw [hv] at hv'
  cases hv'
  dsimp only
  refine RepP.bind (kStateSame_findC fe c) (RepP.findC hc) (fun ci σ₁ _ _ hci => ?_)
  rcases ci with _ | ci
  · exact RepP.pure (DP.none st)
  · dsimp only
    obtain ⟨hT1, hT2⟩ := hT ci hci.symm
    refine RepP.bind (kStateSame_lsLen us) (RepP.triv (Rep.lsLen hi us)) (fun l _ _ _ _ => ?_)
    by_cases hl : l = ci.cv.lps.length
    · rw [if_pos hl, if_pos hl]
      have hts : RepP st st' (M3c.typeSortPWLH fe ci.cv.type) (M3c.typeSortPWLH fe' ci.cv.type) (DQ st) := by
        rw [M3c.typeSortPWLH, M3c.typeSortPWLH]
        exact rep_typeSortGo hwf hi hF hT1 ci.cv.type 0 hT1 hT2
      refine RepP.bind (kStateSame_typeSortPWLH fe ci.cv.type) hts (fun o _ _ _ hq => ?_)
      rcases o with _ | dt
      · exact RepP.pure (DP.none st)
      · dsimp only
        exact RepP.bind (kStateSame_Red_lsView us) (RepP.lsView hi us)
          (fun hs _ _ _ hv => RepP.pure (fun dt' b h => by
            cases h
            exact dok_addSub (hq dt rfl) (lsView_dok hwf hv)))
    · rw [if_neg hl, if_neg hl]; exact RepP.pure (DP.none st)

theorem rep_proofPWGo_const (hwf : st.WF) (hi : Incl st st') (hF : FindOK env fe fe' st st') {hd c us : H}
    (hv : st.viewE? hd = some (.const c us)) (hc : fe'.findV st' c = fe.findV st c)
    (hT : ∀ ci, fe.findV st c = some ci → RH st env ci.cv.type ∧
      ∀ hd', Red.appFnS st (piEnd st ci.cv.type) = some hd' → GI env fe st hd') :
    RepP st st' (M3c.proofPWGoLH fe hd) (M3c.proofPWGoLH fe' hd) (DP st) := by
  rw [M3c.proofPWGoLH, M3c.proofPWGoLH]
  refine RepP.bind (kStateSame_viewE hd) (RepP.viewE hi hd) (fun v σ _ _ hv' => ?_)
  rw [hv] at hv'
  cases hv'
  exact rep_headProof_const hwf hi hF hv hc hT

end Walk2

end ConLecheX86.Hand.Kept.PwRun

namespace ConLecheX86.Hand.Kept.PwRun

open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Link

set_option autoImplicit false

/-- **What a run of the class step does to the store**: it stays well formed, keeps every node, keeps the
declaration words, and keeps the F_RES bit of every node it started with. -/
structure Grow (st st₁ : Store) : Prop where
  wf : st₁.WF
  ext : Store.Ext st st₁
  decl : st₁.decl = st.decl
  res : ∀ g, (st.node? g).isSome = true → st₁.resBit g = st.resBit g

theorem Grow.refl {st : Store} (hwf : st.WF) : Grow st st :=
  ⟨hwf, Store.Ext.refl st, rfl, fun _ _ => rfl⟩

theorem Grow.trans {a b c : Store} (h₁ : Grow a b) (h₂ : Grow b c) : Grow a c where
  wf := h₂.wf
  ext := h₁.ext.trans h₂.ext
  decl := by rw [h₂.decl, h₁.decl]
  res := fun g hg => by
    have hb : (b.node? g).isSome = true := by
      cases hv : a.node? g with
      | none => rw [hv] at hg; cases hg
      | some v => rw [h₁.ext.node? hv]; rfl
    rw [h₂.res g hb, h₁.res g hg]

theorem Incl.decodeL_isSome {a b : Store} (hx : Incl a b) {h : Handle} (hd : (a.decodeL h).isSome = true) :
    (b.decodeL h).isSome = true := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hd
  rw [hx.decodeL hu]; rfl

theorem node_of_decodeL {st : Store} {h : Handle} (hd : (st.decodeL h).isSome = true) :
    ∃ v, st.viewL? h = some v := by
  cases hv : st.viewL? h with
  | some v => exact ⟨v, rfl⟩
  | none =>
    rw [Store.decodeL.eq_def, hv] at hd
    cases hd

theorem isSome_node_of_viewL {st : Store} {h : Handle} {v : NodeL} (hv : st.viewL? h = some v) :
    (st.node? h).isSome = true := by
  rw [node?_of_viewL hv]; rfl

theorem opt2_isSome {α β γ : Type} {f : α → β → γ} {a : Option α} {b : Option β}
    (h : (opt2 f a b).isSome = true) : a.isSome = true ∧ b.isSome = true := by
  cases a <;> cases b <;> simp_all [opt2]

theorem dL_succ {st : Store} {h u : Handle} (hd : (st.decodeL h).isSome = true)
    (hv : st.viewL? h = some (.succ u)) : (st.decodeL u).isSome = true := by
  rw [Store.decodeL.eq_def, hv] at hd
  dsimp only at hd
  split at hd
  · simpa using hd
  · cases hd

theorem dL_two {st : Store} {h u w : Handle} (hd : (st.decodeL h).isSome = true)
    (hv : st.viewL? h = some (.max u w) ∨ st.viewL? h = some (.imax u w)) :
    (st.decodeL u).isSome = true ∧ (st.decodeL w).isSome = true := by
  rcases hv with hv | hv <;>
  · rw [Store.decodeL.eq_def, hv] at hd
    dsimp only at hd
    split at hd
    · split at hd
      · exact opt2_isSome hd
      · cases hd
    · cases hd

theorem lpLookupS_mem : ∀ (ks us : List Handle) (n x : Handle), lpLookupS ks us n = some x → x ∈ us
  | [], _, _, _, h => by simp [lpLookupS] at h
  | _ :: _, [], _, _, h => by simp [lpLookupS] at h
  | k :: ks, u :: us, n, x, h => by
    rw [lpLookupS] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lpLookupS_mem ks us n x h)

/-- An intern on a well-formed store: what it does to the store, and the node at the answer. -/
theorem grow_intern2 {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hk : st.KidsOK v)
    (hi : st.intern2 v = some (h, st')) : Grow st st' ∧ st'.node? h = some v := by
  obtain ⟨hwf', hx, hn, -⟩ := intern2_spec hwf hk hi
  refine ⟨⟨hwf', hx, ?_, ?_⟩, hn⟩
  · rcases intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
    · rfl
    · rfl
  · intro g hg
    rcases intern2_res hwf hi with rfl | ⟨rfl, hr⟩
    · rfl
    · rw [hr g]
      have hne : g ≠ placeU st.top v := by
        intro he
        subst he
        unfold Store.node? at hg
        cases hent : st.nodes[placeU st.top v]? with
        | none => rw [hent] at hg; cases hg
        | some ent =>
          exact (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hwf.lt_top hent) (top_le_place st.top v))).elim
      rw [if_neg hne]

/-- **An intern hits** on a well-formed store that holds the node. -/
theorem intern2_hit_of {st st'' : Store} {v : Node} {r : Handle} (hi : Incl st st'') (hwf : st''.WF)
    (hn : st.node? r = some v) : st''.intern2 v = some (r, st'') := by
  have hidx : st''.index[v]? = some r := (hwf.index v r).2 (hi.node? hn)
  unfold Store.intern2
  rw [hidx]

theorem substLW_rep (ks us : List Handle) : ∀ (h : Handle) (st : Store) (r : Handle) (st₁ : Store),
    st.WF → (st.decodeL h).isSome = true → (∀ x ∈ us, (st.decodeL x).isSome = true) →
    substLWF2 st ks us h = some (r, st₁) →
    Grow st st₁ ∧ (st₁.decodeL r).isSome = true ∧
      ∀ st'', Incl st₁ st'' → st''.WF → substLWF2 st'' ks us h = some (r, st'') := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  intro st r st₁ hwf hd hus hr
  obtain ⟨v, hv⟩ := node_of_decodeL hd
  have hn := isSome_node_of_viewL hv
  rw [substLWF2] at hr
  by_cases hlp : st.hasLP h = true
  · rw [hlp] at hr
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr
    rw [hv] at hr
    have hpre : ∀ st'', Incl st st'' → st''.hasLP h = true ∧ st''.viewL? h = some v := fun st'' hi =>
      ⟨by rw [hi.hasLP hn]; exact hlp, hi.viewL? hv⟩
    cases v with
    | zero =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine ⟨Grow.refl hwf, hd, fun st'' hi hwf'' => ?_⟩
      obtain ⟨h1, h2⟩ := hpre st'' hi
      rw [substLWF2, h1, h2]; rfl
    | param n =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine ⟨Grow.refl hwf, ?_, fun st'' hi hwf'' => ?_⟩
      · cases hl : lpLookupS ks us n with
        | none => exact hd
        | some x => exact hus x (lpLookupS_mem ks us n x hl)
      · obtain ⟨h1, h2⟩ := hpre st'' hi
        rw [substLWF2, h1, h2]; rfl
    | succ u =>
      dsimp only at hr
      split at hr
      · rename_i hu
        obtain ⟨⟨u', stA⟩, hA⟩ : ∃ p, substLWF2 st ks us u = some p := by
          cases hA : substLWF2 st ks us u with
          | none => rw [hA] at hr; cases hr
          | some p => exact ⟨p, rfl⟩
        rw [hA] at hr
        dsimp only at hr
        obtain ⟨gA, hdA, repA⟩ := ih u hu st u' stA hwf (dL_succ hd hv) hus hA
        simp only [Store.mkLSucc2, Store.internL2] at hr
        obtain ⟨g₁, hn₁⟩ := grow_intern2 gA.wf (by simpa [Store.KidsOK] using hdA) hr
        refine ⟨gA.trans g₁, g₁.wf.decodes_node hn₁, fun st'' hi hwf'' => ?_⟩
        have hiA : Incl stA st'' := (Incl.of_ext g₁.ext).trans hi
        obtain ⟨h1, h2⟩ := hpre st'' ((Incl.of_ext gA.ext).trans hiA)
        rw [substLWF2, h1, h2]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [dif_pos hu, repA st'' hiA hwf'']
        simp only [Store.mkLSucc2, Store.internL2]
        exact intern2_hit_of hi hwf'' hn₁
      · cases hr
    | max u w =>
      dsimp only at hr
      split at hr
      · rename_i hu
        split at hr
        · rename_i hw
          obtain ⟨hdu, hdw⟩ := dL_two hd (Or.inl hv)
          obtain ⟨⟨u', stA⟩, hA⟩ : ∃ p, substLWF2 st ks us u = some p := by
            cases hA : substLWF2 st ks us u with
            | none => rw [hA] at hr; cases hr
            | some p => exact ⟨p, rfl⟩
          rw [hA] at hr
          dsimp only at hr
          obtain ⟨gA, hdA, repA⟩ := ih u hu st u' stA hwf hdu hus hA
          have iA : Incl st stA := Incl.of_ext gA.ext
          obtain ⟨⟨w', stB⟩, hB⟩ : ∃ p, substLWF2 stA ks us w = some p := by
            cases hB : substLWF2 stA ks us w with
            | none => rw [hB] at hr; cases hr
            | some p => exact ⟨p, rfl⟩
          rw [hB] at hr
          dsimp only at hr
          obtain ⟨gB, hdB, repB⟩ := ih w hw stA w' stB gA.wf (iA.decodeL_isSome hdw)
            (fun x hx => iA.decodeL_isSome (hus x hx)) hB
          have iB : Incl stA stB := Incl.of_ext gB.ext
          simp only [Store.mkLMax2, Store.internL2] at hr
          obtain ⟨g₁, hn₁⟩ := grow_intern2 gB.wf
            (by simpa [Store.KidsOK] using And.intro (iB.decodeL_isSome hdA) hdB) hr
          refine ⟨(gA.trans gB).trans g₁, g₁.wf.decodes_node hn₁, fun st'' hi hwf'' => ?_⟩
          have hiB : Incl stB st'' := (Incl.of_ext g₁.ext).trans hi
          have hiA : Incl stA st'' := iB.trans hiB
          obtain ⟨h1, h2⟩ := hpre st'' (iA.trans hiA)
          rw [substLWF2, h1, h2]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [dif_pos hu, dif_pos hw, repA st'' hiA hwf'']
          dsimp only
          rw [repB st'' hiB hwf'']
          simp only [Store.mkLMax2, Store.internL2]
          exact intern2_hit_of hi hwf'' hn₁
        · cases hr
      · cases hr
    | imax u w =>
      dsimp only at hr
      split at hr
      · rename_i hu
        split at hr
        · rename_i hw
          obtain ⟨hdu, hdw⟩ := dL_two hd (Or.inr hv)
          obtain ⟨⟨u', stA⟩, hA⟩ : ∃ p, substLWF2 st ks us u = some p := by
            cases hA : substLWF2 st ks us u with
            | none => rw [hA] at hr; cases hr
            | some p => exact ⟨p, rfl⟩
          rw [hA] at hr
          dsimp only at hr
          obtain ⟨gA, hdA, repA⟩ := ih u hu st u' stA hwf hdu hus hA
          have iA : Incl st stA := Incl.of_ext gA.ext
          obtain ⟨⟨w', stB⟩, hB⟩ : ∃ p, substLWF2 stA ks us w = some p := by
            cases hB : substLWF2 stA ks us w with
            | none => rw [hB] at hr; cases hr
            | some p => exact ⟨p, rfl⟩
          rw [hB] at hr
          dsimp only at hr
          obtain ⟨gB, hdB, repB⟩ := ih w hw stA w' stB gA.wf (iA.decodeL_isSome hdw)
            (fun x hx => iA.decodeL_isSome (hus x hx)) hB
          have iB : Incl stA stB := Incl.of_ext gB.ext
          simp only [Store.mkLIMax2, Store.internL2] at hr
          obtain ⟨g₁, hn₁⟩ := grow_intern2 gB.wf
            (by simpa [Store.KidsOK] using And.intro (iB.decodeL_isSome hdA) hdB) hr
          refine ⟨(gA.trans gB).trans g₁, g₁.wf.decodes_node hn₁, fun st'' hi hwf'' => ?_⟩
          have hiB : Incl stB st'' := (Incl.of_ext g₁.ext).trans hi
          have hiA : Incl stA st'' := iB.trans hiB
          obtain ⟨h1, h2⟩ := hpre st'' (iA.trans hiA)
          rw [substLWF2, h1, h2]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [dif_pos hu, dif_pos hw, repA st'' hiA hwf'']
          dsimp only
          rw [repB st'' hiB hwf'']
          simp only [Store.mkLIMax2, Store.internL2]
          exact intern2_hit_of hi hwf'' hn₁
        · cases hr
      · cases hr
  · have hlp' : st.hasLP h = false := by simpa using hlp
    rw [hlp'] at hr
    simp only [Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨Grow.refl hwf, hd, fun st'' hi hwf'' => ?_⟩
    rw [substLWF2, hi.hasLP hn, hlp']
    rfl

/-! ### The monad's store write -/

theorem runW_eq {α : Type} (f : Store → Option (α × Store)) (σ : RState) :
    Red.runW f σ = (match f σ.store with
      | some (a, st') => .ok (a, { σ with store := st' })
      | none => .error Stop.exhausted) := by
  unfold Red.runW
  rw [get_bind_run]
  cases hf : f σ.store with
  | none => simp only [hf]; rfl
  | some p => obtain ⟨a, st'⟩ := p; simp only [hf]; rfl

theorem runW_ok {α : Type} {f : Store → Option (α × Store)} {σ σ₁ : RState} {a : α}
    (hr : Red.runW f σ = .ok (a, σ₁)) : f σ.store = some (a, σ₁.store) := by
  rw [runW_eq] at hr
  cases hf : f σ.store with
  | none => rw [hf] at hr; cases hr
  | some p =>
    obtain ⟨b, st'⟩ := p
    rw [hf] at hr
    simp only [Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    rfl

theorem runW_of {α : Type} {f : Store → Option (α × Store)} {σ : RState} {a : α}
    (hf : f σ.store = some (a, σ.store)) : Red.runW f σ = .ok (a, σ) := by
  rw [runW_eq, hf]

theorem decLH_ok {u : H} {σ σ₁ : RState} {l : Level} (hr : M3c.decLH u σ = .ok (l, σ₁)) :
    σ.store.decodeL u = some l ∧ σ₁ = σ := by
  unfold M3c.decLH at hr
  rw [get_bind_run] at hr
  cases hv : σ.store.decodeL u with
  | none => simp only [hv] at hr; exact (gen_throw_ok hr).elim
  | some w => simp only [hv] at hr; obtain ⟨rfl, rfl⟩ := gen_pure_ok hr; exact ⟨rfl, rfl⟩

theorem decLH_of {u : H} {σ : RState} {l : Level} (hv : σ.store.decodeL u = some l) :
    M3c.decLH u σ = .ok (l, σ) := by
  unfold M3c.decLH; rw [get_bind_run]; simp only [hv]; rfl

theorem substAll_rep : ∀ (subs : List (List H × List H)) (u : H) (σ σ₁ : RState) (r : H),
    σ.store.WF → (σ.store.decodeL u).isSome = true →
    (∀ p ∈ subs, ∀ x ∈ p.2, (σ.store.decodeL x).isSome = true) →
    M3c.substAllLHF2 subs u σ = .ok (r, σ₁) →
    Grow σ.store σ₁.store ∧ (σ₁.store.decodeL r).isSome = true ∧
      ∀ σ' : RState, Incl σ₁.store σ'.store → σ'.store.WF → M3c.substAllLHF2 subs u σ' = .ok (r, σ') := by
  intro subs
  induction subs with
  | nil =>
    intro u σ σ₁ r hwf hd _ hr
    rw [M3c.substAllLHF2.eq_1] at hr
    obtain ⟨rfl, rfl⟩ := gen_pure_ok hr
    exact ⟨Grow.refl hwf, hd, fun σ' _ _ => by rw [M3c.substAllLHF2.eq_1]; rfl⟩
  | cons p rest ih =>
    obtain ⟨ks, us⟩ := p
    intro u σ σ₁ r hwf hd hsub hr
    rw [M3c.substAllLHF2.eq_2] at hr
    obtain ⟨a, s₁, h1, h2⟩ := gen_bind_ok hr
    have hw := runW_ok (f := fun st => substLWF2 st ks us u) h1
    obtain ⟨g₁, hda, rep₁⟩ := substLW_rep ks us u σ.store a s₁.store hwf hd
      (hsub (ks, us) List.mem_cons_self) hw
    have i₁ : Incl σ.store s₁.store := Incl.of_ext g₁.ext
    obtain ⟨g₂, hdr, rep₂⟩ := ih a s₁ σ₁ r g₁.wf hda
      (fun q hq x hx => i₁.decodeL_isSome (hsub q (List.mem_cons_of_mem _ hq) x hx)) h2
    refine ⟨g₁.trans g₂, hdr, fun σ' hi hwf' => ?_⟩
    rw [M3c.substAllLHF2.eq_2]
    have hi₁ : Incl s₁.store σ'.store := (Incl.of_ext g₂.ext).trans hi
    have h1' : Red.substLHF2 ks us u σ' = .ok (a, σ') :=
      runW_of (f := fun st => substLWF2 st ks us u) (rep₁ σ'.store hi₁ hwf')
    rw [bind_of_ok h1']
    exact rep₂ σ' hi hwf'

theorem pwOfDatum_rep (dt : M3c.PWDatum) (σ σ₁ : RState) (pw : PropWhen) (hwf : σ.store.WF)
    (hdok : DOK σ.store dt) (hr : M3c.pwOfDatumHF2 dt σ = .ok (pw, σ₁)) :
    Grow σ.store σ₁.store ∧
      ∀ σ' : RState, Incl σ₁.store σ'.store → σ'.store.WF → M3c.pwOfDatumHF2 dt σ' = .ok (pw, σ') := by
  cases dt with
  | never =>
    rw [M3c.pwOfDatumHF2.eq_1] at hr
    obtain ⟨rfl, rfl⟩ := gen_pure_ok hr
    exact ⟨Grow.refl hwf, fun σ' _ _ => by rw [M3c.pwOfDatumHF2.eq_1]; rfl⟩
  | lvl u subs =>
    rw [M3c.pwOfDatumHF2.eq_2] at hr
    obtain ⟨l, s₁, h1, h2⟩ := gen_bind_ok hr
    obtain ⟨hl, hs₁⟩ := decLH_ok h1
    rw [hs₁] at h2
    try dsimp only at h2
    split at h2
    · rename_i hc
      obtain ⟨r, s₂, h3, h4⟩ := gen_bind_ok h2
      obtain ⟨l₂, s₃, h5, h6⟩ := gen_bind_ok h4
      obtain ⟨hl₂, hs₃⟩ := decLH_ok h5
      rw [hs₃] at h6
      obtain ⟨hpw, hσ₁⟩ := gen_pure_ok h6
      obtain ⟨g, -, rep⟩ := substAll_rep subs u σ s₂ r hwf (by rw [hl]; rfl) hdok h3
      subst hσ₁ hpw
      refine ⟨g, fun σ' hi hwf' => ?_⟩
      have i₀ : Incl σ.store σ'.store := (Incl.of_ext g.ext).trans hi
      rw [M3c.pwOfDatumHF2.eq_2, bind_of_ok (decLH_of (i₀.decodeL hl))]
      try dsimp only
      rw [if_pos hc, bind_of_ok (rep σ' hi hwf'), bind_of_ok (decLH_of (hi.decodeL hl₂))]
      rfl
    · rename_i hc
      obtain ⟨hpw, hσ₁⟩ := gen_pure_ok h2
      subst hσ₁ hpw
      refine ⟨Grow.refl hwf, fun σ' hi hwf' => ?_⟩
      rw [M3c.pwOfDatumHF2.eq_2, bind_of_ok (decLH_of (hi.decodeL hl))]
      try dsimp only
      rw [if_neg hc]
      rfl

end ConLecheX86.Hand.Kept.PwRun

namespace ConLecheX86.Hand.Kept.PwRun

open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Link

set_option autoImplicit false

/-- **What the knot keeps from `(fe, st)` to `(fe', st')`**: every node; the declaration word of every
declared name that is a node; and every record of the base table. -/
structure Keep (fe : EnvV) (st : Store) (fe' : EnvV) (st' : Store) : Prop where
  incl : Incl st st'
  decl : ∀ n, (st.node? n).isSome = true → st.declOf n ≠ 0 → st'.declOf n = st.declOf n
  base : ∀ i, i < fe.base.consts.size → fe'.base.consts[i]? = fe.base.consts[i]?

theorem Keep.refl (fe : EnvV) (st : Store) : Keep fe st fe st :=
  ⟨Incl.refl st, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem Incl.isSome_node {a b : Store} (hi : Incl a b) {n : Handle} (hn : (a.node? n).isSome = true) :
    (b.node? n).isSome = true := by
  cases hv : a.node? n with
  | none => rw [hv] at hn; cases hn
  | some v => rw [hi.node? hv]; rfl

theorem lt_size_of_getElem? {α : Type} {xs : Array α} {i : Nat} {a : α} (h : xs[i]? = some a) :
    i < xs.size := by
  rcases Nat.lt_or_ge i xs.size with hl | hl
  · exact hl
  · rw [Array.getElem?_eq_none hl] at h; cases h

theorem Keep.trans {a b c : EnvV} {sa sb sc : Store} (h₁ : Keep a sa b sb) (h₂ : Keep b sb c sc) :
    Keep a sa c sc where
  incl := h₁.incl.trans h₂.incl
  decl := fun n hn hd => by
    have e1 := h₁.decl n hn hd
    rw [h₂.decl n (h₁.incl.isSome_node hn) (by rw [e1]; exact hd), e1]
  base := fun i hi => by
    have hb := h₁.base i hi
    have hib : i < b.base.consts.size := by
      rw [Array.getElem?_eq_getElem hi] at hb
      exact lt_size_of_getElem? hb
    rw [h₂.base i hib, hb]

theorem keep_step {fe fe₁ : EnvV} {σ σ₁ : RState} (hs : OneStep fe σ fe₁ σ₁) : Keep fe σ.store fe₁ σ₁.store := by
  cases hs with
  | ext hwf hx hd =>
    exact ⟨Incl.of_ext hx, fun n _ _ => by unfold Store.declOf; rw [hd], fun _ _ => rfl⟩
  | lsUp _ => exact Keep.refl _ _
  | @install _ c hn =>
    refine ⟨fun h e he => he, fun n _ hd => ?_, fun i hi => ?_⟩
    · have hne : c.cv.name ≠ n := by intro he; rw [he] at hn; exact hd hn
      simp [EnvT.pushConst, Store.declOf, Store.setDecl, Std.HashMap.getD_insert, hne]
    · simp only [EnvT.pushConst]
      rw [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]
  | view hb => exact ⟨Incl.refl _, fun _ _ _ => rfl, fun i _ => by rw [hb]⟩
  | tables Q => exact ⟨Incl.refl _, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | emptyLoc => exact Keep.refl _ _
  | bumpLgen => exact Keep.refl _ _
  | ctx G => exact ⟨fun _ _ he => he, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | retop t c hwf =>
    refine ⟨fun h e he => ?_, fun n hn _ => ?_, fun _ _ => rfl⟩
    · show (σ.store.restrict _ t c).nodes[h]? = some e
      rw [restrict_nodes]
      have := hwf.lt_top he
      simp [this, he]
    · show (σ.store.restrict _ t c).declOf n = σ.store.declOf n
      rw [restrict_declOf]
      unfold Store.node? at hn
      cases hent : σ.store.nodes[n]? with
      | none => rw [hent] at hn; cases hn
      | some ent =>
        have := hwf.lt_top hent
        simp [this]

theorem keep_later {fe fe' : EnvV} {σ σ' : RState} (hl : Later fe σ fe' σ') : Keep fe σ.store fe' σ'.store := by
  induction hl with
  | refl => exact Keep.refl _ _
  | step hs _ ih => exact (keep_step hs).trans ih

/-! ### Finds -/

theorem findV_ovl {fe : EnvV} {st : Store} (hfr : OvlFresh fe st) {n : Handle} (hd : st.declOf n ≠ 0) :
    fe.findV st n = fe.base.findH st n := by
  unfold EnvV.findV
  cases hc : List.find? (fun c => c.cv.name == n) fe.ovl with
  | none => rfl
  | some c =>
    exfalso
    have hm := List.mem_of_find?_eq_some hc
    have hp := List.find?_some hc
    have h0 := hfr c hm
    rw [beq_iff_eq.1 hp] at h0
    exact hd h0

theorem findV_ofT (fe : EnvV) (st : Store) (n : Handle) :
    (EnvV.ofT fe.base fe.wk).findV st n = fe.base.findH st n := by
  simp [EnvV.findV, EnvV.ofT]

theorem findH_decl {E : EnvT} {st st' : Store} {n : Handle} (h : st'.declOf n = st.declOf n) :
    E.findH st' n = E.findH st n := by
  unfold EnvT.findH; rw [h]

theorem node_of_decodeN {st : Store} {n : Handle} {N : Name} (hN : st.decodeN n = some N) :
    (st.node? n).isSome = true := by
  cases hv : st.viewN? n with
  | none => rw [Store.decodeN.eq_def, hv] at hN; cases hN
  | some v => rw [node?_of_viewN hv]; rfl

theorem node_of_decodeE {st : Store} {h : Handle} (hd : (st.decodeE h).isSome = true) :
    (st.node? h).isSome = true := by
  cases hv : st.viewE? h with
  | none => rw [Store.decodeE.eq_def, hv] at hd; cases hd
  | some v => rw [node?_of_viewE hv]; rfl

theorem declOf_ne_of_findH {E : EnvT} {st : Store} {n : Handle} {ci : CInfoH} (hb : E.findH st n = some ci) :
    st.declOf n ≠ 0 := by
  intro h0; unfold EnvT.findH at hb; rw [h0] at hb; cases hb

/-- **The finds of the later view at resolved names are the first's**, when both overlays name no declared
constant and the knot kept the declaration words and the base records. -/
theorem findOK_of {env : Env} {fe fe' : EnvV} {st st' : Store} (hE : EnvOKV (st.withCtx []) (EnvV.ofT fe.base fe.wk) env)
    (hfr : OvlFresh fe st) (hk : Keep fe st fe' st') (hfr' : OvlFresh fe' st') : FindOK env fe fe' st st' := by
  intro n N hN hs
  have hf := hE.find n N (by rw [ConLecheX86.Link.decodeN_withCtx]; exact hN)
  rw [findV_ofT, show fe.base.findH (st.withCtx []) n = fe.base.findH st n from rfl] at hf
  cases hb : fe.base.findH st n with
  | none => rw [hb] at hf; rw [← hf] at hs; simp at hs
  | some ci =>
    have hd0 : st.declOf n ≠ 0 := declOf_ne_of_findH hb
    obtain ⟨i, hi⟩ : ∃ i, st.declOf n = i + 1 := ⟨st.declOf n - 1, by omega⟩
    have hci : fe.base.consts[i]? = some ci := by unfold EnvT.findH at hb; rw [hi] at hb; exact hb
    have hlt : i < fe.base.consts.size := lt_size_of_getElem? hci
    have hd' := hk.decl n (node_of_decodeN hN) hd0
    rw [findV_ovl hfr' (by rw [hd']; exact hd0), findV_ovl hfr hd0, hb]
    unfold EnvT.findH
    rw [hd', hi]
    dsimp only
    rw [hk.base i hlt, hci]

end ConLecheX86.Hand.Kept.PwRun

namespace ConLecheX86.Hand.Kept.PwRun

open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.ExtKeep.PropPW
open ConLecheX86.Prove.F11.ExtKeep
open ConLecheX86.Link

set_option autoImplicit false

/-- The declaration words, and the F_RES bit of every node of `st`, are those of `st`. -/
def RD (st st₁ : Store) : Prop :=
  st₁.decl = st.decl ∧ ∀ g, (st.node? g).isSome = true → st₁.resBit g = st.resBit g

theorem RD.refl (st : Store) : RD st st := ⟨rfl, fun _ _ => rfl⟩

theorem RD.trans {a b c : Store} (hx : Store.Ext a b) (h₁ : RD a b) (h₂ : RD b c) : RD a c :=
  ⟨by rw [h₂.1, h₁.1], fun g hg => by rw [h₂.2 g ((Incl.of_ext hx).isSome_node hg), h₁.2 g hg]⟩

theorem intern2_rd {st st' : Store} {v : Node} {h : Handle} (ht : TopOK st) (hi : st.intern2 v = some (h, st')) :
    RD st st' := by
  rcases intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
  · exact RD.refl _
  · refine ⟨rfl, fun g hg => ?_⟩
    have hne : placeU st.top v ≠ g := by
      intro he
      subst he
      unfold Store.node? at hg
      cases hent : st.nodes[placeU st.top v]? with
      | none => rw [hent] at hg; cases hg
      | some ent =>
        exact (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (ht _ ent hent) (top_le_place st.top v))).elim
    unfold Store.resBit
    cases hr : st.resOf v <;>
      simp [addNode2, hr, Std.HashSet.contains_insert, Std.HashSet.contains_erase, hne]

theorem substLW_rd (ks us : List Handle) : ∀ (h : Handle) (st : Store) (r : Handle) (st₁ : Store),
    StOK st → substLWF2 st ks us h = some (r, st₁) → RD st st₁ := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  intro st r st₁ hok hr
  rw [substLWF2] at hr
  split at hr
  · simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact RD.refl _
  · split at hr
    · cases hr
    · simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact RD.refl _
    · split at hr
      · rename_i hu
        cases hA : substLWF2 st ks us _ with
        | none => rw [hA] at hr; cases hr
        | some p =>
          obtain ⟨u', stA⟩ := p
          rw [hA] at hr
          dsimp only at hr
          have rA := ih _ hu st u' stA hok hA
          obtain ⟨okA, xA⟩ := ConLecheX86.F2.Prove.F11.ExtKeep.Levels.substLW_ext hA hok
          simp only [Store.mkLSucc2, Store.internL2] at hr
          exact RD.trans xA rA (intern2_rd okA.1 hr)
      · cases hr
    · split at hr
      · rename_i hu
        split at hr
        · rename_i hw
          cases hA : substLWF2 st ks us _ with
          | none => rw [hA] at hr; cases hr
          | some p =>
            obtain ⟨u', stA⟩ := p
            rw [hA] at hr
            dsimp only at hr
            have rA := ih _ hu st u' stA hok hA
            obtain ⟨okA, xA⟩ := ConLecheX86.F2.Prove.F11.ExtKeep.Levels.substLW_ext hA hok
            cases hB : substLWF2 stA ks us _ with
            | none => rw [hB] at hr; cases hr
            | some q =>
              obtain ⟨w', stB⟩ := q
              rw [hB] at hr
              dsimp only at hr
              have rB := ih _ hw stA w' stB okA hB
              obtain ⟨okB, xB⟩ := ConLecheX86.F2.Prove.F11.ExtKeep.Levels.substLW_ext hB okA
              simp only [Store.mkLMax2, Store.internL2] at hr
              exact RD.trans xA rA (RD.trans xB rB (intern2_rd okB.1 hr))
        · cases hr
      · cases hr
    · split at hr
      · rename_i hu
        split at hr
        · rename_i hw
          cases hA : substLWF2 st ks us _ with
          | none => rw [hA] at hr; cases hr
          | some p =>
            obtain ⟨u', stA⟩ := p
            rw [hA] at hr
            dsimp only at hr
            have rA := ih _ hu st u' stA hok hA
            obtain ⟨okA, xA⟩ := ConLecheX86.F2.Prove.F11.ExtKeep.Levels.substLW_ext hA hok
            cases hB : substLWF2 stA ks us _ with
            | none => rw [hB] at hr; cases hr
            | some q =>
              obtain ⟨w', stB⟩ := q
              rw [hB] at hr
              dsimp only at hr
              have rB := ih _ hw stA w' stB okA hB
              obtain ⟨okB, xB⟩ := ConLecheX86.F2.Prove.F11.ExtKeep.Levels.substLW_ext hB okA
              simp only [Store.mkLIMax2, Store.internL2] at hr
              exact RD.trans xA rA (RD.trans xB rB (intern2_rd okB.1 hr))
        · cases hr
      · cases hr
    · simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact RD.refl _

theorem substAll_rd : ∀ (subs : List (List H × List H)) (u : H) (σ σ₁ : RState) (r : H),
    StOK σ.store → M3c.substAllLHF2 subs u σ = .ok (r, σ₁) →
    RD σ.store σ₁.store ∧ StOK σ₁.store ∧ Store.Ext σ.store σ₁.store := by
  intro subs
  induction subs with
  | nil =>
    intro u σ σ₁ r hok hr
    rw [M3c.substAllLHF2.eq_1] at hr
    obtain ⟨rfl, rfl⟩ := gen_pure_ok hr
    exact ⟨RD.refl _, hok, Store.Ext.refl _⟩
  | cons p rest ih =>
    obtain ⟨ks, us⟩ := p
    intro u σ σ₁ r hok hr
    rw [M3c.substAllLHF2.eq_2] at hr
    obtain ⟨a, s₁, h1, h2⟩ := gen_bind_ok hr
    have hw := runW_ok (f := fun st => substLWF2 st ks us u) h1
    have r₁ := substLW_rd ks us u σ.store a s₁.store hok hw
    obtain ⟨ok₁, x₁⟩ := ConLecheX86.F2.Prove.F11.ExtKeep.Levels.substLW_ext hw hok
    obtain ⟨r₂, ok₂, x₂⟩ := ih a s₁ σ₁ r ok₁ h2
    exact ⟨RD.trans x₁ r₁ r₂, ok₂, x₁.toExt.trans x₂⟩

theorem decLH_same {u : H} {σ σ₁ : RState} {l : Level} (hr : M3c.decLH u σ = .ok (l, σ₁)) : σ₁ = σ :=
  (decLH_ok hr).2

theorem pwOfDatum_rd (dt : M3c.PWDatum) (σ σ₁ : RState) (pw : PropWhen) (hok : StOK σ.store)
    (hr : M3c.pwOfDatumHF2 dt σ = .ok (pw, σ₁)) : RD σ.store σ₁.store ∧ Store.Ext σ.store σ₁.store := by
  cases dt with
  | never =>
    rw [M3c.pwOfDatumHF2.eq_1] at hr
    obtain ⟨rfl, rfl⟩ := gen_pure_ok hr
    exact ⟨RD.refl _, Store.Ext.refl _⟩
  | lvl u subs =>
    rw [M3c.pwOfDatumHF2.eq_2] at hr
    obtain ⟨l, s₁, h1, h2⟩ := gen_bind_ok hr
    rw [decLH_same h1] at h2
    try dsimp only at h2
    split at h2
    · obtain ⟨r, s₂, h3, h4⟩ := gen_bind_ok h2
      obtain ⟨l₂, s₃, h5, h6⟩ := gen_bind_ok h4
      rw [decLH_same h5] at h6
      obtain ⟨_, hσ₁⟩ := gen_pure_ok h6
      subst hσ₁
      obtain ⟨rd, -, x⟩ := substAll_rd subs u σ _ r hok h3
      exact ⟨rd, x⟩
    · obtain ⟨_, hσ₁⟩ := gen_pure_ok h2
      subst hσ₁
      exact ⟨RD.refl _, Store.Ext.refl _⟩

theorem RH.piEnd {st : Store} {env : Env} : ∀ (h : Handle), RH st env h → RH st env (piEnd st h) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro hr
    rw [ConLecheX86.Hand.Kept.PwRun.piEnd]
    cases hv : st.viewE? h with
    | none => exact hr
    | some v =>
      cases v with
      | forallE t b =>
        dsimp only
        by_cases hb : b < h
        · rw [dif_pos hb]; exact ih b hb (hr.forallE hv).2
        · rw [dif_neg hb]; exact hr
      | _ => exact hr

theorem dE_forallE {st : Store} {h t b : Handle} (hd : (st.decodeE h).isSome = true)
    (hv : st.viewE? h = some (.forallE t b)) : b < h ∧ (st.decodeE b).isSome = true := by
  rw [Store.decodeE.eq_def, hv] at hd
  dsimp only at hd
  split at hd
  · split at hd
    · rename_i hb; exact ⟨hb, (opt2_isSome hd).2⟩
    · cases hd
  · cases hd

theorem piBody_eq {st st₁ : Store} (hi : Incl st st₁) :
    ∀ (h : Handle), (st.decodeE h).isSome = true → ∀ f, h < f → piBodyH st₁ f h = piEnd st h := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro hd f hf
    obtain ⟨v, hv⟩ : ∃ v, st.viewE? h = some v := by
      cases hv : st.viewE? h with
      | some v => exact ⟨v, rfl⟩
      | none => rw [Store.decodeE.eq_def, hv] at hd; cases hd
    cases f with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ f =>
      rw [piBodyH, hi.viewE? hv, ConLecheX86.Hand.Kept.PwRun.piEnd, hv]
      cases v with
      | forallE t b =>
        obtain ⟨hb, hdb⟩ := dE_forallE hd hv
        dsimp only
        rw [dif_pos hb]
        exact ih b hb hdb f (Nat.lt_of_lt_of_le hb (Nat.le_of_lt_succ hf))
      | _ => rfl

theorem appFn_eq {st st₁ : Store} (hi : Incl st st₁) :
    ∀ (h : Handle) {r : Handle}, Red.appFnS st h = some r → ∀ f, h < f → appFnH st₁ f h = r := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro r hr f hf
    rw [Red.appFnS] at hr
    cases hv : st.viewE? h with
    | none => rw [hv] at hr; cases hr
    | some v =>
      rw [hv] at hr
      cases f with
      | zero => exact absurd hf (Nat.not_lt_zero _)
      | succ f =>
        rw [appFnH, hi.viewE? hv]
        cases v with
        | app g a =>
          dsimp only at hr ⊢
          split at hr
          · rename_i hg; exact ih g hg hr f (Nat.lt_of_lt_of_le hg (Nat.le_of_lt_succ hf))
          · cases hr
        | _ => (simp only [Option.some.injEq] at hr; subst hr; rfl)

theorem walkHead_eq {st st₁ : Store} (hi : Incl st st₁) {T hd : Handle} (hT : (st.decodeE T).isSome = true)
    (hA : Red.appFnS st (piEnd st T) = some hd) : walkHeadH st₁ T = hd := by
  simp only [walkHeadH]
  rw [piBody_eq hi T hT (T + 1) (Nat.lt_succ_self T)]
  exact appFn_eq hi _ hA _ (Nat.lt_succ_self _)

theorem decCV_type {st : Store} {cv : CValH} (h : (st.decCV cv).isSome = true) :
    (st.decodeE cv.type).isSome = true := by
  cases h3 : st.decodeE cv.type with
  | some _ => rfl
  | none =>
    exfalso
    unfold Store.decCV at h
    cases st.decodeN cv.name <;> cases st.decNs cv.lps <;> simp_all

theorem decCI_cv {st : Store} {ci : CInfoH} (h : (st.decCI ci).isSome = true) : (st.decCV ci.cv).isSome = true := by
  cases hc : st.decCV ci.cv with
  | some _ => rfl
  | none =>
    exfalso
    cases ci <;> simp_all [Store.decCI, CInfoH.cv]

/-- **A resolved name's base record has a resolved type**, when the type node's F_RES bit is set at a later
store that kept it. -/
theorem rh_type {env : Env} {fe : EnvV} {st st₁ : Store} (hwf : st.WF) (hE : EnvOKV (st.withCtx []) (EnvV.ofT fe.base fe.wk) env)
    (hres : Store.ResOK env (st.withCtx [])) (rd : RD st st₁) {n : Handle} {N : Name} {ci : CInfoH} (hN : st.decodeN n = some N)
    (hs : (env.find? N).isSome = true) (hf : (EnvV.ofT fe.base fe.wk).findV st n = some ci) (hb : st₁.resBit ci.cv.type = true) :
    RH st env ci.cv.type := by
  have hfind := hE.find n N (by rw [ConLecheX86.Link.decodeN_withCtx]; exact hN)
  rw [show (EnvV.ofT fe.base fe.wk).findV (st.withCtx []) n = (EnvV.ofT fe.base fe.wk).findV st n from rfl, hf] at hfind
  have hci : ((st.withCtx []).decCI ci).isSome = true := by
    change (st.withCtx []).decCI ci = env.find? N at hfind
    rw [hfind]; exact hs
  have hn : (st.node? ci.cv.type).isSome = true := node_of_decodeE (st := st.withCtx []) (decCV_type (st := st.withCtx []) (decCI_cv (st := st.withCtx []) hci))
  exact ConLecheX86.Prove.View.resOK_withCtx (ConLecheX86.Link.wf_withCtx hwf []) hres st.ctx _ (by
    show st.resBit ci.cv.type = true
    rw [← rd.2 _ hn]; exact hb)

end ConLecheX86.Hand.Kept.PwRun

/-! Part H: the put obligation. -/

namespace ConLecheX86.Hand.Kept.PwRun

open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.ExtKeep.PropPW
open ConLecheX86.Prove.F11.ExtKeep
open ConLecheX86.Link

set_option autoImplicit false

/-- **The put obligation of a PWM slot**: a run of the model at `hd` that answered `pw`, whose guard holds at the
state after it, makes the slot `(hd, pwCode pw)` valid at that state. -/
theorem pwRun_of_run {fe : EnvV} {σ₀ σ₁ : RState} {hd : Nat} {pw : Option PropWhen}
    (hwf : σ₀.store.WF) (hfr : OvlFresh fe σ₀.store) (hR : ConLecheX86.Prove.View.RBase σ₀.store fe)
    (hrun : M3c.proofPWLHF2 fe hd σ₀ = .ok (pw, σ₁)) (hG : PwGuard fe σ₁.store hd) :
    PwRun fe σ₁ hd (ConLecheX86.F2.Prove.F7.pwCode pw) := by
  intro fe' σ' hl hwf' hfr'
  obtain ⟨env, hE, hres, -, -⟩ := hR
  have hok : StOK σ₀.store := StOK.of_WF hwf
  rw [M3c.proofPWLHF2.eq_1] at hrun
  obtain ⟨o, s₁, h1, h2⟩ := gen_bind_ok hrun
  have hs₁ : s₁ = σ₀ := kStateSame_proofPWGoLH fe hd σ₀ s₁ o h1
  rw [hs₁] at h1 h2
  have hrx : RD σ₀.store σ₁.store ∧ Store.Ext σ₀.store σ₁.store := by
    rcases o with _ | ⟨dt, b⟩
    · obtain ⟨_, hσ⟩ := gen_pure_ok h2
      subst hσ
      exact ⟨RD.refl _, Store.Ext.refl _⟩
    · obtain ⟨pw0, s₂, h3, h4⟩ := gen_bind_ok h2
      obtain ⟨_, hσ⟩ := gen_pure_ok h4
      subst hσ
      exact pwOfDatum_rd dt σ₀ _ pw0 hok h3
  obtain ⟨rd, x01⟩ := hrx
  have i01 : Incl σ₀.store σ₁.store := Incl.of_ext x01
  have hdecl : ∀ n, σ₁.store.declOf n = σ₀.store.declOf n := fun n => by unfold Store.declOf; rw [rd.1]
  obtain ⟨v, hv⟩ : ∃ v, σ₀.store.viewE? hd = some v := by
    rw [M3c.proofPWGoLH] at h1
    obtain ⟨v, s, hv, -⟩ := gen_bind_ok h1
    exact ⟨v, (viewE_ok hv).1⟩
  obtain ⟨hrb, c, us, ci, hvc, hdc, hfc, hrt, hW⟩ := hG
  have hv0 : σ₀.store.viewE? hd = some (.const c us) := by
    have h1v := i01.viewE? hv
    rw [h1v] at hvc
    rw [hv, hvc]
  have hnd : (σ₀.store.node? hd).isSome = true := by rw [node?_of_viewE hv0]; rfl
  have hRHd : RH σ₀.store env hd :=
    ConLecheX86.Prove.View.resOK_withCtx (ConLecheX86.Link.wf_withCtx hwf []) hres σ₀.store.ctx hd (by
      show σ₀.store.resBit hd = true
      rw [← rd.2 hd hnd]; exact hrb)
  have hofT : ∀ n, (EnvV.ofT fe.base fe.wk).findV σ₁.store n = (EnvV.ofT fe.base fe.wk).findV σ₀.store n :=
    fun n => by rw [findV_ofT, findV_ofT, findH_decl (hdecl n)]
  have hfe : ∀ n, σ₀.store.declOf n ≠ 0 → fe.findV σ₀.store n = (EnvV.ofT fe.base fe.wk).findV σ₀.store n :=
    fun n hn => by rw [findV_ovl hfr hn, findV_ofT]
  have hk : Keep fe σ₀.store fe' σ'.store :=
    Keep.trans ⟨i01, fun n _ _ => hdecl n, fun _ _ => rfl⟩ (keep_later hl)
  have hF : FindOK env fe fe' σ₀.store σ'.store := findOK_of hE hfr hk hfr'
  have hc : fe'.findV σ'.store c = fe.findV σ₀.store c := hF.const hRHd hv0
  have hfc0 : fe.findV σ₀.store c = some ci := by
    rw [hfe c (by rw [← hdecl c]; exact hdc), ← hofT c]; exact hfc
  obtain ⟨Nc, hNc, hsc⟩ := hRHd.const hv0
  have hT : ∀ ci', fe.findV σ₀.store c = some ci' → RH σ₀.store env ci'.cv.type ∧
      ∀ hd', Red.appFnS σ₀.store (piEnd σ₀.store ci'.cv.type) = some hd' → GI env fe σ₀.store hd' := by
    intro ci' hci'
    rw [hfc0] at hci'
    cases hci'
    have hRT : RH σ₀.store env ci.cv.type := rh_type hwf hE hres rd hNc hsc (by rw [← hofT c]; exact hfc) hrt
    refine ⟨hRT, fun hd' hA I us' ciI' hvI hfI => ?_⟩
    have hdT : (σ₀.store.decodeE ci.cv.type).isSome = true := by
      obtain ⟨e, he, -⟩ := hRT; rw [he]; rfl
    have hw := walkHead_eq i01 hdT hA
    have hvI1 := i01.viewE? hvI
    obtain ⟨hdI, ciI, hfI1, hrI⟩ := hW I us' (by rw [hw]; exact hvI1)
    have hdI0 : σ₀.store.declOf I ≠ 0 := by rw [← hdecl I]; exact hdI
    have hfI0 : (EnvV.ofT fe.base fe.wk).findV σ₀.store I = some ciI := by rw [← hofT I]; exact hfI1
    rw [hfe I hdI0, hfI0] at hfI
    cases hfI
    have hRhd' : RH σ₀.store env hd' := RH.appFnS _ (RH.piEnd _ hRT) hA
    obtain ⟨NI, hNI, hsI⟩ := hRhd'.const hvI
    exact rh_type hwf hE hres rd hNI hsI hfI0 hrI
  obtain ⟨hwalk', hdp⟩ := rep_proofPWGo_const hwf hk.incl hF hv0 hc hT σ₀ σ' o rfl rfl h1
  refine ⟨pw, ?_, rfl⟩
  rw [M3c.proofPWLHF2.eq_1, bind_of_ok hwalk']
  rcases o with _ | ⟨dt, b⟩
  · obtain ⟨hpw, _⟩ := gen_pure_ok h2
    subst hpw
    rfl
  · obtain ⟨pw0, s₂, h3, h4⟩ := gen_bind_ok h2
    obtain ⟨hpw, hσ⟩ := gen_pure_ok h4
    subst hσ
    have hrep2 := (pwOfDatum_rep dt σ₀ _ pw0 hwf (hdp dt b rfl) h3).2 σ' (keep_later hl).incl hwf'
    try dsimp only
    rw [bind_of_ok hrep2]
    subst hpw
    rfl

end ConLecheX86.Hand.Kept.PwRun
