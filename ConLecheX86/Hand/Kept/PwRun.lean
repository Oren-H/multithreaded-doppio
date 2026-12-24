import ConLecheX86.Hand.Kept.FlushKeep
import ConLecheX86.M3k.Model
import ConLecheX86.M4a.Env
import ConLecheX86.F2.Prove.F7.G7aSpec

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.Hand.Kept.PwRun

inductive OneStep : EnvV → RState → EnvV → RState → Prop
  | ext {fe : EnvV} {σ : RState} {st' : Store} : σ.store.WF → Ext σ.store st' → st'.decl = σ.store.decl →
      OneStep fe σ fe { σ with store := st' }
  | lsUp {fe : EnvV} {σ σ' : RState} : (∀ u v, σ.lsimp.get? u = some v → σ'.lsimp.get? u = some v) →
      OneStep fe { σ with store := σ'.store } fe σ'
  | install {fe : EnvV} {σ : RState} {c : CInfoH} : σ.store.declOf c.cv.name = 0 →
      OneStep fe σ { fe with base := (EnvT.pushConst σ.store fe.base c).2 }
        { σ with store := (EnvT.pushConst σ.store fe.base c).1 }
  | view {fe fe' : EnvV} {σ : RState} : fe'.base = fe.base → OneStep fe σ fe' σ
  | tables {fe : EnvV} {σ : RState} (Q : List ProjTableH) :
      OneStep fe σ { fe with base := { fe.base with tables := fe.base.tables ++ Q.toArray } } σ
  | emptyLoc {fe : EnvV} {σ : RState} : OneStep fe σ fe { σ with loc := {} }
  | bumpLgen {fe : EnvV} {σ : RState} : OneStep fe σ fe { σ with lgen := σ.lgen + 1 }
  | retop {fe : EnvV} {σ : RState} (t c : Nat) : σ.store.WF →
      OneStep fe σ fe { σ with store := σ.store.restrict (fun g => decide (g < σ.store.top)) t c }
  | ctx {fe : EnvV} {σ : RState} (G : List Handle) : OneStep fe σ fe { σ with store := σ.store.withCtx G }

/-- The views and states reached from `(fe, σ)` by steps. -/
inductive Later : EnvV → RState → EnvV → RState → Prop
  | refl (fe : EnvV) (σ : RState) : Later fe σ fe σ
  | step {fe fe₁ fe' : EnvV} {σ σ₁ σ' : RState} : OneStep fe σ fe₁ σ₁ → Later fe₁ σ₁ fe' σ' → Later fe σ fe' σ'

/-- The overlay of a view names no constant of the base table (the view's lookups of base names are the
table's): what the environment's representation gives at every state of the knot (`EnvRep.fresh`). -/
def OvlFresh (fe : EnvV) (st : Store) : Prop :=
  ∀ c ∈ fe.ovl, st.declOf c.cv.name = 0

/-- **A PWM slot `(h, c)` is valid at `(fe, σ)`**: at every view and state reached from them by steps, with a
well-formed store and an overlay that names no base constant, the model's run of `prop_pw` at `h` answers code `c`
and leaves the state as it is. -/
def PwRun (fe : EnvV) (σ : RState) (h c : Nat) : Prop :=
  ∀ fe' σ', Later fe σ fe' σ' → σ'.store.WF → OvlFresh fe' σ'.store →
    ∃ pw, M3c.proofPWLHF2 fe' h σ' = .ok (pw, σ') ∧ ConLecheX86.F2.Prove.F7.pwCode pw = c

/-- The run at the slot's own view and state. -/
theorem PwRun.now {fe : EnvV} {σ : RState} {h c : Nat} (hr : PwRun fe σ h c) (hwf : σ.store.WF)
    (hfr : OvlFresh fe σ.store) :
    ∃ pw, M3c.proofPWLHF2 fe h σ = .ok (pw, σ) ∧ ConLecheX86.F2.Prove.F7.pwCode pw = c :=
  hr fe σ (.refl fe σ) hwf hfr

/-- A step keeps the clause. -/
theorem PwRun.of_step {fe fe₁ : EnvV} {σ σ₁ : RState} {h c : Nat} (hs : OneStep fe σ fe₁ σ₁)
    (hr : PwRun fe σ h c) : PwRun fe₁ σ₁ h c :=
  fun fe' σ' hl => hr fe' σ' (.step hs hl)

/-! ## The laws in the free range's forms -/

theorem PwRun.ext {fe : EnvV} {σ : RState} {st' : Store} {h c : Nat} (hr : PwRun fe σ h c) (hwf : σ.store.WF)
    (hx : Ext σ.store st') (hd : st'.decl = σ.store.decl) : PwRun fe { σ with store := st' } h c :=
  hr.of_step (.ext hwf hx hd)

theorem PwRun.lsUp {fe : EnvV} {σ σ' : RState} {h c : Nat} (hr : PwRun fe { σ with store := σ'.store } h c)
    (hls : ∀ u v, σ.lsimp.get? u = some v → σ'.lsimp.get? u = some v) : PwRun fe σ' h c :=
  hr.of_step (.lsUp hls)

theorem PwRun.install {fe : EnvV} {σ : RState} {cc : CInfoH} {h c : Nat} (hr : PwRun fe σ h c)
    (hn : σ.store.declOf cc.cv.name = 0) :
    PwRun { fe with base := (EnvT.pushConst σ.store fe.base cc).2 }
      { σ with store := (EnvT.pushConst σ.store fe.base cc).1 } h c :=
  hr.of_step (.install hn)

theorem PwRun.view {fe fe' : EnvV} {σ : RState} {h c : Nat} (hb : fe'.base = fe.base) (hr : PwRun fe σ h c) :
    PwRun fe' σ h c :=
  hr.of_step (.view hb)

theorem PwRun.tables {fe : EnvV} {σ : RState} {h c : Nat} (Q : List ProjTableH) (hr : PwRun fe σ h c) :
    PwRun { fe with base := { fe.base with tables := fe.base.tables ++ Q.toArray } } σ h c :=
  hr.of_step (.tables Q)

theorem PwRun.bumpLgen {fe : EnvV} {σ : RState} {h c : Nat} (hr : PwRun fe σ h c) :
    PwRun fe { σ with lgen := σ.lgen + 1 } h c :=
  hr.of_step .bumpLgen

theorem PwRun.retop {fe : EnvV} {σ : RState} {h c : Nat} (t cap : Nat) (hwf : σ.store.WF) (hr : PwRun fe σ h c) :
    PwRun fe { σ with store := σ.store.restrict (fun g => decide (g < σ.store.top)) t cap } h c :=
  hr.of_step (.retop t cap hwf)

theorem PwRun.withCtx {fe : EnvV} {σ : RState} {h c : Nat} (hr : PwRun fe σ h c) (G : List Handle) :
    PwRun fe { σ with store := σ.store.withCtx G } h c :=
  hr.of_step (.ctx G)

/-! ## The guard `prop_pw__out` tests, in the model's terms -/

/-- The head of a type below its `∀` chain (`prop_pw__out_pi`), at most `f` steps. -/
def piBodyH (st : Store) : Nat → Nat → Nat
  | 0, h => h
  | f + 1, h => match st.viewE? h with
    | some (.forallE _ b) => piBodyH st f b
    | _ => h

/-- The function of a spine (`prop_pw__out_app_l`), at most `f` steps. -/
def appFnH (st : Store) : Nat → Nat → Nat
  | 0, h => h
  | f + 1, h => match st.viewE? h with
    | some (.app g _) => appFnH st f g
    | _ => h

/-- The head the walk at `prop_pw__out` reaches from the type node `T`. -/
def walkHeadH (st : Store) (T : Nat) : Nat :=
  let P := piBodyH st (T + 1) T
  appFnH st (P + 1) P

/-- **The guard of a put**, in the model's terms: `h` is a const node with its R bit whose name the base table
declares; the type node of that base record has its R bit; and when the walked head of that type is a const node,
its name is declared in the base table and the type node of its base record has its R bit. -/
def PwGuard (fe : EnvV) (st : Store) (h : Nat) : Prop :=
  st.resBit h = true ∧ ∃ c us ci, st.viewE? h = some (.const c us) ∧ st.declOf c ≠ 0 ∧
    (EnvV.ofT fe.base fe.wk).findV st c = some ci ∧ st.resBit ci.cv.type = true ∧
    ∀ I us', st.viewE? (walkHeadH st ci.cv.type) = some (.const I us') →
      st.declOf I ≠ 0 ∧ ∃ ciI, (EnvV.ofT fe.base fe.wk).findV st I = some ciI ∧ st.resBit ciI.cv.type = true

end ConLecheX86.Hand.Kept.PwRun
