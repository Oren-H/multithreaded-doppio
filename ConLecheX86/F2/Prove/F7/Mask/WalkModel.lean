import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Prove.F7.Mask.WalkC
import ConLecheX86.Prove.F7.WcR5Aux

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link ConLecheX86.Link.Head
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Mask

/-- **The walk's model**: a question place where `m = 0`, else `m` open arguments behind the node. -/
noncomputable def walkM : WM := fun lv fe a =>
  if a.m = 0 then maskPlaceF2 fe (lv + 1) a.t a.V a.w else maskDispF2 fe (maskPlaceF2 fe lv) a.w.steps a.t a.V (maskHoles a.m) .new a.w

/-- What follows one turn of the dispatcher, with `n` steps left. -/
noncomputable def contW (fe : EnvV) (go : Handle → List MV → MW → RM (Bool × MW)) (n : Nat) : MNext → RM (Bool × MW)
  | .disp t V A p w => maskDispF2 fe go n t V A p w
  | .q A w => maskAsk go A w
  | .ret b w => pure (b, w)

/-- The answer of `prop_pw` at a question place's head `h`. -/
noncomputable def recW (fe : EnvV) (lv : Nat) (t : Handle) (V : List MV) (w : MW) : Option Bool → RM (Bool × MW)
  | none => pure (false, w)
  | some true => pure (true, w)
  | some false => maskDispF2 fe (maskPlaceF2 fe lv) w.steps t V [] .loop w

/-- What follows the head of a question place. -/
noncomputable def headW (fe : EnvV) (lv : Nat) (t : Handle) (V : List MV) (w : MW) : Option Handle → RM (Bool × MW)
  | none => pure (false, w)
  | some h => (do match ← viewE h with
      | .const _ _ | .fvar _ _ | .proj _ _ _ => maskKnownF2 fe h
      | _ => pure none) >>= recW fe lv t V w

variable {α β : Type} {fe : EnvV} {go : Handle → List MV → MW → RM (Bool × MW)} {σ σ' : RState} {t u f a h : Handle} {V A : List MV} {p : MF} {w : MW} {n lv : Nat}

theorem bind_val {x : RM α} {k : α → RM β} {v : α} (h : x σ = .ok (v, σ')) : (x >>= k) σ = k v σ' := by
  show StateT.bind x k σ = _
  simp only [StateT.bind, h]
  rfl

theorem bind_run {x y : RM α} {k : α → RM β} (h : x σ = y σ') : (x >>= k) σ = (y >>= k) σ' := by
  show StateT.bind x k σ = StateT.bind y k σ'
  simp only [StateT.bind, h]

theorem bind_assoc' {γ : Type} (x : RM α) (k : α → RM β) (k' : β → RM γ) : (x >>= k) >>= k' = x >>= fun a => k a >>= k' := by
  rw [bind_assoc]

theorem run_view {v : NodeE} (hv : σ.store.viewE? h = some v) : viewE h σ = .ok (v, σ) := by
  simp [viewE, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind]

theorem run_lbr (h : Handle) : lbrM h σ = .ok (σ.store.lbr h, σ) := rfl

/-! ## The dispatcher -/

theorem disp_zero : maskDispF2 fe go 0 t V A p w = pure (false, w) := rfl

theorem disp_succ : maskDispF2 fe go (n + 1) t V A p w = maskStepF2 fe t V A p { w with steps := n } >>= contW fe go n := rfl

/-- One turn taken: the step's own model stands before what follows it. -/
theorem disp_turn (hn : w.steps = n + 1) : maskDispF2 fe go w.steps t V A p w = maskStepF2 fe t V A p { w with steps := n } >>= contW fe go n := by
  rw [hn]; exact disp_succ

/-! ## The question place -/

theorem place_app (hv : σ.store.viewE? t = some (.app f a)) : maskPlaceF2 fe (lv + 1) t V w σ = (maskHead (maskEnvCap + 2) t V >>= headW fe lv t V w) σ := by
  show (maskStandsF2 fe (maskEnvCap + 2) t V >>= _) σ = _
  unfold maskStandsF2
  rw [bind_assoc', bind_val (run_view hv)]
  dsimp only
  rw [bind_assoc']
  cases hh : maskHead (maskEnvCap + 2) t V σ with
  | error e => show StateT.bind _ _ σ = StateT.bind _ _ σ; simp only [StateT.bind, hh]; rfl
  | ok r =>
    obtain ⟨o, σ1⟩ := r
    rw [bind_val hh, bind_val hh]
    cases o with
    | none => rfl
    | some h =>
      refine congrFun (congrArg (fun k => (do match ← viewE h with
        | .const _ _ | .fvar _ _ | .proj _ _ _ => maskKnownF2 fe h
        | _ => pure none) >>= k) (funext fun r => ?_)) σ1
      rcases r with _ | _ | _ <;> rfl

theorem place_other {v : NodeE} (hv : σ.store.viewE? t = some v) (hn : ∀ f a, v ≠ .app f a) : maskPlaceF2 fe (lv + 1) t V w σ = .ok ((false, w), σ) := by
  show (maskStandsF2 fe (maskEnvCap + 2) t V >>= _) σ = _
  unfold maskStandsF2
  rw [bind_assoc', bind_val (run_view hv)]
  cases v with
  | app f a => exact absurd rfl (hn f a)
  | _ => rfl

theorem run_appFn (hh : Red.appFnS σ.store t = some h) : Red.appFn t σ = .ok (h, σ) := by
  simp [Red.appFn, Red.readS, hh, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind]

/-- The head of an application is the head of its function. -/
theorem head_app (hv : Red.appFnS σ.store t = Red.appFnS σ.store f) : maskHead (n + 1) t V σ = maskHead (n + 1) f V σ := by
  show (Red.appFn t >>= _) σ = (Red.appFn f >>= _) σ
  exact bind_run (by simp only [Red.appFn, Red.readS, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind, hv])

/-- A head that is no variable is itself. -/
theorem head_self {v : NodeE} (hh : Red.appFnS σ.store t = some h) (hv : σ.store.viewE? h = some v) (hn : ∀ i, v ≠ .bvar i) :
    maskHead (n + 1) t V σ = .ok (some h, σ) := by
  show (Red.appFn t >>= _) σ = _
  rw [bind_val (run_appFn hh), bind_val (run_view hv)]
  cases v with
  | bvar i => exact absurd rfl (hn i)
  | _ => rfl

/-- A variable that stands for an open argument. -/
theorem head_hole {i j : Nat} (hh : Red.appFnS σ.store t = some h) (hv : σ.store.viewE? h = some (.bvar i)) (hV : V[i]? = some (.hole j)) :
    maskHead (n + 1) t V σ = .ok (none, σ) := by
  show (Red.appFn t >>= _) σ = _
  rw [bind_val (run_appFn hh), bind_val (run_view hv)]
  dsimp only
  rw [hV]; rfl

/-- A variable whose value is an application: that one's head. -/
theorem head_var_app {i : Nat} {t' f' a' : Handle} {V' : List MV} {o : Bool} (hh : Red.appFnS σ.store t = some h) (hv : σ.store.viewE? h = some (.bvar i))
    (hV : V[i]? = some (.clo t' V' o)) (hv' : σ.store.viewE? t' = some (.app f' a')) : maskHead (n + 1) t V σ = maskHead n t' V' σ := by
  show (Red.appFn t >>= _) σ = _
  rw [bind_val (run_appFn hh), bind_val (run_view hv)]
  dsimp only
  rw [hV]
  dsimp only
  rw [bind_val (run_view hv')]

theorem head_var_var {i j : Nat} {t' : Handle} {V' : List MV} {o : Bool} (hh : Red.appFnS σ.store t = some h) (hv : σ.store.viewE? h = some (.bvar i))
    (hV : V[i]? = some (.clo t' V' o)) (hv' : σ.store.viewE? t' = some (.bvar j)) : maskHead (n + 1) t V σ = .ok (none, σ) := by
  show (Red.appFn t >>= _) σ = _
  rw [bind_val (run_appFn hh), bind_val (run_view hv)]
  dsimp only
  rw [hV]
  dsimp only
  rw [bind_val (run_view hv')]; rfl

theorem head_var {i : Nat} {t' : Handle} {V' : List MV} {o : Bool} {v : NodeE} (hh : Red.appFnS σ.store t = some h) (hv : σ.store.viewE? h = some (.bvar i))
    (hV : V[i]? = some (.clo t' V' o)) (hv' : σ.store.viewE? t' = some v) (h1 : ∀ f a, v ≠ .app f a) (h2 : ∀ j, v ≠ .bvar j) :
    maskHead (n + 1) t V σ = .ok (some t', σ) := by
  show (Red.appFn t >>= _) σ = _
  rw [bind_val (run_appFn hh), bind_val (run_view hv)]
  dsimp only
  rw [hV]
  dsimp only
  rw [bind_val (run_view hv')]
  cases v with
  | app f a => exact absurd rfl (h1 f a)
  | bvar j => exact absurd rfl (h2 j)
  | _ => rfl

/-- The heads that `prop_pw` is asked about. -/
def asked : NodeE → Bool
  | .const _ _ | .fvar _ _ | .proj _ _ _ => true
  | _ => false

theorem headW_asked {v : NodeE} (hv : σ.store.viewE? h = some v) (ha : asked v = true) : headW fe lv t V w (some h) σ = (maskKnownF2 fe h >>= recW fe lv t V w) σ := by
  show ((viewE h >>= _) >>= _) σ = _
  rw [bind_assoc', bind_val (run_view hv)]
  cases v <;> first | rfl | exact Bool.noConfusion ha

theorem headW_other {v : NodeE} (hv : σ.store.viewE? h = some v) (ha : asked v = false) : headW fe lv t V w (some h) σ = .ok ((false, w), σ) := by
  show ((viewE h >>= _) >>= _) σ = _
  rw [bind_assoc', bind_val (run_view hv)]
  cases v <;> first | rfl | exact Bool.noConfusion ha

/-- `prop_pw`'s answer as the walk reads it. -/
theorem known_run {o : Option ConLeche.PropWhen} (h : proofPWLHF2 fe t σ = .ok (o, σ')) : maskKnownF2 fe t σ = .ok (o.map (·.isProp), σ') := by
  show (proofPWLHF2 fe t >>= _) σ = _
  rw [bind_val h]; rfl

end ConLecheX86.F2.Prove.F7.Mask
