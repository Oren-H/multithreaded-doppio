import ConLecheX86.Prove.F7.G7aSpec
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.PropPw
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.PropPw

/-! ## Runs of the readers -/

section Readers

variable {σ : RState}

theorem bind_run {α β : Type} {m : RM α} {f : α → RM β} {a : α} {σ' : RState} (h : m σ = .ok (a, σ')) :
    (m >>= f) σ = f a σ' := by
  show (do let p ← m σ; f p.1 p.2 : Except Stop (β × RState)) = _
  rw [h]; rfl

theorem bind_congr {α β : Type} {m m' : RM α} {f : α → RM β} (h : m σ = m' σ) : (m >>= f) σ = (m' >>= f) σ := by
  show (do let p ← m σ; f p.1 p.2 : Except Stop (β × RState)) = (do let p ← m' σ; f p.1 p.2)
  rw [h]

theorem bind_assoc_run {α β γ : Type} (m : RM α) (f : α → RM β) (g : β → RM γ) :
    ((m >>= f) >>= g) σ = (m >>= fun a => f a >>= g) σ := by
  rw [bind_assoc]

theorem pure_run {α : Type} (a : α) : (pure a : RM α) σ = .ok (a, σ) := rfl

theorem viewE_run {w : Handle} {v : NodeE} (hv : σ.store.viewE? w = some v) : viewE w σ = .ok (v, σ) := by
  unfold viewE
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, Except.pure, Except.bind, hv,
    StateT.pure]

theorem readS_run {α : Type} {f : Store → Option α} {a : α} (h : f σ.store = some a) :
    Red.readS f σ = .ok (a, σ) := by
  unfold Red.readS
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, Except.pure, Except.bind, h,
    StateT.pure]

theorem findC_run (fe : EnvV) (c : Handle) : findC fe c σ = .ok (fe.findV σ.store c, σ) := rfl

theorem findTableC_run (fe : EnvV) (c : Handle) : findTableC fe c σ = .ok (fe.findTableV σ.store c, σ) := rfl

theorem lsLen_run {us : Handle} {n : Nat} (h : σ.store.lsLen? us = some n) : lsLen us σ = .ok (n, σ) := by
  unfold lsLen
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, Except.pure, Except.bind, h,
    StateT.pure]

theorem appFn_run {h a : Handle} (hf : Red.appFnS σ.store h = some a) : Red.appFn h σ = .ok (a, σ) :=
  readS_run hf

theorem numArgs_run {h : Handle} {n : Nat} (hf : Red.numArgsS σ.store h 0 = some n) :
    Red.numArgs h σ = .ok (n, σ) := readS_run hf

theorem appArgs_run {h : Handle} {l : List Handle} (hf : Red.appArgsAccS σ.store h [] = some l) :
    Red.appArgs h σ = .ok (l, σ) := readS_run hf

theorem lsView_run {us : Handle} {l : List Handle} (hf : σ.store.viewLs? us = some l) :
    Red.lsView us σ = .ok (l, σ) := readS_run hf

end Readers

/-! ## The continuations, as the model writes them -/

/-- `proofPWLH`'s tail: the class step and the proj filter. -/
noncomputable def tailP : Option (PWDatum × Bool) → RM (Option PropWhen) := fun r =>
  match r with
  | none => pure none
  | some (dt, proj) => do
    let pw ← pwOfDatumHF2 dt
    pure (if proj then (if pw.isNever then some pw else none) else some pw)

theorem proofPWLH_eq (fe : EnvV) (a : Handle) : proofPWLHF2 fe a = proofPWGoLH fe a >>= tailP := rfl

/-- How `headProofPWLH` turns `typeSortPWLH`'s answer into the walk's (the mode `r8` of the text): `plain` (the fvar
arm), `proj` (the proj arm), `outer lps us` (the const arm: the outer substitution). -/
inductive Mode where
  | plain
  | proj
  | outer (lps : List Handle) (us : Handle)

/-- The arm's continuation (`headProofPWLH`'s text, arm by arm). -/
def hkM : Mode → Option PWDatum → RM (Option (PWDatum × Bool))
  | .plain => fun r => match r with
    | some dt => pure (some (dt, false))
    | none => pure none
  | .proj => fun r => match r with
    | some dt => pure (some (dt, true))
    | none => pure none
  | .outer lps us => fun r => match r with
    | some dt => do pure (some (dt.addSub (lps, ← Red.lsView us), false))
    | none => pure none

noncomputable def HK (md : Mode) (r : Option PWDatum) : RM (Option PropWhen) := hkM md r >>= tailP

/-- How `headTypePWLH` turns the residual into a datum (the inner substitution, register `r9`): `none` (the fvar and
bvar arms) or `some (lps, us)` (the const arm). -/
def ikM : Option (List Handle × Handle) → Option Handle → RM (Option PWDatum)
  | none => fun o => match o with
    | some u => pure (some (.lvl u []))
    | none => pure none
  | some (lps, us) => fun o => match o with
    | some u => do pure (some (.lvl u [(lps, ← Red.lsView us)]))
    | none => pure none

noncomputable def PK (md : Mode) (inn : Option (List Handle × Handle)) (o : Option Handle) :
    RM (Option PropWhen) :=
  residualLH o >>= fun o' => ikM inn o' >>= HK md

/-- `peelPisWH` after the unwrap: `k = 0` the result, `k + 1` one more ∀ or none. -/
def aUW (fe : EnvV) : Nat → Handle → RM (Option Handle)
  | 0 => fun e' => pure (some e')
  | k + 1 => fun e' => do
    match ← viewE e' with
    | .forallE _ b => peelPisWH fe k b
    | _ => pure none

/-! ## The walk (W) and the head (H) -/

section Walk

variable {fe : EnvV} {σ : RState}

theorem go_lam {h t b : Handle} (hv : σ.store.viewE? h = some (.lam t b)) (hb : b < h) :
    proofPWGoLH fe h σ = proofPWGoLH fe b σ := by
  rw [proofPWGoLH, bind_run (viewE_run hv)]
  simp only [hb, ite_true]

theorem go_let {h t x b : Handle} (hv : σ.store.viewE? h = some (.letE t x b)) (hb : b < h) :
    proofPWGoLH fe h σ = proofPWGoLH fe b σ := by
  rw [proofPWGoLH, bind_run (viewE_run hv)]
  simp only [hb, ite_true]

theorem go_app {h f a : Handle} (hv : σ.store.viewE? h = some (.app f a)) (hf : f < h) :
    proofPWGoLH fe h σ = proofPWGoLH fe f σ := by
  rw [proofPWGoLH, bind_run (viewE_run hv)]
  simp only [hf, ite_true]

theorem go_head {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) (hl : ∀ t b, v ≠ .lam t b)
    (hlt : ∀ t x b, v ≠ .letE t x b) (ha : ∀ f a, v ≠ .app f a) :
    proofPWGoLH fe h σ = headProofPWLH fe h σ := by
  rw [proofPWGoLH, bind_run (viewE_run hv)]
  cases v with
  | lam t b => exact absurd rfl (hl t b)
  | letE t x b => exact absurd rfl (hlt t x b)
  | app f a => exact absurd rfl (ha f a)
  | _ => rfl

theorem hp_const {h c us : Handle} {ci : CInfoH} (hv : σ.store.viewE? h = some (.const c us))
    (hf : fe.findV σ.store c = some ci) (hn : σ.store.lsLen? us = some ci.cv.lps.length) :
    headProofPWLH fe h σ = (typeSortPWLH fe ci.cv.type >>= hkM (.outer ci.cv.lps us)) σ := by
  rw [headProofPWLH, bind_run (viewE_run hv)]
  dsimp only
  rw [bind_run (findC_run fe c), hf]
  dsimp only
  rw [bind_run (lsLen_run hn)]
  simp only [ite_true]
  rfl

theorem hp_const_none {h c us : Handle} (hv : σ.store.viewE? h = some (.const c us))
    (hf : fe.findV σ.store c = none) : headProofPWLH fe h σ = .ok (none, σ) := by
  rw [headProofPWLH, bind_run (viewE_run hv)]
  dsimp only
  rw [bind_run (findC_run fe c), hf]
  rfl

theorem hp_const_len {h c us : Handle} {ci : CInfoH} {n : Nat} (hv : σ.store.viewE? h = some (.const c us))
    (hf : fe.findV σ.store c = some ci) (hn : σ.store.lsLen? us = some n) (hne : n ≠ ci.cv.lps.length) :
    headProofPWLH fe h σ = .ok (none, σ) := by
  rw [headProofPWLH, bind_run (viewE_run hv)]
  dsimp only
  rw [bind_run (findC_run fe c), hf]
  dsimp only
  rw [bind_run (lsLen_run hn)]
  simp only [hne, ite_false]
  rfl

theorem hp_fvar {h ty : Handle} {i : Nat} (hv : σ.store.viewE? h = some (.fvar i ty)) :
    headProofPWLH fe h σ = (typeSortPWLH fe ty >>= hkM .plain) σ := by
  rw [headProofPWLH, bind_run (viewE_run hv)]
  rfl

theorem hp_bvar {h : Handle} {i : Nat} (hv : σ.store.viewE? h = some (.bvar i)) :
    headProofPWLH fe h σ = .ok (none, σ) := by
  rw [headProofPWLH, bind_run (viewE_run hv)]
  rfl

/-- The `never` arms: `sort`, `forallE`, `natLit`, `strLit`. -/
theorem hp_never {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v)
    (hc : (∃ u, v = .sort u) ∨ (∃ a b, v = .forallE a b) ∨ (∃ n, v = .natLit n) ∨ (∃ s, v = .strLit s)) :
    headProofPWLH fe h σ = .ok (some (.never, false), σ) := by
  rw [headProofPWLH, bind_run (viewE_run hv)]
  rcases hc with ⟨u, h1⟩ | ⟨a, b, h1⟩ | ⟨n, h1⟩ | ⟨s, h1⟩ <;> rw [h1] <;> rfl

theorem hp_proj_none {h S x : Handle} {i : Nat} (hv : σ.store.viewE? h = some (.proj S i x))
    (hf : fe.findTableV σ.store S = none) : headProofPWLH fe h σ = .ok (none, σ) := by
  rw [headProofPWLH, bind_run (viewE_run hv)]
  dsimp only
  rw [bind_run (findTableC_run fe S), hf]
  rfl

theorem hp_proj_ge {h S x : Handle} {i : Nat} {tb : ProjTableH} (hv : σ.store.viewE? h = some (.proj S i x))
    (hf : fe.findTableV σ.store S = some tb) (hge : ¬ i < tb.numFields) : headProofPWLH fe h σ = .ok (none, σ) := by
  rw [headProofPWLH, bind_run (viewE_run hv)]
  dsimp only
  rw [bind_run (findTableC_run fe S), hf]
  simp only [hge, ite_false]
  rfl

theorem hp_proj {h S x body : Handle} {i : Nat} {tb : ProjTableH} (hv : σ.store.viewE? h = some (.proj S i x))
    (hf : fe.findTableV σ.store S = some tb) (hlt : i < tb.numFields) (hb : tb.bodies[i]? = some body) :
    headProofPWLH fe h σ = (typeSortPWLH fe body >>= hkM .proj) σ := by
  rw [headProofPWLH, bind_run (viewE_run hv)]
  dsimp only
  rw [bind_run (findTableC_run fe S), hf]
  simp only [hlt, ite_true, hb]
  rfl

end Walk

/-! ## The tail: `none` is code 0, `never` is code 1 -/

section Tail

variable {σ : RState}

theorem tailP_none : tailP none σ = .ok (none, σ) := rfl

theorem tailP_never (b : Bool) : tailP (some (.never, b)) σ = .ok (some .never, σ) := by
  cases b <;> rfl

theorem HK_none (md : Mode) : HK md none σ = .ok (none, σ) := by
  cases md <;> rfl

theorem HK_never {md : Mode} (hmd : ∀ lps us, md = .outer lps us → (σ.store.viewLs? us).isSome) :
    HK md (some .never) σ = .ok (some .never, σ) := by
  cases md with
  | plain => rfl
  | proj => rfl
  | outer lps us =>
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hmd lps us rfl)
    unfold HK hkM
    dsimp only
    rw [bind_assoc_run, bind_run (lsView_run hl)]
    rfl

end Tail

/-! ## The type's sort (T) and its head (`headTypePWLH`) -/

section TypeSort

variable {fe : EnvV} {σ : RState}

theorem ts_pi {root h t b : Handle} {d : Nat} (hv : σ.store.viewE? h = some (.forallE t b)) (hb : b < h) :
    typeSortPWGoLH fe root h d σ = typeSortPWGoLH fe root b (d + 1) σ := by
  rw [typeSortPWGoLH, bind_run (viewE_run hv)]
  simp only [hb, ite_true]

theorem ts_sort {root h u : Handle} {d : Nat} (hv : σ.store.viewE? h = some (.sort u)) :
    typeSortPWGoLH fe root h d σ = .ok (some .never, σ) := by
  rw [typeSortPWGoLH, bind_run (viewE_run hv)]
  rfl

theorem ts_other {root h hd : Handle} {d n : Nat} {v : NodeE} (hv : σ.store.viewE? h = some v)
    (hp : ∀ t b, v ≠ .forallE t b) (hs : ∀ u, v ≠ .sort u) (hf : Red.appFnS σ.store h = some hd)
    (hn : Red.numArgsS σ.store h 0 = some n) :
    typeSortPWGoLH fe root h d σ = headTypePWLH fe root d hd n σ := by
  rw [typeSortPWGoLH, bind_run (viewE_run hv)]
  cases v <;> (try exact absurd rfl (hp _ _)) <;> (try exact absurd rfl (hs _)) <;>
    exact (bind_run (appFn_run hf)).trans (bind_run (numArgs_run hn))

theorem typeSortPWLH_eq (T : Handle) : typeSortPWLH fe T = typeSortPWGoLH fe T T 0 := rfl

theorem ht_const {root hd I us : Handle} {d n : Nat} {ci : CInfoH} (hv : σ.store.viewE? hd = some (.const I us))
    (hf : fe.findV σ.store I = some ci) (hn : σ.store.lsLen? us = some ci.cv.lps.length) :
    headTypePWLH fe root d hd n σ =
      ((peelPisWH fe n ci.cv.type >>= residualLH) >>= ikM (some (ci.cv.lps, us))) σ := by
  rw [headTypePWLH, bind_run (viewE_run hv)]
  dsimp only
  rw [bind_run (findC_run fe I), hf]
  dsimp only
  rw [bind_run (lsLen_run hn)]
  simp only [ite_true]
  rw [bind_assoc_run]
  rfl

theorem ht_const_none {root hd I us : Handle} {d n : Nat} (hv : σ.store.viewE? hd = some (.const I us))
    (hf : fe.findV σ.store I = none) : headTypePWLH fe root d hd n σ = .ok (none, σ) := by
  rw [headTypePWLH, bind_run (viewE_run hv)]
  dsimp only
  rw [bind_run (findC_run fe I), hf]
  rfl

theorem ht_const_len {root hd I us : Handle} {d n m : Nat} {ci : CInfoH}
    (hv : σ.store.viewE? hd = some (.const I us)) (hf : fe.findV σ.store I = some ci)
    (hn : σ.store.lsLen? us = some m) (hne : m ≠ ci.cv.lps.length) : headTypePWLH fe root d hd n σ = .ok (none, σ) := by
  rw [headTypePWLH, bind_run (viewE_run hv)]
  dsimp only
  rw [bind_run (findC_run fe I), hf]
  dsimp only
  rw [bind_run (lsLen_run hn)]
  simp only [hne, ite_false]
  rfl

theorem ht_fvar {root hd ty : Handle} {d n i : Nat} (hv : σ.store.viewE? hd = some (.fvar i ty)) :
    headTypePWLH fe root d hd n σ = ((peelPisWH fe n ty >>= residualLH) >>= ikM none) σ := by
  rw [headTypePWLH, bind_run (viewE_run hv)]
  dsimp only
  rw [bind_assoc_run]
  rfl

/-- The bvar arm's continuation after `binderDomH`. -/
def bdK (fe : EnvV) (n : Nat) : Option Handle → RM (Option PWDatum) := fun o =>
  match o with
  | some D => do
    match ← residualLH (← peelPisWH fe n D) with
    | some u => pure (some (.lvl u []))
    | none => pure none
  | none => pure none

theorem ht_bvar {root hd : Handle} {d n i : Nat} (hv : σ.store.viewE? hd = some (.bvar i)) (hi : i < d) :
    headTypePWLH fe root d hd n σ = (binderDomH (d - 1 - i) root >>= bdK fe n) σ := by
  rw [headTypePWLH, bind_run (viewE_run hv)]
  simp only [hi, ite_true]
  rfl

theorem ht_bvar_ge {root hd : Handle} {d n i : Nat} (hv : σ.store.viewE? hd = some (.bvar i)) (hi : ¬ i < d) :
    headTypePWLH fe root d hd n σ = .ok (none, σ) := by
  rw [headTypePWLH, bind_run (viewE_run hv)]
  simp only [hi, ite_false]
  rfl

theorem ht_other {root hd : Handle} {d n : Nat} {v : NodeE} (hv : σ.store.viewE? hd = some v)
    (hc : ∀ I us, v ≠ .const I us) (hf : ∀ i ty, v ≠ .fvar i ty) (hb : ∀ i, v ≠ .bvar i) :
    headTypePWLH fe root d hd n σ = .ok (none, σ) := by
  rw [headTypePWLH, bind_run (viewE_run hv)]
  cases v with
  | const I us => exact absurd rfl (hc I us)
  | fvar i ty => exact absurd rfl (hf i ty)
  | bvar i => exact absurd rfl (hb i)
  | _ => rfl

theorem bdK_none (n : Nat) : bdK fe n none σ = .ok (none, σ) := rfl

theorem bdK_some (n : Nat) (D : Handle) :
    bdK fe n (some D) σ = ((peelPisWH fe n D >>= residualLH) >>= ikM none) σ := by
  unfold bdK
  dsimp only
  rw [bind_assoc_run]
  rfl

theorem bd_zero {e A b : Handle} (hv : σ.store.viewE? e = some (.forallE A b)) :
    binderDomH 0 e σ = .ok (some A, σ) := by
  rw [binderDomH, bind_run (viewE_run hv)]
  rfl

theorem bd_succ {e A b : Handle} {k : Nat} (hv : σ.store.viewE? e = some (.forallE A b)) :
    binderDomH (k + 1) e σ = binderDomH k b σ := by
  rw [binderDomH, bind_run (viewE_run hv)]

theorem bd_other {e : Handle} {k : Nat} {v : NodeE} (hv : σ.store.viewE? e = some v) (hp : ∀ t b, v ≠ .forallE t b) :
    binderDomH k e σ = .ok (none, σ) := by
  cases k with
  | zero =>
    rw [binderDomH, bind_run (viewE_run hv)]
    cases v with
    | forallE t b => exact absurd rfl (hp t b)
    | _ => rfl
  | succ k =>
    rw [binderDomH, bind_run (viewE_run hv)]
    cases v with
    | forallE t b => exact absurd rfl (hp t b)
    | _ => rfl

end TypeSort

/-! ## The peel (K), the unwrap (U), the residual (R) -/

section Peel

variable {fe : EnvV} {σ : RState}

theorem peel_pi {e t b : Handle} {k : Nat} (hv : σ.store.viewE? e = some (.forallE t b)) :
    peelPisWH fe (k + 1) e σ = peelPisWH fe k b σ := by
  rw [peelPisWH, bind_run (viewE_run hv)]

theorem peel_other {e : Handle} {k : Nat} {v : NodeE} (hv : σ.store.viewE? e = some v) (hp : ∀ t b, v ≠ .forallE t b) :
    peelPisWH fe (k + 1) e σ = (unwrapIdDefsH fe 4 e >>= aUW fe (k + 1)) σ := by
  rw [peelPisWH, bind_run (viewE_run hv)]
  cases v with
  | forallE t b => exact absurd rfl (hp t b)
  | _ => rfl

theorem aUW_zero (e' : Handle) : aUW fe 0 e' σ = .ok (some e', σ) := rfl

theorem aUW_succ (k : Nat) (e' : Handle) : aUW fe (k + 1) e' =
    (viewE e' >>= fun x => match x with | .forallE _ b => peelPisWH fe k b | _ => pure none) := rfl

theorem aUW_pi {e' t b : Handle} {k : Nat} (hv : σ.store.viewE? e' = some (.forallE t b)) :
    aUW fe (k + 1) e' σ = peelPisWH fe k b σ := by
  rw [aUW_succ, bind_run (viewE_run hv)]

theorem aUW_other {e' : Handle} {k : Nat} {v : NodeE} (hv : σ.store.viewE? e' = some v)
    (hp : ∀ t b, v ≠ .forallE t b) : aUW fe (k + 1) e' σ = .ok (none, σ) := by
  rw [aUW_succ, bind_run (viewE_run hv)]
  cases v with
  | forallE t b => exact absurd rfl (hp t b)
  | _ => rfl

theorem uw_fuel0 (e : Handle) : unwrapIdDefsH fe 0 e = pure e := rfl

theorem uw_nconst {e hd : Handle} {f : Nat} {v : NodeE} (ha : Red.appFnS σ.store e = some hd)
    (hv : σ.store.viewE? hd = some v) (hc : ∀ c us, v ≠ .const c us) :
    unwrapIdDefsH fe (f + 1) e σ = .ok (e, σ) := by
  rw [unwrapIdDefsH, bind_run (appFn_run ha), bind_run (viewE_run hv)]
  cases v with
  | const c us => exact absurd rfl (hc c us)
  | _ => rfl

theorem uw_ndefn {e hd c us : Handle} {f : Nat} (ha : Red.appFnS σ.store e = some hd)
    (hv : σ.store.viewE? hd = some (.const c us))
    (hd' : ∀ cv v h, fe.findV σ.store c ≠ some (.defnInfo cv v h)) :
    unwrapIdDefsH fe (f + 1) e σ = .ok (e, σ) := by
  rw [unwrapIdDefsH, bind_run (appFn_run ha), bind_run (viewE_run hv)]
  dsimp only
  rw [bind_run (findC_run fe c)]
  cases hfc : fe.findV σ.store c with
  | none => rfl
  | some ci =>
    cases ci with
    | defnInfo cv v h => exact absurd hfc (hd' cv v h)
    | _ => rfl

theorem uw_nolp {e hd c us v : Handle} {f : Nat} {cv : CValH} {hint : ReducibilityHint}
    (ha : Red.appFnS σ.store e = some hd) (hv : σ.store.viewE? hd = some (.const c us))
    (hfc : fe.findV σ.store c = some (.defnInfo cv v hint)) (hl : lamProjH? 0 v σ = .ok (none, σ)) :
    unwrapIdDefsH fe (f + 1) e σ = .ok (e, σ) := by
  rw [unwrapIdDefsH, bind_run (appFn_run ha), bind_run (viewE_run hv)]
  dsimp only
  rw [bind_run (findC_run fe c), hfc]
  dsimp only
  rw [bind_run hl]
  rfl

theorem uw_lenne {e hd c us v : Handle} {f k j : Nat} {cv : CValH} {hint : ReducibilityHint} {args : List Handle}
    (ha : Red.appFnS σ.store e = some hd) (hv : σ.store.viewE? hd = some (.const c us))
    (hfc : fe.findV σ.store c = some (.defnInfo cv v hint)) (hl : lamProjH? 0 v σ = .ok (some (k, j), σ))
    (hargs : Red.appArgsAccS σ.store e [] = some args) (hne : args.length ≠ k) :
    unwrapIdDefsH fe (f + 1) e σ = .ok (e, σ) := by
  rw [unwrapIdDefsH, bind_run (appFn_run ha), bind_run (viewE_run hv)]
  dsimp only
  rw [bind_run (findC_run fe c), hfc]
  dsimp only
  rw [bind_run hl]
  dsimp only
  rw [bind_run (appArgs_run hargs)]
  have : (decide (k ≤ args.length) && args.length == k) = false := by
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; exact Or.inr hne
  simp only [this]
  rfl

theorem uw_step {e hd c us v : Handle} {f k j : Nat} {cv : CValH} {hint : ReducibilityHint} {args : List Handle}
    (ha : Red.appFnS σ.store e = some hd) (hv : σ.store.viewE? hd = some (.const c us))
    (hfc : fe.findV σ.store c = some (.defnInfo cv v hint)) (hl : lamProjH? 0 v σ = .ok (some (k, j), σ))
    (hargs : Red.appArgsAccS σ.store e [] = some args) (heq : args.length = k) :
    unwrapIdDefsH fe (f + 1) e σ = unwrapIdDefsH fe f (args.getD (k - 1 - j) e) σ := by
  rw [unwrapIdDefsH, bind_run (appFn_run ha), bind_run (viewE_run hv)]
  dsimp only
  rw [bind_run (findC_run fe c), hfc]
  dsimp only
  rw [bind_run hl]
  dsimp only
  rw [bind_run (appArgs_run hargs)]
  have : (decide (k ≤ args.length) && args.length == k) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
  simp only [this, ite_true]

theorem lp_bvar {k h j : Nat} (hv : σ.store.viewE? h = some (.bvar j)) :
    lamProjH? k h σ = .ok (if j < k then some (k, j) else none, σ) := by
  rw [lamProjH?, bind_run (viewE_run hv)]
  rfl

theorem lp_other {k h : Nat} {v : NodeE} (hv : σ.store.viewE? h = some v) (hl : ∀ t b, v ≠ .lam t b)
    (hb : ∀ j, v ≠ .bvar j) : lamProjH? k h σ = .ok (none, σ) := by
  rw [lamProjH?, bind_run (viewE_run hv)]
  cases v with
  | lam t b => exact absurd rfl (hl t b)
  | bvar j => exact absurd rfl (hb j)
  | _ => rfl

theorem res_some_eq (e : Handle) : residualLH (some e) =
    (viewE e >>= fun x => match x with | .sort u => pure (some u) | _ => pure none) := rfl

theorem res_sort_run {e u : Handle} (hv : σ.store.viewE? e = some (.sort u)) :
    residualLH (some e) σ = .ok (some u, σ) := by
  rw [res_some_eq, bind_run (viewE_run hv)]
  rfl

theorem res_other {e : Handle} {v : NodeE} (hv : σ.store.viewE? e = some v) (hs : ∀ u, v ≠ .sort u) :
    residualLH (some e) σ = .ok (none, σ) := by
  rw [res_some_eq, bind_run (viewE_run hv)]
  cases v with
  | sort u => exact absurd rfl (hs u)
  | _ => rfl

theorem res_none : residualLH none σ = .ok (none, σ) := rfl

theorem ikM_none (inn : Option (List Handle × Handle)) : ikM inn none σ = .ok (none, σ) := by
  cases inn with
  | none => rfl
  | some p => obtain ⟨_, _⟩ := p; rfl

theorem PK_none (md : Mode) (inn : Option (List Handle × Handle)) : PK md inn none σ = .ok (none, σ) := by
  unfold PK
  rw [bind_run res_none]
  show (ikM inn none >>= HK md) σ = _
  rw [bind_run (ikM_none inn), HK_none]

end Peel

end ConLecheX86.F2.Prove.F7.PropPw
