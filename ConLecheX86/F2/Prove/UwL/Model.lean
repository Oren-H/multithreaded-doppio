import ConLecheX86.F2.Prove.F7.LoopC
import ConLecheX86.F2.Prove.Head.CoreC
import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Models.Head.Counts
import ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC
import ConLecheX86.Prove.F7.UnfoldDefM

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link.Head
open ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC (unfoldable_facts)

namespace ConLecheX86.F2.Prove.UwL

noncomputable section

/-- A successful first half of a run. -/
theorem runB {α β : Type} {x : RM α} {f : α → RM β} {σ σ' : RState} {v : α} (h : x σ = .ok (v, σ')) : (x >>= f) σ = f v σ' := runBind h

section

variable (L : Lim2) (C : EnvV → Bool → KnotH → WmFns) (fe : EnvV) (eg : Bool) (k : KnotH) (lr : Handle → Handle → Array Handle → RM Handle) (d : Nat)
variable (lim : Option Nat) (e v : Handle) (args : List Handle) (raw : Option Handle)

/-- The routine's answer from an answer with its cost. -/
def someR (m : RM (Handle × Nat)) : RM (Option (Handle × Nat)) := do let r ← m; pure (some r)

/-- `whnf_core` on the term made. -/
def tailR (a : Handle) : RM (Handle × Nat) := do let r ← k.whnfCore true d a; pure (r, 0)

/-- The arguments from `i` on applied to `a`. -/
def mkR (a : Handle) (i : Nat) : RM (Handle × Nat) := do let a ← Red.mkAppRangeF2 a args.toArray i args.length; tailR k d a

/-- How the first `i` arguments are put into the body. -/
def instOf : Handle → Nat → RM Handle :=
  match raw with
  | none => fun t i => Red.instRevRangeF2 t args.toArray 0 i
  | some c => fun t i => lr c t (args.toArray.extract 0 i)

/-- The constant whose levels are still to come, 0 for none. -/
def levOf : Option Handle → Handle
  | none => 0
  | some c => c

/-- The first `i` arguments put into the body `t`, the others applied. -/
def instR (t : Handle) (i : Nat) : RM (Handle × Nat) := do let w ← instOf lr args raw t i; mkR k d args w i

/-- The machine asked for the body `t`. -/
def coreR (t : Handle) (i : Nat) : RM (Handle × Nat) := do
  match ← wmCoreHF2 L (wmPc C fe eg k d lim) t (levOf raw) args i with
  | some r => pure (r, 4096)
  | none => instR k lr d args raw t i

/-- Behind the peel: is the machine asked? -/
def lookR (t : Handle) (i : Nat) : RM (Handle × Nat) := do
  if ← coreLook fe lim t then
    if (← lbrM e) = 0 ∧ (← lbrM v) = 0 then coreR L C fe eg k lr d lim args raw t i else instR k lr d args raw t i
  else instR k lr d args raw t i

/-- The body `b` of the value. -/
def goR (b : Handle) : RM (Handle × Nat) := do
  let q ← peelTo (args.length - 1) b 1
  lookR L C fe eg k lr d lim e v args raw q.1 q.2

/-- The value at its levels is known. -/
abbrev valR : RM (Handle × Nat) := unfoldValHF2 L C fe eg k d lim e v args

/-- The definition of name `n` at the head `hd`: which way to its value. -/
abbrev constR (hd n : Handle) : RM (Handle × Nat) := unfoldConstHF2 L C fe eg k lr d lim e hd n args

/-- The value made at the constant's levels, then its body, without the limit. -/
def copyR (hd : Handle) : RM (Handle × Nat) := do let v ← constValHF2 fe hd; valR L C fe eg k d none e v args

variable {L C fe eg k lr d lim e v args raw}

/-! ## The head -/

/-- **The routine's start**: the head is a definition with its number of levels. -/
theorem lim_start {σ : RState} {hd n us : Handle} {cv : CValH} {x : Handle} {hint : ReducibilityHint} (hh : Red.appFnS σ.store e = some hd)
    (hv : σ.store.viewE? hd = some (.const n us)) (hf : fe.findV σ.store n = some (.defnInfo cv x hint)) (hl : σ.store.lsLen? us = some cv.lps.length)
    (ha : Red.appArgsAccS σ.store e [] = some args) :
    unfoldLimHF2 L C fe eg k lr d lim e σ = someR (constR L C fe eg k lr d lim e args hd n) σ := by
  unfold unfoldLimHF2
  rw [runB (ConLecheX86.Link.Red.appFn_ok.mpr ⟨hh, rfl⟩), runB (ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩)]
  dsimp only
  rw [runB (ConLecheX86.Link.findC_ok.mpr ⟨rfl, rfl⟩), hf]
  dsimp only
  rw [runB (ConLecheX86.Link.lsLen_ok.mpr ⟨hl, rfl⟩), ite_eq_left rfl, runB (ConLecheX86.Prove.F7.UnfoldDef.appArgs_ok ha)]
  rfl

/-- The value is kept at the constant's node. -/
theorem const_kept {σ : RState} {hd n w : Handle} (h : probeConstVal hd σ = .ok (some w, σ)) :
    someR (constR L C fe eg k lr d lim e args hd n) σ = someR (valR L C fe eg k d lim e w args) σ := by
  unfold someR constR unfoldConstHF2
  rw [bind_assoc, runB h]

theorem const_copy {σ : RState} {hd n : Handle} (h : probeConstVal hd σ = .ok (none, σ)) (hr : rawBodyH fe n e args σ = .ok (none, σ)) :
    someR (constR L C fe eg k lr d lim e args hd n) σ = someR (copyR L C fe eg k d e args hd) σ := by
  unfold someR constR unfoldConstHF2
  rw [bind_assoc, runB h]
  dsimp only
  rw [bind_assoc, runB hr]
  rfl

theorem const_copy' {σ σ' : RState} {hd n x b : Handle} (h : probeConstVal hd σ = .ok (none, σ)) (hr : rawBodyH fe n e args σ = .ok (some (x, b), σ))
    (ha : (C fe eg k).askRaw hd σ = .ok (false, σ')) :
    someR (constR L C fe eg k lr d lim e args hd n) σ = someR (copyR L C fe eg k d e args hd) σ' := by
  unfold someR constR unfoldConstHF2
  rw [bind_assoc, runB h]
  dsimp only
  rw [bind_assoc, runB hr]
  dsimp only
  rw [bind_assoc, runB ha]
  rfl

theorem const_raw {σ σ' : RState} {hd n x b : Handle} (h : probeConstVal hd σ = .ok (none, σ)) (hr : rawBodyH fe n e args σ = .ok (some (x, b), σ))
    (ha : (C fe eg k).askRaw hd σ = .ok (true, σ')) :
    someR (constR L C fe eg k lr d lim e args hd n) σ = someR (goR L C fe eg k lr d lim e x args (some hd) b) σ' := by
  unfold someR constR unfoldConstHF2
  rw [bind_assoc, runB h]
  dsimp only
  rw [bind_assoc, runB hr]
  dsimp only
  rw [bind_assoc, runB ha]
  rfl

/-- The value made at the levels. -/
theorem copy_val {σ σ' : RState} {hd w : Handle} (h : constValHF2 fe hd σ = .ok (w, σ')) :
    someR (copyR L C fe eg k d e args hd) σ = someR (valR L C fe eg k d none e w args) σ' := by
  unfold someR copyR
  rw [bind_assoc, runB h]

/-! ## The value -/

/-- No argument. -/
theorem val_nil (σ : RState) : someR (valR L C fe eg k d lim e v []) σ = someR (tailR k d v) σ := rfl

/-- The value is a lambda. -/
theorem val_lam {σ : RState} {ty b : Handle} (hv : σ.store.viewE? v = some (.lam ty b)) (ha : args ≠ []) :
    someR (valR L C fe eg k d lim e v args) σ = someR (goR L C fe eg k lr d lim e v args none b) σ := by
  obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil ha
  unfold someR valR unfoldValHF2
  dsimp only
  rw [bind_assoc, runB (ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩)]
  rfl

/-- The value is no lambda: the arguments are applied to it. -/
theorem val_app {σ σ' : RState} {w : NodeE} {a : Handle} (hv : σ.store.viewE? v = some w) (hw : ∀ ty b, w ≠ .lam ty b) (ha : args ≠ [])
    (hm : Red.mkAppNF2 v args σ = .ok (a, σ')) : someR (valR L C fe eg k d lim e v args) σ = someR (tailR k d a) σ' := by
  obtain ⟨a0, as, rfl⟩ := List.exists_cons_of_ne_nil ha
  unfold someR valR unfoldValHF2
  dsimp only
  rw [bind_assoc, runB (ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩)]
  cases w with
  | lam ty b => exact absurd rfl (hw ty b)
  | _ => dsimp only; rw [bind_assoc, runB hm]; rfl

/-! ## The peel -/

/-- What is left of the peel at the body `t` with `i` arguments consumed. -/
def peelR (t : Handle) (i : Nat) : RM (Handle × Nat) := do
  let q ← peelTo (args.length - i) t i
  lookR L C fe eg k lr d lim e v args raw q.1 q.2

theorem go_peel (b : Handle) (σ : RState) :
    someR (goR L C fe eg k lr d lim e v args raw b) σ = someR (peelR (L := L) (C := C) (fe := fe) (eg := eg) (k := k) (lr := lr) (d := d) (lim := lim) (e := e) (v := v)
      (args := args) (raw := raw) b 1) σ := rfl

/-- One lambda more. -/
theorem peel_lam {σ : RState} {t ty b : Handle} {i : Nat} (hv : σ.store.viewE? t = some (.lam ty b)) (hi : i < args.length) :
    someR (peelR (L := L) (C := C) (fe := fe) (eg := eg) (k := k) (lr := lr) (d := d) (lim := lim) (e := e) (v := v) (args := args) (raw := raw) t i) σ =
      someR (peelR (L := L) (C := C) (fe := fe) (eg := eg) (k := k) (lr := lr) (d := d) (lim := lim) (e := e) (v := v) (args := args) (raw := raw) b (i + 1)) σ := by
  unfold someR peelR
  obtain ⟨m, hm⟩ : ∃ m, args.length - i = m + 1 := ⟨args.length - i - 1, by omega⟩
  rw [hm, show args.length - (i + 1) = m by omega]
  rw [bind_assoc, bind_assoc]
  conv => lhs; rw [peelTo]
  rw [bind_assoc, runB (ConLecheX86.Link.Red.view_ok.mpr ⟨hv, rfl⟩)]

/-- The end of the peel: no argument is left. -/
theorem peel_full (σ : RState) (t : Handle) :
    someR (peelR (L := L) (C := C) (fe := fe) (eg := eg) (k := k) (lr := lr) (d := d) (lim := lim) (e := e) (v := v) (args := args) (raw := raw) t args.length) σ =
      someR (lookR L C fe eg k lr d lim e v args raw t args.length) σ := by
  unfold someR peelR
  rw [Nat.sub_self]; rfl

/-- The end of the peel: the body is no lambda. -/
theorem peel_end {σ : RState} {t : Handle} {w : NodeE} {i : Nat} (hv : σ.store.viewE? t = some w) (hw : ∀ ty b, w ≠ .lam ty b) :
    someR (peelR (L := L) (C := C) (fe := fe) (eg := eg) (k := k) (lr := lr) (d := d) (lim := lim) (e := e) (v := v) (args := args) (raw := raw) t i) σ =
      someR (lookR L C fe eg k lr d lim e v args raw t i) σ := by
  unfold someR peelR
  cases hm : args.length - i with
  | zero => rfl
  | succ m =>
    rw [bind_assoc]
    conv => lhs; rw [peelTo]
    rw [bind_assoc, runB (ConLecheX86.Link.Red.view_ok.mpr ⟨hv, rfl⟩)]
    cases w with
    | lam ty b => exact absurd rfl (hw ty b)
    | _ => rfl

/-! ## The question to the machine -/

/-- The machine is not asked: the body's head says no. -/
theorem look_no {σ : RState} {t : Handle} {i : Nat} (h : coreLook fe lim t σ = .ok (false, σ)) :
    someR (lookR L C fe eg k lr d lim e v args raw t i) σ = someR (instR k lr d args raw t i) σ := by
  unfold someR lookR
  rw [bind_assoc, runB h]; rfl

/-- The machine is not asked: `e` or the value is not closed. -/
theorem look_open {σ : RState} {t : Handle} {i : Nat} (h : coreLook fe lim t σ = .ok (true, σ)) (hc : ¬ (σ.store.lbr e = 0 ∧ σ.store.lbr v = 0)) :
    someR (lookR L C fe eg k lr d lim e v args raw t i) σ = someR (instR k lr d args raw t i) σ := by
  unfold someR lookR
  rw [bind_assoc, runB h]
  simp only [ite_true]
  rw [bind_assoc, runB (v := σ.store.lbr e) (σ' := σ) rfl, bind_assoc, runB (v := σ.store.lbr v) (σ' := σ) rfl, ite_eq_right hc]

/-- The machine is asked. -/
theorem look_yes {σ : RState} {t : Handle} {i : Nat} (h : coreLook fe lim t σ = .ok (true, σ)) (h1 : σ.store.lbr e = 0) (h2 : σ.store.lbr v = 0) :
    someR (lookR L C fe eg k lr d lim e v args raw t i) σ = someR (coreR L C fe eg k lr d lim args raw t i) σ := by
  unfold someR lookR
  rw [bind_assoc, runB h]
  simp only [ite_true]
  rw [bind_assoc, runB (v := σ.store.lbr e) (σ' := σ) rfl, bind_assoc, runB (v := σ.store.lbr v) (σ' := σ) rfl, ite_eq_left ⟨h1, h2⟩]

/-- The machine has answered. -/
theorem core_some {σ σ' : RState} {t r : Handle} {i : Nat} (h : wmCoreHF2 L (wmPc C fe eg k d lim) t (levOf raw) args i σ = .ok (some r, σ')) :
    someR (coreR L C fe eg k lr d lim args raw t i) σ = .ok (some (r, 4096), σ') := by
  unfold someR coreR
  rw [bind_assoc, runB h]; rfl

/-- The machine has given it back. -/
theorem core_none {σ σ' : RState} {t : Handle} {i : Nat} (h : wmCoreHF2 L (wmPc C fe eg k d lim) t (levOf raw) args i σ = .ok (none, σ')) :
    someR (coreR L C fe eg k lr d lim args raw t i) σ = someR (instR k lr d args raw t i) σ' := by
  unfold someR coreR
  rw [bind_assoc, runB h]

/-! ## The values put in, the arguments applied, the end -/

theorem inst_mk {σ σ' : RState} {t w : Handle} {i : Nat} (h : instOf lr args raw t i σ = .ok (w, σ')) :
    someR (instR k lr d args raw t i) σ = someR (mkR k d args w i) σ' := by
  unfold someR instR
  rw [bind_assoc, runB h]

theorem mk_end (σ : RState) (a : Handle) : someR (mkR k d args a args.length) σ = someR (tailR k d a) σ := by
  unfold someR mkR
  rw [Red.mkAppRangeF2]
  simp only [Nat.lt_irrefl, false_and, dite_false]
  rfl

theorem mk_step {σ σ' : RState} {a a' : Handle} {i : Nat} (hi : i < args.length) (h : Red.mkAppF2 a (args.toArray[i]'(by simpa using hi)) σ = .ok (a', σ')) :
    someR (mkR k d args a i) σ = someR (mkR k d args a' (i + 1)) σ' := by
  unfold someR mkR
  conv => lhs; rw [Red.mkAppRangeF2]
  rw [dite_eq_left ⟨hi, by simpa using hi⟩, bind_assoc, bind_assoc, runB h, bind_assoc]

theorem tail_run {σ σ' : RState} {a r : Handle} (h : k.whnfCore true d a σ = .ok (r, σ')) : someR (tailR k d a) σ = .ok (some (r, 0), σ') := by
  unfold someR tailR
  rw [bind_assoc, runB h]; rfl

end

end

end ConLecheX86.F2.Prove.UwL
