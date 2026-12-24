import ConLecheX86.F2.Prove.F7.ProjFieldDef
import ConLecheX86.F2.Prove.F7.ReduceProj
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.Prove.F7.WcR3Aux

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.F2.Prove.F7.ProjField
open_if_ns ConLecheX86.Prove

/-! ## Reads -/

section Reads

variable {fe : EnvV} {h : Nat} {σ : RState}

theorem run_view {v : NodeE} (hv : σ.store.viewE? h = some v) : viewE h σ = .ok (v, σ) := by
  simp [viewE, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind]

theorem run_appFn {hd : Nat} (hh : Red.appFnS σ.store h = some hd) : Red.appFn h σ = .ok (hd, σ) := by
  simp [Red.appFn, Red.readS, hh, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind]

theorem run_appArgs {L : List Handle} (hh : Red.appArgsAccS σ.store h [] = some L) : Red.appArgs h σ = .ok (L, σ) := by
  simp [Red.appArgs, Red.readS, hh, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind]

theorem run_lbr (h : Handle) (σ : RState) : ConLecheX86.Link.Head.lbrM h σ = .ok (σ.store.lbr h, σ) := rfl

end Reads

/-! ## The value of the projection function -/

section Peel

variable {fuel n v : Nat} {σ : RState}

theorem peel_lam {ty bd : Handle} (hv : σ.store.viewE? v = some (.lam ty bd)) : projFnGo (fuel + 1) n v σ = projFnGo fuel (n + 1) bd σ := by
  rw [projFnGo, RM.bind_ok (run_view hv)]

theorem peel_proj {sn i e : Nat} (hv : σ.store.viewE? v = some (.proj sn i e)) (he : σ.store.viewE? e = some (.bvar 0)) :
    projFnGo (fuel + 1) n v σ = .ok (some (n, sn, i), σ) := by
  rw [projFnGo, RM.bind_ok (run_view hv)]
  dsimp only
  rw [RM.bind_ok (run_view he)]
  rfl

theorem peel_proj_no {sn i e : Nat} {w : NodeE} (hv : σ.store.viewE? v = some (.proj sn i e)) (he : σ.store.viewE? e = some w) (hw : w ≠ .bvar 0) :
    projFnGo (fuel + 1) n v σ = .ok (none, σ) := by
  rw [projFnGo, RM.bind_ok (run_view hv)]
  dsimp only
  rw [RM.bind_ok (run_view he)]
  cases w with
  | bvar j =>
    cases j with
    | zero => exact absurd rfl hw
    | succ j => rfl
  | _ => rfl

theorem peel_other {w : NodeE} (hv : σ.store.viewE? v = some w) (h6 : tagOf (.e w) ≠ 6) (h11 : tagOf (.e w) ≠ 11) :
    projFnGo (fuel + 1) n v σ = .ok (none, σ) := by
  rw [projFnGo, RM.bind_ok (run_view hv)]
  cases w with
  | lam _ _ => exact absurd rfl h6
  | proj _ _ _ => exact absurd rfl h11
  | _ => rfl

end Peel

/-! ## The two applications -/

section Tail

variable (k : KnotH) (fe : EnvV) (d : Nat)

/-- The two fields are made and compared; the comparison's answer is the answer. -/
noncomputable def twoM (p q : Handle) (l : List (Handle × Handle)) : RM (Option Bool) := do
  let r ← projFieldTwoHF2 k d p q l
  pure (some r)

/-- One field `w` before the arguments of both sides: the arguments that the mask of `w` names are asked, or the two applications are compared. -/
noncomputable def maskM (e : Bool) (w : Handle) (l : List (Handle × Handle)) : RM (Option Bool) := do
  let r ← projFieldMaskHF2 k fe e d w l
  pure (some r)

/-- The arguments of a row are asked; behind a no the two applications are compared. -/
noncomputable def bitM (w : Handle) (l : List (Handle × Handle)) (r : List Nat) : RM (Option Bool) := do
  let b ← (do if ← askRowH k d l r then pure true else projFieldTwoHF2 k d w w l)
  pure (some b)

/-- The pairs that differ are asked; a no is no answer. -/
def askM (l : List (Handle × Handle)) : RM (Option Bool) := do
  if ← askPairsH k d l then pure (some true) else pure none

/-- What follows once the structures `f`, `g` and the arguments `xs`, `ys` behind them are known. -/
noncomputable def tail (e : Bool) (f g sn : Handle) (i : Nat) (xs ys : List Handle) : RM (Option Bool) := do
  match ← projFieldOfHF2 k fe d f sn i with
  | none => pure none
  | some wf =>
    if f = g then
      if xs = ys then pure (some true) else
        match wf with
        | some w => maskM k fe d e w (xs.zip ys)
        | none => askM k d (xs.zip ys)
    else
      match wf with
      | none => pure none
      | some w =>
        match ← projFieldOfHF2 k fe d g sn i with
        | some (some w') => do
          let r ← (if w = w' ∧ xs ≠ ys then projFieldMaskHF2 k fe e d w (xs.zip ys) else projFieldTwoHF2 k d w w' (xs.zip ys))
          pure (some r)
        | _ => pure none

/-- `tail` behind the question for the second structure's head. -/
noncomputable def headed (e : Bool) (f g sn : Handle) (i : Nat) (xs ys : List Handle) : RM (Option Bool) := do
  if !(← projFieldDefH fe g) then pure none else tail k fe d e f g sn i xs ys

variable {k fe d} {e : Bool} {a b v n sn i ha hb : Nat} {as bs : List Handle} {σ σ1 σ2 σ3 : RState}

theorem field_none_fn (h : projFnH v σ = .ok (none, σ)) : projFieldHF2 k fe e d a b v σ = .ok (none, σ) := by
  unfold projFieldHF2
  rw [RM.bind_ok h]
  rfl

theorem field_none_args (h : projFnH v σ = .ok (some (n, sn, i), σ)) (hfa : Red.appFnS σ.store a = some ha) (hfb : Red.appFnS σ.store b = some hb)
    (haa : Red.appArgsAccS σ.store a [] = some as) (hab : Red.appArgsAccS σ.store b [] = some bs)
    (hc : ¬ (ha = hb ∧ as.length = bs.length ∧ n < as.length ∧ as.length ≤ n + 16)) : projFieldHF2 k fe e d a b v σ = .ok (none, σ) := by
  unfold projFieldHF2
  rw [RM.bind_ok h]
  dsimp only
  rw [RM.bind_ok (run_appFn hfa), RM.bind_ok (run_appFn hfb), RM.bind_ok (run_appArgs haa), RM.bind_ok (run_appArgs hab), ite_eq_right hc]
  rfl

theorem field_tail {f g : Handle} {xs ys : List Handle} (h : projFnH v σ = .ok (some (n, sn, i), σ)) (hfa : Red.appFnS σ.store a = some ha)
    (hfb : Red.appFnS σ.store b = some hb) (haa : Red.appArgsAccS σ.store a [] = some as) (hab : Red.appArgsAccS σ.store b [] = some bs)
    (hc : ha = hb ∧ as.length = bs.length ∧ n < as.length ∧ as.length ≤ n + 16) (h0a : σ.store.lbr a = 0) (h0b : σ.store.lbr b = 0) (hda : as.drop (n - 1) = f :: xs) (hdb : bs.drop (n - 1) = g :: ys)
    (hne : ¬ (f = g ∧ xs = ys)) : projFieldHF2 k fe e d a b v σ = headed k fe d e f g sn i xs ys σ := by
  unfold projFieldHF2
  rw [RM.bind_ok h]
  dsimp only
  rw [RM.bind_ok (run_appFn hfa), RM.bind_ok (run_appFn hfb), RM.bind_ok (run_appArgs haa), RM.bind_ok (run_appArgs hab), ite_eq_left hc]
  rw [RM.bind_ok (run_lbr a σ), ite_eq_right (fun h => h h0a), RM.bind_ok (run_lbr b σ), ite_eq_right (fun h => h h0b)]
  simp only [hda, hdb]
  rw [ite_eq_right hne]
  rfl

/-- A side that is not closed is not answered. -/
theorem field_open (h : projFnH v σ = .ok (some (n, sn, i), σ)) (hfa : Red.appFnS σ.store a = some ha)
    (hfb : Red.appFnS σ.store b = some hb) (haa : Red.appArgsAccS σ.store a [] = some as) (hab : Red.appArgsAccS σ.store b [] = some bs)
    (hc : ha = hb ∧ as.length = bs.length ∧ n < as.length ∧ as.length ≤ n + 16) (h0 : σ.store.lbr a ≠ 0 ∨ σ.store.lbr b ≠ 0) :
    projFieldHF2 k fe e d a b v σ = .ok (none, σ) := by
  unfold projFieldHF2
  rw [RM.bind_ok h]
  dsimp only
  rw [RM.bind_ok (run_appFn hfa), RM.bind_ok (run_appFn hfb), RM.bind_ok (run_appArgs haa), RM.bind_ok (run_appArgs hab), ite_eq_left hc]
  rw [RM.bind_ok (run_lbr a σ)]
  by_cases ha0 : σ.store.lbr a ≠ 0
  · rw [ite_eq_left ha0]; rfl
  · rw [ite_eq_right ha0, RM.bind_ok (run_lbr b σ), ite_eq_left (h0.resolve_left ha0)]; rfl

/-- One structure and no argument that differs: not answered here. -/
theorem field_same {f : Handle} {xs : List Handle} (h : projFnH v σ = .ok (some (n, sn, i), σ)) (hfa : Red.appFnS σ.store a = some ha)
    (hfb : Red.appFnS σ.store b = some hb) (haa : Red.appArgsAccS σ.store a [] = some as) (hab : Red.appArgsAccS σ.store b [] = some bs)
    (hc : ha = hb ∧ as.length = bs.length ∧ n < as.length ∧ as.length ≤ n + 16) (h0a : σ.store.lbr a = 0) (h0b : σ.store.lbr b = 0) (hda : as.drop (n - 1) = f :: xs) (hdb : bs.drop (n - 1) = f :: xs) :
    projFieldHF2 k fe e d a b v σ = .ok (none, σ) := by
  unfold projFieldHF2
  rw [RM.bind_ok h]
  dsimp only
  rw [RM.bind_ok (run_appFn hfa), RM.bind_ok (run_appFn hfb), RM.bind_ok (run_appArgs haa), RM.bind_ok (run_appArgs hab), ite_eq_left hc]
  rw [RM.bind_ok (run_lbr a σ), ite_eq_right (fun h => h h0a), RM.bind_ok (run_lbr b σ), ite_eq_right (fun h => h h0b)]
  simp only [hda, hdb]
  rw [ite_eq_left (by simp)]
  rfl

variable {f g : Handle} {xs ys : List Handle}

theorem headed_no (h : projFieldDefH fe g σ = .ok (false, σ1)) : headed k fe d e f g sn i xs ys σ = .ok (none, σ1) := by
  unfold headed; rw [RM.bind_ok h]; rfl

theorem headed_yes (h : projFieldDefH fe g σ = .ok (true, σ1)) : headed k fe d e f g sn i xs ys σ = tail k fe d e f g sn i xs ys σ1 := by
  unfold headed; rw [RM.bind_ok h]; rfl

theorem tail_none (h : projFieldOfHF2 k fe d f sn i σ = .ok (none, σ1)) : tail k fe d e f g sn i xs ys σ = .ok (none, σ1) := by
  unfold tail; rw [RM.bind_ok h]; rfl

theorem tail_same_mask {w : Handle} (h : projFieldOfHF2 k fe d f sn i σ = .ok (some (some w), σ1)) (hne : xs ≠ ys) :
    tail k fe d e f f sn i xs ys σ = maskM k fe d e w (xs.zip ys) σ1 := by
  unfold tail; rw [RM.bind_ok h]; dsimp only; rw [ite_eq_left rfl, ite_eq_right hne]

theorem tail_same_ask (h : projFieldOfHF2 k fe d f sn i σ = .ok (some none, σ1)) (hne : xs ≠ ys) :
    tail k fe d e f f sn i xs ys σ = askM k d (xs.zip ys) σ1 := by
  unfold tail; rw [RM.bind_ok h]; dsimp only; rw [ite_eq_left rfl, ite_eq_right hne]

theorem tail_diff_none (h : projFieldOfHF2 k fe d f sn i σ = .ok (some none, σ1)) (hne : f ≠ g) : tail k fe d e f g sn i xs ys σ = .ok (none, σ1) := by
  unfold tail; rw [RM.bind_ok h]; dsimp only; rw [ite_eq_right hne]; rfl

theorem tail_diff_old {w : Handle} {r : Option (Option Handle)} (h : projFieldOfHF2 k fe d f sn i σ = .ok (some (some w), σ1)) (hne : f ≠ g)
    (h2 : projFieldOfHF2 k fe d g sn i σ1 = .ok (r, σ2)) (hr : ∀ w', r ≠ some (some w')) : tail k fe d e f g sn i xs ys σ = .ok (none, σ2) := by
  unfold tail; rw [RM.bind_ok h]; dsimp only; rw [ite_eq_right hne]; rw [RM.bind_ok h2]
  rcases r with _ | _ | w'
  · rfl
  · rfl
  · exact absurd rfl (hr w')

theorem tail_diff_two {w w' : Handle} (h : projFieldOfHF2 k fe d f sn i σ = .ok (some (some w), σ1)) (hne : f ≠ g)
    (h2 : projFieldOfHF2 k fe d g sn i σ1 = .ok (some (some w'), σ2)) (hw : ¬ (w = w' ∧ xs ≠ ys)) :
    tail k fe d e f g sn i xs ys σ = twoM k d w w' (xs.zip ys) σ2 := by
  unfold tail; rw [RM.bind_ok h]; dsimp only; rw [ite_eq_right hne]; rw [RM.bind_ok h2]; dsimp only; rw [ite_eq_right hw]; rfl

theorem tail_diff_mask {w : Handle} (h : projFieldOfHF2 k fe d f sn i σ = .ok (some (some w), σ1)) (hne : f ≠ g)
    (h2 : projFieldOfHF2 k fe d g sn i σ1 = .ok (some (some w), σ2)) (hxy : xs ≠ ys) :
    tail k fe d e f g sn i xs ys σ = maskM k fe d e w (xs.zip ys) σ2 := by
  unfold tail; rw [RM.bind_ok h]; dsimp only; rw [ite_eq_right hne]; rw [RM.bind_ok h2]; dsimp only; rw [ite_eq_left ⟨rfl, hxy⟩]; rfl

/-! ### The mask -/

section Mask

variable {w y : Handle} {l : List (Handle × Handle)} {r : List Nat}

/-- In the eager tower, or over an overlay, no mask is asked. -/
theorem mask_off (h : (e || !fe.ovl.isEmpty) = true) : maskM k fe d e w l σ = twoM k d w w l σ := by
  unfold maskM projFieldMaskHF2 twoM
  rw [ite_eq_left h]

/-- No answer: the two applications. -/
theorem mask_none (h : (e || !fe.ovl.isEmpty) = false) (hy : ConLecheX86.Link.Head.projMaskHF2 fe w l.length σ = .ok (y, σ1)) (hr : ConLecheX86.Link.rowR y = none) :
    maskM k fe d e w l σ = twoM k d w w l σ1 := by
  unfold maskM projFieldMaskHF2 twoM
  rw [ite_eq_right (by rw [h]; exact Bool.false_ne_true), bind_assoc, RM.bind_ok hy, hr]

/-- A row: its arguments are asked. -/
theorem mask_some (h : (e || !fe.ovl.isEmpty) = false) (hy : ConLecheX86.Link.Head.projMaskHF2 fe w l.length σ = .ok (y, σ1)) (hr : ConLecheX86.Link.rowR y = some r) :
    maskM k fe d e w l σ = bitM k d w l r σ1 := by
  unfold maskM projFieldMaskHF2 bitM
  rw [ite_eq_right (by rw [h]; exact Bool.false_ne_true), bind_assoc, RM.bind_ok hy, hr]

theorem bit_nil : bitM k d w l [] σ = .ok (some true, σ) := by rfl

theorem bit_eq {j : Nat} {u : Handle} (h : l[j]? = some (u, u)) : bitM k d w l (j :: r) σ = bitM k d w l r σ := by
  unfold bitM
  rw [askRowH, h]
  dsimp only
  rw [ite_eq_left rfl]

theorem bit_yes {j : Nat} {u u' : Handle} (h : l[j]? = some (u, u')) (hne : u ≠ u') (hq : k.defeq d u u' σ = .ok (true, σ1)) :
    bitM k d w l (j :: r) σ = bitM k d w l r σ1 := by
  unfold bitM
  rw [askRowH, h]
  dsimp only
  rw [ite_eq_right hne, bind_assoc, bind_assoc, RM.bind_ok hq, bind_assoc]
  rfl

theorem bit_no {j : Nat} {u u' : Handle} (h : l[j]? = some (u, u')) (hne : u ≠ u') (hq : k.defeq d u u' σ = .ok (false, σ1)) :
    bitM k d w l (j :: r) σ = twoM k d w w l σ1 := by
  unfold bitM
  rw [askRowH, h]
  dsimp only
  rw [ite_eq_right hne, bind_assoc, bind_assoc, RM.bind_ok hq]
  rfl

end Mask

/-! ### The two loops -/

variable {p q p' q' x y u u' : Handle} {l : List (Handle × Handle)}

theorem two_cons (hp : mkAppHF2 p x σ = .ok (p', σ1)) (hq : mkAppHF2 q y σ1 = .ok (q', σ2)) :
    twoM k d p q ((x, y) :: l) σ = twoM k d p' q' l σ2 := by
  have e : mkApp2HF2 p q ((x, y) :: l) σ = mkApp2HF2 p' q' l σ2 := by
    show (Red.mkAppF2 p x >>= fun p' => Red.mkAppF2 q y >>= fun q' => mkApp2HF2 p' q' l) σ = _
    rw [RM.bind_ok (show Red.mkAppF2 p x σ = .ok (p', σ1) from hp), RM.bind_ok (show Red.mkAppF2 q y σ1 = .ok (q', σ2) from hq)]
  unfold twoM projFieldTwoHF2
  simp only [bind, StateT.bind, e]

theorem two_nil_eq (h1 : k.whnfCore false d p σ = .ok (u, σ1)) (h2 : k.whnfCore false d q σ1 = .ok (u, σ2)) :
    twoM k d p q [] σ = .ok (some true, σ2) := by
  unfold twoM projFieldTwoHF2
  rw [bind_assoc, RM.bind_ok (show mkApp2HF2 p q [] σ = .ok ((p, q), σ) from rfl)]
  dsimp only
  rw [bind_assoc, RM.bind_ok h1, bind_assoc, RM.bind_ok h2, ite_eq_left rfl]
  rfl

theorem two_nil_ne {r : Bool} (h1 : k.whnfCore false d p σ = .ok (u, σ1)) (h2 : k.whnfCore false d q σ1 = .ok (u', σ2)) (hne : u ≠ u')
    (h3 : k.defeq d u u' σ2 = .ok (r, σ3)) : twoM k d p q [] σ = .ok (some r, σ3) := by
  unfold twoM projFieldTwoHF2
  rw [bind_assoc, RM.bind_ok (show mkApp2HF2 p q [] σ = .ok ((p, q), σ) from rfl)]
  dsimp only
  rw [bind_assoc, RM.bind_ok h1, bind_assoc, RM.bind_ok h2, ite_eq_right hne, RM.bind_ok h3]
  rfl

theorem ask_nil : askM k d [] σ = .ok (some true, σ) := by rfl

theorem ask_eq : askM k d ((x, x) :: l) σ = askM k d l σ := by
  unfold askM
  rw [askPairsH, ite_eq_left rfl]

theorem ask_yes (hne : x ≠ y) (h : k.defeq d x y σ = .ok (true, σ1)) : askM k d ((x, y) :: l) σ = askM k d l σ1 := by
  unfold askM
  rw [askPairsH, ite_eq_right hne, bind_assoc, RM.bind_ok h]
  rfl

theorem ask_no (hne : x ≠ y) (h : k.defeq d x y σ = .ok (false, σ1)) : askM k d ((x, y) :: l) σ = .ok (none, σ1) := by
  unfold askM
  rw [askPairsH, ite_eq_right hne, bind_assoc, RM.bind_ok h]
  rfl

end Tail

/-! ## Spines -/

section Spine

variable {st : Store}

/-- A live expression has a head and a list of arguments, all of them live. -/
theorem spine_of_live (hwf : st.WF) : ∀ (h : Nat), (st.viewE? h).isSome → ∃ hd L, Red.appFnS st h = some hd ∧ (st.viewE? hd).isSome ∧
    Red.appArgsAccS st h [] = some L ∧ ∀ v ∈ L, (st.viewE? v).isSome := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro hl
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
    by_cases hap : ∃ f a, v = .app f a
    · obtain ⟨f, a, rfl⟩ := hap
      obtain ⟨hf, -, hlf, hla⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hwf hv
      obtain ⟨hd, L, h1, h2, h3, h4⟩ := ih f hf hlf
      refine ⟨hd, L ++ [a], by rw [ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf]; exact h1, h2, ?_, ?_⟩
      · rw [ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_app hv hf, ReduceProj.acc_map, h3]
        rfl
      · intro v hvm
        rcases List.mem_append.mp hvm with h | h
        · exact h4 v h
        · rw [List.mem_singleton.mp h]; exact hla
    · have hna : ∀ f a, v ≠ .app f a := fun f a he => hap ⟨f, a, he⟩
      exact ⟨h, [], ConLecheX86.F2.Prove.F5.Spine.appFnS_other hv hna, hl, ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_other hv hna [],
        fun _ h => absurd h List.not_mem_nil⟩

/-- One step towards the head: the last argument goes off. -/
theorem step_app {h f a : Handle} {L : List Handle} (hwf : st.WF) (hv : st.viewE? h = some (.app f a)) (hL : Red.appArgsAccS st h [] = some L) :
    Red.appArgsAccS st f [] = some L.dropLast ∧ L.length = L.dropLast.length + 1 ∧ L.getLast? = some a := by
  have hne : L ≠ [] := by
    rintro rfl
    rw [ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_app hv (ConLecheX86.F2.Prove.F5.Spine.app_kids hwf hv).1, ReduceProj.acc_map] at hL
    cases hf : Red.appArgsAccS st f [] with
    | none => rw [hf] at hL; cases hL
    | some L' => rw [hf] at hL; simp at hL
  obtain ⟨f', a', L', hv', -, hL', rfl⟩ := ReduceProj.step_split hL hne
  rw [hv] at hv'; cases hv'
  exact ⟨by rw [List.dropLast_concat]; exact hL', by simp, by simp⟩

/-- A node that is no application has no arguments. -/
theorem args_other {h : Handle} {v : NodeE} {L : List Handle} (hv : st.viewE? h = some v) (hna : ∀ f a, v ≠ .app f a)
    (hL : Red.appArgsAccS st h [] = some L) : L = [] ∧ Red.appFnS st h = some h := by
  rw [ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_other hv hna] at hL
  exact ⟨(Option.some.inj hL).symm, ConLecheX86.F2.Prove.F5.Spine.appFnS_other hv hna⟩

/-- One step of the copy: at a node with the first `n + r + 1` arguments of `as`, the last of them is argument `n + r`. -/
theorem step_take {h : Handle} {as : List Handle} {m : Nat} (hL : Red.appArgsAccS st h [] = some (as.take (m + 1))) (hm : m < as.length) :
    ∃ f a, st.viewE? h = some (.app f a) ∧ f < h ∧ Red.appArgsAccS st f [] = some (as.take m) ∧ as[m]? = some a := by
  have hne : as.take (m + 1) ≠ [] := by
    intro e; have := congrArg List.length e; rw [List.length_take, List.length_nil] at this; omega
  obtain ⟨f, a, L', hv, hf, hL', e⟩ := ReduceProj.step_split hL hne
  rw [List.take_succ_eq_append_getElem hm] at e
  obtain ⟨e1, e2⟩ := List.append_inj' e rfl
  refine ⟨f, a, hv, hf, by rw [hL', e1], ?_⟩
  rw [List.getElem?_eq_getElem hm]
  simp at e2
  rw [e2]

end Spine

end ConLecheX86.F2.Prove.F7.ProjField
