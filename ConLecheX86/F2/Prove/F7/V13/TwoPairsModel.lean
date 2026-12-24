import ConLecheX86.F2.Prove.F7.Spine
import ConLecheX86.F2.Prove.F7.DsAppApp

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.V13.TwoPairs

def Dif : List Handle → List Handle → List (Handle × Handle)
  | a :: as, b :: bs => if a = b then Dif as bs else (a, b) :: Dif as bs
  | _, _ => []

theorem dif_same (a : Handle) (as bs : List Handle) : Dif (a :: as) (a :: bs) = Dif as bs := ite_eq_left rfl

theorem dif_ne {a b : Handle} (h : a ≠ b) (as bs : List Handle) : Dif (a :: as) (b :: bs) = (a, b) :: Dif as bs := ite_eq_right h

theorem dif_mem : ∀ (as bs : List Handle) (p : Handle × Handle), p ∈ Dif as bs → p.1 ∈ as ∧ p.2 ∈ bs
  | [], _, _, h => absurd h (by simp [Dif])
  | _ :: _, [], _, h => absurd h (by simp [Dif])
  | a :: as, b :: bs, p, h => by
    by_cases e : a = b
    · subst e
      rw [dif_same] at h
      exact ⟨List.mem_cons_of_mem _ (dif_mem as bs p h).1, List.mem_cons_of_mem _ (dif_mem as bs p h).2⟩
    · rw [dif_ne e] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨List.mem_cons_self, List.mem_cons_self⟩
      · exact ⟨List.mem_cons_of_mem _ (dif_mem as bs p h).1, List.mem_cons_of_mem _ (dif_mem as bs p h).2⟩

noncomputable abbrev PRun (fe : EnvV) (e : Bool) (k : KnotH) (d : Nat) (ps : List (Handle × Handle)) : RM Bool := defEqListH fe e k d (ps.map Prod.fst) (ps.map Prod.snd)

variable {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat}

theorem prun_nil (σ : RState) : PRun fe e k d [] σ = .ok (true, σ) := rfl

theorem prun_step_true {a b : Handle} {ps : List (Handle × Handle)} {σ σ' : RState} (h : k.defeq d a b σ = .ok (true, σ')) : PRun fe e k d ((a, b) :: ps) σ = PRun fe e k d ps σ' :=
  Spine.dl_true h

theorem prun_step_false {a b : Handle} {ps : List (Handle × Handle)} {σ σ' : RState} (h : k.defeq d a b σ = .ok (false, σ')) : PRun fe e k d ((a, b) :: ps) σ = .ok (false, σ') :=
  Spine.dl_false h

theorem list_dif (hrefl : ∀ c σ, k.defeq d c c σ = .ok (true, σ)) : ∀ (as bs : List Handle), as.length = bs.length → ∀ σ, defEqListH fe e k d as bs σ = PRun fe e k d (Dif as bs) σ
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => absurd h (by simp)
  | _ :: _, [], h, _ => absurd h (by simp)
  | a :: as, b :: bs, h, σ => by
    have ih := list_dif hrefl as bs (Nat.succ.inj h)
    by_cases hab : a = b
    · subst hab
      rw [dif_same, Spine.dl_true (hrefl a σ)]
      exact ih σ
    · rw [dif_ne hab]
      show (k.defeq d a b >>= fun r => if r = true then defEqListH fe e k d as bs else pure false) σ = (k.defeq d a b >>= fun r => if r = true then PRun fe e k d (Dif as bs) else pure false) σ
      have hf : (fun r : Bool => if r = true then defEqListH fe e k d as bs else (pure false : RM Bool)) = fun r => if r = true then PRun fe e k d (Dif as bs) else pure false := by
        funext r σ'
        cases r with
        | false => rfl
        | true => exact ih σ'
      rw [hf]

theorem stuck_len {a b f x g y : Handle} {A B : List Handle} {σ : RState} (hva : σ.store.viewE? a = some (.app f x)) (hvb : σ.store.viewE? b = some (.app g y))
    (hA : Red.appArgsAccS σ.store a [] = some A) (hB : Red.appArgsAccS σ.store b [] = some B) (hl : A.length ≠ B.length) :
    M3c.defeqStuckHF2 e k fe d a b σ = M3c.stuckIrrelHF2 e k fe d a b σ :=
  DefeqStuck.DsAppApp.m_arm7_ne e k fe d a b σ hva hvb hA hB hl

theorem stuck_dif (hrefl : ∀ c σ, k.defeq d c c σ = .ok (true, σ)) {a b f x g y h : Handle} {A B : List Handle} {σ : RState} (hva : σ.store.viewE? a = some (.app f x))
    (hvb : σ.store.viewE? b = some (.app g y)) (hfa : Red.appFnS σ.store a = some h) (hfb : Red.appFnS σ.store b = some h) (hA : Red.appArgsAccS σ.store a [] = some A)
    (hB : Red.appArgsAccS σ.store b [] = some B) (hl : A.length = B.length) {v : Bool} {σ' : RState} (hr : PRun fe e k d (Dif A B) σ = .ok (v, σ')) :
    M3c.defeqStuckHF2 e k fe d a b σ = if v then .ok (true, σ') else M3c.stuckIrrelHF2 e k fe d a b σ' := by
  rw [DefeqStuck.DsAppApp.m_arm7 e k fe d a b σ hva hvb hA hB hl hfa hfb, RM.bind_ok (hrefl h σ), ite_eq_left rfl]
  rw [← list_dif hrefl A B hl σ] at hr
  cases v with
  | true => exact DefeqStuck.DsAppApp.m_tl_true hr
  | false => exact DefeqStuck.DsAppApp.m_tl_false hr

variable {st : Store}

theorem args_longer (hwf : st.WF) {g f x : Handle} {acc B : List Handle} (hv : st.viewE? g = some (.app f x)) (hB : Red.appArgsAccS st g acc = some B) : acc.length < B.length := by
  obtain ⟨_, _, L, -, -, hL, hl⟩ := Spine.walk_app_total hwf hv acc
  cases hL.symm.trans hB
  exact hl

theorem ends_same {A : Handle} {v : NodeE} (hv : st.viewE? A = some v) (hna : ∀ f y, v ≠ .app f y) (SA SB : List Handle) :
    Red.appArgsAccS st A SA = some SA ∧ Red.appArgsAccS st A SB = some SB := ⟨(Spine.walk_end hv hna SA).2, (Spine.walk_end hv hna SB).2⟩

theorem ends_ne (hwf : st.WF) {A B h : Handle} {va vb : NodeE} (hva : st.viewE? A = some va) (hvb : st.viewE? B = some vb) (hA : Red.appFnS st A = some h) (hB : Red.appFnS st B = some h)
    (hne : A ≠ B) (hend : (∀ f y, va ≠ .app f y) ∨ ∀ f y, vb ≠ .app f y) {SA SB LA LB : List Handle} (hl : SA.length = SB.length) (hLA : Red.appArgsAccS st A SA = some LA)
    (hLB : Red.appArgsAccS st B SB = some LB) : LA.length ≠ LB.length := by
  have key : ∀ {X Y : Handle} {vx vy : NodeE} {SX SY LX LY : List Handle}, st.viewE? X = some vx → st.viewE? Y = some vy → Red.appFnS st X = some h → Red.appFnS st Y = some h → X ≠ Y →
      (∀ f y, vx ≠ .app f y) → SX.length = SY.length → Red.appArgsAccS st X SX = some LX → Red.appArgsAccS st Y SY = some LY → LX.length < LY.length := by
    intro X Y vx vy SX SY LX LY hvx hvy hX hY hxy hx hs hLX hLY
    have h1 := Spine.walk_end hvx hx SX
    cases h1.1.symm.trans hX
    cases h1.2.symm.trans hLX
    by_cases hy : ∃ f y, vy = .app f y
    · obtain ⟨f, y, rfl⟩ := hy
      rw [hs]
      exact args_longer hwf hvy hLY
    · have h2 := Spine.walk_end hvy (fun f y e => hy ⟨f, y, e⟩) SY
      cases h2.1.symm.trans hY
      exact absurd rfl hxy
  rcases hend with h1 | h1
  · exact Nat.ne_of_lt (key hva hvb hA hB hne h1 hl hLA hLB)
  · exact (Nat.ne_of_lt (key hvb hva hB hA (Ne.symm hne) h1 hl.symm hLB hLA)).symm

end ConLecheX86.F2.Prove.F7.V13.TwoPairs
