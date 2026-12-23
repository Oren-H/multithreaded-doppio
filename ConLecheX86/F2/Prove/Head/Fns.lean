import ConLecheX86.F2.Prove.Head.WmIotaModel
import ConLecheX86.F2.Prove.Head.Ends
import ConLecheX86.F2.Models.Head.Num
import ConLecheX86.Hand.Model.SeenBy

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

/-- An area is taken from the explicit stack, or there is no room. -/
def enterM : RM Bool := do
  let s ← get
  if 24880 ≤ s.hm.room then do
    set { s with hm := { s.hm with room := s.hm.room - 24880 } }
    pure true
  else pure false

/-- The area is given back. -/
def leaveM : RM Unit := modify fun s => { s with hm := { s.hm with room := s.hm.room + 24880 } }

/-- The iota step's answer. -/
def iotaAns : WmIota.WmI → IotaAns
  | .no => .no
  | .ask => .ask
  | .fire b m nf => .fire b m nf

/-- **The routines.** -/
noncomputable def wmC (lr : EnvV → Handle → Handle → Array Handle → RM Handle) (ask : Handle → RM Bool) (fe : EnvV) (e : Bool) (k : KnotH) : WmFns where
  force := fun A i => wmForceHF2 (lr fe) A i
  inst := fun A t p => wmInstHF2 (lr fe) A t p
  lv := fun t L => wmLvHF2 fe t L
  iota := fun d c us ci m =>
    match ci with
    | .recInfo cv mI _ isK rules => do pure (iotaAns (← WmIota.wmIotaHF2 fe e k d c us cv mI isK rules m))
    | _ => throw .exhausted
  iotaRec := fun d c us ci args =>
    match ci with
    | .recInfo cv mI rP isK rules => iotaRecHF2 fe e k d c us cv mI rP isK rules args.toArray
    | _ => throw .exhausted
  seenBy := ConLecheX86.Hand.Model.SeenBy.xSeenByH
  askRaw := ask
  enter := enterM
  leave := leaveM
  num := numH fe

variable {lr : EnvV → Handle → Handle → Array Handle → RM Handle} {ask : Handle → RM Bool}

theorem enterM_yes {σ : RState} (h : 24880 ≤ σ.hm.room) : enterM σ = .ok (true, { σ with hm := { σ.hm with room := σ.hm.room - 24880 } }) := by
  unfold enterM
  rw [runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl), ite_eq_left h]; rfl

theorem enterM_no {σ : RState} (h : ¬ 24880 ≤ σ.hm.room) : enterM σ = .ok (false, σ) := by
  unfold enterM
  rw [runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl), ite_eq_right h]; rfl

theorem leaveM_run (σ : RState) : leaveM σ = .ok ((), { σ with hm := { σ.hm with room := σ.hm.room + 24880 } }) := rfl

structure RoomOK [XHost] {W : KView} (hs : W.Stk) (C : EnvV → Bool → KnotH → WmFns) : Prop where
  no : ∀ {fe : EnvV} {e : Bool} {k : KnotH} {x : KImg (KView.withEnv W)} {σ : RState}, KRep (KView.withEnv W) fe x σ →
    (hs.stk x).lim.toNat < (hs.stk x).top.toNat + 24880 → (hs.stk x).top.toNat ≤ (hs.stk x).lim.toNat → (C fe e k).enter σ = .ok (false, σ)
  yes : ∀ {fe : EnvV} {e : Bool} {k : KnotH} {x : KImg (KView.withEnv W)} {σ : RState}, KRep (KView.withEnv W) fe x σ →
    (hs.stk x).top.toNat + 24880 ≤ (hs.stk x).lim.toNat → ∃ σ', (C fe e k).enter σ = .ok (true, σ') ∧ σ'.store = σ.store ∧
      KRep (KView.withEnv W) fe (hs.setTop x ((hs.stk x).top + 24880#64)) σ'
  back : ∀ {fe : EnvV} {e : Bool} {k : KnotH} {x : KImg (KView.withEnv W)} {σ : RState} {b : BitVec 64}, KRep (KView.withEnv W) fe x σ →
    (hs.stk x).top = b + 24880#64 → b.toNat + 24880 < 2 ^ 64 → (hs.stk x).top.toNat ≤ (hs.stk x).lim.toNat →
    ∃ σ', (C fe e k).leave σ = .ok ((), σ') ∧ σ'.store = σ.store ∧ KRep (KView.withEnv W) fe (hs.setTop x b) σ'

/-- **A view that holds the explicit stack gives it.** -/
theorem roomOK [XHost] {W : KView} (hs : W.Stk) : RoomOK hs (wmC lr ask) where
  no := by
    intro fe e k x σ h h1 h2
    have hr := hs.krep_room h
    exact enterM_no (by omega)
  yes := by
    intro fe e k x σ h h1
    have hr := hs.krep_room h
    refine ⟨_, enterM_yes (by omega), rfl, ?_⟩
    have h2 := hs.krep_setTop ((hs.stk x).top + 24880#64) h
    have hl := (hs.stk x).lim.isLt
    have e1 : ((hs.stk x).top + 24880#64).toNat = (hs.stk x).top.toNat + 24880 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [e1] at h2
    rw [hr, show (hs.stk x).lim.toNat - (hs.stk x).top.toNat - 24880 = (hs.stk x).lim.toNat - ((hs.stk x).top.toNat + 24880) by omega]
    exact h2
  back := by
    intro fe e k x σ b h h1 h3 h2
    have hr := hs.krep_room h
    refine ⟨_, leaveM_run σ, rfl, ?_⟩
    have h4 := hs.krep_setTop b h
    have e1 : (hs.stk x).top.toNat = b.toNat + 24880 := by
      rw [h1]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hr, show (hs.stk x).lim.toNat - (hs.stk x).top.toNat + 24880 = (hs.stk x).lim.toNat - b.toNat by omega]
    exact h4

end ConLecheX86.F2.Prove.Head
