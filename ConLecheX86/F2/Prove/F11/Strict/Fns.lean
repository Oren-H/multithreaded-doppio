import ConLecheX86.F2.Prove.Head.Fns
import ConLecheX86.Prove.F11.Strict.Record
import ConLecheX86.F2.Prove.F11.Strict.Walks
import ConLecheX86.F2.Prove.F11.Strict.Head
import ConLecheX86.F2.Prove.Head.HotHeadLaws

set_option autoImplicit false

open ConLecheX86.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict.Knot ConLecheX86.F2.Prove.F11.Strict.Walks
open ConLecheX86.Prove.F11.EnvKeepRead (DeclFlags)
open ConLecheX86.Prove.F11.OpenRun (bind_run)
open ConLecheX86.F2.Prove.F11.EnvKeepRead (intern_flags2 internC2_declFlags)
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F11.Strict.M3c
open ConLecheX86.F2.Prove.F11.Strict.M3a
open ConLecheX86.F2.Prove.F11.Strict.PropPW
open ConLecheX86.F2.Prove.F11.Strict.Iota
open ConLecheX86.F2.Prove.F11.Strict.Defeq

namespace ConLecheX86.F2.Prove.F11.Strict.Fns
open ConLecheX86.F2.Prove.Head

variable {dd : Nat}

section Walks

variable {lr : Handle → Handle → Array Handle → RM Handle} (hlr : ∀ {dp : Nat} L t args, St dp (lr L t args))

include hlr

theorem st_force : (∀ (A : Area) (i : Nat), St dd (wmForceHF2 lr A i)) ∧ (∀ (A : Area) (t : Handle) (e : Nat) (L : Handle), St dd (wmInstLHF2 lr A t e L)) ∧
    (∀ (A : Area) (e n : Nat), St dd (wmSlotsHF2 lr A e n)) ∧ (∀ (A : Area) (t : Handle) (e : Nat), St dd (wmInstHF2 lr A t e)) := by
  refine wmForceHF2.mutual_fixpoint_induct lr _ _ _ _ (admissible_st2 _) (admissible_st4 _) (admissible_st3 _) (admissible_st3 _) ?_ ?_ ?_ ?_
  · intro fL fI ihL ihI A i
    dsimp only
    refine st_ite (st_pure _) (st_ite (st_pure _) ?_)
    split
    · exact st_bind (ihI _ _ _) (fun _ => st_pure _)
    · exact st_bind (ihL _ _ _ _) (fun _ => st_pure _)
  · intro fS ihS A t e L
    dsimp only
    refine st_get_bind (fun _ => rfl) (fun _ => ?_)
    exact st_bind (ihS _ _ _) (fun _ => st_bind (st_asks (hlr _ _ _)) (fun _ => st_pure _))
  · intro fF fS ihF ihS A e n
    cases n with
    | zero => exact st_pure _
    | succ n =>
      dsimp only
      exact st_ite (ihS _ _ _) (st_bind (ihF _ _) (fun _ => ihS _ _ _))
  · intro fS ihS A t e
    dsimp only
    refine st_get_bind (fun _ => rfl) (fun _ => st_ite (st_pure _) ?_)
    exact st_bind (ihS _ _ _) (fun _ => st_bind (ConLecheX86.F2.Prove.F11.Strict.M3a.st_askRangeH _ _ _ _) (fun _ => st_pure _))

end Walks

theorem st_wmLv (fe : EnvV) (t L : Handle) : St dd (wmLvHF2 fe t L) :=
  ConLecheX86.F2.Prove.F11.Strict.WhnfCoreP.st_constInstH fe L t

theorem st_noCertNear (fe : EnvV) (isK : Bool) (ind : Handle) (n : Nat) : St dd (WmIota.noCertNear fe isK ind n) := by
  unfold WmIota.noCertNear noCertNearH
  refine st_ite (st_pure _) (st_get_bind (fun _ => rfl) (fun _ => ?_))
  exact st_ite (rd_iotaNoCertH _ _ _ _) (st_pure _)

/-- An entry of the kept answers about recursors is written. -/
theorem st_rkPut (x : Nat) (s : RkSlot) : St dd (rkPut x s) := st_modify (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem st_rkKeep (fe : EnvV) (r cj b : Handle) (nf na : Nat) : St dd (rkKeep fe r cj b nf na) := by
  unfold rkKeep
  exact st_get_bind (fun _ => rfl) (fun _ => st_ite (st_rkPut _ _) (st_pure _))

/-- The rule for a major made ready. -/
theorem st_ruleStep (fe : EnvV) (c r : Handle) (isK : Bool) (rules : List RecRuleH) (v : MajorViewH) : St dd (ruleStepHF2 fe c r isK rules v) := by
  unfold ruleStepHF2
  split
  · split
    · refine st_bind (rd_Red_appArgsArr _) (fun _ => st_ite ?_ (st_pure _))
      refine st_bind (st_noCertNear _ _ _ _) (fun _ => st_ite ?_ (st_pure _))
      refine st_get_bind (fun _ => rfl) (fun _ => ?_)
      exact st_bind (st_ruleBodyAtH _ (ConLecheX86.F2.Prove.F11.Strict.Iota.st_ruleBodyCompute _) _) (fun _ => st_bind (st_rkKeep _ _ _ _ _ _) (fun _ => st_pure _))
    · exact st_pure _
  · exact st_pure _

/-- The short way. -/
theorem st_shortWay {k : KnotH} (hK : StKnot k) (fe : EnvV) (e : Bool) (d : Nat) (c r : Handle) (isK : Bool) (rules : List RecRuleH) (m : Handle) :
    St d (shortHF2 fe e k d c r isK rules m) := by
  unfold shortHF2
  refine st_bind (hK.whnf _ _) (fun _ => st_bind (ConLecheX86.F2.Prove.F11.Strict.Iota.st_litToCtorIfNatH _ _ _) (fun _ => st_get_bind (fun _ => rfl) (fun _ => ?_)))
  split
  · split
    · exact st_pure _
    · exact st_ruleStep _ _ _ _ _ _
  · exact st_bind (ConLecheX86.F2.Prove.F11.Strict.Iota.st_majorToCtorH hK _ _ _ _ _ _ _) (fun _ => st_ruleStep _ _ _ _ _ _)
  · exact st_pure _

theorem st_slowWay {k : KnotH} (hK : StKnot k) (fe : EnvV) (e : Bool) (d : Nat) (c r : Handle) (isK : Bool) (rules : List RecRuleH) (m : Handle) :
    St d (slowHF2 fe e k d c r isK rules m) := by
  unfold slowHF2
  exact st_bind (ConLecheX86.F2.Prove.F11.Strict.Iota.st_prepareMajorH hK _ _ _ _ _ _ _) (fun _ => st_ruleStep _ _ _ _ _ _)

/-- A major that is no constructor's application as it stands. -/
theorem st_prepWay {k : KnotH} (hK : StKnot k) (fe : EnvV) (e : Bool) (d : Nat) (c r : Handle) (cv : CValH) (mI : Nat) (isK : Bool) (rules : List RecRuleH)
    (m : Handle) : St d (prepHF2 fe e k d c r cv mI isK rules m) := by
  unfold prepHF2
  refine st_get_bind (fun _ => rfl) (fun _ => st_ite (st_shortWay hK _ _ _ _ _ _ _ _) (st_ite (st_ite ?_ (st_slowWay hK _ _ _ _ _ _ _ _)) (st_pure _)))
  exact st_bind (st_rkPut _ _) (fun _ => st_shortWay hK _ _ _ _ _ _ _ _)

/-- `wm_iota`'s model. -/
theorem st_wmIota {k : KnotH} (hK : StKnot k) (fe : EnvV) (e : Bool) (d : Nat) (c r : Handle) (cv : CValH) (mI : Nat) (isK : Bool) (rules : List RecRuleH)
    (m : Handle) : St d (WmIota.wmIotaHF2 fe e k d c r cv mI isK rules m) := by
  unfold WmIota.wmIotaHF2 ConLecheX86.Link.Head.wmIotaHF2
  refine st_get_bind (fun _ => rfl) (fun _ => ?_)
  dsimp only
  split
  · refine st_ite (st_ite (st_prepWay hK _ _ _ _ _ _ _ _ _ _) (st_ite (st_slowWay hK _ _ _ _ _ _ _ _) (st_pure _))) ?_
    split
    · exact st_pure _
    · exact st_ite (st_ruleStep _ _ _ _ _ _) (st_pure _)
  · exact st_ite (st_slowWay hK _ _ _ _ _ _ _ _) (st_pure _)
  · exact st_prepWay hK _ _ _ _ _ _ _ _ _ _

theorem st_xSeenBy (pe : Handle) (i : Nat) : St dd (ConLecheX86.Hand.Model.SeenBy.xSeenByH pe i) := fun s s' a hs h => by
  rw [ConLecheX86.Hand.Model.SeenBy.xSeenByH_run] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  have hp : ∀ s : RState, ConLecheX86.Hand.Model.SeenBy.seenByPut (up s) pe i = up (ConLecheX86.Hand.Model.SeenBy.seenByPut s pe i) ∧ (ConLecheX86.Hand.Model.SeenBy.seenByPut s pe i).strict = s.strict ∧
      (ConLecheX86.Hand.Model.SeenBy.seenByPut s pe i).opened = s.opened ∧ (ConLecheX86.Hand.Model.SeenBy.seenByPut s pe i).lows = s.lows ∧ (ConLecheX86.Hand.Model.SeenBy.seenByPut s pe i).store.ctx = s.store.ctx := fun s => by
    have hx := pass_xPut pe (fun x => { x with seen := ConLecheX86.Hand.Model.SeenBy.markOf i })
    unfold ConLecheX86.Hand.Model.SeenBy.seenByPut
    by_cases hc : s.store.resBit pe = true ∧ ConLecheX86.Hand.Model.SeenBy.markStays s pe = false
    · have hc' : (up s).store.resBit pe = true ∧ ConLecheX86.Hand.Model.SeenBy.markStays (up s) pe = false := hc
      rw [ite_eq_left hc, ite_eq_left hc']; exact ⟨hx.up s, hx.strict s, hx.opened s, hx.lows s, hx.ctx s⟩
    · have hc' : ¬ ((up s).store.resBit pe = true ∧ ConLecheX86.Hand.Model.SeenBy.markStays (up s) pe = false) := hc
      rw [ite_eq_right hc, ite_eq_right hc']; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp s
  refine ⟨⟨h2.trans hs, by rw [h3]; exact .refl _ _, by rw [h4]; exact .refl _ _⟩, fun _ => ⟨?_, h5⟩⟩
  rw [ConLecheX86.Hand.Model.SeenBy.xSeenByH_run, h1]; rfl

theorem st_askSeenBy (pe : Handle) (i : Nat) : St dd (ConLecheX86.Hand.Model.SeenBy.askSeenByH pe i) := by
  unfold ConLecheX86.Hand.Model.SeenBy.askSeenByH
  exact st_bind (st_xSeenBy pe i) (fun _ => st_ite (st_asks (st_pure _)) (st_pure _))

variable {lr : EnvV → Handle → Handle → Array Handle → RM Handle} {ask : Handle → RM Bool}

theorem stFns_wmC {fe : EnvV} {e : Bool} {k : KnotH} (hlr : ∀ {dp : Nat} L t args, St dp (lr fe L t args)) (hask : ∀ {dp : Nat} c, St dp (ask c)) (hK : StKnot k) :
    StFns (wmC lr ask fe e k) where
  force := (st_force hlr).1
  inst := (st_force hlr).2.2.2
  lv := fun t L => st_asks (st_wmLv fe t L)
  lr := hlr
  iota := fun d c us ci x => by
    cases ci with
    | recInfo cv mI rP isK rules => exact st_wmIota hK _ _ _ _ _ _ _ _ _ _
    | _ => exact st_throw _
  iotaRec := fun d c us ci args => by
    cases ci with
    | recInfo cv mI rP isK rules => exact ConLecheX86.F2.Prove.F11.Strict.Iota.st_iotaRecH hK _ _ _ _ _ _ _ _ _ _ _
    | _ => exact st_throw _
  seenBy := st_askSeenBy
  askRaw := hask
  enter := fun {dp} s s' a hs h => by
    by_cases r : 24880 ≤ s.hm.room
    · rw [show (wmC lr ask fe e k).enter s = _ from enterM_yes r] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨⟨hs, .refl _ _, .refl _ _⟩, fun _ => ⟨enterM_yes (σ := up s) r, rfl⟩⟩
    · rw [show (wmC lr ask fe e k).enter s = _ from enterM_no r] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨.refl hs, fun _ => ⟨enterM_no (σ := up s) r, rfl⟩⟩
  leave := st_modify (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  head := fun p d n => st_wmHead hK fe (numH fe) p d n
  apps := ConLecheX86.F2.Prove.F11.Strict.M3c.st_Red_mkAppN
  keepHead := st_wantPut1 e fe

end ConLecheX86.F2.Prove.F11.Strict.Fns
