import ConLecheX86.F2.Prove.Head.Regs
import ConLecheX86.F2.Prove.Head.ROpenAll
import ConLecheX86.F2.Prove.Head.FnsLaws
import ConLecheX86.F2.Prove.Head.KeepsC
import ConLecheX86.F2.Prove.Head.FallsC

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11.ExtKeep ConLecheX86.Prove.F11.ExtKeep.Knot
open ConLecheX86.F2.Prove.F11.ExtKeep.Defeq (FnsKeepX)

namespace ConLecheX86.F2.Prove.Head

/-- What holds at a label does not look at the machine's routines. -/
theorem safe_guard {P : WmP} {st : Store} {l : Lab} {s : MS} : Safe (guardP P) st l s ↔ Safe P st l s :=
  ⟨fun h => ⟨h.wf, h.a, h.sb, h.e, h.c, h.u, h.want, h.fr, h.run0, h.at'⟩, fun h => ⟨h.wf, h.a, h.sb, h.e, h.c, h.u, h.want, h.fr, h.run0, h.at'⟩⟩

/-- **A step keeps what holds**, from the guarded machine's. -/
theorem stepKeeps_guard {L : Lim2} {P : WmP} (hX : FnsKeepX P.C) (h : StepKeeps L (guardP P)) : StepKeeps L P where
  safe := fun hs hwf hT hr hx hwf' hl => safe_guard.1 (h.safe (safe_guard.2 hs) hwf hT (step_guard hX hr hwf hwf') hx hwf' hl)
  twin := fun hs hwf hT ht hr hx hwf' hl => by
    obtain ⟨A₂', h1, h2⟩ := h.twin (safe_guard.2 hs) hwf hT ht (step_guard hX hr hwf hwf') hx hwf' hl
    exact ⟨A₂', guard_step h1, h2⟩

theorem fnsFall_guard {P : WmP} (h : FnsFall (guardP P)) : FnsFall P := ⟨h.lv, h.force⟩

variable [XHost] {L : Lim2} {W : KView} {K : EnvV → Nat → Bool → KnotH} {lr : EnvV → Handle → Handle → Array Handle → RM Handle} {ask : Handle → RM Bool}

/-- **`RunFns` holds of the machine's record** over a walk `lr` with its law and a count table that leaves the store: the knot only lets the store grow. -/
theorem runFns_wmC {n m : Nat} (hlr : ∀ fe, LrOK (LvS fe) (lr fe)) (hlrX : ∀ fe L t args, KExtKeep (lr fe L t args)) (hask : ∀ c, KExtKeep (ask c))
    (hask' : ∀ {c : Handle} {σ σ' : RState} {v : Bool}, ask c σ = .ok (v, σ') → σ'.store = σ.store) (hK : ∀ fe e, KnotKeepsX (K fe n e)) :
    RunFns L (W := W) K (wmC lr ask) lr n m := by
  have hX : ∀ (fe : EnvV) (e : Bool), FnsKeepX (wmC lr ask fe e (K fe n e)) := fun fe e => fnsKeepX_wmC (hlrX fe) hask (hK fe e)
  have hG : ∀ y : KArgs (KView.withEnv W) RunA, Repd W y.fe → FnsOK (guardP (runP K (wmC lr ask) n y)) := fun y ⟨_, _, hr⟩ =>
    fnsOK_guard (lr := lr) (ask := ask) (fe := y.fe) (e := y.e) rfl rfl (hlr y.fe) (ovl_none hr) hask' (hX y.fe y.e) (hK y.fe y.e)
  have hKp : ∀ y : KArgs (KView.withEnv W) RunA, Repd W y.fe → StepKeeps L (runP K (wmC lr ask) n y) := fun y hr =>
    stepKeeps_guard (hX y.fe y.e) (stepKeeps L (hG y hr) (natExt_of (P := guardP (runP K (wmC lr ask) n y)) (hK y.fe y.e))
      (fnsZeroF2 (P := guardP (runP K (wmC lr ask) n y)) (hlr y.fe) rfl rfl))
  exact
    { keeps := fun y _ hr => hKp y hr
      falls := fun y _ hr => stepFalls (fnsFall_guard (FnsFall.of_laws (hG y hr).force (hG y hr).lv)) (hKp y hr)
      fi := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
      lrOK := hlr
      lvOK := fun fe e hr => lvOK_of (hG ⟨0, 0, fe, hr.choose, hr.choose_spec.choose, 0, e, 0, 0, ⟨0, false, 0, 0, 0, 0⟩⟩ hr) }

omit [XHost] in
theorem askRawM_store {c : Handle} {σ σ' : RState} {v : Bool} (h : askRawM c σ = .ok (v, σ')) : σ'.store = σ.store := by
  unfold askRawM at h
  rw [runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)] at h
  dsimp only at h
  split at h
  · split at h <;> (cases h; rfl)
  · cases h; rfl

omit [XHost] in
theorem kExtKeep_askRawM (c : Handle) : KExtKeep (askRawM c) := fun _ _ _ h => by
  show ExtTop _ _
  rw [askRawM_store h]

end ConLecheX86.F2.Prove.Head
