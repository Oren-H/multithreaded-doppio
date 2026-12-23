import ConLecheX86.Prove.F11.BelowKeep.NatPins.Walk
import ConLecheX86.M4a.ByteOps
import ConLecheX86.M4a.StrGate

open Kraken.X64

set_option autoImplicit false

open ConLeche
open ConLecheX86.Model
open ConLecheX86.Model.Store
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.BelowKeep

namespace ConLecheX86.Prove.F11.BelowKeep.NatPinsX

variable {C : CoreI}

/-! ## Reads -/

theorem cread_envTestH (V : EnvV) (f : Env → Bool) : CRead C (envTestH C V f) := by
  intro s s' a h
  simp only [envTestH] at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.symm
  · exact nomatch h

theorem cread_ofListEnvH (V V₂ : EnvV) (N : Name) : CRead C (StrGate.ofListEnvH C V V₂ N) := by
  intro s s' a h
  simp only [StrGate.ofListEnvH] at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.symm
  · exact nomatch h

section Core

variable (hC : CoreExt C)
include hC

/-! ## The certified byte array operations -/

theorem cext_certifyEqsH (V : EnvV) (d : Nat) : ∀ (eqs : List (Handle × Handle)),
    CExt C (NatPins.certifyEqsH C V d eqs)
  | [] => by simp only [NatPins.certifyEqsH]; exact cext_pure _
  | (a, b) :: rest => by
    simp only [NatPins.certifyEqsH]
    refine cext_bind (hC.defeq V d a b) (fun ok => ?_)
    split
    · exact cext_certifyEqsH V d rest
    · exact cext_pure _

theorem cext_natEqsGo (c value' : Handle) : ∀ (eqs : List (Expr × Expr)),
    CExt C (NatPins.natEqsH.go C c value' eqs)
  | [] => by simp only [NatPins.natEqsH.go]; exact cext_pure _
  | eq :: rest => by
    simp only [NatPins.natEqsH.go]
    refine cext_bind (cext_exprH hC _) (fun a => ?_)
    refine cext_bind (cext_exprH hC _) (fun b => ?_)
    refine cext_bind (cext_liftStore hC.store_with (substConst0H_extTop _)) (fun a' => ?_)
    refine cext_bind (cext_liftStore hC.store_with (substConst0H_extTop _)) (fun b' => ?_)
    exact cext_bind (cext_natEqsGo c value' rest) (fun _ => cext_pure _)

/-- **The check of a certified byte array operation extends the store.** -/
theorem cext_byteOpArmH (V : EnvV) (ci : CInfoH) (c : Handle) : CExt C (ByteOps.byteOpArmH C V ci c) := by
  refine cext_bind (cext_of_cread (cread_nameOf c)) (fun N => ?_)
  refine cext_bind (cext_of_cread (cread_envTestH V _)) (fun b1 => ?_)
  split
  · split
    · split
      · refine cext_bind (cext_isExpr hC _ _) (fun b2 => ?_)
        split
        · refine cext_bind (cext_natEqsGo hC c _ _) (fun eqs => ?_)
          refine cext_bind (cext_certifyEqsH hC V 3 eqs) (fun b3 => ?_)
          split
          · exact cext_pure _
          · exact cext_exitW _
        · exact cext_exitW _
      · exact cext_exitW _
    · exact cext_exitW _
  · exact cext_exitW _

theorem cext_sbH (s : StrGate.Sb) (e : Handle) : CExt C (StrGate.sbH C s e) := by
  unfold StrGate.sbH
  split
  · exact cext_pure _
  · exact cext_liftStore hC.store_with (substConst0H_extTop _)

theorem cext_stH (s : StrGate.Sb) (E : Expr) : CExt C (StrGate.stH C s E) :=
  cext_bind (cext_exprH hC E) (fun h => cext_sbH hC s h)

theorem cext_tysGuardH (V : EnvV) (fl : StrGate.LitFl) (s : StrGate.Sb) :
    ∀ (Ts : List Expr), CExt C (StrGate.tysGuardH C V fl s Ts)
  | [] => by simp only [StrGate.tysGuardH]; exact cext_pure _
  | T :: Ts => by
    simp only [StrGate.tysGuardH]
    refine cext_bind (cext_stH hC s T) (fun h => ?_)
    refine cext_bind (cext_of_cread (cread_constsResolveH V fl h)) (fun b => ?_)
    split
    · exact cext_tysGuardH V fl s Ts
    · exact cext_pure _

theorem cext_teleGuardH (V : EnvV) (fl : StrGate.LitFl) (s : StrGate.Sb) (q : StrGate.CStmt) (p : Handle) :
    CExt C (StrGate.teleGuardH C V fl s q p) := by
  refine cext_bind (cext_of_cread (cread_termGuardH V fl p)) (fun b1 => ?_)
  split
  · refine cext_bind (cext_tysGuardH hC V fl s q.tys) (fun b2 => ?_)
    split
    · exact cext_bind (cext_stH hC s q.concl) (fun h => cext_of_cread (cread_constsResolveH V fl h))
    · exact cext_pure _
  · exact cext_pure _

theorem cext_teleAppliedH (s : StrGate.Sb) : ∀ (Ts : List Expr) (i : Nat) (a : Handle),
    CExt C (StrGate.teleAppliedH C s i Ts a)
  | [], _, _ => by simp only [StrGate.teleAppliedH]; exact cext_pure _
  | T :: Ts, i, a => by
    simp only [StrGate.teleAppliedH]
    refine cext_bind (cext_stH hC s T) (fun h => ?_)
    refine cext_bind (cext_liftStore hC.store_with internE_extTop) (fun x => ?_)
    refine cext_bind (cext_liftStore hC.store_with internE_extTop) (fun a' => ?_)
    exact cext_teleAppliedH s Ts (i + 1) a'

theorem cext_teleCheckH (V : EnvV) (s : StrGate.Sb) (q : StrGate.CStmt) (p : Handle) :
    CExt C (StrGate.teleCheckH C V s q p) := by
  refine cext_bind (cext_teleAppliedH hC s q.tys 0 p) (fun a => ?_)
  refine cext_bind (hC.infer V q.d a) (fun tp => ?_)
  exact cext_bind (cext_stH hC s q.concl) (fun h => hC.defeq V q.d tp h)

theorem cext_teleGuardsH (V : EnvV) (fl : StrGate.LitFl) (s : StrGate.Sb) :
    ∀ (qs : List StrGate.CStmt) (ps : List Handle), CExt C (StrGate.teleGuardsH C V fl s qs ps)
  | [], _ => by simp only [StrGate.teleGuardsH]; exact cext_pure _
  | _ :: _, [] => by simp only [StrGate.teleGuardsH]; exact cext_pure _
  | q :: qs, p :: ps => by
    simp only [StrGate.teleGuardsH]
    refine cext_bind (cext_teleGuardH hC V fl s q p) (fun b => ?_)
    split
    · exact cext_teleGuardsH V fl s qs ps
    · exact cext_pure _

theorem cext_teleChecksH (V : EnvV) (s : StrGate.Sb) :
    ∀ (qs : List StrGate.CStmt) (ps : List Handle), CExt C (StrGate.teleChecksH C V s qs ps)
  | [], [] => by simp only [StrGate.teleChecksH]; exact cext_pure _
  | [], _ :: _ => by simp only [StrGate.teleChecksH]; exact cext_pure _
  | _ :: _, [] => by simp only [StrGate.teleChecksH]; exact cext_pure _
  | q :: qs, p :: ps => by
    simp only [StrGate.teleChecksH]
    refine cext_bind (cext_teleCheckH hC V s q p) (fun b => ?_)
    split
    · exact cext_teleChecksH V s qs ps
    · exact cext_pure _

omit hC in
theorem cread_pinGuardH (V : EnvV) (fl : StrGate.LitFl) (up : Option (Handle × Handle)) :
    CRead C (StrGate.pinGuardH C V fl up) := by
  unfold StrGate.pinGuardH
  split
  · exact cread_pure _
  · exact cread_termGuardH V fl _

theorem cext_pinCheckH (V : EnvV) (up : Option (Handle × Handle)) : CExt C (StrGate.pinCheckH C V up) := by
  unfold StrGate.pinCheckH
  split
  · exact cext_pure _
  · exact hC.defeq V 0 _ _

theorem cext_gateTryH (V : EnvV) (fl : StrGate.LitFl) (s : StrGate.Sb) (Q : List StrGate.CStmt)
    (up : Option (Handle × Handle)) (tps : List (Handle × Handle)) (ps : List Handle) :
    CExt C (StrGate.gateTryH C V fl s Q up tps ps) := by
  refine cext_bind (cext_teleGuardsH hC V fl s Q ps) (fun b1 => ?_)
  split
  · refine cext_bind (cext_typePinsGuardH hC V fl tps) (fun b2 => ?_)
    split
    · refine cext_bind (cext_of_cread (cread_pinGuardH V fl up)) (fun b3 => ?_)
      split
      · refine cext_bind (cext_checkTypePinsH hC V tps) (fun b4 => ?_)
        split
        · refine cext_bind (cext_pinCheckH hC V up) (fun b5 => ?_)
          split
          · exact cext_teleChecksH hC V s Q ps
          · exact cext_pure _
        · exact cext_pure _
      · exact cext_pure _
    · exact cext_pure _
  · exact cext_pure _

theorem cext_upH (f : StrGate.GateFld) (ps : NatOpPinSet) (u : Option Handle) : CExt C (StrGate.upH C f ps u) := by
  unfold StrGate.upH
  split
  · exact cext_pure _
  · exact cext_bind (cext_exprH hC _) (fun _ => cext_pure _)

theorem cext_prfSbH (s : StrGate.Sb) (ps : List Handle) : CExt C (StrGate.prfSbH C s ps) := by
  unfold StrGate.prfSbH
  split
  · exact cext_pure _
  · exact cext_liftStore hC.store_with substConstAllListH_extTop

/-- **The loop over the pin variants extends the store.** -/
theorem cext_gateLoopH (V : EnvV) (fl : StrGate.LitFl) (s : StrGate.Sb) (Q : List StrGate.CStmt)
    (u : Option Handle) (f : StrGate.GateFld) (inl : Handle × Handle) :
    ∀ (pins : List NatOpPinSet) (k : Nat) (pst : Pins.PinSt),
      CExt C (StrGate.gateLoopH C V fl s Q u f inl k pst pins)
  | [], k, pst => by
    simp only [StrGate.gateLoopH]
    refine cext_bind (cext_pnVariantW hC inl k pst) (fun rp => ?_)
    split
    · exact cext_exitW _
    · exact cext_exitW _
  | ps :: rest, k, pst => by
    simp only [StrGate.gateLoopH]
    refine cext_bind (cext_pnVariantW hC inl k pst) (fun rp => ?_)
    split
    · exact cext_exitW _
    · refine cext_bind (cext_upH hC f ps u) (fun up => ?_)
      refine cext_bind (cext_typePinsInternH hC _) (fun tps => ?_)
      refine cext_bind (cext_liftStore hC.store_with internExprsT_extTop) (fun hs => ?_)
      refine cext_bind (cext_prfSbH hC s hs) (fun sps => ?_)
      refine cext_bind (cext_gateTryH hC V fl s Q up tps sps) (fun b => ?_)
      split
      · exact cext_pure _
      · exact cext_gateLoopH V fl s Q u f inl rest (k + 1) _

/-! ## The gates -/

theorem cext_utf8StoredH (V : EnvV) : CExt C (StrGate.utf8StoredH C V) := by
  refine cext_bind (cext_findN hC V _) (fun o => ?_)
  split
  · exact cext_pure _
  · exact cext_pure _

theorem cext_strCertPinH (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle) (V : EnvV) :
    CExt C (StrGate.strCertPinH C pins pst inl V) := by
  refine cext_bind (cext_of_cread (cread_envTestH V _)) (fun b1 => ?_)
  split
  · refine cext_bind (cext_utf8StoredH hC V) (fun o => ?_)
    split
    · refine cext_bind (cext_litFlagsH hC V) (fun fl => ?_)
      exact cext_gateLoopH hC V fl _ _ _ _ inl pins 0 pst
    · exact cext_exitW _
  · exact cext_exitW _

theorem cext_ofListGateH (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle) (V : EnvV)
    (ci : CInfoH) (c : Handle) : CExt C (StrGate.ofListGateH C pins pst inl V ci c) := by
  refine cext_bind (cext_of_cread (cread_nameOf c)) (fun N => ?_)
  refine cext_bind (cext_of_cread (cread_ofListEnvH V _ N)) (fun b1 => ?_)
  split
  · refine cext_bind (cext_of_cread (cread_findHd _ c)) (fun o => ?_)
    split
    · refine cext_bind (cext_litFlagsH hC V) (fun fl => ?_)
      split
      · refine cext_bind (cext_utf8StoredH hC V) (fun o2 => ?_)
        split
        · refine cext_bind (cext_stH hC _ _) (fun l => ?_)
          refine cext_bind (cext_exprH hC _) (fun r => ?_)
          refine cext_bind (hC.defeq V 1 l r) (fun b2 => ?_)
          split
          · exact cext_gateLoopH hC V fl _ _ _ _ inl pins 0 pst
          · exact cext_exitW _
        · exact cext_exitW _
      · exact cext_gateLoopH hC V fl _ _ _ _ inl pins 0 pst
    · exact cext_exitW _
  · exact cext_exitW _

theorem cext_strGateBeforeH (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle) (V : EnvV)
    (r : DeclH) : CExt C (StrGate.strGateBeforeH C pins pst inl V r) := by
  intro s s' a h
  simp only [StrGate.strGateBeforeH] at h
  split at h
  · split at h
    · exact cext_strCertPinH hC pins pst inl V s s' a h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [h.2]
  · exact nomatch h

end Core

end ConLecheX86.Prove.F11.BelowKeep.NatPinsX
