import ConLecheX86.Compose.Supply.PartColdKeep
import ConLecheX86.M4a.ByteOps
import ConLecheX86.M4a.StrGate

open Kraken.X64

open ConLeche
open ConLecheX86.Model
open ConLecheX86.Model.Store
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot

namespace ConLecheX86.Prove.F9.ColdKeep

variable {C : CoreI}

/-! ## Reads -/

theorem csame_envTestH (V : EnvV) (f : Env → Bool) : CSame C (envTestH C V f) := by
  intro s s' a h
  simp only [envTestH] at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.symm
  · exact nomatch h

theorem csame_ofListEnvH (V V₂ : EnvV) (N : Name) : CSame C (StrGate.ofListEnvH C V V₂ N) := by
  intro s s' a h
  simp only [StrGate.ofListEnvH] at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.symm
  · exact nomatch h

section Core

variable (hC : CoreKeep C)
include hC

/-! ## The certified byte array operations -/

theorem ckeep_certifyEqsH (V : EnvV) (d : Nat) : ∀ (eqs : List (Handle × Handle)),
    CKeep C (NatPins.certifyEqsH C V d eqs)
  | [] => by simp only [NatPins.certifyEqsH]; exact ckeep_pure _
  | (a, b) :: rest => by
    simp only [NatPins.certifyEqsH]
    refine ckeep_bind (hC.defeq V d a b) (fun ok => ?_)
    split
    · exact ckeep_certifyEqsH V d rest
    · exact ckeep_pure _

theorem ckeep_natEqsGo (c value' : Handle) : ∀ (eqs : List (Expr × Expr)),
    CKeep C (NatPins.natEqsH.go C c value' eqs)
  | [] => by simp only [NatPins.natEqsH.go]; exact ckeep_pure _
  | eq :: rest => by
    simp only [NatPins.natEqsH.go]
    refine ckeep_bind (ckeep_exprH hC _) (fun a => ?_)
    refine ckeep_bind (ckeep_exprH hC _) (fun b => ?_)
    refine ckeep_bind (ckeep_liftStore hC.store_with (substConst0H_flags _)) (fun a' => ?_)
    refine ckeep_bind (ckeep_liftStore hC.store_with (substConst0H_flags _)) (fun b' => ?_)
    exact ckeep_bind (ckeep_natEqsGo c value' rest) (fun _ => ckeep_pure _)

/-- **The check of a certified byte array operation declares nothing.** -/
theorem ckeep_byteOpArmH (V : EnvV) (ci : CInfoH) (c : Handle) : CKeep C (ByteOps.byteOpArmH C V ci c) := by
  refine ckeep_bind (ckeep_of_csame (csame_nameOf c)) (fun N => ?_)
  refine ckeep_bind (ckeep_of_csame (csame_envTestH V _)) (fun b1 => ?_)
  split
  · split
    · split
      · refine ckeep_bind (ckeep_isExpr hC _ _) (fun b2 => ?_)
        split
        · refine ckeep_bind (ckeep_natEqsGo hC c _ _) (fun eqs => ?_)
          refine ckeep_bind (ckeep_certifyEqsH hC V 3 eqs) (fun b3 => ?_)
          split
          · exact ckeep_pure _
          · exact ckeep_exitW _
        · exact ckeep_exitW _
      · exact ckeep_exitW _
    · exact ckeep_exitW _
  · exact ckeep_exitW _

theorem ckeep_sbH (s : StrGate.Sb) (e : Handle) : CKeep C (StrGate.sbH C s e) := by
  unfold StrGate.sbH
  split
  · exact ckeep_pure _
  · exact ckeep_liftStore hC.store_with (substConst0H_flags _)

theorem ckeep_stH (s : StrGate.Sb) (E : Expr) : CKeep C (StrGate.stH C s E) :=
  ckeep_bind (ckeep_exprH hC E) (fun h => ckeep_sbH hC s h)

theorem ckeep_tysGuardH (V : EnvV) (fl : StrGate.LitFl) (s : StrGate.Sb) :
    ∀ (Ts : List Expr), CKeep C (StrGate.tysGuardH C V fl s Ts)
  | [] => by simp only [StrGate.tysGuardH]; exact ckeep_pure _
  | T :: Ts => by
    simp only [StrGate.tysGuardH]
    refine ckeep_bind (ckeep_stH hC s T) (fun h => ?_)
    refine ckeep_bind (ckeep_of_csame (csame_constsResolveH V fl h)) (fun b => ?_)
    split
    · exact ckeep_tysGuardH V fl s Ts
    · exact ckeep_pure _

theorem ckeep_teleGuardH (V : EnvV) (fl : StrGate.LitFl) (s : StrGate.Sb) (q : StrGate.CStmt) (p : Handle) :
    CKeep C (StrGate.teleGuardH C V fl s q p) := by
  refine ckeep_bind (ckeep_of_csame (csame_termGuardH V fl p)) (fun b1 => ?_)
  split
  · refine ckeep_bind (ckeep_tysGuardH hC V fl s q.tys) (fun b2 => ?_)
    split
    · exact ckeep_bind (ckeep_stH hC s q.concl) (fun h => ckeep_of_csame (csame_constsResolveH V fl h))
    · exact ckeep_pure _
  · exact ckeep_pure _

theorem ckeep_teleAppliedH (s : StrGate.Sb) : ∀ (Ts : List Expr) (i : Nat) (a : Handle),
    CKeep C (StrGate.teleAppliedH C s i Ts a)
  | [], _, _ => by simp only [StrGate.teleAppliedH]; exact ckeep_pure _
  | T :: Ts, i, a => by
    simp only [StrGate.teleAppliedH]
    refine ckeep_bind (ckeep_stH hC s T) (fun h => ?_)
    refine ckeep_bind (ckeep_liftStore hC.store_with internE_flags) (fun x => ?_)
    refine ckeep_bind (ckeep_liftStore hC.store_with internE_flags) (fun a' => ?_)
    exact ckeep_teleAppliedH s Ts (i + 1) a'

theorem ckeep_teleCheckH (V : EnvV) (s : StrGate.Sb) (q : StrGate.CStmt) (p : Handle) :
    CKeep C (StrGate.teleCheckH C V s q p) := by
  refine ckeep_bind (ckeep_teleAppliedH hC s q.tys 0 p) (fun a => ?_)
  refine ckeep_bind (hC.infer V q.d a) (fun tp => ?_)
  exact ckeep_bind (ckeep_stH hC s q.concl) (fun h => hC.defeq V q.d tp h)

theorem ckeep_teleGuardsH (V : EnvV) (fl : StrGate.LitFl) (s : StrGate.Sb) :
    ∀ (qs : List StrGate.CStmt) (ps : List Handle), CKeep C (StrGate.teleGuardsH C V fl s qs ps)
  | [], _ => by simp only [StrGate.teleGuardsH]; exact ckeep_pure _
  | _ :: _, [] => by simp only [StrGate.teleGuardsH]; exact ckeep_pure _
  | q :: qs, p :: ps => by
    simp only [StrGate.teleGuardsH]
    refine ckeep_bind (ckeep_teleGuardH hC V fl s q p) (fun b => ?_)
    split
    · exact ckeep_teleGuardsH V fl s qs ps
    · exact ckeep_pure _

theorem ckeep_teleChecksH (V : EnvV) (s : StrGate.Sb) :
    ∀ (qs : List StrGate.CStmt) (ps : List Handle), CKeep C (StrGate.teleChecksH C V s qs ps)
  | [], [] => by simp only [StrGate.teleChecksH]; exact ckeep_pure _
  | [], _ :: _ => by simp only [StrGate.teleChecksH]; exact ckeep_pure _
  | _ :: _, [] => by simp only [StrGate.teleChecksH]; exact ckeep_pure _
  | q :: qs, p :: ps => by
    simp only [StrGate.teleChecksH]
    refine ckeep_bind (ckeep_teleCheckH hC V s q p) (fun b => ?_)
    split
    · exact ckeep_teleChecksH V s qs ps
    · exact ckeep_pure _

omit hC in
theorem csame_pinGuardH (V : EnvV) (fl : StrGate.LitFl) (up : Option (Handle × Handle)) :
    CSame C (StrGate.pinGuardH C V fl up) := by
  unfold StrGate.pinGuardH
  split
  · exact csame_pure _
  · exact csame_termGuardH V fl _

theorem ckeep_pinCheckH (V : EnvV) (up : Option (Handle × Handle)) : CKeep C (StrGate.pinCheckH C V up) := by
  unfold StrGate.pinCheckH
  split
  · exact ckeep_pure _
  · exact hC.defeq V 0 _ _

theorem ckeep_gateTryH (V : EnvV) (fl : StrGate.LitFl) (s : StrGate.Sb) (Q : List StrGate.CStmt)
    (up : Option (Handle × Handle)) (tps : List (Handle × Handle)) (ps : List Handle) :
    CKeep C (StrGate.gateTryH C V fl s Q up tps ps) := by
  refine ckeep_bind (ckeep_teleGuardsH hC V fl s Q ps) (fun b1 => ?_)
  split
  · refine ckeep_bind (ckeep_typePinsGuardH hC V fl tps) (fun b2 => ?_)
    split
    · refine ckeep_bind (ckeep_of_csame (csame_pinGuardH V fl up)) (fun b3 => ?_)
      split
      · refine ckeep_bind (ckeep_checkTypePinsH hC V tps) (fun b4 => ?_)
        split
        · refine ckeep_bind (ckeep_pinCheckH hC V up) (fun b5 => ?_)
          split
          · exact ckeep_teleChecksH hC V s Q ps
          · exact ckeep_pure _
        · exact ckeep_pure _
      · exact ckeep_pure _
    · exact ckeep_pure _
  · exact ckeep_pure _

theorem ckeep_upH (f : StrGate.GateFld) (ps : NatOpPinSet) (u : Option Handle) : CKeep C (StrGate.upH C f ps u) := by
  unfold StrGate.upH
  split
  · exact ckeep_pure _
  · exact ckeep_bind (ckeep_exprH hC _) (fun _ => ckeep_pure _)

theorem ckeep_prfSbH (s : StrGate.Sb) (ps : List Handle) : CKeep C (StrGate.prfSbH C s ps) := by
  unfold StrGate.prfSbH
  split
  · exact ckeep_pure _
  · exact ckeep_liftStore hC.store_with substConstAllListH_flags

/-- **The loop over the pin variants declares nothing.** -/
theorem ckeep_gateLoopH (V : EnvV) (fl : StrGate.LitFl) (s : StrGate.Sb) (Q : List StrGate.CStmt)
    (u : Option Handle) (f : StrGate.GateFld) (inl : Handle × Handle) :
    ∀ (pins : List NatOpPinSet) (k : Nat) (pst : Pins.PinSt),
      CKeep C (StrGate.gateLoopH C V fl s Q u f inl k pst pins)
  | [], k, pst => by
    simp only [StrGate.gateLoopH]
    refine ckeep_bind (ckeep_pnVariantW hC inl k pst) (fun rp => ?_)
    split
    · exact ckeep_exitW _
    · exact ckeep_exitW _
  | ps :: rest, k, pst => by
    simp only [StrGate.gateLoopH]
    refine ckeep_bind (ckeep_pnVariantW hC inl k pst) (fun rp => ?_)
    split
    · exact ckeep_exitW _
    · refine ckeep_bind (ckeep_upH hC f ps u) (fun up => ?_)
      refine ckeep_bind (ckeep_typePinsInternH hC _) (fun tps => ?_)
      refine ckeep_bind (ckeep_liftStore hC.store_with internExprsT_flags) (fun hs => ?_)
      refine ckeep_bind (ckeep_prfSbH hC s hs) (fun sps => ?_)
      refine ckeep_bind (ckeep_gateTryH hC V fl s Q up tps sps) (fun b => ?_)
      split
      · exact ckeep_pure _
      · exact ckeep_gateLoopH V fl s Q u f inl rest (k + 1) _

/-! ## The gates -/

theorem ckeep_utf8StoredH (V : EnvV) : CKeep C (StrGate.utf8StoredH C V) := by
  refine ckeep_bind (ckeep_findN hC V _) (fun o => ?_)
  split
  · exact ckeep_pure _
  · exact ckeep_pure _

theorem ckeep_strCertPinH (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle) (V : EnvV) :
    CKeep C (StrGate.strCertPinH C pins pst inl V) := by
  refine ckeep_bind (ckeep_of_csame (csame_envTestH V _)) (fun b1 => ?_)
  split
  · refine ckeep_bind (ckeep_utf8StoredH hC V) (fun o => ?_)
    split
    · refine ckeep_bind (ckeep_litFlagsH hC V) (fun fl => ?_)
      exact ckeep_gateLoopH hC V fl _ _ _ _ inl pins 0 pst
    · exact ckeep_exitW _
  · exact ckeep_exitW _

theorem ckeep_ofListGateH (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle) (V : EnvV)
    (ci : CInfoH) (c : Handle) : CKeep C (StrGate.ofListGateH C pins pst inl V ci c) := by
  refine ckeep_bind (ckeep_of_csame (csame_nameOf c)) (fun N => ?_)
  refine ckeep_bind (ckeep_of_csame (csame_ofListEnvH V _ N)) (fun b1 => ?_)
  split
  · refine ckeep_bind (ckeep_of_csame (csame_findHd _ c)) (fun o => ?_)
    split
    · refine ckeep_bind (ckeep_litFlagsH hC V) (fun fl => ?_)
      split
      · refine ckeep_bind (ckeep_utf8StoredH hC V) (fun o2 => ?_)
        split
        · refine ckeep_bind (ckeep_stH hC _ _) (fun l => ?_)
          refine ckeep_bind (ckeep_exprH hC _) (fun r => ?_)
          refine ckeep_bind (hC.defeq V 1 l r) (fun b2 => ?_)
          split
          · exact ckeep_gateLoopH hC V fl _ _ _ _ inl pins 0 pst
          · exact ckeep_exitW _
        · exact ckeep_exitW _
      · exact ckeep_gateLoopH hC V fl _ _ _ _ inl pins 0 pst
    · exact ckeep_exitW _
  · exact ckeep_exitW _

theorem ckeep_strGateBeforeH (pins : List NatOpPinSet) (pst : Pins.PinSt) (inl : Handle × Handle) (V : EnvV)
    (r : DeclH) : CKeep C (StrGate.strGateBeforeH C pins pst inl V r) := by
  intro s s' a h
  simp only [StrGate.strGateBeforeH] at h
  split at h
  · split at h
    · exact ckeep_strCertPinH hC pins pst inl V s s' a h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [h.2]
  · exact nomatch h

end Core

end ConLecheX86.Prove.F9.ColdKeep
