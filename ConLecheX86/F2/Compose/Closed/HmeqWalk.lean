import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Prove.F11.CcvBridge
import ConLecheX86.F2.Compose.Bridge.PinViewWhole
import ConLecheX86.F2.Prove.F9.CrHrun
import ConLecheX86.F2.Prove.F9.CrHrunR
import ConLecheX86.F2.Prove.F9.PinsC.CrGlue
import ConLecheX86.F2.Prove.F9.ResolveC
import ConLecheX86.M4a.NamesLink
import ConLecheX86.M1.LinkBase
import ConLecheX86.Hand.F2.Prove.F9.ResolveCR
import ConLecheX86.Hand.F2.Compose.TierF11R
import ConLecheX86.Hand.Model.ResolveMark

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.F2.Compose.Closed.HmeqWalk

open ConLeche ConLecheX86.Model ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

/-- **The resolve equation at one state** `s`, at the tier `Tier.theTier L` of any whole view: the fast resolve check
and the arms' `resolveAt` run to the same result at `s`, under `WF2`, `EnvOKV`, the R bits at a boundary view,
`WkOK` and a live handle. -/
theorem hwalk_theTier [X86WP.XHost] {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ∀ (fe : EnvV) (e : Handle) (s : RState) (env : Env), s.store.WF2 → EnvOKV s.store fe env →
      (fe.ovl = [] → ConLecheX86.Link.ResOK env s.store) → WkOK s.store fe.wk →
      ConLecheX86.Prove.F7.LiveE s.store e →
      ConLecheX86.F2.Prove.F9.Resolve.cvResolveKR (ConLecheX86.F2.Compose.Tier.theTierR L) fe e s
        = ConLecheX86.Model.Arms.resolveAtR (ConLecheX86.F2.Compose.Tier.theTierR L).core
            (ConLecheX86.F2.Compose.Tier.theColdM3 L2) fe e s := by
  intro fe e s env hwf2 henv hR hwk hlive
  by_cases ho : fe.ovl.isEmpty = true
  ·
    have hL : ConLecheX86.F2.Prove.F9.Resolve.cvResolveKR (ConLecheX86.F2.Compose.Tier.theTierR L) fe e s
        = (match ConLecheX86.Model.resMarkH s.store fe (natLitH s.store fe fe.wk) (litFlagsH s.store fe fe.wk) e with
          | some (true, st') => (Except.ok ((), { s with store := st' }) : Except Exit (Unit × RState))
          | some (false, st') => .error (ConLecheX86.Prove.F9.Resolve.unresClass st' fe e)
          | none => .error .exhausted) := by
      unfold ConLecheX86.F2.Prove.F9.Resolve.cvResolveKR
      first | (rw [if_pos ho]; done) | (rw [if_pos ho]; rfl)
    have hRt : ConLecheX86.Model.Arms.resolveAtR (ConLecheX86.F2.Compose.Tier.theTierR L).core
        (ConLecheX86.F2.Compose.Tier.theColdM3 L2) fe e s
        = (match ConLecheX86.Model.resMarkH s.store fe (natLitH s.store fe fe.wk) (litFlagsH s.store fe fe.wk) e with
          | some (true, st') => (Except.ok ((), { s with store := st' }) : Except Exit (Unit × RState))
          | some (false, st') => .error ((ConLecheX86.Model.unresolvedExitH st' (fe.wk.get .sorryAxName)
              (strLitH st' fe fe.wk) e).getD .exhausted)
          | none => .error .exhausted) := rfl
    rw [hL, hRt]
    rcases hmk : ConLecheX86.Model.resMarkH s.store fe (natLitH s.store fe fe.wk) (litFlagsH s.store fe fe.wk) e
      with _ | ⟨b, st'⟩
    · rfl
    ·
      cases b <;> rfl
  ·
    have hL : ConLecheX86.F2.Prove.F9.Resolve.cvResolveKR (ConLecheX86.F2.Compose.Tier.theTierR L) fe e s
        = (do if (← @ConLecheX86.Model.Ind.constsResolveFFastF2 RState (ConLecheX86.F2.Compose.Tier.theTierR L).I fe e)
                then pure ()
                else fun σ => .error (ConLecheX86.Prove.F9.Resolve.unresClass σ.store fe e)) s := by
      unfold ConLecheX86.F2.Prove.F9.Resolve.cvResolveKR
      first | (rw [if_neg ho]; done) | (rw [if_neg ho]; rfl)
    rw [hL]
    have hwf : s.store.WF := hwf2.toWF
    have hrun := ConLecheX86.F2.Prove.F9.CrHrun.crFFast_val_T (ConLecheX86.F2.Compose.Tier.theTierR L) hwf hwk hlive
    obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hlive
    obtain ⟨E, hd⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
    have hN := ConLecheX86.Link.natLitH_eq hwf hwk henv
    have hS := ConLecheX86.Link.litFlagsH_eq hwf hwk henv
    have hb : ConLecheX86.F2.Prove.F9.CrHrun.crV s.store fe (natLitH s.store fe fe.wk) (litFlagsH s.store fe fe.wk) e
        = resolves env E :=
      ConLecheX86.F2.Prove.F9.CrHrun.crV_eq_resolves henv hN hS e E hd
    rw [hb] at hrun
    have hc : ConLecheX86.Model.constsResolveH s.store fe (natLitH s.store fe fe.wk) (litFlagsH s.store fe fe.wk) e
        = some (resolves env E) :=
      ConLecheX86.F2.Prove.F9.PinsC.rwConstsResolveH_eq hwf2 henv hR hN hS hd
    have hRt : ConLecheX86.Model.Arms.resolveAtR (ConLecheX86.F2.Compose.Tier.theTierR L).core
        (ConLecheX86.F2.Compose.Tier.theColdM3 L2) fe e s
        = (match ConLecheX86.Model.resMarkH s.store fe (natLitH s.store fe fe.wk) (litFlagsH s.store fe fe.wk) e with
          | some (true, st') => (Except.ok ((), { s with store := st' }) : Except Exit (Unit × RState))
          | some (false, st') => .error ((ConLecheX86.Model.unresolvedExitH st' (fe.wk.get .sorryAxName)
              (strLitH st' fe fe.wk) e).getD .exhausted)
          | none => .error .exhausted) := rfl
    have hm : ConLecheX86.Model.resMarkH s.store fe (natLitH s.store fe fe.wk) (litFlagsH s.store fe fe.wk) e
        = (ConLecheX86.Model.constsResolveH s.store fe (natLitH s.store fe fe.wk) (litFlagsH s.store fe fe.wk) e).map
            (fun b => (b, s.store)) := by
      unfold ConLecheX86.Model.resMarkH
      first | (rw [if_neg ho]; done) | (rw [if_neg ho]; rfl)
    rw [hRt, hm, hc]
    simp only [bind, StateT.bind, hrun]
    cases resolves env E <;> rfl

/-! ## The tier law `CcvRes` and its one discharge -/

/-- **Two `EnvOKV` of one view name one environment** (the field `decode`). -/
theorem envOKV_unique {st : Store} {fe : EnvV} {env env' : Env} (h : EnvOKV st fe env)
    (h' : EnvOKV st fe env') : env' = env := by
  have h1 := h.decode
  have h2 := h'.decode
  rw [h1] at h2
  exact (Option.some.inj h2).symm

/-- **`CcvRes T`**: at every state the tier's view represents, the four facts the walk equation needs: the store is
well formed (`WF2`), the well-known words name their names, and the view denotes an environment whose R bits are
sound at a boundary view (M3k's `Store.ResOK`; M4a's `Link.ResOK` is the same proposition,
`CrHrun.resOK_of_storeResOK`). -/
def CcvRes (T : ConLecheX86.F2.Prove.F11.TierI) : Prop :=
  ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg T.V) (σ : RState), ConLecheX86.F2.Prove.F7.KRep T.V fe x σ →
    σ.store.WF2 ∧ WkOK σ.store fe.wk ∧
      ∃ env, EnvOKV σ.store fe env ∧ (fe.ovl = [] → ConLecheX86.Model.Store.ResOK env σ.store)

end ConLecheX86.F2.Compose.Closed.HmeqWalk
