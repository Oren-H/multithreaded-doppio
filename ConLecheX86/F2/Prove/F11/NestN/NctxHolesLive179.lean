import ConLecheX86.F2.Prove.F11.NestN.NctxRes158
import ConLecheX86.M4b.Proof.Rerun
import ConLecheX86.Prove.F7.StructEtaExpand
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.NestN.NctxModel
import ConLecheX86.F2.Prove.F11.NestN.NctxRet
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aEtaCode
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Link.Rerun

set_option autoImplicit false

namespace ConLecheX86.F2.Prove.F11.NestN.NctxHolesLive
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestN

variable [XHost] (T : TierI)

/-- **Every former's type decodes.** `KidsOK` of the fvar the walk interns is exactly this at that former, so it is what keeps the store well formed across the walk. -/
def FTy (ctx : NestCtx) (st : Store) : Prop :=
  ∀ (mm : Nat) (cv : CValH), ctx.formers[mm]? = some cv → (st.decodeE cv.type).isSome = true

omit [XHost] in
/-- It is kept by every extension of the store. -/
theorem FTy.ext {ctx : NestCtx} {st st' : Store} (hx : Store.Ext st st') (h : FTy ctx st) :
    FTy ctx st' := by
  intro mm cv hc
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (h mm cv hc)
  rw [ConLecheX86.Link.decodeE_ext hx he]
  rfl

omit [XHost] in
/-- `RR`'s own `hset`, from the tier's stronger `setStore_eq`. -/
theorem hset_of : ∀ (s : RState) (st : Store),
    @IndCtx.store RState T.I (@IndCtx.setStore RState T.I s st) = st := by
  intro s st
  rw [T.setStore_eq, T.store_eq]

theorem nestHoles_go_live (ctx : NestCtx) :
    ∀ (ns : List Handle) (mm : Nat) (out : List Handle) {s s' : RState} {hs : List Handle},
      s.store.WF → DecL s.store ctx.params → FTy ctx s.store →
      (∀ h' ∈ out, LiveE s.store h') →
      @nestHoles.goF2 RState T.I ctx mm ns out s = .ok (some hs, s') →
      ∀ h' ∈ hs, LiveE s'.store h' := by
  intro ns
  induction ns with
  | nil =>
    intro mm out s s' hs _ _ _ hout h
    simp only [nestHoles.goF2] at h
    obtain ⟨he, hs'⟩ := ConLecheX86.F2.Prove.F11.NestN.NctxRes.pure_ok158 h
    subst hs'
    rw [Option.some.inj he]
    exact hout
  | cons n ns ih =>
    intro mm out s s' hs hwf hdecl hty hout h
    simp only [nestHoles.goF2] at h
    cases hf : ctx.formers[mm]? with
    | none =>
      rw [hf] at h
      exact absurd (ConLecheX86.F2.Prove.F11.NestN.NctxRes.pure_ok158 h).1 (by simp)
    | some cv =>
      rw [hf] at h
      obtain ⟨o, s₁, h1, h2⟩ := ConLecheX86.F2.Prove.F11.NestN.NctxRes.bind_ok158 h
      obtain ⟨hwf₁, hx₁, hp₁, -⟩ :=
        @instPisWith_RRF2 RState T.I (hset_of T) ctx.params cv.type s s₁ o
          (by rw [T.store_eq]; exact hwf) (by rw [T.store_eq]; exact ⟨hdecl, hty mm cv hf⟩) h1
      cases o with
      | none => exact absurd (ConLecheX86.F2.Prove.F11.NestN.NctxRes.pure_ok158 h2).1 (by simp)
      | some t =>
        obtain ⟨v, s₂, h3, hgo⟩ := ConLecheX86.F2.Prove.F11.NestN.NctxRes.bind_ok158 h2
        obtain ⟨hwf₂, hx₂, hp₂, -⟩ :=
          @internFVarE_RRF2 RState T.I (hset_of T) (ctx.nP + mm) t s₁ s₂ v hwf₁ (hp₁ t rfl) h3
        rw [T.store_eq, T.store_eq] at hx₁
        rw [T.store_eq, T.store_eq] at hx₂
        rw [T.store_eq] at hwf₂ hp₂
        have hx : Store.Ext s.store s₂.store := hx₁.trans hx₂
        have hv : LiveE s₂.store v :=
          ConLecheX86.Prove.F7.StructEtaExpand.live_of_decode (by simpa using hp₂)
        refine ih (mm + 1) (out ++ [v]) hwf₂ (DecL.ext hx hdecl) (FTy.ext hx hty) ?_ hgo
        intro h' hh
        rcases List.mem_append.mp hh with hh' | hh'
        · exact LiveE.ext hx (hout h' hh')
        · rw [List.mem_singleton.mp hh']
          exact hv

theorem nestHoles_live {ctx : NestCtx} {s s' : RState} {hs : List Handle}
    (hwf : s.store.WF) (hdecl : DecL s.store ctx.params) (hty : FTy ctx s.store)
    (h : @nestHolesF2 RState T.I ctx s = .ok (some hs, s')) :
    ∀ h' ∈ hs, LiveE s'.store h' := by
  simp only [nestHolesF2] at h
  exact nestHoles_go_live T ctx ctx.names 0 [] hwf hdecl hty (by simp) h

end ConLecheX86.F2.Prove.F11.NestN.NctxHolesLive
