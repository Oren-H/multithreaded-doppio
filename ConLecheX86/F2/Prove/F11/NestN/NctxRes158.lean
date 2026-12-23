-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.F2.Prove.F11.NestN.NctxModel
import ConLecheX86.F2.Prove.F11.NestN.NctxRet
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
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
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
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.NestN.Nctx (NcA ctxSig ctxC ctxOf blockNestCtx_ok)

set_option autoImplicit false

namespace ConLecheX86.F2.Prove.F11.NestN.NctxRes
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestN

variable [XHost] (T : TierI)

theorem pure_ok158 {α : Type} {a b : α} {s s' : RState}
    (h : (Pure.pure a : AM RState α) s = .ok (b, s')) : b = a ∧ s' = s := by
  have h' : (Except.ok (a, s) : Except _ (α × RState)) = Except.ok (b, s') := h
  injection h' with h2
  exact ⟨(congrArg Prod.fst h2).symm, (congrArg Prod.snd h2).symm⟩

/-- The `AM` bind, inverted. -/
theorem bind_ok158 {α β : Type} {x : AM RState α} {f : α → AM RState β} {s s' : RState} {b : β}
    (h : (x >>= f) s = .ok (b, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  rw [show (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) from rfl] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p =>
    obtain ⟨a, s₁⟩ := p
    intro h
    exact ⟨a, s₁, rfl, h⟩

/-- **The accumulator loop of `nestHoles` adds one handle per name**: the two arms
that answer `none` (no former at `mm`, or the former's type does not bind the parameters) cannot give `some`. -/
theorem nestHoles_go_len (ctx : NestCtx) :
    ∀ (ns : List Handle) (mm : Nat) (out : List Handle) {s s' : RState} {hs : List Handle},
      @nestHoles.goF2 RState T.I ctx mm ns out s = .ok (some hs, s') →
        hs.length = out.length + ns.length := by
  intro ns
  induction ns with
  | nil =>
    intro mm out s s' hs h
    simp only [nestHoles.goF2] at h
    obtain ⟨he, -⟩ := pure_ok158 h
    rw [Option.some.inj he]
    simp
  | cons n ns ih =>
    intro mm out s s' hs h
    simp only [nestHoles.goF2] at h
    cases hf : ctx.formers[mm]? with
    | none =>
      rw [hf] at h
      exact absurd (pure_ok158 h).1 (by simp)
    | some cv =>
      rw [hf] at h
      obtain ⟨o, s₁, -, h2⟩ := bind_ok158 h
      cases o with
      | none => exact absurd (pure_ok158 h2).1 (by simp)
      | some t =>
        obtain ⟨v, s₂, -, hgo⟩ := bind_ok158 h2
        have hlen := ih (mm + 1) (out ++ [v]) hgo
        have e : (out ++ [v]).length = out.length + 1 := by
          first | simp | (rw [List.length_append]; rfl)
        rw [hlen, e, List.length_cons]
        omega

/-- **`nestHoles` answers one hole per member name**: the pure fact `NctxFix` carries. -/
theorem nestHoles_len {ctx : NestCtx} {s s' : RState} {hs : List Handle}
    (h : @nestHolesF2 RState T.I ctx s = .ok (some hs, s')) : hs.length = ctx.names.length := by
  simp only [nestHolesF2] at h
  have := nestHoles_go_len T ctx ctx.names 0 [] h
  simpa using this

/-- **The model equality and `ctxSig`'s answer facts**, from the three model steps of the calls and the four
live-ness facts at the end. `σ0` is the state at entry, `σ3` the state `ib_nest_holes` returns. -/
theorem ctx_model_res (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    {p : BlockShape} {cv : CValH} {rest : List CValH} (hf : p.formers = cv :: rest)
    {σ0 σ1 σ2 σ3 : RState} {fvs : List Handle} {r lvls : Handle} {hs : List Handle} {s : MachineData}
    (h1 : @openPisAtFvarsFF2 RState T.I p.nP cv.type 0 σ0 = .ok (some (fvs, r), σ1))
    (h2 : @paramLevelsMkF2 RState T.I p.lps σ1 = .ok (lvls, σ2))
    (h3 : @nestHolesF2 RState T.I (ctxOf p fvs lvls) σ2 = .ok (some hs, σ3))
    (hh : ∀ h ∈ hs, LiveE σ3.store h) (hp : ∀ f ∈ fvs, LiveE σ3.store f)
    (hl : Leaf.LiveLs σ3.store lvls) (hnk : p.nP + p.memberNames.length < 2 ^ 32) :
    @blockNestCtxMkF2 RState T.I p σ0 = .ok ((ctxOf p fvs lvls, hs), σ3) ∧
      (ctxSig FA nd).res (ctxOf p fvs lvls, hs) σ3 s :=
  ⟨@blockNestCtx_ok RState T.I p cv rest hf σ0 σ1 σ2 σ3 fvs r lvls hs h1 h2 h3,
    NctxRet.ctx_res FA nd hh hp hl hnk⟩

theorem state_of_pure {α : Type} {v w : α} {σ σ' : RState}
    (h : (Pure.pure v : AM RState α) σ = .ok (w, σ')) : σ' = σ := by
  have h' : (Except.ok (v, σ) : Except _ (α × RState)) = Except.ok (w, σ') := h
  injection h' with h2
  exact (congrArg Prod.snd h2).symm

/-- **`ret_outcome`'s `hres`**: `ctx_model_res` packed with the seven facts the call chain carries. -/
theorem ctx_hres (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) (a : IArgs T NcA)
    {cv : CValH} {rest : List CValH} (hf : a.a.p.formers = cv :: rest)
    {σ1 σ2 σ' : RState} {fvs : List Handle} {r lvls : Handle} {hs : List Handle} {s : MachineData}
    {x' : KImg T.V} {φ' : Nat} {rt' : BitVec 64}
    (h1 : @openPisAtFvarsFF2 RState T.I a.a.p.nP cv.type 0 a.σ = .ok (some (fvs, r), σ1))
    (h2 : @paramLevelsMkF2 RState T.I a.a.p.lps σ1 = .ok (lvls, σ2))
    (h3 : @nestHolesF2 RState T.I (ctxOf a.a.p fvs lvls) σ2 = .ok (some hs, σ'))
    (hh : ∀ h ∈ hs, LiveE σ'.store h) (hp : ∀ f ∈ fvs, LiveE σ'.store f)
    (hl : Leaf.LiveLs σ'.store lvls) (hnk : a.a.p.nP + a.a.p.memberNames.length < 2 ^ 32)
    (hrep : KRep T.V a.fe x' σ') (hgeo : IGeom T a.x x') (hacc : KAcc T.V a.S a.B x')
    (hext : a.σ.store.Ext σ'.store) (hφ : φ' ≤ a.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img) (hrt : a.rt.toNat ≤ rt'.toNat)
    (hroom : IbRoomOK a.rb rt' a.rl) :
    @blockNestCtxMkF2 RState T.I a.a.p a.σ = .ok ((ctxOf a.a.p fvs lvls, hs), σ') ∧
      (ctxSig FA nd).res (ctxOf a.a.p fvs lvls, hs) σ' s ∧
      KRep T.V a.fe x' σ' ∧ IGeom T a.x x' ∧ KAcc T.V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img ∧
      a.rt.toNat ≤ rt'.toNat ∧ IbRoomOK a.rb rt' a.rl := by
  obtain ⟨hm, hr⟩ := ctx_model_res T FA nd (p := a.a.p) hf h1 h2 h3 hh hp hl hnk (s := s)
  exact ⟨hm, hr, hrep, hgeo, hacc, hext, hφ, hext_pk, hrt, hroom⟩

/-- **`ret_outcome`'s `hres` as the region has it**: `ctx_hres` with the `ib_flags_at` step between the levels
and the holes, so that the region can apply this one with `exact`. -/
theorem ctx_hres_flags (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) (a : IArgs T NcA)
    {cv : CValH} {rest : List CValH} (hf : a.a.p.formers = cv :: rest)
    {σ1 σ2 σ3 σ' : RState} {fvs : List Handle} {r lvls : Handle} {hs : List Handle} {s : MachineData}
    {x' : KImg T.V} {φ' : Nat} {rt' : BitVec 64} {α : Type} {vf wf : α}
    (h1 : @openPisAtFvarsFF2 RState T.I a.a.p.nP cv.type 0 a.σ = .ok (some (fvs, r), σ1))
    (h2 : @paramLevelsMkF2 RState T.I a.a.p.lps σ1 = .ok (lvls, σ2))
    (hfl : (Pure.pure vf : AM RState α) σ2 = .ok (wf, σ3))
    (h3 : @nestHolesF2 RState T.I (ctxOf a.a.p fvs lvls) σ3 = .ok (some hs, σ'))
    (hh : ∀ h ∈ hs, LiveE σ'.store h) (hp : ∀ f ∈ fvs, LiveE σ'.store f)
    (hl : Leaf.LiveLs σ'.store lvls) (hnk : a.a.p.nP + a.a.p.memberNames.length < 2 ^ 32)
    (hrep : KRep T.V a.fe x' σ') (hgeo : IGeom T a.x x') (hacc : KAcc T.V a.S a.B x')
    (hext : a.σ.store.Ext σ'.store) (hφ : φ' ≤ a.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img) (hrt : a.rt.toNat ≤ rt'.toNat)
    (hroom : IbRoomOK a.rb rt' a.rl) :
    @blockNestCtxMkF2 RState T.I a.a.p a.σ = .ok ((ctxOf a.a.p fvs lvls, hs), σ') ∧
      (ctxSig FA nd).res (ctxOf a.a.p fvs lvls, hs) σ' s ∧
      KRep T.V a.fe x' σ' ∧ IGeom T a.x x' ∧ KAcc T.V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img ∧
      a.rt.toNat ≤ rt'.toNat ∧ IbRoomOK a.rb rt' a.rl := by
  rw [state_of_pure hfl] at h3
  exact ctx_hres T FA nd a hf h1 h2 h3 hh hp hl hnk hrep hgeo hacc hext hφ hext_pk hrt hroom

end ConLecheX86.F2.Prove.F11.NestN.NctxRes
