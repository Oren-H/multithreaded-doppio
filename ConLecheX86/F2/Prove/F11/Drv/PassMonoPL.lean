import ConLecheX86.Prove.F11.Drv.PassMonoPL
import ConLecheX86.F2.Prove.F11.Drv.PassSpecE
import ConLecheX86.F2.Prove.F11.TierXW
import ConLecheX86.F2.Prove.F11.ExtKeep.Tier
import ConLecheX86.F2.Prove.F11.ExtKeep.EnvDecOK

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Drv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv
open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

/-- **A stronger `res` at every run strengthens `ibXWC`**. -/
theorem ibXWC_mono_res (T : TierI) {α β : Type} (sig : ISig α β) (res' : β → RState → MachineData → Prop)
    (xout : α → β → MachineData → BitVec 64 → BitVec 64 → KImg T.V → Store → SepProp)
    (wpre : α → SepProp) (m : α → EnvV → RM β) (wargs : IArgs T α → Prop)
    (hres : ∀ (a : IArgs T α) (t : MachineData) (v : β) (σ' : RState) (x' : KImg T.V) (s : MachineData),
      (ibXWC T sig xout wpre m wargs).args a t → m a.a a.fe a.σ = .ok (v, σ') → a.σ.store.Ext σ'.store →
      KRep T.V (sig.view a.a a.fe v) x' σ' → sig.res v σ' s → res' v σ' s) {l : Int64}
    (h : (ibXWC T sig xout wpre m wargs).Meets 0 l) :
    (ibXWC T { sig with res := res' } xout wpre m wargs).Meets 0 l := by
  refine X86WP.Mech.Contract.Meets.refine h ?_
  intro y t mm R hargs hacc _hm
  refine ⟨y, SepProp.emp, ?_, hargs, hacc, ?_, ?_, ?_⟩
  · simp only [ibXWC, sepConj_emp]
    exact Entails.refl _
  · intro s
    simp only [ibXWC, sepConj_emp]
    refine Entails.sepExists_elim fun v => Entails.sepExists_right v <| Entails.sepExists_elim fun σ' => ?_
    refine Entails.sepExists_right σ' <| Entails.sepExists_elim fun x' => Entails.sepExists_right x' <| ?_
    refine Entails.sepExists_elim fun φ' => Entails.sepExists_right φ' <| Entails.sepExists_elim fun rt' => ?_
    refine Entails.sepExists_right rt' ?_
    exact Entails.pure_left fun ⟨hm, hr, hk, hg, hka, hx, hφ, hx_pk, hrt, hro⟩ =>
      Entails.pure_right ⟨hm, hres y _ v σ' x' s hargs hm hx hk hr, hk, hg, hka, hx, hφ, hx_pk, hrt, hro⟩ (Entails.refl _)
  · intro s hr; exact hr
  · intro a s he; exact he

theorem passICE_mono_PL (T : TierI) (L : Leaf.EnvLink T.V) {PR : PassViewE} {PL PL' : PassLive}
    {PS : PassShapeB} {nd : Nat}
    (hPL : ∀ (a : IArgs T PassA) (t : MachineData) (q : BlockPass) (σ' : RState),
      (passICE T L PR PL PS nd).args a t →
      @ConLecheX86.Model.Ind.checkBlockPassOnceF2 RState T.I a.a.mode a.fe a.a.p a.a.isRec a.σ = .ok (q, σ') →
      a.σ.store.Ext σ'.store →
      ∀ x' : KImg T.V, KRep T.V q.env1 x' σ' → G2.ShapeLive σ'.store q.p → PL σ'.store q → PL' σ'.store q)
    {l : Int64} (h : (passICE T L PR PL PS nd).Meets 0 l) : (passICE T L PR PL' PS nd).Meets 0 l := by
  have h' := ibXWC_mono_res T
    { regs := fun σ x t => PassA.regs σ x t ∧ PS σ.store x.R x.b x.block x.pa x.p,
      res := fun q σ' _ => G2.ShapeLive σ'.store q.p ∧ PL σ'.store q,
      xcells := fun x => ROCells x.R ∗ x.b.cells, xacc := fun x => ROAcc x.R ∧ x.b.acc,
      out := fun _ _ _ _ _ => emp, view := fun _ _ q => q.env1, need := 64 + nd }
    (fun q σ' _ => G2.ShapeLive σ'.store q.p ∧ PL' σ'.store q)
    (fun x q s rt rt' x' st => PR (L.img x'.env) st x.R x.b x.block s.regs.rax.toBitVec q rt rt')
    (fun _ => emp) (fun x fe => @ConLecheX86.Model.Ind.checkBlockPassOnceF2 RState T.I x.mode fe x.p x.isRec)
    (fun a => RbPos T a ∧ RbSize T a ∧ NoneOpen T a)
    (fun a t q σ' x' _ hargs hm hx hk hr => ⟨hr.1, hPL a t q σ' hargs hm hx x' hk hr.1 hr.2⟩) h
  exact h'

/-- **The two tier laws the nest walk's model lemmas ask**. -/
def PassLaws (T : TierI) : Prop :=
  ExtKeep.TierLaw.KeepsExtTop T ∧ ExtKeep.TierLaw.EnvDecOK T

/-- **The classes' answer is of the store, under the tier's two laws**. -/
def ClsLive (T : TierI) (st : Store) (rd : ClassRead) (ms : List TargetMajor) : Prop :=
  PassLaws T → (∀ M ∈ ms, Dgen.TmLiveG st M) ∧ ∀ sl ∈ rd.slots, Dgen.SlotLive st sl

omit [XHost] in
/-- `ClsLive` survives the store's growth. -/
theorem ClsLive.ext {T : TierI} {st st' : Store} {rd : ClassRead} {ms : List TargetMajor} (hx : st.Ext st')
    (h : ClsLive T st rd ms) : ClsLive T st' rd ms := fun hL =>
  And.intro (fun M hM => Dgen.gm_TmLiveG_ext hx ((h hL).1 M hM))
    (fun sl hsl => Dgen.slotLive_ext hx ((h hL).2 sl hsl))

def TailStoreK (T : TierI) : PassLive := fun st q =>
  TailStoreP st q ∧ (PassLaws T → ∀ e ∈ q.tbl, Dgen.NfLive st e) ∧ ClsLive T st q.rd q.cls

omit [XHost] in
/-- Under the laws, `TailStoreK` gives `TailStoreX`. -/
theorem tailStoreX_of_K {T : TierI} (hL : PassLaws T) {st : Store} {q : BlockPass} (h : TailStoreK T st q) :
    TailStoreX st q :=
  And.intro h.1.1 (And.intro h.1.2 (And.intro (h.2.1 hL) (h.2.2 hL)))

end ConLecheX86.F2.Prove.F11.Drv
