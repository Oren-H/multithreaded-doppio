import ConLecheX86.Prove.F11.BelowKeep.NestAnch
import ConLecheX86.Prove.F11.BelowKeep.EnvDecOK
import ConLecheX86.Prove.F11.NestC
import ConLecheX86.Prove.F11.NestState.CtorNfC
import ConLecheX86.Prove.F11.NestState.Contracts
import ConLecheX86.Prove.F11.NestN.Forms
import ConLecheX86.Prove.F11.Nest.Keeps158

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.BelowKeep.NestLiveC

open ConLecheX86.Prove.F11.BelowKeep
open ConLecheX86.Prove.F11.BelowKeep.NestAnch
open ConLecheX86.Prove.F11.BelowKeep.TierLaw (KeepsExtTop EnvDecOK)

/-- Every entry of the nest state's table is live. -/
def TblLive (st : Store) (ns : NestState) : Prop := ∀ e ∈ ns.ctorNfs.toList, Dgen.NfLive st e

theorem nfLive_ext {st st' : Store} (hx : st.Ext st') {e : NestCtorNf} (h : Dgen.NfLive st e) :
    Dgen.NfLive st' e := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨XSt.liveNm _ st st' hx h1, ?_, LiveE.ext hx h3, fun g hg => LiveE.ext hx (h4 g hg)⟩
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h2
  rw [ConLecheX86.Link.decodeLs_ext hx hu]; rfl

theorem TblLive.ext {st st' : Store} (hx : st.Ext st') {ns : NestState} (h : TblLive st ns) : TblLive st' ns :=
  fun e he => nfLive_ext hx (h e he)

/-- A signature with its registers and its exit widened. -/
def sigL {α β : Type} (sig : ISig α β) (R0 : RState → α → MachineData → Prop) (Res0 : β → RState → Prop) :
    ISig α β :=
  { sig with regs := fun σ x t => sig.regs σ x t ∧ R0 σ x t, res := fun v σ' s => sig.res v σ' s ∧ Res0 v σ' }

variable (T : TierI) [XHost]

/-! ## The refinements -/

theorem ibKWC.refineL {α β : Type} {sig : ISig α β} {wpre : α → SepProp} {m : α → EnvV → RM β}
    {wargs : IArgs T α → Prop} (R0 : RState → α → MachineData → Prop) (W0 : IArgs T α → Prop)
    (Res0 : β → RState → Prop) {d : Nat} {f : Int64} (h : (ibKWC T sig wpre m wargs).Meets d f)
    (hk : ∀ (a : IArgs T α) (t : MachineData) (v : β) (σ' : RState) (x' : KImg T.V),
      sig.regs a.σ a.a t → R0 a.σ a.a t → W0 a → KRep T.V a.fe a.x a.σ → m a.a a.fe a.σ = .ok (v, σ') →
      KRep T.V (sig.view a.a a.fe v) x' σ' → a.σ.store.Ext σ'.store → Res0 v σ') :
    (ibKWC T (sigL sig R0 Res0) wpre m (fun a => wargs a ∧ W0 a)).Meets d f := by
  refine Contract.Meets.refine h fun y t _ _ hargs hacc _ => ?_
  obtain ⟨⟨h14, h15, ⟨hr, hr0⟩, hK, hφ, hlo, hneed, hroom⟩, hw, hw0⟩ := hargs
  refine ⟨y, emp, ?_, ⟨⟨h14, h15, hr, hK, hφ, hlo, hneed, hroom⟩, hw⟩, hacc, fun s => ?_, fun _ h => h,
    fun _ _ h => h⟩
  · rw [sepConj_emp]; exact fun _ h => h
  · rw [sepConj_emp]
    refine sepExists_elim fun v => Entails.sepExists_right v ?_
    refine sepExists_elim fun σ' => Entails.sepExists_right σ' ?_
    refine sepExists_elim fun x' => Entails.sepExists_right x' ?_
    refine sepExists_elim fun φ' => Entails.sepExists_right φ' ?_
    refine sepExists_elim fun rt' => Entails.sepExists_right rt' ?_
    intro mm hmm
    rw [pure_sepConj] at hmm ⊢
    obtain ⟨⟨⟨hm, hres, hK', rest⟩, henv⟩, hcells⟩ := hmm
    exact ⟨⟨⟨hm, ⟨hres, hk y t.noMem v σ' x' hr hr0 hw0 hK hm hK' rest.2.2.1⟩, hK', rest⟩, henv⟩, hcells⟩

/-- **`ibWC` with its registers, ghost facts and exit widened.** -/
theorem ibWC.refineL {α β : Type} {sig : ISig α β} {wpre : α → SepProp} {m : α → EnvV → RM β}
    {wargs : IArgs T α → Prop} (R0 : RState → α → MachineData → Prop) (W0 : IArgs T α → Prop)
    (Res0 : β → RState → Prop) {d : Nat} {f : Int64} (h : (ibWC T sig wpre m wargs).Meets d f)
    (hk : ∀ (a : IArgs T α) (t : MachineData) (v : β) (σ' : RState) (x' : KImg T.V),
      sig.regs a.σ a.a t → R0 a.σ a.a t → W0 a → KRep T.V a.fe a.x a.σ → m a.a a.fe a.σ = .ok (v, σ') →
      KRep T.V (sig.view a.a a.fe v) x' σ' → a.σ.store.Ext σ'.store → Res0 v σ') :
    (ibWC T (sigL sig R0 Res0) wpre m (fun a => wargs a ∧ W0 a)).Meets d f := by
  refine Contract.Meets.refine h fun y t _ _ hargs hacc _ => ?_
  obtain ⟨⟨h14, h15, ⟨hr, hr0⟩, hK, hφ, hlo, hneed, hroom⟩, hw, hw0⟩ := hargs
  refine ⟨y, emp, ?_, ⟨⟨h14, h15, hr, hK, hφ, hlo, hneed, hroom⟩, hw⟩, hacc, fun s => ?_, fun _ h => h,
    fun _ _ h => h⟩
  · rw [sepConj_emp]; exact fun _ h => h
  · rw [sepConj_emp]
    refine sepExists_elim fun v => Entails.sepExists_right v ?_
    refine sepExists_elim fun σ' => Entails.sepExists_right σ' ?_
    refine sepExists_elim fun x' => Entails.sepExists_right x' ?_
    refine sepExists_elim fun φ' => Entails.sepExists_right φ' ?_
    refine sepExists_elim fun rt' => Entails.sepExists_right rt' ?_
    intro mm hmm
    rw [pure_sepConj] at hmm ⊢
    obtain ⟨⟨hm, hres, hK', rest⟩, hcells⟩ := hmm
    exact ⟨⟨hm, ⟨hres, hk y t.noMem v σ' x' hr hr0 hw0 hK hm hK' rest.2.2.1⟩, hK', rest⟩, hcells⟩

/-! ## The ten contracts and the root -/

section Nest

variable (hRF : ∀ (ctx : NestCtx) (prog : List NestHole) (n : Nat) (e : Handle) (σ : RState) (r : Handle)
    (σ' : RState), (@replaceFVars RState T.I (.holeImg ctx prog n) e) σ = .ok (r, σ') → StOK σ.store →
    LiveE σ'.store r)

variable (hGC : ∀ (fe : EnvV) (nPc : Nat) (cs : List Handle) (out : List (CValH × Nat)) (σ : RState)
    (r : List (CValH × Nat)) (σ' : RState), (@nestGroupCtors RState T.I fe nPc cs out) σ = .ok (r, σ') →
    StOK σ.store → OvlDec σ.store fe → EnvDec σ.store fe → (∀ c ∈ out, Leaf.LiveNm σ.store c.1.name) →
    ∀ c ∈ r, Leaf.LiveNm σ'.store c.1.name)

variable (hT : KeepsExtTop T)

variable (hE : EnvDecOK T)

/-- **`ib_nest_pos` with the table live at the exit.** -/
def npCL (nd : Nat) : Contract (IArgs T Nest.NPA) :=
  ibKWC T (sigL (Nest.npSig nd) (fun σ x _ => TblLive σ.store x.ns) (fun v σ' => TblLive σ'.store v.2.2))
    (fun x => Nest.NsCells x.C x.ns)
    (fun x fe => @nestPos RState T.I x.mode fe x.ctx x.fuel x.prog x.dep x.kb x.e x.ns)
    (fun a => Nest.nestW T (·.ns) a ∧ True)

include hRF hGC hT hE in
theorem npCL_of {nd d : Nat} {f : Int64} (h : (Nest.npC T nd).Meets d f) : (npCL T nd).Meets d f :=
  ibKWC.refineL T _ _ _ h fun a _ v σ' _ _ hr0 hw0 hK hm hK' _ =>
    TblAnch.nfLive hK'.1.wf (ht_nestPos T hRF hT a.a.mode a.fe a.a.ctx hGC a.a.fuel a.a.prog a.a.dep a.a.kb
      a.a.e a.a.ns a.σ v σ' hm (StOK.of_WF hK.1.wf) ⟨(hE _ _ _ _ hK.2.2.1).1, (hE _ _ _ _ hK.2.2.1).2, TblAnch.of_nfLive hr0⟩)

/-- **`ib_nest_fields` with the table live at the exit.** -/
def nfdCL (nd : Nat) : Contract (IArgs T Nest.NFdA) :=
  ibKWC T (sigL (Nest.nfdSig nd) (fun σ x _ => TblLive σ.store x.ns) (fun v σ' => TblLive σ'.store v.2.2.2))
    (fun x => Nest.NsCells x.C x.ns ∗ memRegion x.Kp (4 * x.nF) ∗ memRegion x.Np (4 * x.nF))
    (fun x fe => @nestFields RState T.I x.mode fe x.ctx x.fuel x.prog x.fr.hi x.nF 0 x.cur x.ns [] [])
    (fun a => Nest.nestW T (·.ns) a ∧ True)

include hRF hGC hT hE in
theorem nfdCL_of {nd d : Nat} {f : Int64} (h : (Nest.nfdC T nd).Meets d f) : (nfdCL T nd).Meets d f :=
  ibKWC.refineL T _ _ _ h fun a _ v σ' _ _ hr0 hw0 hK hm hK' _ =>
    TblAnch.nfLive hK'.1.wf (ht_nestFields T hRF hT a.a.mode a.fe a.a.ctx hGC a.a.fuel a.a.nF a.a.prog
      a.a.fr.hi 0 a.a.cur a.a.ns [] [] a.σ v σ' hm (StOK.of_WF hK.1.wf) ⟨(hE _ _ _ _ hK.2.2.1).1, (hE _ _ _ _ hK.2.2.1).2, TblAnch.of_nfLive hr0⟩)

/-- **`ib_nest_ctors` with the table live at the exit**: the registers also carry the decoding of every
constructor's name. -/
def ncsCL (EL : Leaf.EnvLink T.V) (nd : Nat) : Contract (IArgs T Nest.NCsA) :=
  ibKWC T (sigL (Nest.ncsSig nd)
      (fun σ x _ => TblLive σ.store x.ns ∧ ∀ c ∈ x.cs, Leaf.LiveNm σ.store c.1.name)
      (fun v σ' => TblLive σ'.store v.2))
    (fun x => Nest.NsCells x.C x.ns ∗ memRegion x.O (16 * x.cs.length))
    (fun x fe => @nestCtors RState T.I x.mode fe x.ctx x.fr.root x.fr.fuel x.prog x.fr.hi x.fr.us x.fr.ds
      x.fr.names x.fr.holes x.cs x.ns [])
    (fun a => (Nest.nestW T (·.ns) a ∧ Nest.NLk.tie T EL a.a.lk a.x) ∧ True)

include hRF hGC hT hE in
theorem ncsCL_of {EL : Leaf.EnvLink T.V} {nd d : Nat} {f : Int64} (h : (Nest.ncsC T EL nd).Meets d f) :
    (ncsCL T EL nd).Meets d f :=
  ibKWC.refineL T _ _ _ h fun a _ v σ' _ hr hr0 hw0 hK hm hK' _ => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hus, _⟩ := hr
    exact TblAnch.nfLive hK'.1.wf (ht_nestCtors T hRF hT a.a.mode a.fe a.a.ctx hGC a.a.fr.root a.a.fr.fuel a.a.cs
      a.a.prog a.a.fr.hi a.a.fr.us a.a.fr.ds a.a.fr.names a.a.fr.holes a.a.ns [] a.σ v σ' hm (StOK.of_WF hK.1.wf)
      ⟨(hE _ _ _ _ hK.2.2.1).1, (hE _ _ _ _ hK.2.2.1).2, Or.inl hus, hr0.2, TblAnch.of_nfLive hr0.1⟩)

/-- **`ib_nest_frame` with the table live at the exit.** -/
def nfCL (nd : Nat) : Contract (IArgs T Nest.NFA) :=
  ibKWC T (sigL (Nest.nfSig nd) (fun σ x _ => TblLive σ.store x.ns) (fun v σ' => TblLive σ'.store v))
    (fun x => Nest.NsCells x.C x.ns)
    (fun x fe => @nestFrame RState T.I x.mode fe x.ctx x.fuel x.prog x.hi x.key.lvls x.key.ds x.nPc x.grp x.ns)
    (fun a => Nest.nestW T (·.ns) a ∧ True)

include hRF hGC hT hE in
theorem nfCL_of {nd d : Nat} {f : Int64} (h : (Nest.nfC T nd).Meets d f) : (nfCL T nd).Meets d f :=
  ibKWC.refineL T _ _ _ h fun a _ v σ' _ hr hr0 hw0 hK hm hK' _ => by
    obtain ⟨_, _, _, _, _, _, _, _, hus, _⟩ := hr
    exact TblAnch.nfLive hK'.1.wf (ht_nestFrame T hRF hT a.a.mode a.fe a.a.ctx hGC a.a.fuel a.a.prog a.a.hi
      a.a.key.lvls a.a.key.ds a.a.nPc a.a.grp a.a.ns a.σ v σ' hm (StOK.of_WF hK.1.wf)
      ⟨(hE _ _ _ _ hK.2.2.1).1, (hE _ _ _ _ hK.2.2.1).2, Or.inl hus, TblAnch.of_nfLive hr0⟩)

/-- **`ib_nest_cont_new` with the table live at the exit.** -/
def ncnCL (nd : Nat) : Contract (IArgs T Nest.NKA) :=
  ibKWC T (sigL (Nest.nkSig nd) (fun σ x _ => TblLive σ.store x.ns) (fun v σ' => TblLive σ'.store v.2))
    (fun x => Nest.NsCells x.C x.ns)
    (fun x fe => @nestContNew RState T.I x.mode fe x.ctx x.fuel x.prog x.kb x.key.cname x.key.lvls x.key.ds x.nPc
      x.cty x.ns)
    (fun a => Nest.nestW T (·.ns) a ∧ True)

include hRF hGC hT hE in
theorem ncnCL_of {nd d : Nat} {f : Int64} (h : (Nest.ncnC T nd).Meets d f) : (ncnCL T nd).Meets d f :=
  ibKWC.refineL T _ _ _ h fun a _ v σ' _ hr hr0 hw0 hK hm hK' _ => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hus, _⟩ := hr
    exact TblAnch.nfLive hK'.1.wf (ht_nestContNew T hRF hT a.a.mode a.fe a.a.ctx hGC a.a.fuel a.a.prog a.a.kb
      a.a.key.cname a.a.key.lvls a.a.key.ds a.a.nPc a.a.cty a.a.ns a.σ v σ' hm (StOK.of_WF hK.1.wf)
      ⟨(hE _ _ _ _ hK.2.2.1).1, (hE _ _ _ _ hK.2.2.1).2, AnchLs.of_lsLen hus, TblAnch.of_nfLive hr0⟩)

/-- **`ib_nest_cont_key` with the table live at the exit.** -/
def nckCL (nd : Nat) : Contract (IArgs T Nest.NKA) :=
  ibKWC T (sigL (Nest.nkSig nd) (fun σ x _ => TblLive σ.store x.ns) (fun v σ' => TblLive σ'.store v.2))
    (fun x => Nest.NsCells x.C x.ns)
    (fun x fe => @nestContKey RState T.I x.mode fe x.ctx x.fuel x.prog x.kb x.key.cname x.key.lvls x.key.ds x.nPc
      x.cty x.ns)
    (fun a => Nest.nestW T (·.ns) a ∧ True)

include hRF hGC hT hE in
theorem nckCL_of {nd d : Nat} {f : Int64} (h : (Nest.nckC T nd).Meets d f) : (nckCL T nd).Meets d f :=
  ibKWC.refineL T _ _ _ h fun a _ v σ' _ hr hr0 hw0 hK hm hK' _ => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hus, _⟩ := hr
    exact TblAnch.nfLive hK'.1.wf (ht_nestContKey T hRF hT a.a.mode a.fe a.a.ctx hGC a.a.fuel a.a.prog a.a.kb
      a.a.key.cname a.a.key.lvls a.a.key.ds a.a.nPc a.a.cty a.a.ns a.σ v σ' hm (StOK.of_WF hK.1.wf)
      ⟨(hE _ _ _ _ hK.2.2.1).1, (hE _ _ _ _ hK.2.2.1).2, AnchLs.of_lsLen hus, TblAnch.of_nfLive hr0⟩)

/-- **`ib_nest_cont` with the table live at the exit**: the head's constant node anchors its level list. -/
def ncCL (nd : Nat) : Contract (IArgs T Nest.NCA) :=
  ibKWC T (sigL (Nest.ncSig nd) (fun σ x _ => TblLive σ.store x.ns) (fun v σ' => TblLive σ'.store v.2))
    (fun x => Nest.NsCells x.C x.ns)
    (fun x fe => @nestCont RState T.I x.mode fe x.ctx x.fuel x.prog x.kb x.n x.us x.args x.ns)
    (fun a => Nest.nestW T (·.ns) a ∧ True)

include hRF hGC hT hE in
theorem ncCL_of {nd d : Nat} {f : Int64} (h : (Nest.ncC T nd).Meets d f) : (ncCL T nd).Meets d f :=
  ibKWC.refineL T _ _ _ h fun a _ v σ' _ hr hr0 hw0 hK hm hK' _ => by
    obtain ⟨_, _, _, _, _, _, hv, _⟩ := hr
    exact TblAnch.nfLive hK'.1.wf (ht_nestCont T hRF hT a.a.mode a.fe a.a.ctx hGC a.a.fuel a.a.prog a.a.kb
      a.a.n a.a.us a.a.args a.a.ns a.σ v σ' hm (StOK.of_WF hK.1.wf)
      ⟨(hE _ _ _ _ hK.2.2.1).1, (hE _ _ _ _ hK.2.2.1).2, Or.inr ⟨_, _, hv⟩, TblAnch.of_nfLive hr0⟩)

/-- **`ib_nest_seeds` with the table live at the exit**: the seeds' level lists are anchored by `KeyLive`. -/
def seedsKCL : Contract (IArgs T NestN.SdA) :=
  ibKWC T (sigL NestN.seedsSig (fun σ x _ => TblLive σ.store x.ns) (fun v σ' => TblLive σ'.store v))
    (fun x => Nest.NsCells x.X x.ns)
    (fun x fe => @nestSeeds RState T.I x.mode fe x.ctx x.seeds x.ns)
    (fun a => Nest.nestW T (·.ns) a ∧ True)

include hRF hGC hT hE in
theorem seedsKCL_of {d : Nat} {f : Int64} (h : (Nest.seedsKC T).Meets d f) : (seedsKCL T).Meets d f :=
  ibKWC.refineL T _ _ _ h fun a _ v σ' _ hr hr0 hw0 hK hm hK' _ => by
    obtain ⟨_, _, hkl, _⟩ := hr
    exact TblAnch.nfLive hK'.1.wf (ht_nestSeeds T hRF hT a.a.mode a.fe a.a.ctx hGC a.a.seeds a.a.ns a.σ v σ' hm
      (StOK.of_WF hK.1.wf) ⟨(hE _ _ _ _ hK.2.2.1).1, (hE _ _ _ _ hK.2.2.1).2, fun s hs => AnchLs.of_lsLen (hkl s hs).2.1, TblAnch.of_nfLive hr0⟩)

/-- **`ib_nest_root` with the table live at the exit**: the registers also carry the decoding of every member
constructor's name; the block's levels decode by `CtorsLive`. -/
def rootCL : Contract (IArgs T NestN.RtA) :=
  ibKWC T (sigL NestN.rootSig
      (fun σ x _ => TblLive σ.store x.ns ∧ ∀ c ∈ x.css.flatten, Leaf.LiveNm σ.store c.1.name)
      (fun v σ' => TblLive σ'.store v.2))
    (fun x => Nest.NsCells x.X x.ns ∗ memRegion x.O (16 * x.css.flatten.length))
    (fun x fe => @nestRoot RState T.I x.mode fe x.ctx x.holes x.css x.ns [])
    (fun a => Nest.nestW T (·.ns) a ∧ True)

include hRF hGC hT hE in
theorem rootCL_of {d : Nat} {f : Int64} (h : (NestN.rootC T).Meets d f) : (rootCL T).Meets d f :=
  ibKWC.refineL T _ _ _ h fun a _ v σ' _ hr hr0 hw0 hK hm hK' _ => by
    obtain ⟨_, _, _, _, _, hcl, _⟩ := hr
    exact TblAnch.nfLive hK'.1.wf (ht_nestRoot T hRF hT a.a.mode a.fe a.a.ctx hGC a.a.holes a.a.css a.a.ns [] a.σ
      v σ' hm (StOK.of_WF hK.1.wf) ⟨(hE _ _ _ _ hK.2.2.1).1, (hE _ _ _ _ hK.2.2.1).2, AnchLs.of_decodeLs hcl.2,
        fun cs hcs c hc => hr0.2 c (List.mem_flatten.mpr ⟨cs, hcs, hc⟩), TblAnch.of_nfLive hr0.1⟩)

/-- **`ib_nest_ctor_nf` with the table live at the exit**: the registers also carry the frame's level list
anchored and the constructor's name decoding. -/
def ctorNfCL (nd : Nat) : Contract (IArgs T NestSt.CtorNf.NfA) :=
  ibWC T (sigL (NestSt.CtorNf.nfSig nd)
      (fun σ x _ => TblLive σ.store x.ns ∧ AnchLs σ.store x.fr.us ∧ Leaf.LiveNm σ.store x.cv.name)
      (fun v σ' => TblLive σ'.store v))
    (fun x => Nest.NsCells x.C x.ns) (fun x _ => NestSt.CtorNf.model T x)
    (fun a => NestSt.CtorNf.nfWargs T a ∧ True)

include hRF in
theorem ht_ctorNfModel (x : NestSt.CtorNf.NfA) :
    HT (fun st => TblAnch st x.ns ∧ AnchLs st x.fr.us ∧ Leaf.LiveNm st x.cv.name) (NestSt.CtorNf.model T x)
      (fun v st => TblAnch st v) := by
  unfold NestSt.CtorNf.model
  refine HT.bindK (ht_nestCtorNf T hRF x.ctx x.prog x.fr.us x.fr.ds x.cv x.closed)
    (NestWalk.dkx_nestCtorNf T _ _ _ _ _ _) (fun _ _ h => ⟨h.2.2, h.2.1⟩)
    (XSt.and (XSt.tblAnch _) (XSt.and (XSt.anchLs _) (XSt.liveNm _))) fun nf => ?_
  exact HT.pure fun st _ h => TblAnch.push h.1.1 h.2 _ rfl

include hRF in
theorem ctorNfCL_of {nd d : Nat} {f : Int64} (h : (NestSt.CtorNf.ctorNfC T nd).Meets d f) :
    (ctorNfCL T nd).Meets d f :=
  ibWC.refineL T _ _ _ h fun a _ v σ' _ _ hr0 _ hK hm hK' _ =>
    TblAnch.nfLive hK'.1.wf (ht_ctorNfModel T hRF a.a a.σ v σ' hm (StOK.of_WF hK.1.wf)
      ⟨TblAnch.of_nfLive hr0.1, hr0.2.1, hr0.2.2⟩)

/-- **`ib_nest_accept_group` with the table live at the exit**: the table is the entry's. -/
def acceptKCL : Contract (IArgs T NestSt.AGArgs) :=
  ibKWC T (sigL NestSt.acceptSig (fun σ x _ => TblLive σ.store x.ns) (fun v σ' => TblLive σ'.store v))
    (fun x => Nest.NsCells x.C x.ns)
    (fun x _ => pure { x.ns with keys := nestAcceptGroup x.k.lvls x.k.ds x.grp x.ns.keys })
    (fun a => 0 < a.rb.toNat ∧ True)

theorem acceptKCL_of {d : Nat} {f : Int64} (h : (NestSt.acceptKC T).Meets d f) : (acceptKCL T).Meets d f :=
  ibKWC.refineL T _ _ _ h fun a _ v σ' _ _ hr0 _ _ hm _ _ => by
    obtain ⟨rfl, rfl⟩ := DKA.dkA_pure_ok hm
    exact fun e he => hr0 e he

end Nest

end ConLecheX86.Prove.F11.BelowKeep.NestLiveC
