import ConLecheX86.Prove.F11.ExtKeep.NestAnch
import ConLecheX86.Prove.F11.ExtKeep.NestWalk
import ConLecheX86.F2.Prove.F11.ExtKeep.NestWalk
import ConLecheX86.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open scoped ConLecheX86.Prove.F11.ExtKeep.DKA
open scoped ConLecheX86.Prove.F11.ExtKeep.Shared
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.Shared
open scoped ConLecheX86.Prove.F11.ExtKeep.Replace
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.Replace
open scoped ConLecheX86.Prove.F11.ExtKeep.NestWalk
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.NestWalk
open scoped ConLecheX86.Prove.F11.ExtKeep.NestAnch
namespace ConLecheX86.F2.Prove.F11.ExtKeep.NestAnch
open_if_ns ConLecheX86.Prove.F11.ExtKeep.NestAnch
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.ExtKeep

open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep
open ConLecheX86.F2.Prove.F11.ExtKeep.TierLaw (KeepsExtTop)
open ConLecheX86.Prove.F11.ExtKeep.DKA

variable (T : TierI)

theorem ht_view (h : Handle) :
    HT (fun _ => True) (@Ind.view RState T.I h) (fun v st => st.viewE? h = some v) := by
  intro σ v σ' hr hok _
  unfold Ind.view at hr
  obtain ⟨st, σ1, h1, h2⟩ := dkA_bind_ok hr
  obtain ⟨e1, e2⟩ := DKA.dkA_getStore_ok T h1
  subst e1; subst σ1
  cases hv : σ.store.viewE? h with
  | none =>
    rw [hv] at h2
    exact (HT.fail (P := fun _ => True) (Q := fun _ _ => False) _ σ v σ' h2 hok trivial).elim
  | some w =>
    rw [hv] at h2
    obtain ⟨rfl, rfl⟩ := dkA_pure_ok h2
    exact hv

scoped macro_rules | `(tactic| ht_known) => `(tactic| apply ht_view)

/-! ## `nestCtorNfF2`: the entry is anchored -/

section Read

variable (hRF : ∀ (ctx : NestCtx) (prog : List NestHole) (n : Nat) (e : Handle) (σ : RState) (r : Handle)
    (σ' : RState), (@replaceFVarsF2 RState T.I (.holeImg ctx prog n) e) σ = .ok (r, σ') → StOK σ.store →
    LiveE σ'.store r)

include hRF in
theorem ht_replaceFVars (ctx : NestCtx) (prog : List NestHole) (n : Nat) (e : Handle) :
    HT (fun _ => True) (@replaceFVarsF2 RState T.I (.holeImg ctx prog n) e) (fun r st => LiveE st r) :=
  fun σ r σ' h hok _ => hRF ctx prog n e σ r σ' h hok

include hRF in
theorem ht_nestCtorNf (ctx : NestCtx) (prog : List NestHole) (us : Handle) (ds : List Handle) (cv : CValH)
    (closed : Handle) :
    HT (fun st => Leaf.LiveNm st cv.name ∧ AnchLs st us) (@nestCtorNfF2 RState T.I ctx prog us ds cv closed)
      (fun nf st => NfAnch st nf) := by
  have hR := ht_replaceFVars T hRF ctx prog prog.length
  have hM := HT.mapM (fun b => XSt.liveE b) hR
    (fun x => ConLecheX86.F2.Prove.F11.ExtKeep.Replace.dkx_replaceFVars T _ x) ds
  unfold nestCtorNfF2
  htY

/-! ## The walk's mutual block: the table stays anchored -/

section Block

variable (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx)

variable (hGC : ∀ (fe : EnvV) (nPc : Nat) (cs : List Handle) (out : List (CValH × Nat)) (σ : RState)
    (r : List (CValH × Nat)) (σ' : RState), (@nestGroupCtors RState T.I fe nPc cs out) σ = .ok (r, σ') →
    StOK σ.store → OvlDec σ.store fe → EnvDec σ.store fe → (∀ c ∈ out, Leaf.LiveNm σ.store c.1.name) →
    ∀ c ∈ r, Leaf.LiveNm σ'.store c.1.name)

include hGC in
theorem ht_nestGroupCtors (fe : EnvV) (nPc : Nat) (cs : List Handle) (out : List (CValH × Nat)) :
    HT (fun st => OvlDec st fe ∧ EnvDec st fe ∧ ∀ c ∈ out, Leaf.LiveNm st c.1.name)
      (@nestGroupCtors RState T.I fe nPc cs out) (fun r st => ∀ c ∈ r, Leaf.LiveNm st c.1.name) :=
  fun σ r σ' h hok hp => hGC fe nPc cs out σ r σ' h hok hp.1 hp.2.1 hp.2.2

include hRF hT hGC in
theorem ht_nestFields_of (fuel : Nat)
    (hP : ∀ prog dep kb e ns, HT (fun st => OvlDec st fe ∧ EnvDec st fe ∧ TblAnch st ns)
      (@nestPosF2 RState T.I mode fe ctx fuel prog dep kb e ns) (fun r st => TblAnch st r.2.2)) :
    ∀ (nF : Nat) (prog : List NestHole) (base j : Nat) (cur : Handle) (ns : NestState)
      (ks : List NestFieldKind) (nds : List Handle),
    HT (fun st => OvlDec st fe ∧ EnvDec st fe ∧ TblAnch st ns)
      (@nestFieldsF2 RState T.I mode fe ctx fuel prog base nF j cur ns ks nds)
      (fun r st => TblAnch st r.2.2.2) := by
  have dP := NestWalk.dkx_nestPos T hT mode fe ctx fuel
  intro nF
  induction nF with
  | zero => intro prog base j cur ns ks nds; unfold nestFieldsF2; htY
  | succ nF ih => intro prog base j cur ns ks nds; unfold nestFieldsF2; htY

include hRF hT hGC in
theorem ht_nestCtors_of (root : Bool) (fuel : Nat)
    (hF : ∀ nF prog base j cur ns ks nds, HT (fun st => OvlDec st fe ∧ EnvDec st fe ∧ TblAnch st ns)
      (@nestFieldsF2 RState T.I mode fe ctx fuel prog base nF j cur ns ks nds) (fun r st => TblAnch st r.2.2.2))
    (hFr : root = true → ∀ fuel' nF prog base j cur ns ks nds,
      HT (fun st => OvlDec st fe ∧ EnvDec st fe ∧ TblAnch st ns)
        (@nestFieldsF2 RState T.I mode fe ctx fuel' prog base nF j cur ns ks nds) (fun r st => TblAnch st r.2.2.2)) :
    ∀ (cs : List (CValH × Nat)) (prog : List NestHole) (hi : Nat) (us : Handle) (ds names holes : List Handle)
      (ns : NestState) (outs : List (List NestFieldKind × Handle)),
    HT (fun st => OvlDec st fe ∧ EnvDec st fe ∧ AnchLs st us ∧ (∀ c ∈ cs, Leaf.LiveNm st c.1.name) ∧ TblAnch st ns)
      (@nestCtorsF2 RState T.I mode fe ctx root fuel prog hi us ds names holes cs ns outs)
      (fun r st => TblAnch st r.2) := by
  have dF := NestWalk.dkx_nestFields T hT mode fe ctx
  have hN := ht_nestCtorNf T hRF
  intro cs
  induction cs with
  | nil => intro prog hi us ds names holes ns outs; unfold nestCtorsF2; htY
  | cons c cs ih =>
    obtain ⟨cv, nF⟩ := c
    intro prog hi us ds names holes ns outs
    refine HT.conseq (P0 := fun st => (OvlDec st fe ∧ EnvDec st fe ∧ AnchLs st us ∧
      (∀ c ∈ cs, Leaf.LiveNm st c.1.name) ∧ TblAnch st ns) ∧ Leaf.LiveNm st cv.name) ?_ ?_ (fun _ _ h => h)
    · unfold nestCtorsF2; htY
    · intro st _ ⟨h1, h2, h3, h4, h5⟩
      exact ⟨⟨h1, h2, h3, fun c hc => h4 c (List.mem_cons_of_mem _ hc), h5⟩, h4 _ List.mem_cons_self⟩

include hRF hT hGC in
theorem ht_nestFrame_of (fuel : Nat)
    (hC : ∀ cs prog hi us ds names holes ns outs,
      HT (fun st => OvlDec st fe ∧ EnvDec st fe ∧ AnchLs st us ∧ (∀ c ∈ cs, Leaf.LiveNm st c.1.name) ∧ TblAnch st ns)
        (@nestCtorsF2 RState T.I mode fe ctx false fuel prog hi us ds names holes cs ns outs)
        (fun r st => TblAnch st r.2)) :
    ∀ (prog : List NestHole) (hi : Nat) (us : Handle) (ds : List Handle) (nPc : Nat)
      (grp : List (Handle × Handle)) (ns : NestState),
    HT (fun st => OvlDec st fe ∧ EnvDec st fe ∧ AnchLs st us ∧ TblAnch st ns)
      (@nestFrameF2 RState T.I mode fe ctx fuel prog hi us ds nPc grp ns) (fun r st => TblAnch st r) := by
  have dC := NestWalk.dkx_nestCtors T hT mode fe ctx false fuel
  have hG := ht_nestGroupCtors T hGC
  intro prog hi us ds nPc grp ns
  unfold nestFrameF2; htY

include hRF hT hGC in
theorem ht_nestContNew_of (fuel : Nat)
    (hR : ∀ prog hi us ds nPc grp ns, HT (fun st => OvlDec st fe ∧ EnvDec st fe ∧ AnchLs st us ∧ TblAnch st ns)
      (@nestFrameF2 RState T.I mode fe ctx fuel prog hi us ds nPc grp ns) (fun r st => TblAnch st r)) :
    ∀ (prog : List NestHole) (kb : Nat) (n us : Handle) (ds : List Handle) (nPc : Nat) (cty : Handle)
      (ns : NestState),
    HT (fun st => OvlDec st fe ∧ EnvDec st fe ∧ AnchLs st us ∧ TblAnch st ns)
      (@nestContNewF2 RState T.I mode fe ctx fuel prog kb n us ds nPc cty ns) (fun r st => TblAnch st r.2) := by
  have dR := NestWalk.dkx_nestFrame T hT mode fe ctx fuel
  intro prog kb n us ds nPc cty ns
  unfold nestContNewF2; htY

include hRF hT hGC in
theorem ht_nestContKey_of (fuel : Nat)
    (hN : ∀ prog kb n us ds nPc cty ns, HT (fun st => OvlDec st fe ∧ EnvDec st fe ∧ AnchLs st us ∧ TblAnch st ns)
      (@nestContNewF2 RState T.I mode fe ctx fuel prog kb n us ds nPc cty ns) (fun r st => TblAnch st r.2)) :
    ∀ (prog : List NestHole) (kb : Nat) (n us : Handle) (ds : List Handle) (nPc : Nat) (cty : Handle)
      (ns : NestState),
    HT (fun st => OvlDec st fe ∧ EnvDec st fe ∧ AnchLs st us ∧ TblAnch st ns)
      (@nestContKeyF2 RState T.I mode fe ctx fuel prog kb n us ds nPc cty ns) (fun r st => TblAnch st r.2) := by
  intro prog kb n us ds nPc cty ns
  unfold nestContKeyF2; htY

include hRF hT hGC in
theorem ht_nestCont_of (fuel : Nat)
    (hK : ∀ prog kb n us ds nPc cty ns, HT (fun st => OvlDec st fe ∧ EnvDec st fe ∧ AnchLs st us ∧ TblAnch st ns)
      (@nestContKeyF2 RState T.I mode fe ctx fuel prog kb n us ds nPc cty ns) (fun r st => TblAnch st r.2)) :
    ∀ (prog : List NestHole) (kb : Nat) (n us : Handle) (args : List Handle) (ns : NestState),
    HT (fun st => OvlDec st fe ∧ EnvDec st fe ∧ AnchLs st us ∧ TblAnch st ns)
      (@nestContF2 RState T.I mode fe ctx fuel prog kb n us args ns) (fun r st => TblAnch st r.2) := by
  intro prog kb n us args ns
  unfold nestContF2; htY

/-! ## The block at every fuel -/

include hRF hT hGC in
/-- **`nestPosF2` keeps the table anchored**, at every fuel: the induction over the block's measure. -/
theorem ht_nestPos : ∀ (fuel : Nat) (prog : List NestHole) (dep kb : Nat) (e : Handle) (ns : NestState),
    HT (fun st => OvlDec st fe ∧ EnvDec st fe ∧ TblAnch st ns) (@nestPosF2 RState T.I mode fe ctx fuel prog dep kb e ns)
      (fun r st => TblAnch st r.2.2) := by
  intro fuel
  induction fuel with
  | zero => intro prog dep kb e ns; unfold nestPosF2; htY
  | succ fuel ih =>
    have hF := ht_nestFields_of T hRF hT mode fe ctx hGC fuel ih
    have hC := ht_nestCtors_of T hRF hT mode fe ctx hGC false fuel hF (fun h => absurd h (by decide))
    have hR := ht_nestFrame_of T hRF hT mode fe ctx hGC fuel hC
    have hN := ht_nestContNew_of T hRF hT mode fe ctx hGC fuel hR
    have hK := ht_nestContKey_of T hRF hT mode fe ctx hGC fuel hN
    have hO := ht_nestCont_of T hRF hT mode fe ctx hGC fuel hK
    have dP := NestWalk.dkx_nestPos T hT mode fe ctx fuel
    have dO := NestWalk.dkx_nestCont T hT mode fe ctx fuel
    have hV := ht_view T
    intro prog dep kb e ns
    unfold nestPosF2; htY

include hRF hT hGC in
theorem ht_nestFields : ∀ (fuel nF : Nat) (prog : List NestHole) (base j : Nat) (cur : Handle) (ns : NestState)
      (ks : List NestFieldKind) (nds : List Handle),
    HT (fun st => OvlDec st fe ∧ EnvDec st fe ∧ TblAnch st ns) (@nestFieldsF2 RState T.I mode fe ctx fuel prog base nF j cur ns ks nds)
      (fun r st => TblAnch st r.2.2.2) :=
  fun fuel => ht_nestFields_of T hRF hT mode fe ctx hGC fuel (ht_nestPos T hRF hT mode fe ctx hGC fuel)

include hRF hT hGC in
/-- **`nestCtorsF2` keeps the table anchored**, the root frame's and a container frame's alike. -/
theorem ht_nestCtors (root : Bool) (fuel : Nat) :
    ∀ (cs : List (CValH × Nat)) (prog : List NestHole) (hi : Nat) (us : Handle) (ds names holes : List Handle)
      (ns : NestState) (outs : List (List NestFieldKind × Handle)),
    HT (fun st => OvlDec st fe ∧ EnvDec st fe ∧ AnchLs st us ∧ (∀ c ∈ cs, Leaf.LiveNm st c.1.name) ∧ TblAnch st ns)
      (@nestCtorsF2 RState T.I mode fe ctx root fuel prog hi us ds names holes cs ns outs)
      (fun r st => TblAnch st r.2) :=
  ht_nestCtors_of T hRF hT mode fe ctx hGC root fuel (ht_nestFields T hRF hT mode fe ctx hGC fuel)
    (fun _ fuel' => ht_nestFields T hRF hT mode fe ctx hGC fuel')

include hRF hT hGC in
theorem ht_nestFrame (fuel : Nat) :
    ∀ (prog : List NestHole) (hi : Nat) (us : Handle) (ds : List Handle) (nPc : Nat)
      (grp : List (Handle × Handle)) (ns : NestState),
    HT (fun st => OvlDec st fe ∧ EnvDec st fe ∧ AnchLs st us ∧ TblAnch st ns)
      (@nestFrameF2 RState T.I mode fe ctx fuel prog hi us ds nPc grp ns) (fun r st => TblAnch st r) :=
  ht_nestFrame_of T hRF hT mode fe ctx hGC fuel (ht_nestCtors T hRF hT mode fe ctx hGC false fuel)

include hRF hT hGC in
theorem ht_nestContNew (fuel : Nat) :
    ∀ (prog : List NestHole) (kb : Nat) (n us : Handle) (ds : List Handle) (nPc : Nat) (cty : Handle)
      (ns : NestState),
    HT (fun st => OvlDec st fe ∧ EnvDec st fe ∧ AnchLs st us ∧ TblAnch st ns)
      (@nestContNewF2 RState T.I mode fe ctx fuel prog kb n us ds nPc cty ns) (fun r st => TblAnch st r.2) :=
  ht_nestContNew_of T hRF hT mode fe ctx hGC fuel (ht_nestFrame T hRF hT mode fe ctx hGC fuel)

include hRF hT hGC in
theorem ht_nestContKey (fuel : Nat) :
    ∀ (prog : List NestHole) (kb : Nat) (n us : Handle) (ds : List Handle) (nPc : Nat) (cty : Handle)
      (ns : NestState),
    HT (fun st => OvlDec st fe ∧ EnvDec st fe ∧ AnchLs st us ∧ TblAnch st ns)
      (@nestContKeyF2 RState T.I mode fe ctx fuel prog kb n us ds nPc cty ns) (fun r st => TblAnch st r.2) :=
  ht_nestContKey_of T hRF hT mode fe ctx hGC fuel (ht_nestContNew T hRF hT mode fe ctx hGC fuel)

/-! ## The seeds and the root frame -/

include hRF hT hGC in
/-- **`nestSeedsF2` keeps the table anchored**: each seed's level list anchored at the entry. -/
theorem ht_nestSeeds : ∀ (seeds : List (NestKey × Nat)) (ns : NestState),
    HT (fun st => OvlDec st fe ∧ EnvDec st fe ∧ (∀ s ∈ seeds, AnchLs st s.1.lvls) ∧ TblAnch st ns)
      (@nestSeedsF2 RState T.I mode fe ctx seeds ns) (fun r st => TblAnch st r) := by
  have hK := ht_nestContKey T hRF hT mode fe ctx hGC
  have dK := NestWalk.dkx_nestContKey T hT mode fe ctx
  intro seeds
  induction seeds with
  | nil =>
    intro ns
    (first | rw [@nestSeedsF2.eq_1 RState T.I] | rw [@nestSeedsF2.eq_2 RState T.I] | rw [nestSeedsF2])
    htY
  | cons s seeds ih =>
    obtain ⟨key, nPc⟩ := s
    intro ns
    refine HT.conseq (P0 := fun st => (OvlDec st fe ∧ EnvDec st fe ∧ (∀ s ∈ seeds, AnchLs st s.1.lvls) ∧ TblAnch st ns) ∧
      AnchLs st key.lvls) ?_ ?_ (fun _ _ h => h)
    · (first | rw [@nestSeedsF2.eq_2 RState T.I] | rw [@nestSeedsF2.eq_1 RState T.I] | rw [nestSeedsF2])
      htY
    · intro st _ ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2, fun s hs => h3 s (List.mem_cons_of_mem _ hs), h4⟩, h3 _ List.mem_cons_self⟩

include hRF hT hGC in
/-- **`nestRootF2` keeps the table anchored**: the block's own levels anchored and every member constructor's
name decoding at the entry. -/
theorem ht_nestRoot (holes : List Handle) : ∀ (ctorss : List (List (CValH × Nat))) (ns : NestState)
      (outs : List (List (List NestFieldKind × Handle))),
    HT (fun st => OvlDec st fe ∧ EnvDec st fe ∧ AnchLs st ctx.lvls ∧ (∀ cs ∈ ctorss, ∀ c ∈ cs, Leaf.LiveNm st c.1.name) ∧ TblAnch st ns)
      (@nestRootF2 RState T.I mode fe ctx holes ctorss ns outs) (fun r st => TblAnch st r.2) := by
  have hC := ht_nestCtors T hRF hT mode fe ctx hGC true 0
  have dC := NestWalk.dkx_nestCtors T hT mode fe ctx true 0
  intro ctorss
  induction ctorss with
  | nil =>
    intro ns outs
    (first | rw [@nestRootF2.eq_1 RState T.I] | rw [@nestRootF2.eq_2 RState T.I] | rw [nestRootF2])
    htY
  | cons cs ctorss ih =>
    intro ns outs
    refine HT.conseq (P0 := fun st => (OvlDec st fe ∧ EnvDec st fe ∧ AnchLs st ctx.lvls ∧
      (∀ cs ∈ ctorss, ∀ c ∈ cs, Leaf.LiveNm st c.1.name) ∧ TblAnch st ns) ∧
      (∀ c ∈ cs, Leaf.LiveNm st c.1.name)) ?_ ?_ (fun _ _ h => h)
    · (first | rw [@nestRootF2.eq_2 RState T.I] | rw [@nestRootF2.eq_1 RState T.I] | rw [nestRootF2])
      htY
    · intro st _ ⟨h1, h2, h3, h4, h5⟩
      exact ⟨⟨h1, h2, h3, fun cs' hc => h4 cs' (List.mem_cons_of_mem _ hc), h5⟩, h4 _ List.mem_cons_self⟩

end Block

end Read

end ConLecheX86.F2.Prove.F11.ExtKeep.NestAnch
