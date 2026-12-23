import ConLecheX86.F2.Prove.F11.CcvBridge
import ConLecheX86.F2.Prove.F11.StreamRecsEC
import ConLecheX86.F2.Prove.F9.CheckConstantVal
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.CcvTier
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F11.CcvBridgeR
import ConLecheX86.Hand.F2.Prove.F9.CcvTierR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt MemRd)
open ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack)
open ConLecheX86.F2.Prove.F9.Arms (CcvI HOK NFlagOK ccvNeed CcvArgs)

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

variable (T : TierI)

section E

variable [XHost]

noncomputable def TierI.toCcvE (K : ColdI T.core) (hlb : Store → Handle → Bool) (hf : CcvFactsR T K hlb) (cap : Nat) : CcvI :=
  { T.toCcvR K hlb hf cap with
    Grows := fun σ (g : CcvGT T) σ' (g' : CcvGT T) =>
      (T.toCcvR K hlb hf cap).Grows σ g σ' g' ∧ g'.1.x.env = g.1.x.env
    grows_refl := fun σ g => ⟨(T.toCcvR K hlb hf cap).grows_refl σ g, rfl⟩
    grows_trans := fun h1 h2 => ⟨(T.toCcvR K hlb hf cap).grows_trans h1.1 h2.1, h2.2.trans h1.2⟩
    live_grows := fun hg hl => (T.toCcvR K hlb hf cap).live_grows hg.1 hl
    dec_grows := fun hg hd => (T.toCcvR K hlb hf cap).dec_grows hg.1 hd
    lo_grows := fun σ g σ' g' lo hg hlo => (T.toCcvR K hlb hf cap).lo_grows σ g σ' g' lo hg.1 hlo
    fv_core := fun σ g c g' hg => (T.toCcvR K hlb hf cap).fv_core σ g c g' hg.1 }

theorem ccvEC_of_W (K : ColdI T.core) (hlb : Store → Handle → Bool) (hf : CcvFactsR T K hlb) {nc d : Nat}
    {l : Int64} (hnc : ccvNeed ≤ nc) (h : ∀ cap, (ConLecheX86.F2.Prove.F9.Arms.CcvI.ccvWR (T.toCcvE K hlb hf cap)).Meets d l) :
    (ConLecheX86.F2.Prove.F11.StreamRecs.EC.ccvEC T nc).Meets d l := by
  intro y R ra t hcall hargs hacc hstk
  let c2 : Contract (IArgs T CcvA) :=
    { ConLecheX86.F2.Prove.F11.StreamRecs.EC.ccvEC T nc with
      args := fun a t => (ConLecheX86.F2.Prove.F11.StreamRecs.EC.ccvEC T nc).args a t ∧ a.x.img.us.length = y.x.img.us.length }
  have hc2 : c2.Meets d l := by
    refine Contract.Meets.refine (h y.x.img.us.length) ?_
    intro a t m R hargs hacc _
    obtain ⟨⟨⟨h14, h15, ⟨hrdi, hrsi, hrdx, hrcx, hLps, hcvl, htop, hnmd, hlpsd⟩, hrep, hφ, hslack, hneed, hroom⟩, -⟩,
      hlen⟩ := hargs
    obtain ⟨hka, hra, hxa, hsa⟩ := hacc
    have hok := hf.hok _ _ _ hrep.2.2.2.1
    have hrepat : RepAt T y.x.img.us.length a.σ := ⟨a.fe, a.x, hrep, hlen⟩
    let g : CcvGT T := ⟨⟨a.fe, a.x, a.φ, a.lim, a.rt⟩, hok.2, hok.1, hf.wkflag _ _ _ hrep.2.2.2.1⟩
    have hq : CcvQ T a.S a.B (ccvDOf T a) a.σ g.1 :=
      ⟨hrep, hka, hφ, hroom, hra, Nat.le_refl _⟩
    refine ⟨⟨a.S, a.B, ccvDOf T a, ccvSOf T a, g, a.lo, ⟨a.a.cv, a.a.L, a.a.aO, a.a.aR, a.a.aS⟩⟩, emp,
      ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
    ·
      show KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗ a.a.b.cells ∗
          memRegion a.lo (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat) ⊢
        (CcvW T a.S a.B (ccvDOf T a) a.σ g.1 ∗ memRegion a.lo (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ emp
      rw [sepConj_emp]
      unfold CcvW
      rw [sepConj_assoc]
      refine entails_trans ?_ (pure_intro hq)
      unfold CcvCells
      show _ ⊢ (KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗ a.a.b.cells ∗
        memRegion a.rt (a.rt.toNat - a.rt.toNat)) ∗ memRegion a.lo (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat)
      rw [Nat.sub_self, memRegion_zero, sepConj_emp]
      xent
    ·
      have hdec : (a.σ.store.decodeE a.a.cv.type).isSome := by
        have hv : (a.σ.store.viewE? a.a.cv.type).isSome := hcvl.2
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hv
        exact ConLecheX86.Link.decodeE_isSome_of_view hrep.1.wf hv
      refine ⟨h14, h15, ⟨hrdi, hrsi, hrdx, hrcx, ⟨hLps, htop⟩, ⟨⟨⟨hcvl.1, hrepat⟩, nameNode_of_decodeN hnmd⟩,
        ⟨⟨liveN_of_liveE hcvl.2, hrepat⟩, hdec⟩⟩, ccv_decNs_isSome _ hlpsd⟩, hslack, ?_⟩
      have hneed' : a.lo.toNat + nc ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
      show a.lo.toNat + ccvNeed ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
    ·
      refine ⟨⟨?_, ?_, hxa⟩, hsa⟩
      · have := RdOK.of_wr hka.1.2.1
        rwa [hlen] at this
      · have := hka.2.2.2.1
        rwa [hok.1] at this
    ·
      intro s
      rw [sepConj_emp]
      refine sepExists_elim fun v => sepExists_elim fun p => pure_elim fun ⟨hmx, _, hg⟩ => ?_
      show CcvW T a.S a.B (ccvDOf T a) p.1.core p.2.1 ∗ _ ⊢ _
      unfold CcvW
      rw [sepConj_assoc]
      refine pure_elim fun hq' => ?_
      have hfe : p.2.1.fe = a.fe := hg.1.2.2.2.2.1
      have hlim : p.2.1.lim = a.lim := hg.1.2.2.2.2.2.1
      have henv : p.2.1.x.env = a.x.env := hg.2
      have hm' : T.I.checkConstantVal a.fe a.a.cv a.a.aO a.a.aR a.a.aS a.σ = .ok (v, p.1.core) := by
        rw [hf.ccv]; exact liftC_ok hmx
      refine Entails.sepExists_right v (Entails.sepExists_right p.1.core (Entails.sepExists_right p.2.1.x
        (Entails.sepExists_right p.2.1.φ (Entails.sepExists_right p.2.1.rt ?_))))
      refine entails_trans ?_ (pure_intro ⟨⟨hm', trivial, hfe ▸ hq'.1, hg.1.2.1, hq'.2.1, hg.1.1, hg.1.2.2.1,
        hg.1.2.2.2.1, hq'.2.2.2.2.2, hq'.2.2.2.1⟩, henv⟩)
      unfold CcvCells
      rw [hlim]
      show (KCells T.V a.S a.B p.2.1.x ∗ KnotWords a.S a.lim p.2.1.φ false ∗ IbRoom a.S a.rb p.2.1.rt a.rl ∗
          a.a.b.cells ∗ memRegion a.rt (p.2.1.rt.toNat - a.rt.toNat)) ∗
          memRegion a.lo (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat) ⊢
        KCells T.V a.S a.B p.2.1.x ∗ KnotWords a.S a.lim p.2.1.φ false ∗ IbRoom a.S a.rb p.2.1.rt a.rl ∗
          a.a.b.cells ∗ memRegion a.rt (p.2.1.rt.toNat - a.rt.toNat) ∗
          memRegion a.lo (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat)
      xent
  exact hc2 y R ra t hcall ⟨hargs, rfl⟩ hacc hstk

theorem ccvEC_meets (K : ColdI T.core) (hlb : Store → Handle → Bool) (hf : CcvFactsR T K hlb) {nc : Nat}
    (hnc : ccvNeed ≤ nc) {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.check_constant_val k)
    (hF : ∀ cap, (ConLecheX86.F2.Prove.F9.Arms.CcvI.envFindW (T.toCcvE K hlb hf cap)).Meets 0 (Kraken.Labels.label! "env_find"))
    (hLS : ∀ cap, (ConLecheX86.F2.Prove.F9.Arms.CcvI.litShapeW (T.toCcvE K hlb hf cap)).Meets 0 (Kraken.Labels.label! "lit_shape_ok"))
    (hND : ∀ cap, (ConLecheX86.F2.Prove.F9.Arms.CcvI.lpsNodupW (T.toCcvE K hlb hf cap)).Meets 0 (Kraken.Labels.label! "lps_nodup"))
    (hH : ∀ cap, (ConLecheX86.F2.Prove.F9.Arms.CcvI.hlbW (T.toCcvE K hlb hf cap)).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hA : ∀ cap, (ConLecheX86.F2.Prove.F9.Arms.CcvI.allLPW (T.toCcvE K hlb hf cap)).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hR : ∀ cap, (ConLecheX86.F2.Prove.F9.Arms.CcvI.resolveWR (T.toCcvE K hlb hf cap)).Meets 0 (Kraken.Labels.label! "cv_resolve"))
    (hI : ∀ cap, (ConLecheX86.F2.Prove.F9.Arms.CcvI.inferW (T.toCcvE K hlb hf cap)).Meets 0 (Kraken.Labels.label! "infer"))
    (hE : ∀ cap, (ConLecheX86.F2.Prove.F9.Arms.CcvI.ensureSortW (T.toCcvE K hlb hf cap)).Meets 0 (Kraken.Labels.label! "ensure_sort")) :
    (ConLecheX86.F2.Prove.F11.StreamRecs.EC.ccvEC T nc).Meets 0 (Kraken.Labels.label! "check_constant_val") :=
  ccvEC_of_W T K hlb hf hnc fun cap =>
    F2.Prove.F9.Arms.CheckConstantVal.check_constant_val_meets (T.toCcvE K hlb hf cap) hk (hF cap)
      (hLS cap) (hND cap) (hH cap) (hA cap) (hR cap) (hI cap) (hE cap)

end E

end ConLecheX86.F2.Prove.F11
