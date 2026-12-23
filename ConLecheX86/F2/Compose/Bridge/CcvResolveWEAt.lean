import ConLecheX86.F2.Prove.F11.CcvBridgeE
import ConLecheX86.F2.Prove.F11.CcvEight158
import ConLecheX86.F2.Prove.F9.CcvTier
import ConLecheX86.F2.Prove.F9.ResolveC
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ResolveCR
import ConLecheX86.Hand.F2.Prove.F11.CcvBridgeR
import ConLecheX86.Hand.F2.Prove.F9.CcvTierR
import ConLecheX86.Hand.Model.ResolveMark

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.F2.Compose.Bridge.CcvResolveWEAt
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (KnotWords)
open ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11 (IbRoom CcvD sat_pure ent_pure_drop liveE_of_decodeE exists4_frame pure_elim_frame
  liftC_of_ok)
open ConLecheX86.F2.Prove.F9.Arms (CcvI HOK)
open ConLecheX86.Model.Arms (liftC resolveAt resolveAtR)

variable [XHost] (T : TierI)

theorem resolveWE_of_cvResolveDC_at (K : ColdI T.core) (hlb : Store → Handle → Bool) (hf : CcvFactsR T K hlb)
    (cap : Nat) {nd : Nat} {l : Int64}
    (hndle : nd ≤ ConLecheX86.F2.Prove.F9.Arms.calleeNeed)
    (hsorry : ∀ (fe : EnvV) (x : F2.Prove.F7.KImg T.V) (s : RState),
      F2.Prove.F7.KRep T.V fe x s → ConLecheX86.Prove.F9.Uc.SorryLive s.store fe.wk)
    (hmeqAt : ∀ (fe : EnvV) (x : F2.Prove.F7.KImg T.V) (s : RState) (e : ConLecheX86.Model.Handle),
      F2.Prove.F7.KRep T.V fe x s → (s.store.decodeE e).isSome →
      ConLecheX86.F2.Prove.F9.Resolve.cvResolveKR T fe e s
        = resolveAtR T.core K fe e s)
    (h : (ConLecheX86.F2.Prove.F9.Resolve.cvResolveDCR T nd).Meets 0 l) :
    (CcvI.resolveWR (T.toCcvE K hlb hf cap)).Meets 0 l := by
  refine Contract.Meets.refine h ?_
  intro y t m R hargs hacc hsat
  obtain ⟨h14, h15, ⟨hrdi, hlive⟩, hlo, hneed⟩ := hargs
  obtain ⟨hacc1, harea⟩ := hacc
  have hsat' : m ⊨ (⌜CcvQ T y.S y.B y.d y.σ.core y.g.1⌝ ∗ CcvCells T y.S y.B y.d y.g.1) ∗
      (memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ R) := by
    rw [← sepConj_assoc]
    exact hsat
  obtain ⟨hrep, hkacc, hφ, hroomOK, hroomAcc, hrt0⟩ := sat_pure hsat'
  refine ⟨⟨y.S, y.B, y.g.1.fe, y.g.1.x, y.σ.core, y.g.1.φ, false, y.lo, y.g.1.lim, ⟨y.a⟩⟩,
    IbRoom y.S y.d.rb y.g.1.rt y.d.rl ∗ y.d.b.cells ∗
      memRegion y.d.rt0 (y.g.1.rt.toNat - y.d.rt0.toNat), ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    show (⌜CcvQ T y.S y.B y.d y.σ.core y.g.1⌝ ∗ CcvCells T y.S y.B y.d y.g.1) ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢
      (KCells T.V y.S y.B y.g.1.x ∗ KnotWords y.S y.g.1.lim y.g.1.φ false ∗ emp ∗
          memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗
        (IbRoom y.S y.d.rb y.g.1.rt y.d.rl ∗ y.d.b.cells ∗
          memRegion y.d.rt0 (y.g.1.rt.toNat - y.d.rt0.toNat))
    refine entails_trans ent_pure_drop ?_
    unfold CcvCells
    rw [emp_sepConj]
    xent
  ·
    refine ⟨⟨h14, h15, ⟨hrdi, liveE_of_decodeE hlive.2⟩, hrep, hφ, hφ, hlo, ?_⟩, hsorry _ _ _ hrep⟩
    show y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat
    have : y.lo.toNat + ConLecheX86.F2.Prove.F9.Arms.calleeNeed ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
    omega
  · exact ⟨hkacc, trivial, harea⟩
  · intro s
    refine exists4_frame fun v σ' x' φ' => ?_
    refine pure_elim_frame fun hp => ?_
    obtain ⟨hrun, -, hrep', hgeo, hext, hφ', hext_pk⟩ := hp
    have hhs : x'.hs = y.g.1.x.hs := hgeo.2.2.2.1
    have hrepat : RepAt T cap σ' := repAt_step T hrep hrep' hgeo.1 hlive.1.2
    have hmodel : liftC T.core (resolveAtR T.core K y.g.1.fe y.a) y.σ
        = .ok (v, ({ y.σ with core := σ' } : ConLecheX86.Model.DS T.core)) := by
      refine liftC_of_ok ?_
      rw [← hmeqAt _ _ _ y.a hrep hlive.2]
      exact hrun
    have hgOK : CcvG.OK (T := T) ⟨y.g.1.fe, x', φ', y.g.1.lim, y.g.1.rt⟩ := by
      refine ⟨?_, ?_, y.g.2.2.2⟩
      · show HOK y.g.1.fe.wk x'.hs
        rw [hhs]; exact y.g.2.1
      · show x'.hs.length = 4096
        rw [hhs]; exact y.g.2.2.1
    refine Entails.sepExists_right v (Entails.sepExists_right
      ({ y.σ with core := σ' }, ⟨⟨y.g.1.fe, x', φ', y.g.1.lim, y.g.1.rt⟩, hgOK⟩) ?_)
    refine entails_trans ?_ (pure_intro
      ⟨hmodel, trivial, ⟨hext, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo, hφ', hext_pk, rfl, rfl, fun _ => hrepat⟩,
        hgeo.2.2.1⟩)
    show (KCells T.V y.S y.B x' ∗ KnotWords y.S y.g.1.lim φ' false ∗ emp ∗
          memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗
        (IbRoom y.S y.d.rb y.g.1.rt y.d.rl ∗ y.d.b.cells ∗
          memRegion y.d.rt0 (y.g.1.rt.toNat - y.d.rt0.toNat)) ⊢
      (⌜CcvQ T y.S y.B y.d σ' ⟨y.g.1.fe, x', φ', y.g.1.lim, y.g.1.rt⟩⌝ ∗
          CcvCells T y.S y.B y.d ⟨y.g.1.fe, x', φ', y.g.1.lim, y.g.1.rt⟩) ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)
    rw [sepConj_assoc (⌜CcvQ T y.S y.B y.d σ' ⟨y.g.1.fe, x', φ', y.g.1.lim, y.g.1.rt⟩⌝)
      (CcvCells T y.S y.B y.d ⟨y.g.1.fe, x', φ', y.g.1.lim, y.g.1.rt⟩)
      (memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat))]
    refine entails_trans ?_ (pure_intro (show
        CcvQ T y.S y.B y.d σ' ⟨y.g.1.fe, x', φ', y.g.1.lim, y.g.1.rt⟩ from
      ⟨hrep', hkacc.of_geom hgeo, Nat.le_trans hφ' hφ, hroomOK, hroomAcc, hrt0⟩))
    unfold CcvCells
    rw [emp_sepConj]
    xent
  · intro _ _; trivial
  ·
    intro _ _ he; exact he

end ConLecheX86.F2.Compose.Bridge.CcvResolveWEAt
