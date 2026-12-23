import ConLecheX86.F2.Prove.F11.CcvEight158
import ConLecheX86.F2.Compose.Bridge.B13
import ConLecheX86.F2.Prove.F9.EnsureSort
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Compose.Bridge.CcvEight158b
import ConLecheX86.Hand.F2.Prove.F11.CcvBridgeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Arms
open_if_ns ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.F2.Prove.F9.Arms (CcvI HOK calleeNeed)

namespace ConLecheX86.F2.Compose.Bridge.CcvEight158b
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11 (sat_pure ent_pure_drop liveE_of_decodeE exists4_frame pure_elim_frame liftC_of_ok LiveN IbRoom)

open ConLecheX86.Compose.Bridge.CcvEight158b (liveN_of_liveL)

section Eight

variable [XHost] (T : TierI)

theorem ensureSortW_of_ensureSortC (K : ColdI T.core) (hlb : Store → Handle → Bool) (hf : CcvFactsR T K hlb)
    (cap : Nat) {d : Nat} {l : Int64}
    (h : (ConLecheX86.F2.Prove.F9.ESort.ensureSortC T.V T.K fuelTop).Meets d l) :
    (CcvI.ensureSortW (T.toCcvR K hlb hf cap)).Meets d l := by
  refine Contract.Meets.refine h ?_
  intro y t m R hargs hacc hsat
  obtain ⟨h14, h15, ⟨hrdi, hrsi, hlive⟩, hlo, hneed⟩ := hargs
  obtain ⟨hacc1, harea⟩ := hacc
  have hsat' : m ⊨ (⌜CcvQ T y.S y.B y.d y.σ.core y.g.1⌝ ∗ CcvCells T y.S y.B y.d y.g.1) ∗
      (memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ R) := by
    rw [← sepConj_assoc]
    exact hsat
  obtain ⟨hrep, hkacc, hφ, hroomOK, hroomAcc, hrt0⟩ := sat_pure hsat'
  refine ⟨⟨y.S, y.B, y.g.1.fe, y.g.1.x, y.σ.core, y.g.1.φ, false, y.lo, y.g.1.lim, ⟨y.a, 0⟩⟩,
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
    refine ⟨h14, h15, ⟨hrdi, ?_, liveE_of_decodeE hlive.2⟩, hrep, hφ, hφ, hlo, ?_⟩
    · show t.noMem.regs.rsi.toBitVec.toNat = 0
      rw [hrsi]; rfl
    · show y.lo.toNat + 16 ≤ t.noMem.regs.rsp.toBitVec.toNat
      have hn : y.lo.toNat + 2048 ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
      omega
  ·
    exact ⟨hkacc, trivial, harea⟩
  ·
    intro s
    refine exists4_frame fun v σ' x' φ' => ?_
    refine pure_elim_frame fun hp => ?_
    obtain ⟨hrun, hres, hrep', hgeo, hext, hφ', hext_pk⟩ := hp
    have hhs : x'.hs = y.g.1.x.hs := hgeo.2.2.2.1
    have hwf : σ'.store.WF := hrep'.1.wf
    obtain ⟨lv, hlv⟩ := Option.isSome_iff_exists.mp hres.2
    have hdec : (σ'.store.decodeL v).isSome := ConLecheX86.Link.decodeL_isSome_of_view hwf hlv
    have hrepat : RepAt T cap σ' := repAt_step T hrep hrep' hgeo.1 hlive.1.2
    have hmodel : T.I.ensureSort y.g.1.fe 0 y.a y.σ.core = .ok (v, σ') := by
      rw [T.ensureSort_eq]
      exact ConLecheX86.Compose.Bridge.B13.ensureSortK_of_H hrun
    have hgOK : CcvG.OK (T := T) ⟨y.g.1.fe, x', φ', y.g.1.lim, y.g.1.rt⟩ := by
      refine ⟨?_, ?_, y.g.2.2.2⟩
      · show HOK y.g.1.fe.wk x'.hs
        rw [hhs]; exact y.g.2.1
      · show x'.hs.length = 4096
        rw [hhs]; exact y.g.2.2.1
    refine Entails.sepExists_right v (Entails.sepExists_right
      ({ y.σ with core := σ' }, ⟨⟨y.g.1.fe, x', φ', y.g.1.lim, y.g.1.rt⟩, hgOK⟩) ?_)
    refine entails_trans ?_ (pure_intro
      ⟨liftC_of_ok hmodel, ⟨hres.1, ⟨liveN_of_liveL hres.2, hrepat⟩, hdec⟩,
       hext, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo, hφ', hext_pk, rfl, rfl, fun _ => hrepat⟩)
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
  ·
    intro _ _; trivial
  ·
    intro _ _ he; exact he

end Eight

end ConLecheX86.F2.Compose.Bridge.CcvEight158b

/-! Axiom guard of a theorem the CCV Grows class touched. -/
