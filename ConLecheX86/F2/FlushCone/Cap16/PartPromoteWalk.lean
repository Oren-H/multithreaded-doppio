import ConLecheX86.F2.FlushCone.Cap16.PromoteInstB
import ConLecheX86.F2.Flush.PromoteWalk

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells)
open ConLecheX86.Prove.F5c (WalkCells)
open ConLecheX86.Prove.F9.Decl (Iface AccD)
open ConLecheX86.Prove.F9.Flush (FlushI LArgs Parts partC StageV)
open ConLecheX86.Prove.Walk (aWords StampsLe)
open ConLecheX86.Cap16.BvarSweep (BvarView BvarOKBelow sweepScr)

namespace ConLecheX86.F2.Prove.Cap16.Part119
open ConLecheX86.F2.Flush.Promote ConLecheX86.F2.Flush.Rehash

open ConLecheX86.Prove.Cap16

variable [XHost] {I : Iface}

/-- **Where the walk area stands in the promotion's rest**, for the step relation `promote`: the area's words in a
layout, the layout with other words, and what does not read them. -/
structure WalkPart (F : FlushI I) (W : BvarView I) (RV : RehashView2 I F W) (D : PromoData I)
    (promote : I.P.St → I.G → I.P.St → I.G → Prop) where
  gen : I.G → BitVec 32
  wb : I.G → BitVec 64
  aws : I.G → List (BitVec 64)
  /-- The layout with another generation and other words in the area. -/
  bump : I.G → BitVec 32 → List (BitVec 64) → I.G
  /-- The rest without the area. -/
  VPr : BitVec 64 → BitVec 64 → I.P.St → I.G → SepProp
  vp : ∀ S B s g, D.VP S B s g = WalkCells S (gen g) (wb g) (aws g) ∗ VPr S B s g
  vp_bump : ∀ S B s g gen' aws', D.VQ S B s g → aws'.length = aWords → StampsLe gen' aws' →
    WalkCells S gen' (wb g) aws' ∗ VPr S B s g ⊢ D.VP S B s (bump g gen' aws')
  ok : ∀ s g, I.Inv s g → (aws g).length = aWords ∧ StampsLe (gen g) (aws g)
  acc : ∀ S B d s g, I.Inv s g → AccD I S B d → D.VQ S B s g →
    WrOK (wb g) (8 * aWords) ∧ (wb g).toNat + 8 * aWords ≤ 2 ^ 64
  tiled : ∀ s g gen' aws', F.Tiled s g → F.Tiled s (bump g gen' aws')
  inv : ∀ s g gen' aws', aws'.length = aWords → StampsLe gen' aws' → I.Inv s g → I.Inv s (bump g gen' aws')
  vq : ∀ S B s g gen' aws', aws'.length = aWords → StampsLe gen' aws' → D.VQ S B s g → D.VQ S B s (bump g gen' aws')
  lo : ∀ g gen' aws' lo, I.LoOK g lo → I.LoOK (bump g gen' aws') lo
  scr : ∀ S B s g gen' aws', W.scr S B s (bump g gen' aws') = W.scr S B s g
  bv : ∀ S B s g gen' aws', W.bv S B s (bump g gen' aws') = W.bv S B s g
  pure : ∀ S B s g gen' aws' img' g', M2Pure W RV S B s g img' g' → M2Pure W RV S B s (bump g gen' aws') img' g'
  ghost_eq : ∀ S B s g gen' aws' img' g' lo,
    ghost W RV D S B s (bump g gen' aws') img' g' lo = ghost W RV D S B s g img' g' lo
  step : ∀ s g gen' aws' s' g', promote s (bump g gen' aws') s' g' → promote s g s' g'

variable {F : FlushI I} {W : BvarView I} {RV : RehashView2 I F W} {D : PromoData I}

theorem callees_promote_M2W {Q : Parts I F} (L : PromoLaws F W RV D Q.promote) (K : WalkPart F W RV D Q.promote)
    (hM2 : Q.M2 = M2_2 F W RV) (hM3 : Q.M3 = M3 W RV D Q.promote) (h : CapPromoteMeetsW PV) :
    (partC I Q.M2 Q.M3 Q.promote).Meets 0 (Kraken.Labels.label! "cap_promote") := by
  let B := bridgeM2 L hM2 hM3
  have hc : ({ partC I Q.M2 Q.M3 Q.promote with
      pre := fun y t => ∃∗ w, B.P2 y.S y.B y.d y.s y.g w ∗ ConLecheX86.Prove.F9.Decl.StackCells y.lo t } :
        Contract (LArgs I)).Meets 0 (Kraken.Labels.label! "cap_promote") := by
    refine meets_of_pre_sepExists'
      (fun w y t => B.P2 y.S y.B y.d y.s y.g w ∗ ConLecheX86.Prove.F9.Decl.StackCells y.lo t)
      (fun _ _ => rfl) (fun w => ?_)
    refine Contract.Meets.refine h (fun y t0 m R hargs hacc hsat => ?_)
    generalize t0.noMem = t at hargs hacc hsat ⊢
    have hsat' : m ⊨ (P2 F W RV y.S y.B y.d y.s y.g w ∗ ConLecheX86.Prove.F9.Decl.StackCells y.lo t) ∗ R := hsat
    obtain ⟨h1, h2, h3, h4⟩ := p2_pure hsat'
    have hvq := vq_of_sat L hsat'
    obtain ⟨hS, hB, hLo, hroom⟩ := hargs
    have hargs : (partC I Q.M2 Q.M3 Q.promote).args y t := ⟨hS, hB, hLo, hroom⟩
    obtain ⟨hwr, hwb⟩ := K.acc y.S y.B y.d y.s y.g h2 hacc.1 hvq
    obtain ⟨hlen, hst⟩ := K.ok y.s y.g h2
    refine ⟨⟨B.gh y t w, K.gen y.g, K.wb y.g, K.aws y.g⟩, DeclCells y.S y.d ∗ K.VPr y.S y.B y.s y.g, ?_,
      ⟨B.args_ok y t w m R hsat hargs hacc, hlen, hst, hwb⟩,
      ⟨B.acc_ok y t w m R hsat hargs hacc, hwr⟩, fun s => ?_, fun _ _ => trivial, fun _ _ he => he⟩
    · refine Entails.trans (B.pre_split y t w hargs) ?_
      show (capPromoteC2 PV).pre (B.gh y t w) t ∗ frame D y.S y.B y.d y.s y.g ⊢ _
      show _ ⊢ ((capPromoteC2 PV).pre (B.gh y t w) t ∗
        WalkCells t.regs.r14.toBitVec (K.gen y.g) (K.wb y.g) (K.aws y.g)) ∗ (DeclCells y.S y.d ∗ K.VPr y.S y.B y.s y.g)
      rw [hS]
      unfold frame
      rw [K.vp]
      generalize (capPromoteC2 PV).pre (B.gh y t w) t = X
      exact Entails.of_eq (by ac_rfl)
    · simp only [capPromoteWC, sepExists_sepConj, sepConj_sepExists]
      refine sepExists_elim fun gen' => sepExists_elim fun aws' => ?_
      have e : ((capPromoteC2 PV).post (B.gh y t w) t s ∗
          ⌜aws'.length = aWords ∧ StampsLe gen' aws'⌝ ∗ WalkCells t.regs.r14.toBitVec gen' (K.wb y.g) aws') ∗
          (DeclCells y.S y.d ∗ K.VPr y.S y.B y.s y.g) =
        ⌜aws'.length = aWords ∧ StampsLe gen' aws'⌝ ∗ ((capPromoteC2 PV).post (B.gh y t w) t s ∗
          (DeclCells y.S y.d ∗ (WalkCells t.regs.r14.toBitVec gen' (K.wb y.g) aws' ∗ K.VPr y.S y.B y.s y.g))) := by
        ac_rfl
      rw [e]
      refine Entails.pure_left fun ⟨hlen', hst'⟩ => ?_
      rw [hS]
      refine Entails.trans (sepConj_mono_right (sepConj_mono_right
        (K.vp_bump y.S y.B y.s y.g gen' aws' hvq hlen' hst'))) ?_
      show (capPromoteC2 PV).post (ghost W RV D y.S y.B y.s y.g w.1 w.2 y.lo) t s ∗
        frame D y.S y.B y.d y.s (K.bump y.g gen' aws') ⊢ _
      rw [← K.ghost_eq y.S y.B y.s y.g gen' aws' w.1 w.2 y.lo]
      simp only [capPromoteC2, partC, sepExists_sepConj]
      refine sepExists_elim fun img2 => sepExists_elim fun vi2 => sepExists_elim fun e2 =>
        sepExists_elim fun st2 => sepExists_elim fun rho => sepExists_elim fun sus => ?_
      rw [sepConj_assoc]
      refine Entails.pure_left fun ⟨hsus, hΦ⟩ => ?_
      have hP : PostPure y.S (ghost W RV D y.S y.B y.s (K.bump y.g gen' aws') w.1 w.2 y.lo) img2 vi2 e2 st2 rho := by
        rw [hS] at hΦ
        obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, f1, f2, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29⟩ := hΦ
        exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, f1, f2⟩
      have h1' := K.tiled y.s y.g gen' aws' h1
      have h2' := K.inv y.s y.g gen' aws' hlen' hst' h2
      have h4' := K.pure y.S y.B y.s y.g gen' aws' _ _ h4
      have h3' : BvarOKBelow (W.store y.s)
          (sweepScr (W.bv y.S y.B y.s (K.bump y.g gen' aws')) (W.scr y.S y.B y.s (K.bump y.g gen' aws')).toNat)
          (W.scr y.S y.B y.s (K.bump y.g gen' aws')).toNat := by rw [K.scr, K.bv]; exact h3
      obtain ⟨hp, hlo⟩ := L.step y.S y.B y.s (K.bump y.g gen' aws') w.1 w.2 y.lo img2 vi2 e2 st2 rho h1' h2' h3' h4'
        (K.lo y.g gen' aws' y.lo hLo) hP
      obtain ⟨p, hpd⟩ : ∃ p, D.after y.S y.B y.s (K.bump y.g gen' aws') img2 vi2 e2 st2 rho = p := ⟨_, rfl⟩
      rw [hpd] at hp hlo
      refine Entails.trans ?_ (sepExists_intro p)
      rw [pure_sepConj_of_true ⟨K.step _ _ _ _ _ _ hp, hlo⟩, hM3]
      have hE : PostCells y.S y.B (ghost W RV D y.S y.B y.s (K.bump y.g gen' aws') w.1 w.2 y.lo) img2 vi2 e2 st2 sus ∗
          frame D y.S y.B y.d y.s (K.bump y.g gen' aws') ⊢ M3 W RV D Q.promote y.S y.B y.d p.1 p.2 := by
        unfold M3
        refine Entails.trans ?_ (sepExists_intro y.s)
        refine Entails.trans ?_ (sepExists_intro (K.bump y.g gen' aws'))
        refine Entails.trans ?_ (sepExists_intro w.1)
        refine Entails.trans ?_ (sepExists_intro w.2)
        refine Entails.trans ?_ (sepExists_intro y.lo)
        refine Entails.trans ?_ (sepExists_intro img2)
        refine Entails.trans ?_ (sepExists_intro vi2)
        refine Entails.trans ?_ (sepExists_intro e2)
        refine Entails.trans ?_ (sepExists_intro st2)
        refine Entails.trans ?_ (sepExists_intro rho)
        refine Entails.trans ?_ (sepExists_intro sus)
        rw [pure_sepConj_of_true ⟨hp, hpd.symm, h1', h2', h4', hP, K.vq y.S y.B y.s y.g gen' aws' hlen' hst' hvq, hsus⟩]
        exact Entails.refl _
      refine Entails.trans ?_ (sepConj_mono_left hE)
      simp only [PostCells, ghost, hS, hB, stack_eq]
      exact Entails.of_eq (by ac_rfl)
  refine Contract.Meets.refine hc (fun y t _m _R hargs hacc _hsat =>
    ⟨y, emp, ?_, hargs, hacc, fun s => ?_, fun _ _ => trivial, fun _ _ he => he⟩)
  · show Q.M2 y.S y.B y.d y.s y.g ∗ ConLecheX86.Prove.F9.Decl.StackCells y.lo t.noMem ⊢
      (∃∗ w, B.P2 y.S y.B y.d y.s y.g w ∗ ConLecheX86.Prove.F9.Decl.StackCells y.lo t.noMem) ∗ emp
    rw [sepConj_emp, ← sepExists_sepConj]
    exact sepConj_mono_left (B.m2 _ _ _ _ _)
  · rw [sepConj_emp]
    exact Entails.refl _

end ConLecheX86.F2.Prove.Cap16.Part119
