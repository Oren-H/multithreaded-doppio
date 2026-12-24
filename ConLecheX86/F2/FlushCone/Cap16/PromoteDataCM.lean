import ConLecheX86.F2.FlushCone.Cap16.PromoteLawCM
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View (KeptW)
open ConLecheX86.Prove.View (oRuleB oRuleM oRuleS oLeqvB oLeqvM oLeqvS)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR fvW)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM CapPureM)
open ConLecheX86.Compose.OuterCap (CapG)
open ConLecheX86.F2.Prove.Cap16.Part119 (PromoData)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)
open ConLecheX86.Model.Layout (S_SCR_MARK S_TAPP_MARK S_TLAM_MARK S_TPI_MARK S_TGEN_MARK S_FLUSH_N S_SMALL
  S_ARENA_END)

namespace ConLecheX86.F2.Prove.Cap16.DataCM

variable [XHost]

def keptRestW (M : LMap) (S _B : BitVec 64) (k : KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ DCells S oRuleB oRuleM oRuleS k.rule ∗
    DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
    ((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk) ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ ConLecheX86.F2.Prove.View.irTailW S k

def capRest (S : BitVec 64) (g : CapG) : SepProp :=
  ((S + BitVec.ofNat 64 S_SCR_MARK) ↦₆₄ g.scrMark) ∗
    ((S + BitVec.ofNat 64 S_TAPP_MARK) ↦₆₄ g.tappMark) ∗ ((S + BitVec.ofNat 64 S_TLAM_MARK) ↦₆₄ g.tlamMark) ∗
    ((S + BitVec.ofNat 64 S_TPI_MARK) ↦₆₄ g.tpiMark) ∗ ((S + BitVec.ofNat 64 S_TGEN_MARK) ↦₆₄ g.tgenMark) ∗
    ((S + BitVec.ofNat 64 S_FLUSH_N) ↦₆₄ g.flushN) ∗ ((S + BitVec.ofNat 64 S_SMALL) ↦₆₄ g.small) ∗
    ((S + BitVec.ofNat 64 S_ARENA_END) ↦₆₄ g.arenaEnd)

section
variable (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

/-- **The rest of the view** after M2's cells and the promotion's five words. -/
def VPCM (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)) : SepProp :=
  ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗ keptRestW M S B g.w.kept ∗
    ConLecheX86.Prove.F7.FuelCell S g.phi ∗ ConLecheX86.Prove.F7.TowerCell S false ∗
    (ConLecheX86.F2.Compose.OuterAll.C16.theOuter F11 Front).cells S B s g.o.1 ∗
    ⌜CapPureM M Lw s g.o.2⌝ ∗ capRest S g.o.2 ∗
    ⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B s g⌝

def wOfCM (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)) (img2 : StoreImg2) (vi2 : StoreTImg)
    (e2 : EnvImg) (st2 : Store) : ConLecheX86.F2.Prove.View.WholeImg :=
  { g.w with img := img2, tv := vi2, env := e2 }

/-- **THE DATA at `theFlushCM`'s interface**, for a scan-mark reading `scan` (see the header: the view holds no
`S_ENV_SCAN` cell). -/
def dataCM (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat) :
    PromoData (ICM M F11 Front Lw L) where
  pl _ _ _ g := g.o.2.promoLimit.toNat
  fe _ _ s _ := fvW s
  e _ _ _ g := g.w.env
  ss := scan
  lim _ _ _ g := g.lim
  lr _ _ _ g := g.w.kept.lr
  VP := VPCM M F11 Front Lw
  after S B s g img2 vi2 e2 st2 rho :=
    (ConLecheX86.F2.Prove.Cap16.PartStep.afterSt s g.o.2.promoTop.toNat st2 rho,
      ConLecheX86.F2.Prove.Cap16.PartStep.afterG g (wOfCM M F11 Front Lw S B s g img2 vi2 e2 st2) st2.top)
  VQ S B s g := ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B s g ∧ CapPureM M Lw s g.o.2

/-- `step_cm`'s `hafter` at this data, by `rfl`. -/
theorem dataCM_after (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat) :
    ∀ S B s g img2 vi2 e2 st2 rho, (dataCM M F11 Front Lw L scan).after S B s g img2 vi2 e2 st2 rho =
      (ConLecheX86.F2.Prove.Cap16.PartStep.afterSt s g.o.2.promoTop.toNat st2 rho,
        ConLecheX86.F2.Prove.Cap16.PartStep.afterG g (wOfCM M F11 Front Lw S B s g img2 vi2 e2 st2) st2.top) :=
  fun _ _ _ _ _ _ _ _ _ => rfl

/-- `step_cm`'s `hfe` at this data, by `rfl`. -/
theorem dataCM_fe (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat) :
    ∀ S B s g, ((dataCM M F11 Front Lw L scan).fe S B s g).base = s.env :=
  fun _ _ _ _ => rfl

/-- **`PromoLaws.lim_ok` at this data**: the interface's floor fact is `lo + C_STACK_SLACK ≤ g.lim` (`LoOKW`), and
`C_STACK_SLACK` = `cStackSlack` = 331776. -/
theorem dataCM_lim_ok (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat) :
    ∀ S B s g lo, (ICM M F11 Front Lw L).LoOK g lo →
      lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ ((dataCM M F11 Front Lw L scan).lim S B s g).toNat :=
  fun _ _ _ _ _ h => h

/-- **The access facts `PromoLaws.acc` asks at this data**, from the view's access facts (`WholeAcc`, which the
view's pure cell `PureW` gives under `AccW`) and M2's pure part, for a rehash view whose images are the layout's
(`RV.img = g.w.img`, `RV.gen = g.w.tv.gen`, as `v_tab` forces at this view). The tables keep their bases and sizes
(`TablesCut.base_*`) and the arena its length (`ArenaCut.len`), so the facts carry over (`StoreAcc.of_geom`). -/
theorem acc_core {F : ConLecheX86.Prove.F9.Flush.FlushI (ICM M F11 Front Lw L)}
    {W : ConLecheX86.Cap16.BvarSweep.BvarView (ICM M F11 Front Lw L)}
    {RV : ConLecheX86.F2.Flush.Rehash.RehashView2 (ICM M F11 Front Lw L) F W}
    {S B : BitVec 64} {s : St L2} {g : DG (theOuterCM F11 Front M Lw)} {img' : StoreImg2} {g' : GenImg}
    (himg : RV.img S B s g = g.w.img) (hgen : RV.gen S B s g = g.w.tv.gen) (hbv : W.bv S B s g = g.w.tv.bv)
    (hacc : ConLecheX86.F2.Prove.View.WholeM.WholeAcc M S B g.w)
    (h4 : ConLecheX86.F2.Prove.Cap16.Part119.M2Pure W RV S B s g img' g') :
    StoreAcc2 B S img' ∧ BvarAcc (ConLecheX86.Cap16.BvarSweep.sweepScr (W.bv S B s g) (W.scr S B s g).toNat) ∧
      GenAcc g' ∧ EnvAcc g.w.env := by
  have hS : StoreAcc2 B S (RV.img S B s g) := himg ▸ hacc.1
  have hB0 : BvarAcc g.w.tv.bv := hacc.2.1.1
  have hB : BvarAcc (ConLecheX86.Cap16.BvarSweep.sweepScr (W.bv S B s g) (W.scr S B s g).toNat) := by
    unfold BvarAcc at hB0 ⊢
    rw [ConLecheX86.Cap16.BvarSweep.sweepScr_base, hbv]
    exact hB0
  have hG0 : GenAcc g.w.tv.gen := hacc.2.1.2
  have hG : GenAcc (RV.gen S B s g) := hgen ▸ hG0
  have hE : EnvAcc g.w.env := hacc.2.2.1
  obtain ⟨hT, hA, -⟩ := h4
  refine ⟨StoreAcc2.of_geom hS hA.len ⟨hT.base_app.1, hT.base_app.2, hT.base_lam.1, hT.base_lam.2, hT.base_pi.1,
    hT.base_pi.2⟩ hT.keep, hB, ?_, hE⟩
  show GenAcc g'
  unfold GenAcc GenImg.n at hG ⊢
  rw [hT.base_gen.1, hT.base_gen.2]
  exact hG

/-- **`PromoLaws.vq` at this data**: the rest holds the view's two pure cells. -/
theorem dataCM_vq (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat) :
    ∀ S B s g, (dataCM M F11 Front Lw L scan).VP S B s g ⊢ ⌜(dataCM M F11 Front Lw L scan).VQ S B s g⌝ ∗ anyHeap := by
  intro S B s g
  show VPCM M F11 Front Lw S B s g ⊢
    ⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B s g ∧ CapPureM M Lw s g.o.2⌝ ∗ anyHeap
  have e : VPCM M F11 Front Lw S B s g =
      (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B s g⌝ ∗ (⌜CapPureM M Lw s g.o.2⌝ ∗
        (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗ keptRestW M S B g.w.kept ∗
          ConLecheX86.Prove.F7.FuelCell S g.phi ∗ ConLecheX86.Prove.F7.TowerCell S false ∗
          (ConLecheX86.F2.Compose.OuterAll.C16.theOuter F11 Front).cells S B s g.o.1 ∗ capRest S g.o.2))) := by
    unfold VPCM
    ac_rfl
  rw [e, pure_sepConj_pure_assoc]
  exact sepConj_mono_right (entails_anyHeap _)

theorem dataCM_acc (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    {F : ConLecheX86.Prove.F9.Flush.FlushI (ICM M F11 Front Lw L)}
    {W : ConLecheX86.Cap16.BvarSweep.BvarView (ICM M F11 Front Lw L)}
    {RV : ConLecheX86.F2.Flush.Rehash.RehashView2 (ICM M F11 Front Lw L) F W}
    (hRV : ∀ S B s g, RV.img S B s g = g.w.img ∧ RV.gen S B s g = g.w.tv.gen)
    (hW : ∀ S B s g, W.bv S B s g = g.w.tv.bv) :
    ∀ S B d s g img' g', ConLecheX86.F2.Prove.Cap16.Part119.M2Pure W RV S B s g img' g' →
      ConLecheX86.Prove.F9.Decl.AccD (ICM M F11 Front Lw L) S B d → (dataCM M F11 Front Lw L scan).VQ S B s g →
      StoreAcc2 B S img' ∧ BvarAcc (ConLecheX86.Cap16.BvarSweep.sweepScr (W.bv S B s g) (W.scr S B s g).toNat) ∧
        GenAcc g' ∧ EnvAcc ((dataCM M F11 Front Lw L scan).e S B s g) := by
  intro S B d s g img' g' h4 hA hq
  exact acc_core M F11 Front Lw L (hRV S B s g).1 (hRV S B s g).2 (hW S B s g) (hq.1.2.1 hA.1) h4

end

end ConLecheX86.F2.Prove.Cap16.DataCM
