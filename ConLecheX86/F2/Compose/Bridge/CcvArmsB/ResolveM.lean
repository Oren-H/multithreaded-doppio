import ConLecheX86.F2.Compose.Bridge.CcvArmsB.Resolve
import ConLecheX86.F2.Compose.Bridge.KeptLit
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Prove.F9.UcTopSpec
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.UcLinkWhole
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSort
import ConLecheX86.F2.Prove.View.Laws.PutLaws
import ConLecheX86.F2.Compose.Bridge.KeptWhole
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptPut
import ConLecheX86.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Prove.Kept.ModelLink
import ConLecheX86.Prove.Kept.ModelX
import ConLecheX86.Prove.Kept.ModelPair
import ConLecheX86.Prove.Kept.LocRelSteps
import ConLecheX86.Prove.View.RBits
import ConLecheX86.Prove.View.LitInstall
import ConLecheX86.Prove.View.LitBasisDef
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.F2.Store.Store2
import ConLecheX86.M4a.ResWalk
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Hand.F2.Compose.Bridge.KeptMark
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.UcTopSpecR
import ConLecheX86.F2.Compose.Bridge.IrTailNum

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)
open ConLecheX86.F2.Compose.Bridge.KeptLit (keptRestLM keptRestW_lit)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells)
open ConLecheX86.F2.Compose.Bridge.KeptNum (numOf numOK setNum)

namespace ConLecheX86.F2.Compose.Bridge.CcvArmsB.ResolveM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

section
variable [XHost] {L2 : ConLecheX86.Model.Lim2} (O : Outer L2) (M : LMap)

/-- **`RestW` besides the limit word and the fuel word**, over the map: the tower word `S_EAGER` (at 0) and
the outer areas. -/
def restXM (S B : BitVec 64) (σ : St L2) (g : DG O) : SepProp :=
  ConLecheX86.Prove.F7.TowerCell S false ∗ O.cells S B σ g.o

/-- **The shape of `RestW` over the map** (the only lemma that unfolds it): the knot's words, the limit and
fuel words apart. -/
theorem restW_splitM (S B : BitVec 64) (σ : St L2) (g : DG O) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW O M S B σ g
      = (((S + 56#64) ↦₆₄ g.lim) ∗ ConLecheX86.Prove.Env.FuelCell S g.phi ∗ restXM O S B σ g ∗
        ⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝) := by
  unfold ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW ConLecheX86.Prove.F7.KnotWords restXM
  simp only [ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
    ConLecheX86.Prove.Env.FuelCell]
  ac_rfl

/-- **The parts of `PureW` over the map**. -/
theorem pureW_partsM {S B : BitVec 64} {σ : St L2} {g : DG O}
    (hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g) :
    ConLecheX86.F2.Prove.View.WholeM.WholeRep M L2 (fvW σ) g.w σ.rs ∧
      (ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B →
        ConLecheX86.F2.Prove.View.WholeM.WholeAcc M S B g.w) ∧
      g.phi ≤ ConLecheX86.Prove.F7.fuelTop ∧ 8192 + 4 * g.w.hs.length ≤ M.endB :=
  ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1⟩

/-- **The pure part at the new layout**, over the map (with `pureW_partsM` the only lemma that reads `PureW`'s
shape). -/
theorem pureW_updM {S B : BitVec 64} {σ : St L2} {g : DG O} {gen : BitVec 32} {aws : List (BitVec 64)} {f : Nat}
    (hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g)
    (hl : aws.length = ConLecheX86.Prove.Walk.aWords)
    (hs : ConLecheX86.Prove.Walk.StampsLe gen aws) (hf : f ≤ g.phi) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ
      (ConLecheX86.F2.Compose.Bridge.CcvArmsB.Resolve.upd O g gen aws f) := by
  obtain ⟨⟨himg, hT, hE, hH, hK, hM⟩, hA, hphi, hH8⟩ := hP
  have hwl : g.w.kept.walk.length = ConLecheX86.Prove.Walk.aWords := hK.walkLen
  have e : aws.length = g.w.kept.walk.length := hl.trans hwl.symm
  refine ⟨⟨himg, hT, hE, hH, ?_, ?_⟩, ?_, ?_, hH8⟩
  · exact
      { krel := hK.krel, t89 := hK.t89, t11 := hK.t11, side := hK.side, leqvVals := hK.leqvVals,
        inst := hK.inst, walkLen := hl, stamps := hs, lrel := hK.lrel, lbound := hK.lbound, hbound := hK.hbound,
        lbvLen := hK.lbvLen, lbvFit := hK.lbvFit, lbvOK := hK.lbvOK, geom := hK.geom }
  · exact { hM with }
  · intro hacc
    obtain ⟨hsa, hta, hea, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := hA hacc
    refine ⟨hsa, hta, hea, k1, k2, k3, k4, k5, ?_, ?_, k8, k9⟩
    · show WrOK g.w.kept.wb (8 * aws.length)
      rw [e]; exact k6
    · show g.w.kept.wb.toNat + 8 * aws.length ≤ 2 ^ 64
      rw [e]; exact k7
  · show f ≤ ConLecheX86.Prove.F7.fuelTop
    exact Nat.le_trans hf hphi

def keptRestNM (M : LMap) (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) : SepProp :=
  ConLecheX86.Prove.Kept.XCells S k.x ∗ ConLecheX86.Prove.Kept.PairCells S k.p ∗
    ConLecheX86.Prove.Kept.LGCells S k.l ∗
    ConLecheX86.Prove.Kept.DCells S ConLecheX86.Prove.View.oRuleB ConLecheX86.Prove.View.oRuleM
      ConLecheX86.Prove.View.oRuleS k.rule ∗
    ConLecheX86.Prove.Kept.DCells S ConLecheX86.Prove.View.oLeqvB ConLecheX86.Prove.View.oLeqvM
      ConLecheX86.Prove.View.oLeqvS k.leqv ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S ∗ ConLecheX86.Prove.Store.T1MCells S k.t1m ∗ ConLecheX86.Prove.Store.T2MCells S k.t2m ∗
    ConLecheX86.F2.Compose.Bridge.IrTailNum.irTailD S k

theorem keptRestLM_num (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) : keptRestLM M S k = (keptRestNM M S k ∗ (NumCells S (numOf k) ∗ memRegion (S + 3920#64) 8)) := by
  unfold keptRestLM keptRestNM
  rw [ConLecheX86.F2.Compose.Bridge.IrTailNum.irTail_num, ConLecheX86.F2.Compose.Bridge.IrTailNum.irTail0_slot]
  generalize NumCells S (numOf k) = N
  simp only [sepConj_assoc]
  rw [sepConj_comm N]

def frameLM (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) : SepProp :=
  DeclCells S d ∗ ConLecheX86.F2.Prove.View.wT.cells S g.w.tv ∗ keptRestNM M S g.w.kept ∗ restXM O S B σ g

def updM (g : DG O) (img : ConLecheX86.Prove.Store.StoreImg2) (gen : BitVec 32) (aws : List (BitVec 64))
    (f : Nat) (c : NumSt) (h : NumOK c) (o : O.O) : DG O :=
  { g with w := { g.w with img := img, kept := setNum { g.w.kept with gen := gen, walk := aws } c h }, phi := f, o := o }

end

section
variable [XHost] {L2 : ConLecheX86.Model.Lim2} (O : Outer L2) (M : LMap) {rd : Parse.LineReader}
  {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB)

open ConLecheX86.F2.Compose.Bridge.CcvArmsB.Resolve (gx resolve_ok upd growsW_upd)
open ConLecheX86.Compose.Bridge.CcvArmsB.Resolve (rs_ent_of_eq node_e_of_dec hsorry_of)

abbrev gxN (S B : BitVec 64) (σ : St L2) (g : DG O) (lo : BitVec 64) (h : Handle) : ConLecheX86.F2.Prove.F9.Uc.CrForm.GArgs :=
  { gx O S B σ g lo h with nst := numOf g.w.kept }

/-- The arms' call's ghost from its fields, over the map. -/
abbrev AYM (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (h : Handle) :
    ConLecheX86.F2.Prove.F9.Arms.AArgsR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) Handle :=
  ⟨S, B, d, σ, g, lo, h⟩

/-- **The arms' cells and the stack area are the pure part, the call's cells and the frame**, over the map. -/
theorem split_topM (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo r : BitVec 64) (h : Handle) :
    (ConLecheX86.F2.Prove.F9.Arms.ACellsR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) S B d σ g ∗
        memRegion lo (r.toNat - lo.toNat)) =
      (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝ ∗
        (ConLecheX86.F2.Prove.F9.Uc.CvCells (gxN O S B σ g lo h) g.w.kept.gen g.w.kept.walk g.phi (numOf g.w.kept) r ∗
          frameLM O M S B d σ g)) := by
  show (DeclCells S d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g) ∗
    memRegion lo (r.toNat - lo.toNat) = _
  rw [ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole O M S B σ g, restW_splitM O M S B σ g]
  simp only [ConLecheX86.F2.Prove.View.WholeM.WholeCells,
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW_split, keptRestW_lit, keptRestLM_num, ConLecheX86.F2.Prove.View.wEnvCells,
    ConLecheX86.F2.Prove.View.walkCellsW, ConLecheX86.F2.Prove.F9.Uc.CvCells, ConLecheX86.F2.Prove.F9.Cr.TopCells, gx, frameLM, restXM,
    ConLecheX86.Prove.Env.FuelCell]
  generalize NumCells S (numOf g.w.kept) = N0
  generalize keptRestNM M S g.w.kept = K0
  ac_rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem resolve_preM (WL : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hO : ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSort.OuterKeepCore O)
    (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (h : Handle)
    (t : MachineData) (m : Mem 64) (R : SepProp)
    (hargs : (ConLecheX86.F2.Prove.F9.Arms.resolveCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).args
      (AYM O M L S B d σ g lo h) t.noMem)
    (hacc : (ConLecheX86.F2.Prove.F9.Arms.resolveCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).acc
      (AYM O M L S B d σ g lo h) t.noMem)
    (hm : m ⊨ (ConLecheX86.F2.Prove.F9.Arms.resolveCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).pre
      (AYM O M L S B d σ g lo h) t.noMem ∗ R) :
    ∃ (x : ConLecheX86.F2.Prove.F9.Uc.CrForm.GArgs) (F : SepProp),
      ((ConLecheX86.F2.Prove.F9.Arms.resolveCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).pre
        (AYM O M L S B d σ g lo h) t.noMem ⊢ ConLecheX86.F2.Prove.F9.Uc.cvCR.pre x t.noMem ∗ F) ∧
      ConLecheX86.F2.Prove.F9.Uc.cvCR.args x t.noMem ∧ ConLecheX86.F2.Prove.F9.Uc.cvCR.acc x t.noMem ∧
      (∀ s, ConLecheX86.F2.Prove.F9.Uc.cvCR.res x t.noMem s →
        ConLecheX86.F2.Prove.F9.Uc.cvCR.post x t.noMem s ∗ F ⊢
          (ConLecheX86.F2.Prove.F9.Arms.resolveCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).post
            (AYM O M L S B d σ g lo h) t.noMem s) ∧
      (∀ s, ConLecheX86.F2.Prove.F9.Uc.cvCR.res x t.noMem s →
        (ConLecheX86.F2.Prove.F9.Arms.resolveCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).res
          (AYM O M L S B d σ g lo h) t.noMem s) ∧
      (∀ a s, ConLecheX86.F2.Prove.F9.Uc.cvCR.ends x t.noMem a s →
        (ConLecheX86.F2.Prove.F9.Arms.resolveCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).ends
          (AYM O M L S B d σ g lo h) t.noMem a s) := by
  obtain ⟨h14, h15, ⟨hdi, -, hdec⟩, hlo, hneed⟩ := hargs
  obtain ⟨⟨hA, -⟩, hSA⟩ := hacc
  have hA' : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B := hA
  have e : (ConLecheX86.F2.Prove.F9.Arms.resolveCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).pre
      (AYM O M L S B d σ g lo h) t.noMem =
      (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝ ∗
        (ConLecheX86.F2.Prove.F9.Uc.CvCells (gxN O S B σ g lo h) g.w.kept.gen g.w.kept.walk g.phi (numOf g.w.kept)
          t.noMem.regs.rsp.toBitVec ∗ frameLM O M S B d σ g)) :=
    split_topM O M L S B d σ g lo t.noMem.regs.rsp.toBitVec h
  rw [e] at hm
  have hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g :=
    ConLecheX86.Prove.F9.IfaceWhole.sat_pure_ofW hm
  obtain ⟨hrep, hAW, hphi, hH8⟩ := pureW_partsM O M hP
  obtain ⟨himg, hT, henv, hH, hK, hM⟩ := hrep
  have henv' : ConLecheX86.F2.Prove.F7.EnvOKW (fvW σ) σ.rs.store g.w.img g.w.env := henv
  have hwf : σ.rs.store.WF := himg.wf
  have hd' : (σ.rs.store.decodeE h).isSome := hdec
  refine ⟨gxN O S B σ g lo h, frameLM O M S B d σ g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [e]
    exact pure_elim fun _ => entails_refl _
  ·
    have hlim : lo.toNat + 331776 ≤ g.lim.toNat := hlo
    have hn : lo.toNat + 2048 ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
    show ConLecheX86.F2.Prove.F9.Uc.TopArgs (gx O S B σ g lo h) t.noMem ∧ _
    unfold ConLecheX86.F2.Prove.F9.Uc.TopArgs
    exact ⟨⟨h14, h15, hdi, himg, henv'.rep, node_e_of_dec hd', ConLecheX86.F2.Prove.F9.Uc.hnames_of_hOKW hH hM.lit.1,
      ConLecheX86.F2.Prove.F9.Uc.hwk_of_hOKW hH, hsorry_of hH, ConLecheX86.Prove.View.sorryLive_of_wkOK hwf hH.wkOK, hK.walkLen, hK.stamps,
      (show lo.toNat + 64 ≤ g.lim.toNat by lia),
      (show lo.toNat + 96 ≤ t.noMem.regs.rsp.toBitVec.toNat by lia), hM.wfit,
      Nat.lt_of_le_of_lt hphi ConLecheX86.Prove.F9.IfaceWhole.fuelTop_lt⟩, hM.res, numOK g.w.kept,
      (show lo.toNat + 112 ≤ t.noMem.regs.rsp.toBitVec.toNat by lia)⟩
  · obtain ⟨hsa, -, hea, hka⟩ := hAW hA'
    have hnum := ConLecheX86.F2.Compose.Bridge.KeptNum.numAcc_of hka
    obtain ⟨-, -, -, -, -, k6, -⟩ := hka
    have hW : RdOK S M.endB := hA'.1.1
    have hWs : WrOK S 4096 := hA'.1.2.1
    have hbig : 8192 ≤ M.endB := Nat.le_trans (Nat.le_add_right 8192 _) hH8
    refine ⟨?_, hnum⟩
    show ConLecheX86.F2.Prove.F9.Uc.TopAcc (gx O S B σ g lo h) t.noMem
    unfold ConLecheX86.F2.Prove.F9.Uc.TopAcc
    refine ⟨hsa, hea, hW.sub 8192 _ hH8, hW.sub 56 8 (by lia),
      hWs.sub 532 4 (by lia), hW.sub 928 8 (by lia), ?_, hSA⟩
    show WrOK g.w.kept.wb (8 * ConLecheX86.Prove.Walk.aWords)
    rw [← hK.walkLen]
    exact k6
  ·
    intro s _
    refine entails_trans (rs_ent_of_eq (sepExists_sepConj _ _)) (sepExists_elim fun st' => ?_)
    refine entails_trans (rs_ent_of_eq (sepExists_sepConj _ _)) (sepExists_elim fun img' => ?_)
    refine entails_trans (rs_ent_of_eq (sepExists_sepConj _ _)) (sepExists_elim fun gen' => ?_)
    refine entails_trans (rs_ent_of_eq (sepExists_sepConj _ _)) (sepExists_elim fun aws' => ?_)
    refine entails_trans (rs_ent_of_eq (sepExists_sepConj _ _)) (sepExists_elim fun f' => ?_)
    refine entails_trans (rs_ent_of_eq (sepExists_sepConj _ _)) (sepExists_elim fun c' => ?_)
    refine entails_trans (rs_ent_of_eq (sepConj_assoc _ _ _)) (pure_elim fun hφ => ?_)
    obtain ⟨hrun0, hok', hfw0, hl', hs', hf0, hc'⟩ := hφ
    have hrun : resMarkH σ.rs.store (fvW σ) (natLitH σ.rs.store (fvW σ) (fvW σ).wk)
        (litFlagsH σ.rs.store (fvW σ) (fvW σ).wk) h = some (true, st') := hrun0
    have hfw : ConLecheX86.F2.Prove.Kept.Fresh.FreshWords σ.rs.store g.w.img img' := hfw0
    have hf' : f' ≤ g.phi := hf0
    have hst : st' = { σ.rs.store with res := st'.res } := ConLecheX86.F2.Compose.Bridge.KeptMark.mark_store hrun
    have hext : σ.rs.store.Ext st' := by
      rw [hst]; exact ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩
    have hmA := resolve_ok σ h hrun
    obtain ⟨o', hog, hoc⟩ :=
      hO S B σ { σ with core := (CW L2).withStore σ.core st' } g.o ⟨hext, rfl, rfl, rfl⟩
    obtain ⟨-, hT1, hE1, hH1, hK1, hM1⟩ :=
      ConLecheX86.F2.Compose.Bridge.KeptMark.wholeRepM_mark M WL hP.1 hd' hrun hok' hfw
    let g' := updM O g img' gen' aws' f' c' hc' o'
    let σ' : St L2 := { σ with core := (CW L2).withStore σ.core st' }
    have hgu := growsW_upd O σ g gen' aws' f' (hl'.trans hK.walkLen.symm)
    obtain ⟨-, c2, c3, c4, c5, c6, c7, c8, c9, c10, -, c12, c13, -, -, -, -, -⟩ := hgu
    have hhot : HotGeomW g.w.img img' := by
      rw [hfw.1]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    have hgrows : GrowsW O σ g σ' g' :=
      ⟨hext, c2, c3, c4, c5, c6, c7, c8, c9, c10, hfw.2.1, c12, c13, newAtW_refl O g, hog, hhot,
        fireNewW_of_off_eq O rfl, ConLecheX86.F2.Compose.Bridge.KeptMark.kpads_of_freshW hst hfw.2⟩
    have hPure : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ' g' := by
      have hPu := pureW_updM O M hP hl' hs' hf'
      obtain ⟨-, hAU, hphiU, hH8U, -⟩ := hPu
      refine ⟨⟨hok', hT1, hE1, hH1, ?_, ?_⟩, ?_, hphiU, hH8U, tabsZeroOK_growsW O hgrows hP.2.2.2.2.1, hgrows.1.ctx.trans hP.2.2.2.2.2⟩
      · exact
          { krel := hK1.krel, t89 := hK1.t89, t11 := hK1.t11, side := hK1.side, leqvVals := hK1.leqvVals,
            inst := hK1.inst, walkLen := hl', stamps := hs', lrel := hK1.lrel, lbound := hK1.lbound, hbound := hK1.hbound,
            lbvLen := hK1.lbvLen, lbvFit := hK1.lbvFit, lbvOK := hK1.lbvOK, geom := hK1.geom }
      · exact { hM1 with mem := hM1.mem }
      · intro hacc
        obtain ⟨hsa, hta, hea, hka⟩ := hAU hacc
        exact ⟨ConLecheX86.Prove.Store.StoreAcc2.of_geom hsa hfw.2.1 hhot.1 hhot.2, hta, hea, hka⟩
    refine entails_trans ?_ (sepExists_intro ())
    refine entails_trans ?_
      (sepExists_intro ((σ', g') :
        DS (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).C ×
          (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).G))
    refine entails_trans ?_ (pure_intro ⟨hmA, trivial, hgrows⟩)
    refine entails_trans ?_
      (rs_ent_of_eq (split_topM O M L S B d σ' g' lo t.noMem.regs.rsp.toBitVec h).symm)
    refine entails_trans ?_ (pure_intro hPure)
    unfold frameLM restXM
    have key : ∀ (A Dc Tc Kc Tw Oc Oc' : SepProp), (Oc ⊢ Oc') →
        A ∗ (Dc ∗ Tc ∗ Kc ∗ (Tw ∗ Oc)) ⊢ A ∗ (Dc ∗ Tc ∗ Kc ∗ (Tw ∗ Oc')) := by
      intro A Dc Tc Kc Tw Oc Oc' hc
      exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right hc))))
    exact key _ _ _ _ _ _ _ hoc
  · intro _ _
    trivial
  · intro _ _ he
    exact he.1
end

end ConLecheX86.F2.Compose.Bridge.CcvArmsB.ResolveM
