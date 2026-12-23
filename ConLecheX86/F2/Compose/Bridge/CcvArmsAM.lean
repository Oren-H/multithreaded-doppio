import ConLecheX86.F2.Compose.Bridge.CcvArmsA
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.M1.Layout
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptLbv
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
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.Hand.F2.Compose.Bridge.CcvArmsAR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole (CW St St.rs fvW Outer DG topW IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.Prove.F9.IfaceWhole (EnvCellsR)
open ConLecheX86.Prove.Store (StoreCells2 StoreImgOK2 StoreAcc2 StoreImg2 HotCells T1MCells T2MCells)
open ConLecheX86.F2.Prove.F5.Read (RdArgs RdCells hasLooseBVarInC)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full full_is)

namespace ConLecheX86.F2.Compose.Bridge.CcvArmsAM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost] {L2 : ConLecheX86.Model.Lim2} (O : Outer L2)

open X86WP X86WP.Heap SepProp ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
  ConLecheX86.Prove.Kept ConLecheX86.Prove.View in
def keptCellsNLM (M : LMap) (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ LitCell S k.lr ∗ DCells S oRuleB oRuleM oRuleS k.rule ∗
    DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
    ((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk) ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ ConLecheX86.F2.Prove.View.irTailW S k

/-- **The frame of a call that LENDS LBV's table**, over the map: `frameH M` without those cells. -/
def frameHNL (M : LMap) (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) : SepProp :=
  DeclCells S d ∗ ((S + 1256#64) ↦₆₄ topW O S B g) ∗ ConLecheX86.F2.Compose.Bridge.CcvArmsA.storeRestH S g.w.img ∗
    ConLecheX86.F2.Prove.View.wT.cells S g.w.tv ∗
    EnvCellsR S g.w.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗
    keptCellsNLM M S g.w.kept ∗ ConLecheX86.Prove.F7.FuelCell S g.phi ∗
    ConLecheX86.Prove.F7.TowerCell S false ∗ O.cells S B σ g.o ∗
    ⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝

set_option maxRecDepth 16384 in
/-- `cells_eq` for a lent reader, over the map: LBV's cells travel with the reader, so they leave the frame. -/
theorem cells_eq_lbv (M : LMap) (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (R : SepProp) :
    ((DeclCells S d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g) ∗ R) =
      ((((X86WP.Heap.pointsToWords32 B g.w.img.us) ∗ ((S + 56#64) ↦₆₄ g.lim) ∗ R) ∗ g.w.kept.lbvI.cells S) ∗
        frameHNL O M S B d σ g) := by
  simp only [ConLecheX86.F2.Prove.F9.IfaceWholeM.VW, ConLecheX86.F2.Prove.F9.IfaceWholeM.VRW,
    ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW, ConLecheX86.Prove.F7.KnotWords,
    ConLecheX86.Prove.F7.LimitCell, StoreCells2, frameHNL, keptCellsNLM,
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW, ConLecheX86.F2.Compose.Bridge.CcvArmsA.storeRestH]
  ac_rfl

set_option maxRecDepth 16384 in
/-- The view's pure part over the map, read off a memory that holds the view. -/
theorem pureW_of_sat {M : LMap} {S B : BitVec 64} {σ : St L2} {g : DG O} {m : Mem 64} {F : SepProp}
    (h : m ⊨ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g ∗ F) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g := by
  have e : (ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g ∗ F) =
      ((⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝ ∗
        (ConLecheX86.F2.Prove.View.WholeM.WholeCells M S B g.w ∗
        ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗ O.cells S B σ g.o)) ∗ F) := by
    rw [ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole]
    simp only [ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW]
    ac_rfl
  rw [e] at h
  exact ConLecheX86.Prove.F9.IfaceWhole.sat_pure_ofW h

/-- The view's pure part over the map, read off the arms' pre (DECL / BLOCK, the view, the stack area `M'`, a
frame `R`). -/
theorem pureW_of_pre {M : LMap} {S B : BitVec 64} {d : DeclImg} {σ : St L2} {g : DG O} {M' R : SepProp}
    {m : Mem 64} (h : m ⊨ ((DeclCells S d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g) ∗ M') ∗ R) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g := by
  have e : (((DeclCells S d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g) ∗ M') ∗ R) =
      (ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g ∗ ((DeclCells S d ∗ M') ∗ R)) := by ac_rfl
  rw [e] at h
  exact pureW_of_sat O h

/-- **The one fact the old bridge took from `W_END`**: the limit word at `S + 56` is writable inside the work
region. Over the map it follows from `AccW M` and `M.Is L`, which gives `W_SMALL_MIN ≤ M.endB` -- so it holds in
the small map too, where `W_END` bytes are not there to be written. -/
theorem limWrOK {M : LMap} {L : Nat} (hM : M.Is L) {S B : BitVec 64}
    (hAcc : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B) : WrOK (S + 56#64) 8 := by
  have hb : ConLecheX86.F2.Model.Layout.W_SMALL_MIN ≤ M.endB := hM.small_le_endB
  exact WrOK.sub hAcc.1 56 8 (by simp only [ConLecheX86.F2.Model.Layout.W_SMALL_MIN] at hb; omega)

/-- The same read-only form, as the bridge's `acc` asks it. -/
theorem limRdOK {M : LMap} {L : Nat} (hM : M.Is L) {S B : BitVec 64}
    (hAcc : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B) : RdOK (S + 56#64) 8 :=
  RdOK.of_wr (limWrOK hM hAcc)

/-! ## LBV's table at the kept part over the map (`CcvArmsA`'s `keptOKW_lbv` / `keptAccW_lbv` at `M`) -/

omit [XHost] in
theorem keptOKWM_lbv {M : LMap} {fe : ConLecheX86.Model.EnvV} {img : StoreImg2}
    {k : ConLecheX86.F2.Prove.View.KeptW} {σ : ConLecheX86.Model.RState}
    (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) :
    k.lbv.length = ConLecheX86.Prove.F5.Read.lbvWords ∧
      k.lbvB.toNat + 8 * ConLecheX86.Prove.F5.Read.lbvWords ≤ 2 ^ 64 ∧ k.lbvI.OK σ.store :=
  ⟨h.1.lbvLen, h.1.lbvFit, h.1.lbvOK⟩

theorem keptAccWM_lbv {M : LMap} {S B : BitVec 64} {k : ConLecheX86.F2.Prove.View.KeptW}
    (h : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) : k.lbvI.acc S :=
  h.2.2.2.2.2.2.2.2.2.2.1

omit [XHost] in
/-- **LBV's new words put back**, over the map: the kept part holds at the image with LBV's words replaced. -/
theorem keptOKWM_setLbv {M : LMap} {fe : ConLecheX86.Model.EnvV} {img : StoreImg2}
    {k : ConLecheX86.F2.Prove.View.KeptW} {σ : ConLecheX86.Model.RState}
    (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) (ws : List (BitVec 64))
    (hl : ws.length = ConLecheX86.Prove.F5.Read.lbvWords)
    (hok : ConLecheX86.Prove.F5.Read.LbvImg.OK ⟨k.lbvB, ws⟩ σ.store) :
    ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img { k with lbv := ws } σ :=
  ⟨{ h.1 with lbvLen := hl, lbvOK := hok }, { h.2 with }⟩

/-- The kept tables' access facts over the map do not see LBV's words (only its base). -/
theorem keptAccWM_setLbv {M : LMap} {S B : BitVec 64} {k : ConLecheX86.F2.Prove.View.KeptW}
    (ws : List (BitVec 64)) (h : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) :
    ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B { k with lbv := ws } := h

/-- **LBV's new words keep the view's pure part** over the map: only `keptOKW`'s and `keptAccW`'s LBV
components move, and the two lemmas above carry exactly those. -/
theorem pureW_setLbv (M : LMap) (S B : BitVec 64) (σ : St L2) (g : DG O) (ws : List (BitVec 64))
    (hlen : ws.length = ConLecheX86.Prove.F5.Read.lbvWords)
    (hok : ConLecheX86.Prove.F5.Read.LbvImg.OK ⟨g.w.kept.lbvB, ws⟩ σ.rs.store)
    (h : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ
      { g with w := { g.w with kept := { g.w.kept with lbv := ws } } } :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, keptOKWM_setLbv h.1.2.2.2.2 ws hlen hok⟩,
    fun ha => ⟨(h.2.1 ha).1, (h.2.1 ha).2.1, (h.2.1 ha).2.2.1,
      keptAccWM_setLbv ws (h.2.1 ha).2.2.2⟩,
    h.2.2.1, h.2.2.2⟩

/-- **The lent frame is the same at the written-back view**, over the map: `frameHNL M` holds no LBV cells, so
the only `g`-dependence that moves is its pure part, and both sides of that are true here. -/
theorem frameHNL_setLbv (M : LMap) (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O)
    (ws : List (BitVec 64)) (h : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g)
    (h' : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ
      { g with w := { g.w with kept := { g.w.kept with lbv := ws } } }) :
    frameHNL O M S B d σ g
      = frameHNL O M S B d σ { g with w := { g.w with kept := { g.w.kept with lbv := ws } } } := by
  have hp : (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝ : SepProp)
      = ⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ
          { g with w := { g.w with kept := { g.w.kept with lbv := ws } } }⌝ :=
    congrArg _ (propext ⟨fun _ => h', fun _ => h⟩)
  simp only [frameHNL, hp]
  rfl

section Bridge

variable {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (M : LMap) (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB) {l : Int64}

theorem hlb_bridge {Ln : Nat} (hM : M.Is Ln)
    (h : hasLooseBVarInC.Meets 0 l) :
    (ConLecheX86.F2.Prove.F9.Arms.hlbCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets 0 l := by
  refine ConLecheX86.Prove.F11.StreamClosedK.meets_refine_res h ?_
  intro y t m R hargs hacc hsat
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hla⟩, hlo, -⟩ := hargs
  obtain ⟨⟨hAcc, -⟩, hsa⟩ := hacc
  have hpw : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M y.S y.B y.σ y.g :=
    pureW_of_pre O (M := M) (S := y.S) (B := y.B) (d := y.d) (σ := y.σ) (g := y.g)
      (M' := memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) (R := R) (m := m) hsat
  have hAccW : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap y.S y.B := hAcc
  have hlo' : y.lo.toNat + ConLecheX86.F2.Model.Layout.C_STACK_SLACK ≤ (y.g : DG O).lim.toNat := hlo
  have hdec : ((St.rs y.σ).store.decodeE y.a).isSome := hla.2
  refine ⟨⟨ConLecheX86.F2.Compose.Bridge.CcvArmsA.hlbX O y.σ y.g y.lo, y.g.w.kept.lbvI⟩,
    frameHNL O M y.S y.B y.d y.σ y.g, ?_, ?_, ?_, ?_,
    fun _ _ => trivial, fun _ _ he => he⟩
  ·
    show (DeclCells y.S y.d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M y.S y.B y.σ y.g) ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢
      ConLecheX86.F2.Prove.F5.Read.LbvCells
          ⟨ConLecheX86.F2.Compose.Bridge.CcvArmsA.hlbX O y.σ y.g y.lo, y.g.w.kept.lbvI⟩ t.noMem ∗
        frameHNL O M y.S y.B y.d y.σ y.g
    rw [cells_eq_lbv O M y.S y.B y.d y.σ y.g, ConLecheX86.F2.Prove.F5.Read.LbvCells, RdCells, h14, h15]
    exact entails_refl _
  ·
    refine ⟨hpw.1.1, ?_, ?_⟩
    · show y.lo.toNat + 64 ≤ (y.g : DG O).lim.toNat
      simp only [ConLecheX86.F2.Model.Layout.C_STACK_SLACK] at hlo'
      omega
    · refine ⟨(keptOKWM_lbv hpw.1.2.2.2.2).1, (keptOKWM_lbv hpw.1.2.2.2.2).2.1,
        (keptOKWM_lbv hpw.1.2.2.2.2).2.2, ?_⟩
      show ((St.rs y.σ).store.decodeE t.noMem.regs.rdx.toBitVec.toNat).isSome
      rw [hdx]; exact hdec
  ·
    refine ⟨?_, ?_, hsa, ?_⟩
    · show RdOK t.noMem.regs.r15.toBitVec (4 * (y.g : DG O).w.img.us.length)
      rw [h15]; exact RdOK.of_wr (hpw.2.1 hAccW).1.2.1
    · show RdOK (t.noMem.regs.r14.toBitVec + 56#64) 8
      rw [h14]
      exact limRdOK hM hAccW
    · show (y.g.w.kept.lbvI).acc t.noMem.regs.r14.toBitVec
      rw [h14]
      exact keptAccWM_lbv (hpw.2.1 hAccW).2.2.2
  ·
    intro s hr
    obtain ⟨b, hb, hax⟩ := hr
    have e1 : t.noMem.regs.rsi.toBitVec.toNat = 4294967295 := by rw [hsi]; rfl
    have e2 : t.noMem.regs.rdi.toBitVec.toNat = 0 := by rw [hdi]; rfl
    have hrun : looseBVarInS (St.rs y.σ).store 4294967295 y.a 0 = some b := by
      have hb' := hb
      simp only [ConLecheX86.F2.Compose.Bridge.CcvArmsA.hlbX, e1, e2, hdx] at hb'
      exact hb'
    have hv : (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).hlb
        (ConLecheX86.F2.Prove.F9.Arms.stOR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) y.σ) y.a = b := by
      show (looseBVarInS (St.rs y.σ).store (2 ^ 32 - 1) y.a 0).getD true = b
      rw [show (2 : Nat) ^ 32 - 1 = 4294967295 from rfl, hrun]; rfl
    simp only [ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC, ConLecheX86.F2.Prove.F5.Read.lbvReadC]
    rw [sepExists_sepConj]
    refine sepExists_elim ?_
    intro ws'
    rw [sepConj_assoc]
    refine pure_elim ?_
    rintro ⟨hlen, hok⟩
    refine entails_trans ?_
      (ConLecheX86.F2.Compose.Bridge.CcvArmsA.amC_post_introR
        (A := ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) (y := y)
        (t := t.noMem) (s := s) b y.σ
        { y.g with w := { y.g.w with kept := { y.g.w.kept with lbv := ws' } } } ?_ ?_ ?_)
    · have hpw' := pureW_setLbv O M y.S y.B y.σ y.g ws' hlen hok hpw
      simp only [ConLecheX86.F2.Prove.F9.Arms.ACellsR, ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole]
      rw [cells_eq_lbv O M y.S y.B y.d y.σ
          { y.g with w := { y.g.w with kept := { y.g.w.kept with lbv := ws' } } },
        ← frameHNL_setLbv O M y.S y.B y.d y.σ y.g ws' hpw hpw', RdCells, h14, h15]
      exact entails_refl _
    · show Except.ok ((ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).hlb
          (ConLecheX86.F2.Prove.F9.Arms.stOR
            (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) y.σ) y.a, y.σ) = Except.ok (b, y.σ)
      rw [hv]
    · exact ConLecheX86.Compose.Bridge.CcvArmsA.resZ_of_toNat hax
    · exact ⟨ConLecheX86.Model.Store.Ext.refl _, List.prefix_refl _, rfl, rfl,
        ConLecheX86.F2.Prove.F9.Arms.Whole.envGeom_refl _, Nat.le_refl _, fun _ _ => rfl,
        List.prefix_refl _,
        ⟨rfl, rfl, rfl⟩, ConLecheX86.F2.Prove.View.keptGeomW_setLbv _ ws', rfl, rfl, rfl,
        ConLecheX86.F2.Prove.F9.IfaceWhole.newAtW_refl O y.g, O.grows_refl y.σ y.g.o,
        ConLecheX86.F2.Prove.F9.IfaceWhole.hotGeomW_refl _,
        ConLecheX86.F2.Prove.F9.IfaceWhole.fireNewW_of_off_eq O rfl,
        fun _ _ _ => rfl⟩

end Bridge

end ConLecheX86.F2.Compose.Bridge.CcvArmsAM
