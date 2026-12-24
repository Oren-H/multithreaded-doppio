import ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLP
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Compose.HostOf
import ConLecheX86.Compose.Placed3.Base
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
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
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
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Prove.F9.ArmsBridgePins
import ConLecheX86.F2.Prove.F9.LpTopC
import ConLecheX86.Hand.Compose.LaterLend
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.F2.Prove.F9.LpEntry
import ConLecheX86.F2.Prove.F9.LpScan
import ConLecheX86.F2.Prove.F9.LpCompound
import ConLecheX86.F2.Prove.F9.LpLoop
import ConLecheX86.F2.Prove.F9.LpM3

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd LpsAt u32At lpsWords)
open ConLecheX86.Prove.Walk (aWords StampsLe LiveFrom)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.Store (StoreCells2 StoreImg2 HotCells HotCellsApp2 HotCellsLam2 HotCellsPi2)
open ConLecheX86.Compose.Bridge.CcvArmsB.AllLP (pvOf tailOf pvOf_length names_pv psOK_pv u32At_slice slice_split
  declRest declCells_split resZ_of_toNat)
open ConLecheX86.Hand.Prove.Lpu (RCells)
open ConLecheX86.Hand.Prove.Lpu.Top (rOff RInv)
open ConLecheX86.Hand.Prove.Lpu2 (R2Cells)
open ConLecheX86.Hand.Prove.Lpu2.Top (allLPU2 TArgs2 RInv2)
open ConLecheX86.Hand.Compose.LpuKept (hiCell hi2Cell keptRestU irTailW_split keptU imgOf keptOK_U keptAccW_U ok_lpu
  acc_lpu rinv_of_ok rinv2_of_ok acc_of acc2_of fit_lpu fit2_lpu ok_imgOf same_imgOf length_lt length2_lt dict_imgOf
  hi_imgOf dict2_imgOf hi2_imgOf)
open ConLecheX86.Hand.Compose.LpuLend (NQU keepQU lpLU lpLU_meets post_elim9)
open ConLecheX86.Hand.Compose.LaterLend (gUL growsW_UL keptRestUL keptRestU_later)
open ConLecheX86.Hand.Compose.LaterKept (keptOK_L keptAccW_L ok_later acc_later)
open ConLecheX86.Hand.Kept (FrLater.Img FrLater.cells FrLater.Holds FrLater.Same)

namespace ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLPM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

open ConLecheX86.F2.Prove.F9.IfaceWhole (St St.rs Outer DG GrowsW IfaceWholeLaws IfaceWholeLawsR)

/-! ## 1. The kept part at the walk's new generation and words, over the map -/

section Bridge

variable [XHost] {l : Int64} (M : LMap) {L2 : ConLecheX86.Model.Lim2} (O : Outer L2)

/-! ## 2. The arms' cells over the map, split for the native -/

/-- `RestW` over the map is the limit word, `restX` and the pure part. -/
theorem restW_split (S B : BitVec 64) (σ : St L2) (g : DG O) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW O M S B σ g =
      (((S + 56#64) ↦₆₄ g.lim) ∗ (ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLP.restX O S B σ g ∗
        ⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝)) := by
  simp only [ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW, ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLP.restX,
    ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell]
  ac_rfl

/-- **The frame of the call over the map**: the declaration's cells but the lent list, the store's cells other than
the arena units (T_APP as `HotCellsApp2`), the tables, the environment, the H area, the kept tables but the walk's
the level-parameter tables' and the list's (`keptRestUL`), the count words' upper halves `hi` and `hi2`, and `restX`. -/
def frameL (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (j K n : Nat) (hi hi2 : BitVec 32) : SepProp :=
  declRest S d j K ∗
    ((d.bb + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 (4 * (n + 1))) ↦₃₂* tailOf ((d.bw.drop j).take K) n) ∗
    (((S + 72#64) ↦₆₄ BitVec.ofNat 64 g.w.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 g.w.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (g.w.img.limit - 3)) ∗
      HotCellsApp2 S g.w.img.tapp ∗
      HotCellsLam2 S g.w.img.tlam ∗
      HotCellsPi2 S g.w.img.tpi) ∗
    ConLecheX86.F2.Prove.View.wT.cells S g.w.tv ∗ ConLecheX86.F2.Prove.View.wEnvCells S B g.w.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗
    keptRestUL M S g.w.kept ∗ hiCell S hi ∗ hi2Cell S hi2 ∗
    ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLP.restX O S B σ g

set_option maxRecDepth 16384 in
/-- **The arms' cells over the map are the pure part, the lent list, the native's other cells, the tables at the
dictionaries `D`, `D2` and the frame** with the count words' upper halves `hi`, `hi2`. -/
theorem pre_eq (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (R : SepProp) (j K n : Nat)
    (hj : j ≤ d.bw.length) (hn : n + 1 ≤ 2 * ((d.bw.drop j).take K).length) (D : List Handle) (hi : BitVec 32)
    (D2 : List Handle) (hi2 : BitVec 32)
    (hD : ConLecheX86.Hand.Kept.FrLpu.dict g.w.kept.mem.fr.lpu = D) (hhi : g.w.kept.mem.fr.lpu.cw.extractLsb' 32 32 = hi)
    (hD2 : ConLecheX86.Hand.Kept.FrLpu.dict2 g.w.kept.mem.fr.lpu = D2)
    (hhi2 : g.w.kept.mem.fr.lpu.cw2.extractLsb' 32 32 = hi2) :
    ((DeclCells S d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g) ∗ R) =
      (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝ ∗
        ((((d.bb + BitVec.ofNat 64 (8 * j)) ↦₃₂* pvOf ((d.bw.drop j).take K) n) ∗
          (((X86WP.Heap.pointsToWords32 B g.w.img.us) ∗ ((S + 56#64) ↦₆₄ g.lim) ∗
            ((S + 532#64) ↦₃₂ g.w.kept.gen) ∗
            ((S + 928#64) ↦₆₄ g.w.kept.wb) ∗ (g.w.kept.wb ↦₆₄* g.w.kept.walk) ∗ R) ∗
            (RCells (S + rOff) D g.w.kept.mem.fr.lpu.dw g.w.kept.mem.fr.lpu.ws ∗
              (R2Cells (S + rOff) D2 g.w.kept.mem.fr.lpu.dw2 g.w.kept.mem.fr.lpu.ws2 ∗ FrLater.cells S g.w.kept.mem.fr.later)))) ∗
          frameL M O S B d σ g j K n hi hi2)) := by
  rw [declCells_split S d j K hj, slice_split _ _ n hn, ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole,
    restW_split]
  simp only [ConLecheX86.F2.Prove.View.WholeM.WholeCells, StoreCells2,
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW_split, ConLecheX86.F2.Prove.View.WholeM.keptRestW,
    ConLecheX86.F2.Prove.View.walkCellsW, frameL, irTailW_split, ConLecheX86.Hand.Compose.LaterKept.irTailU_later, keptRestUL,
    ConLecheX86.Hand.Compose.LpuKept.cells_split, hD, hhi, hD2, hhi2]
  ac_rfl

/-! ## 3. The pure part at the new layout, over the map -/

theorem pureW_U {S B : BitVec 64} {σ : St L2} {g : DG O} {gen' : BitVec 32} {aws' : List (BitVec 64)}
    {f : ConLecheX86.Hand.Kept.FrLpu.Img} {l : FrLater.Img}
    (hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g) (hl : aws'.length = aWords)
    (hs : StampsLe gen' aws') (hf : ConLecheX86.Hand.Kept.FrLpu.OK (ConLecheX86.F2.Prove.F9.IfaceWhole.fvW σ) σ.rs f)
    (hsame : ConLecheX86.Hand.Kept.FrLpu.Same g.w.kept.mem.fr.lpu f) (hq : FrLater.Holds σ.rs.store l) (hqs : FrLater.Same g.w.kept.mem.fr.later l) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ (gUL O g gen' aws' f l) := by
  have hwl : g.w.kept.walk.length = aWords := hP.1.2.2.2.2.1.walkLen
  refine ⟨⟨hP.1.1, hP.1.2.1, hP.1.2.2.1, hP.1.2.2.2.1, keptOK_L (keptOK_U hP.1.2.2.2.2 hl hs hf) hq⟩,
    fun hA => ?_, hP.2.2.1, hP.2.2.2⟩
  obtain ⟨h1, h2, h3, hk⟩ := hP.2.1 hA
  exact ⟨h1, h2, h3, keptAccW_L (keptAccW_U hk (hl.trans hwl.symm) hsame) hqs⟩

/-! ## 4. The bridge over the map -/

variable {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB)

/-- **The refinement obligations at one entry**, over the map, against the lending contract `lpLU`: the ghost (the
native's, the tenant's dictionaries, words and tables), the frame, `allLPU2`'s arguments and access facts, the
return. -/
theorem allLP_pre
    (y : ConLecheX86.F2.Prove.F9.Arms.AArgsR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)
      ConLecheX86.F2.Prove.F9.Arms.LpsE)
    (t : MachineData) (m : Mem 64) (R : SepProp)
    (hargs : (ConLecheX86.F2.Prove.F9.Arms.allLPCR
      (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).args y t.noMem)
    (hacc : (ConLecheX86.F2.Prove.F9.Arms.allLPCR
      (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).acc y t.noMem)
    (hm : m ⊨ (ConLecheX86.F2.Prove.F9.Arms.allLPCR
      (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).pre y t.noMem ∗ R) :
    ∃ (x : TArgs2) (F : SepProp),
      ((ConLecheX86.F2.Prove.F9.Arms.allLPCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).pre y t.noMem ⊢
        lpLU.pre x t.noMem ∗ F) ∧
      lpLU.args x t.noMem ∧
      lpLU.acc x t.noMem ∧
      (∀ s, lpLU.res x t.noMem s →
        lpLU.post x t.noMem s ∗ F ⊢
          (ConLecheX86.F2.Prove.F9.Arms.allLPCR
            (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).post y t.noMem s) ∧
      (∀ s, lpLU.res x t.noMem s →
        (ConLecheX86.F2.Prove.F9.Arms.allLPCR
          (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).res y t.noMem s) ∧
      (∀ a s, lpLU.ends x t.noMem a s →
        (ConLecheX86.F2.Prove.F9.Arms.allLPCR
          (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).ends y t.noMem a s) := by
  obtain ⟨h14, h15, ⟨hdi, hsi, ⟨⟨j, hL, hat⟩, hbl, htop, hnw⟩, ⟨hlive, hdec⟩⟩, hlo, hneed⟩ := hargs
  obtain ⟨⟨hA, hDA⟩, hSA⟩ := hacc
  have hA' : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap y.S y.B := hA
  have hDA' : DeclRd y.S y.d := hDA
  have hlo' : y.lo.toNat + ConLecheX86.F2.Model.Layout.C_STACK_SLACK ≤ y.g.lim.toNat := hlo
  have hneed' : y.lo.toNat + ConLecheX86.F2.Prove.F9.Arms.calleeNeed ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hcn : ConLecheX86.F2.Prove.F9.Arms.calleeNeed = 2048 := rfl
  have hcs : ConLecheX86.F2.Model.Layout.C_STACK_SLACK = 331776 := rfl
  have hjK : j + lpsWords y.a.lps.length ≤ y.d.bw.length := Nat.le_trans hat.1 htop
  have hj : j ≤ y.d.bw.length := by omega
  have hsl : ((y.d.bw.drop j).take (lpsWords y.a.lps.length)).length = lpsWords y.a.lps.length := by
    rw [List.length_take, List.length_drop]; omega
  have hn : y.a.lps.length + 1 ≤ 2 * ((y.d.bw.drop j).take (lpsWords y.a.lps.length)).length := by
    rw [hsl]; unfold lpsWords; omega
  have hpl := pvOf_length hn
  let hi0 := y.g.w.kept.mem.fr.lpu.cw.extractLsb' 32 32
  let hi20 := y.g.w.kept.mem.fr.lpu.cw2.extractLsb' 32 32
  have e : (ConLecheX86.F2.Prove.F9.Arms.allLPCR
      (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).pre y t.noMem ∗ R =
      (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M y.S y.B y.σ y.g⌝ ∗
        ((((y.d.bb + BitVec.ofNat 64 (8 * j)) ↦₃₂*
          pvOf ((y.d.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length) ∗
        (((X86WP.Heap.pointsToWords32 y.B y.g.w.img.us) ∗ ((y.S + 56#64) ↦₆₄ y.g.lim) ∗
          ((y.S + 532#64) ↦₃₂ y.g.w.kept.gen) ∗
          ((y.S + 928#64) ↦₆₄ y.g.w.kept.wb) ∗ (y.g.w.kept.wb ↦₆₄* y.g.w.kept.walk) ∗
          memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗
          (RCells (y.S + rOff) (ConLecheX86.Hand.Kept.FrLpu.dict y.g.w.kept.mem.fr.lpu) y.g.w.kept.mem.fr.lpu.dw
            y.g.w.kept.mem.fr.lpu.ws ∗
           (R2Cells (y.S + rOff) (ConLecheX86.Hand.Kept.FrLpu.dict2 y.g.w.kept.mem.fr.lpu) y.g.w.kept.mem.fr.lpu.dw2
            y.g.w.kept.mem.fr.lpu.ws2 ∗ FrLater.cells y.S y.g.w.kept.mem.fr.later)))) ∗
        frameL M O y.S y.B y.d y.σ y.g j (lpsWords y.a.lps.length) y.a.lps.length hi0 hi20)) ∗ R := by
    show ((DeclCells y.S y.d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M y.S y.B y.σ y.g) ∗
      memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R = _
    rw [pre_eq M O y.S y.B y.d y.σ y.g _ j _ _ hj hn _ hi0 _ hi20 rfl rfl rfl rfl]
  rw [e] at hm
  have hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M y.S y.B y.σ y.g := ConLecheX86.Prove.F9.IfaceWhole.sat_pure_ofW hm
  have hwf : (ConLecheX86.F2.Prove.F9.IfaceWhole.St.rs y.σ).store.WF2 := hP.1.1.wf2
  have hwl : y.g.w.kept.walk.length = aWords := hP.1.2.2.2.2.1.walkLen
  have hW := hP.2.1 hA'
  have hok := ok_lpu hP.1.2.2.2.2
  have hlat : FrLater.Holds (ConLecheX86.F2.Prove.F9.IfaceWhole.St.rs y.σ).store y.g.w.kept.mem.fr.later := ok_later hP.1.2.2.2.2
  have hla : ConLecheX86.Hand.Kept.FrLpu.Acc y.S y.g.w.kept.mem.fr.lpu := acc_lpu hW.2.2.2
  have hnames : ConLecheX86.Prove.F9.Lp.names
      (pvOf ((y.d.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length) = y.a.lps := by
    refine names_pv hn fun i hi => ?_
    rw [u32At_slice y.d.bw j (lpsWords y.a.lps.length) (i + 1) (by unfold lpsWords; omega)]
    exact hat.2.2 i hi
  have hps : ConLecheX86.Prove.F9.Lp.PsOK
      (pvOf ((y.d.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length) := by
    refine psOK_pv hn ?_
    rw [u32At_slice y.d.bw j (lpsWords y.a.lps.length) 0 (by unfold lpsWords; omega)]
    exact hat.2.1
  refine ⟨⟨ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLP.xOf O y.σ y.g
      (pvOf ((y.d.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length) y.lo,
      ConLecheX86.Hand.Kept.FrLpu.dict y.g.w.kept.mem.fr.lpu, y.g.w.kept.mem.fr.lpu.dw, y.g.w.kept.mem.fr.lpu.ws,
      ConLecheX86.Hand.Kept.FrLpu.dict2 y.g.w.kept.mem.fr.lpu, y.g.w.kept.mem.fr.lpu.dw2, y.g.w.kept.mem.fr.lpu.ws2, y.g.w.kept.mem.fr.later⟩,
    frameL M O y.S y.B y.d y.σ y.g j (lpsWords y.a.lps.length) y.a.lps.length hi0 hi20, ?_, ?_, ?_, ?_,
    fun _ _ => trivial, fun _ _ h => h.1⟩
  ·
    show (DeclCells y.S y.d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M y.S y.B y.σ y.g) ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢
      ((X86WP.Heap.pointsToWords32 t.noMem.regs.rdi.toBitVec
          (pvOf ((y.d.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length)) ∗
        NQU ⟨ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLP.xOf O y.σ y.g
            (pvOf ((y.d.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length) y.lo,
            ConLecheX86.Hand.Kept.FrLpu.dict y.g.w.kept.mem.fr.lpu, y.g.w.kept.mem.fr.lpu.dw, y.g.w.kept.mem.fr.lpu.ws,
      ConLecheX86.Hand.Kept.FrLpu.dict2 y.g.w.kept.mem.fr.lpu, y.g.w.kept.mem.fr.lpu.dw2, y.g.w.kept.mem.fr.lpu.ws2, y.g.w.kept.mem.fr.later⟩
          t.noMem.regs.r14.toBitVec t.noMem.regs.r15.toBitVec y.g.w.kept.gen y.g.w.kept.walk
          (ConLecheX86.Hand.Kept.FrLpu.dict y.g.w.kept.mem.fr.lpu) y.g.w.kept.mem.fr.lpu.dw y.g.w.kept.mem.fr.lpu.ws
          (ConLecheX86.Hand.Kept.FrLpu.dict2 y.g.w.kept.mem.fr.lpu) y.g.w.kept.mem.fr.lpu.dw2 y.g.w.kept.mem.fr.lpu.ws2 y.g.w.kept.mem.fr.later
          t.noMem.regs.rsp.toBitVec) ∗
        frameL M O y.S y.B y.d y.σ y.g j (lpsWords y.a.lps.length) y.a.lps.length hi0 hi20
    rw [hdi, hL, h14, h15, pre_eq M O y.S y.B y.d y.σ y.g _ j _ _ hj hn _ hi0 _ hi20 rfl rfl rfl rfl]
    exact pure_elim fun _ => entails_refl _
  ·
    refine ⟨⟨hwf, hP.1.1.arena, ?_, hps, hwl, hP.1.2.2.2.2.1.stamps, ?_, hP.1.2.2.2.2.2.wfit, ?_⟩,
      ⟨rinv_of_ok hok hwf.toWF, ?_, rinv2_of_ok hok hwf.toWF, ?_, ?_, hlat⟩, ?_⟩
    · show ((ConLecheX86.F2.Prove.F9.IfaceWhole.St.rs y.σ).store.viewE? t.noMem.regs.rsi.toBitVec.toNat).isSome = true
      rw [hsi]
      exact ConLecheX86.Prove.F11.WalkPureAux.viewE_isSome_of_decodeE hdec
    · show y.lo.toNat + 32 ≤ y.g.lim.toNat
      omega
    · show y.lo.toNat + 32 ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
    · show (t.noMem.regs.r14.toBitVec + rOff).toNat + _ + _ ≤ _
      rw [h14]; exact fit_lpu hla
    · show (t.noMem.regs.r14.toBitVec + rOff).toNat + _ + _ ≤ _
      rw [h14]; exact fit2_lpu hla
    · show y.lo.toNat + 48 ≤ y.g.lim.toNat
      omega
    · show y.lo.toNat + 96 ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
  ·
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hSA⟩, ?_, ?_, ?_, ?_, ?_⟩
    · show RdOK t.noMem.regs.r15.toBitVec (4 * y.g.w.img.us.length)
      rw [h15]; exact hW.1.2.1
    · show RdOK t.noMem.regs.rdi.toBitVec
        (4 * (pvOf ((y.d.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length).length)
      rw [hdi, hL, hpl]
      exact (hDA'.2.2).sub (8 * j) _ (by unfold lpsWords at hjK; omega)
    · show RdOK (t.noMem.regs.r14.toBitVec + 56#64) 8
      rw [h14]; exact RdOK.of_wr (hDA'.1.sub 56 8 (by omega))
    · show WrOK (t.noMem.regs.r14.toBitVec + 532#64) 4
      rw [h14]; exact hDA'.1.sub 532 4 (by omega)
    · show RdOK (t.noMem.regs.r14.toBitVec + 928#64) 8
      rw [h14]; exact RdOK.of_wr (hDA'.1.sub 928 8 (by omega))
    · show WrOK y.g.w.kept.wb (8 * aWords)
      rw [← hwl]; exact hW.2.2.2.2.2.2.2.2.1
    · show WrOK (t.noMem.regs.r14.toBitVec + rOff) 260
      rw [h14]; exact (acc_of hla hok).1
    · show WrOK (t.noMem.regs.r14.toBitVec + rOff + _) _
      rw [h14]; exact (acc_of hla hok).2
    · show WrOK (t.noMem.regs.r14.toBitVec + rOff + _) 260
      rw [h14]; exact (acc2_of hla hok).1
    · show WrOK (t.noMem.regs.r14.toBitVec + rOff + _) _
      rw [h14]; exact (acc2_of hla hok).2
    · show ConLecheX86.Hand.Kept.FrLater.Acc t.noMem.regs.r14.toBitVec y.g.w.kept.mem.fr.later
      rw [h14]; exact acc_later hW.2.2.2
  ·
    intro s hres
    obtain ⟨b, hb, hrax⟩ := hres
    have hb' : allLPDefinedH (ConLecheX86.F2.Prove.F9.IfaceWhole.St.rs y.σ).store y.a.lps y.a.e = some b := by
      have hb0 : allLPDefinedH (ConLecheX86.F2.Prove.F9.IfaceWhole.St.rs y.σ).store
          (ConLecheX86.Prove.F9.Lp.names
            (pvOf ((y.d.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length))
          t.noMem.regs.rsi.toBitVec.toNat = some b := hb
      rw [hnames, hsi] at hb0
      exact hb0
    have hmA : ConLecheX86.F2.Prove.F9.Arms.pureChk
        ((ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).K.allLPDefinedH
          (ConLecheX86.F2.Prove.F9.Arms.stOR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) y.σ)
          y.a.lps y.a.e) y.σ = .ok (b, y.σ) := by
      show ConLecheX86.F2.Prove.F9.Arms.pureChk
        (allLPDefinedH (ConLecheX86.F2.Prove.F9.IfaceWhole.St.rs y.σ).store y.a.lps y.a.e) y.σ = _
      rw [hb']
      all_goals rfl
    show ((X86WP.Heap.pointsToWords32 t.noMem.regs.rdi.toBitVec
          (pvOf ((y.d.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length)) ∗
        keepQU ⟨ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLP.xOf O y.σ y.g
            (pvOf ((y.d.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length) y.lo,
            ConLecheX86.Hand.Kept.FrLpu.dict y.g.w.kept.mem.fr.lpu, y.g.w.kept.mem.fr.lpu.dw, y.g.w.kept.mem.fr.lpu.ws,
      ConLecheX86.Hand.Kept.FrLpu.dict2 y.g.w.kept.mem.fr.lpu, y.g.w.kept.mem.fr.lpu.dw2, y.g.w.kept.mem.fr.lpu.ws2, y.g.w.kept.mem.fr.later⟩
          t.noMem) ∗ frameL M O y.S y.B y.d y.σ y.g j (lpsWords y.a.lps.length) y.a.lps.length hi0 hi20 ⊢ _
    unfold keepQU
    refine post_elim9 fun gen' aws' D' dw' ws' D2' dw2' ws2' q' hψ => ?_
    obtain ⟨⟨hl', hs', -⟩, -, -, hR, hR2, hq'⟩ := hψ
    have hq2 : FrLater.Holds (ConLecheX86.F2.Prove.F9.IfaceWhole.St.rs y.σ).store q' := hq'
    have hqs : FrLater.Same y.g.w.kept.mem.fr.later q' := hq2.1.trans hlat.1.symm
    have hR' : RInv (ConLecheX86.F2.Prove.F9.IfaceWhole.St.rs y.σ).store D' dw' ws' := hR
    have hR2' : RInv2 (ConLecheX86.F2.Prove.F9.IfaceWhole.St.rs y.σ).store D' D2' dw2' ws2' := hR2
    have hD' := length_lt hR'
    have hD2' := length2_lt hR2'
    refine entails_trans ?_ (sepExists_intro b)
    refine entails_trans ?_
      (sepExists_intro ((y.σ, gUL O y.g gen' aws' (imgOf D' dw' ws' hi0 D2' dw2' ws2' hi20) q') :
        DS (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).C ×
          (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).G))
    refine entails_trans ?_
      (pure_intro ⟨hmA, resZ_of_toNat hrax,
        growsW_UL O y.σ y.g gen' aws' (imgOf D' dw' ws' hi0 D2' dw2' ws2' hi20) q' (hl'.trans hwl.symm) (same_imgOf hi0 hi20 hok hR' hR2') hqs⟩)
    show _ ⊢ (DeclCells y.S y.d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M y.S y.B y.σ
        (gUL O y.g gen' aws' (imgOf D' dw' ws' hi0 D2' dw2' ws2' hi20) q')) ∗
      memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)
    rw [pre_eq M O y.S y.B y.d y.σ (gUL O y.g gen' aws' (imgOf D' dw' ws' hi0 D2' dw2' ws2' hi20) q') _ j _ _ hj hn D' hi0 D2' hi20
      (dict_imgOf ws' hi0 hR'.1 hD') (hi_imgOf dw' ws' hi0 hD') (dict2_imgOf ws2' hi20 hR2'.1 hD2')
      (hi2_imgOf dw2' ws2' hi20 hD2')]
    refine entails_trans ?_ (pure_intro (pureW_U M O hP hl' hs' (ok_imgOf hi0 hi20 hR' hR2') (same_imgOf hi0 hi20 hok hR' hR2') hq2 hqs))
    rw [hdi, hL, h14, h15]
    all_goals exact entails_refl _

/-- **The bridge over the map**: `allLPU2` gives the arms' `allLPC (armsWhole M O L)`. -/
theorem allLP_of_native (h : allLPU2.Meets 0 l) :
    (ConLecheX86.F2.Prove.F9.Arms.allLPCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets 0 l :=
  ConLecheX86.F2.Prove.F9.Arms.BridgePins.meets_refine_res
    (lpLU_meets h)
    fun y t m R hargs hacc hm => allLP_pre M O L y t m R hargs hacc hm

/-- **`all_lparams_defined` meets the arms' form `allLPC (armsWhole M O L)`** at its label, given `allLPU2` there,
at every map. -/
theorem allLP_bridge
    (hU : allLPU2.Meets 0 (Kraken.Labels.label! "all_lparams_defined")) :
    (ConLecheX86.F2.Prove.F9.Arms.allLPCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets 0
      (Kraken.Labels.label! "all_lparams_defined") :=
  allLP_of_native M O L hU

end Bridge

/-! ## 5. At the version's text -/

end ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLPM
