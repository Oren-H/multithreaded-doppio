import ConLecheX86.Compose.Bridge.BasisNames
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.F9.BasisNamesSpec
import ConLecheX86.F2.Prove.F9.BasisNamesOk
import ConLecheX86.F2.Prove.F9.PinListSpec
import ConLecheX86.Prove.F9.Exh
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeMR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open_if_ns ConLecheX86.F2.Model
open ConLecheX86.Prove.Store (StoreCells2 StoreImg2 StoreImgOK2 StoreAcc2)
open ConLecheX86.F2.Prove.F9.IfaceWhole (CW St St.rs fvW Outer DG topW RecLiveW IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.Prove.F9.IfaceWhole (EnvCellsR)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)
open ConLecheX86.Prove.F9.Pin (PinsOK)

namespace ConLecheX86.F2.Compose.Bridge.BasisM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

open ConLecheX86.Prove.F9.Decl (KArgs basisC StackCells)

section
variable [XHost] {L2 : Lim2} (O : Outer L2) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {rd : Parse.LineReader}
  {room : Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

def ghostM (y : KArgs (F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L)) (D : Declaration) :
    ConLecheX86.F2.Prove.F9.BasisNames.BArgs :=
  ⟨y.S, y.B, (St.rs y.σ).store, (y.g : DG O).w.img, (y.g : DG O).w.hs, y.d, y.k, (y.r : DeclH), D,
    y.lo, (y.g : DG O).lim⟩

/-- Everything of the declaration level's cells that `basis_names_ok` does not read, but the pure part. -/
def frameRM (y : KArgs (F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L)) : SepProp :=
  ((y.S + 1256#64) ↦₆₄ topW O y.S y.B (y.g : DG O)) ∗
    ConLecheX86.Prove.F7.FuelCell y.S (y.g : DG O).phi ∗
    ConLecheX86.Prove.F7.TowerCell y.S false ∗ ConLecheX86.F2.Prove.View.wT.cells y.S (y.g : DG O).w.tv ∗
    EnvCellsR y.S (y.g : DG O).w.env ∗ F2.Prove.View.WholeM.keptCellsW M y.S y.B (y.g : DG O).w.kept ∗
    O.cells y.S y.B (y.σ : St L2) (y.g : DG O).o

/-- The frame: the pure part over the map and the rest. -/
def frameM (y : KArgs (F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L)) : SepProp :=
  ⌜F2.Prove.F9.IfaceWholeM.PureW O M y.S y.B (y.σ : St L2) (y.g : DG O)⌝ ∗ frameRM O M L y

theorem pre_eqM (y : KArgs (F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L)) (D : Declaration)
    (t : MachineData) :
    (basisC (F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L)).pre y t
      = (ConLecheX86.F2.Prove.F9.BasisNames.basisNamesC.pre (ghostM O M L y D) t ∗ frameM O M L y) := by
  show (DeclCells y.S y.d ∗ F2.Prove.F9.IfaceWholeM.VW O M y.S y.B (y.σ : St L2) (y.g : DG O)) ∗
      StackCells y.lo t
    = (ConLecheX86.F2.Prove.F9.BasisNames.BCells (ghostM O M L y D) t.regs.rsp.toBitVec ∗ frameM O M L y)
  simp only [F2.Prove.F9.IfaceWholeM.VW, F2.Prove.F9.IfaceWholeM.VRW,
    F2.Prove.F9.IfaceWholeM.RestW, ConLecheX86.F2.Prove.F9.BasisNames.BCells, ghostM, frameM, frameRM,
    ConLecheX86.Prove.F9.PinsB.LimitCell, ConLecheX86.Prove.F9.PinsB.HCells,
    StackCells, ConLecheX86.Prove.F9.Pin.words32_eq, ConLecheX86.Prove.F7.KnotWords,
    ConLecheX86.Prove.F7.LimitCell]
  ac_rfl

/-- The pure part of the memory of the call, over the map. (The record proves it through `pre_eqM`; here the
view's pure part is read off the declaration level's cells directly, as `IfaceWholeM.inv_ofW` does.) -/
theorem pure_of_satM (y : KArgs (F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L)) (D : Declaration)
    (t : MachineData) {R : SepProp} {m : Mem 64}
    (hm : m ⊨ (basisC (F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L)).pre y t ∗ R) :
    F2.Prove.F9.IfaceWholeM.PureW O M y.S y.B (y.σ : St L2) (y.g : DG O) := by
  have e : ((basisC (F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L)).pre y t ∗ R) =
      ((⌜F2.Prove.F9.IfaceWholeM.PureW O M y.S y.B (y.σ : St L2) (y.g : DG O)⌝ ∗
        (DeclCells y.S y.d ∗ (F2.Prove.View.WholeM.WholeCells M y.S y.B (y.g : DG O).w ∗
          ConLecheX86.Prove.F7.KnotWords y.S (y.g : DG O).lim (y.g : DG O).phi false ∗
          O.cells y.S y.B (y.σ : St L2) (y.g : DG O).o) ∗ StackCells y.lo t)) ∗ R) := by
    show ((DeclCells y.S y.d ∗ F2.Prove.F9.IfaceWholeM.VW O M y.S y.B (y.σ : St L2) (y.g : DG O)) ∗
      StackCells y.lo t) ∗ R = _
    rw [F2.Prove.F9.IfaceWholeM.v_whole O M y.S y.B (y.σ : St L2) (y.g : DG O)]
    simp only [F2.Prove.F9.IfaceWholeM.RestW]
    ac_rfl
  rw [e] at hm
  exact ConLecheX86.Compose.Bridge.Basis.sat_pure_of hm

end

theorem basisC_of_basisNamesC_M [XHost] {L2 : Lim2} (O : Outer L2) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    {rd : Parse.LineReader} {room : Parse.Room}
    {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) {e : Int64}
    (h : ConLecheX86.F2.Prove.F9.BasisNames.basisNamesC.Meets 0 e)
    (hpins : ∀ (σ : St L2) (g : DG O),
      F2.Prove.View.WholeM.WholeRep M L2 (fvW σ) g.w σ.rs → PinsOK σ.rs.store g.w.hs)
    (hdecD : ∀ (σ : St L2) (r : DeclH), RecLiveW σ r → (σ.rs.store.decD r).isSome) :
    (basisC (F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L)).Meets 0 e := by
  refine Contract.Meets.refine h ?_
  intro y t m R hargs hacc hm
  obtain ⟨h14, h15, hrdi, hkn, _hk32, hshape, hat, hlive, hlo, hroom⟩ := hargs
  obtain ⟨⟨hAcc, hdacc⟩, hstk⟩ := hacc
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp (hdecD (y.σ : St L2) (y.r : DeclH) hlive)
  have hpw : F2.Prove.F9.IfaceWholeM.PureW O M y.S y.B (y.σ : St L2) (y.g : DG O) :=
    pure_of_satM O M L y D t.noMem hm
  obtain ⟨hrep, hwacc, -, hhs, -⟩ := hpw
  have hAcc' : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap y.S y.B := hAcc
  have hrep' : F2.Prove.View.WholeM.WholeRep M L2 (fvW y.σ) (y.g : DG O).w (St.rs y.σ) := hrep
  obtain ⟨himg, _htv, _henv, _hhok, _hkept⟩ := hrep'
  have hp : PinsOK (St.rs y.σ).store (y.g : DG O).w.hs := hpins y.σ (y.g : DG O) hrep
  have hlo' : (y.lo).toNat + 1048576 ≤ (y.g : DG O).lim.toNat := hlo
  have hroom' : (y.lo).toNat + 4096 ≤ t.noMem.regs.rsp.toBitVec.toNat := hroom
  have hbw : y.d.bw.length ≤ 2 ^ 32 := hshape.2.2.2.1
  have hhs' : 8192 + 4 * (y.g : DG O).w.hs.length ≤ M.endB := hhs
  obtain ⟨hsa, -, -, -⟩ := hwacc hAcc'
  have hsa' : StoreAcc2 y.B y.S (y.g : DG O).w.img := hsa
  refine ⟨ghostM O M L y D, frameM O M L y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [pre_eqM]; exact entails_refl _
  ·
    refine ⟨h14, h15, hrdi, ⟨hkn, hat, hD, himg, hp, hshape.2.1, hshape.1, hshape.2.2.1,
      hshape.2.2.2.2.1, ?_, ?_⟩, ?_⟩
    · show y.d.bw.length < 2 ^ 58
      omega
    · show (y.lo).toNat + 48 ≤ (y.g : DG O).lim.toNat
      omega
    · show (y.lo).toNat + 128 ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
  ·
    exact ⟨RdOK.of_wr hsa'.2.1, (RdOK.of_wr hsa'.1).sub 1080 8 (by omega),
      (RdOK.of_wr hsa'.1).sub 1112 8 (by omega), RdOK.of_wr hdacc.2.1, RdOK.of_wr hdacc.2.2,
      (RdOK.of_wr hAcc'.1).sub 8192 _ hhs', (RdOK.of_wr hsa'.1).sub 56 8 (by omega), hstk⟩
  ·
    intro s
    show ConLecheX86.F2.Prove.F9.BasisNames.basisNamesC.post (ghostM O M L y D) t.noMem s ∗ frameM O M L y
      ⊢ (basisC (F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L)).pre y t.noMem
    rw [pre_eqM]; exact entails_refl _
  ·
    intro s hres hne
    obtain ⟨b, hb, hrax⟩ := hres
    show ConLecheX86.Model.basisNamesOkH (St.rs y.σ).store (y.r : DeclH) = some true
    cases b with
    | false => exact absurd (by rw [hrax]; rfl) hne
    | true => exact hb
  ·
    intro a s he
    exact he

theorem basisC_at_textM [XHost] {L2 : Lim2} (O : Outer L2) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    {rd : Parse.LineReader} {room : Parse.Room}
    {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.basis_names_ok k)
    (hP : (ConLecheX86.Prove.F9.Exh.exh ConLecheX86.F2.Prove.F9.PinList.pinListC).Meets 0
      (Kraken.Labels.label! "pin_list_ok"))
    (hpins : ∀ (σ : St L2) (g : DG O),
      F2.Prove.View.WholeM.WholeRep M L2 (fvW σ) g.w σ.rs → PinsOK σ.rs.store g.w.hs)
    (hdecD : ∀ (σ : St L2) (r : DeclH), RecLiveW σ r → (σ.rs.store.decD r).isSome) :
    (basisC (F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L)).Meets 0
      (Kraken.Labels.label! "basis_names_ok") :=
  basisC_of_basisNamesC_M O M L (ConLecheX86.F2.Prove.F9.BasisNames.basis_names_ok_meets hk hP) hpins hdecD

end ConLecheX86.F2.Compose.Bridge.BasisM
