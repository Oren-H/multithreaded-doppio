import ConLecheX86.F2.Compose.Supply.InstCells
import ConLecheX86.F2.Prove.F9.ArmsBridgeEnvM
import ConLecheX86.F2.Prove.Env.InstallVW
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole

namespace ConLecheX86.F2.Compose.Supply.InstCellsM

open ConLecheX86.F2.Prove.F9.Arms.Whole
open ConLecheX86.Prove.View hiding WholeImg WholeCells WholeRep WholeAcc WholeLaws wholeKView wEnvCells wEnvOK
  wEnvAcc wEnv wT wTGeom KeptW keptCellsW keptAccW keptGeomW KeptOKW keptOKW
open_if_ns ConLecheX86.F2.Prove.View
open ConLecheX86.Prove.Store (StoreCells2 StoreImgOK2 StoreAcc2 StoreImg2)
open ConLecheX86.Prove.Env (EnvCells EnvAcc EnvImg)
open ConLecheX86.F2.Prove.Env.InstallBlock (vcells)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F9.Arms.BridgeEnv (envCells_off)
open ConLecheX86.F2.Prove.F9.Arms.BridgeEnvM (keptNoLit frameQ split_quot acc_quot)

variable [XHost] {L2 : Lim2} (O : Outer L2) (M : LMap)

/-- **The frame of an install wrapper at the map**: env_install_quot's frame at the map and the other tables'
cells, which the four wrappers do not read. -/
def frameI (S B : BitVec 64) (σ : St L2) (g : DG O) : SepProp :=
  wT.cells S g.w.tv ∗ frameQ O M S B σ g

/-- **The arms' view at the map is the install wrapper's view cells, the frame and the view's pure part.** -/
theorem split_inst (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) :
    (DeclCells S d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g) =
      (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝ ∗
        ((vcells S B g.w.img g.w.env g.w.hs g.w.kept.lr ∗ DeclCells S d) ∗ frameI O M S B σ g)) := by
  rw [split_quot O M S B d σ g]
  simp only [vcells, frameI]
  ac_rfl

/-- **The pre step at the map**: the arms' cells entail the wrapper's view cells and the frame, at the
registers. -/
theorem pre_inst {S B r14 r15 : BitVec 64} (h14 : r14 = S) (h15 : r15 = B) (d : DeclImg) (σ : St L2) (g : DG O) :
    (DeclCells S d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g) ⊢
      (vcells r14 r15 g.w.img g.w.env g.w.hs g.w.kept.lr ∗ DeclCells r14 d) ∗ frameI O M S B σ g := by
  rw [h14, h15, split_inst]
  exact pure_elim fun _ => entails_refl _

/-- **The access facts** the wrapper asks (`installVC`'s `acc`), from the arms' at the map. -/
theorem acc_inst {S B r14 r15 : BitVec 64} (h14 : r14 = S) (h15 : r15 = B) {d : DeclImg} {σ : St L2} {g : DG O}
    (hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g)
    (hA : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B) (hD : DeclAcc S d) :
    StoreAcc2 r15 r14 g.w.img ∧ EnvAcc g.w.env ∧
      X86WP.RdOK (r14 + 8192#64) (4 * g.w.hs.length) ∧ DeclAcc r14 d := by
  have h := acc_quot O M h14 h15 hP hA hD
  exact ⟨h.1, h.2.2.1, h.2.2.2.2, h.2.2.2.1⟩

/-- **The view of the installed state at that layout, over the map**: the cells the wrapper's post leaves, the
frame with the outer areas at the new state, and the view's pure part. -/
theorem view_inst_after (S B : BitVec 64) (d : DeclImg) (σ' : St L2) (g : DG O) (img2 : StoreImg2) (e2 : EnvImg)
    (lr' : BitVec 64) (o' : O.O) :
    (DeclCells S d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ'
        (ConLecheX86.F2.Compose.Supply.InstCells.instAfter O g img2 e2 lr' o')) =
      (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ'
          (ConLecheX86.F2.Compose.Supply.InstCells.instAfter O g img2 e2 lr' o')⌝ ∗
        ((vcells S B img2 e2 g.w.hs lr' ∗ DeclCells S d) ∗
          (wT.cells S g.w.tv ∗ keptNoLit M S g.w.kept ∗ ((S + 56#64) ↦₆₄ g.lim) ∗
            ConLecheX86.Prove.F7.FuelCell S g.phi ∗ ConLecheX86.Prove.F7.TowerCell S false ∗
            O.cells S B σ' o'))) := by
  rw [ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole]
  simp only [ConLecheX86.F2.Prove.View.WholeM.WholeCells, wEnvCells,
    ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW, keptNoLit, ConLecheX86.F2.Prove.View.WholeM.keptCellsW,
    ConLecheX86.Prove.Store.LitCell, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
    ConLecheX86.F2.Prove.F9.Arms.WholeRead.words32_eq, ConLecheX86.F2.Compose.Supply.InstCells.instAfter,
    envCells_off, vcells]
  ac_rfl

/-- **The cells after the install, with the frame, are the view of the installed state, over the map.** The
frame of the entailment is `N` here: `M` is the layout map. -/
theorem post_inst_cells {S B : BitVec 64} (d : DeclImg) (σ σ' : St L2) (g : DG O) (img2 : StoreImg2) (e2 : EnvImg)
    (lr' : BitVec 64) (o' : O.O) (N : SepProp)
    (hP' : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ'
      (ConLecheX86.F2.Compose.Supply.InstCells.instAfter O g img2 e2 lr' o'))
    (hoc : O.cells S B σ g.o ⊢ O.cells S B σ' o') :
    ((vcells S B img2 e2 g.w.hs lr' ∗ DeclCells S d) ∗ frameI O M S B σ g) ∗ N ⊢
      (DeclCells S d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ'
        (ConLecheX86.F2.Compose.Supply.InstCells.instAfter O g img2 e2 lr' o')) ∗ N := by
  rw [view_inst_after]
  refine sepConj_mono_left ?_
  refine entails_trans ?_ (pure_intro hP')
  refine sepConj_mono_right ?_
  simp only [frameI, frameQ]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right hoc))))

end ConLecheX86.F2.Compose.Supply.InstCellsM
