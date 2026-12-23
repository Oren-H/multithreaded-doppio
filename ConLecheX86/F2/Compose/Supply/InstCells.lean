import ConLecheX86.F2.Prove.F9.ArmsBridgeEnv
import ConLecheX86.F2.Prove.Env.InstallVW
import ConLecheX86.F2.Compose.OuterKeep
import ConLecheX86.F2.Compose.OuterF11
import ConLecheX86.F2.Compose.Views
import ConLecheX86.Prove.Env.BlockFold
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.Prove.F9.IfaceWhole (AccW)

namespace ConLecheX86.F2.Compose.Supply.InstCells

open ConLecheX86.F2.Prove.F9.Arms.Whole ConLecheX86.F2.Prove.F9.Arms.BridgeEnv
open ConLecheX86.F2.Prove.View (WholeCells wEnvCells keptLitRestW keptCellsW)
open ConLecheX86.Prove.Store (StoreCells2 StoreImgOK2 StoreAcc2 StoreImg2)
open ConLecheX86.Prove.Env (EnvCells EnvAcc EnvImg)
open ConLecheX86.F2.Prove.Env.InstallBlock (vcells)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)

variable [XHost] {L2 : Lim2} (O : Outer L2)

/-- **The frame of an install wrapper**: `env_install_quot`'s frame and the other tables' cells, which the four
wrappers do not read. -/
def frameI (S B : BitVec 64) (σ : St L2) (g : DG O) : SepProp :=
  ConLecheX86.F2.Prove.View.wT.cells S g.w.tv ∗ frameQ O S B σ g

/-- **The layout after an install wrapper returns**: the store image and the ENV image the view's post leaves,
the new word at `S + 704`, the other tables UNCHANGED (the wrappers do not read or write them), and the ENV
ghost offset list grown by the old top, as `quotAfter` grows it (`EnvImg.off` is not in `EnvCells`, and the
installed state's `EnvOKW` / `NewAtW` ask the new offset). -/
def instAfter (g : DG O) (img2 : StoreImg2) (e2 : EnvImg) (lr' : BitVec 64) (o' : O.O) : DG O :=
  ⟨⟨img2, g.w.tv, { e2 with off := g.w.env.off ++ [g.w.env.et] }, { g.w.kept with lr := lr' }, g.w.hs⟩,
    g.lim, g.phi, o'⟩

/-- **The arms' view is the install wrapper's view cells, the frame and the view's pure part.** -/
theorem split_inst (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) :
    (DeclCells S d ∗ VW O S B σ g) =
      (⌜PureW O S B σ g⌝ ∗ ((vcells S B g.w.img g.w.env g.w.hs g.w.kept.lr ∗ DeclCells S d) ∗
        frameI O S B σ g)) := by
  rw [split_quot O S B d σ g]
  simp only [vcells, frameI]
  ac_rfl

/-- **The pre step**: the arms' cells entail the wrapper's view cells and the frame, at the registers. -/
theorem pre_inst {S B r14 r15 : BitVec 64} (h14 : r14 = S) (h15 : r15 = B) (d : DeclImg) (σ : St L2)
    (g : DG O) :
    (DeclCells S d ∗ VW O S B σ g) ⊢
      (vcells r14 r15 g.w.img g.w.env g.w.hs g.w.kept.lr ∗ DeclCells r14 d) ∗ frameI O S B σ g := by
  rw [h14, h15, split_inst]
  exact pure_elim fun _ => entails_refl _

/-- **The access facts** the wrapper asks (`installVC`'s `acc`), from the arms'. -/
theorem acc_inst {S B r14 r15 : BitVec 64} (h14 : r14 = S) (h15 : r15 = B) {d : DeclImg} {σ : St L2}
    {g : DG O} (hP : PureW O S B σ g) (hA : AccW S B) (hD : DeclAcc S d) :
    StoreAcc2 r15 r14 g.w.img ∧ EnvAcc g.w.env ∧
      X86WP.RdOK (r14 + 8192#64) (4 * g.w.hs.length) ∧ DeclAcc r14 d := by
  have h := acc_quot O h14 h15 hP hA hD
  exact ⟨h.1, h.2.2.1, h.2.2.2.2, h.2.2.2.1⟩

/-- **The view of the installed state at that layout**: the cells the wrapper's post leaves, the frame with the
outer areas at the new state, and the view's pure part. -/
theorem view_inst_after (S B : BitVec 64) (d : DeclImg) (σ' : St L2) (g : DG O) (img2 : StoreImg2)
    (e2 : EnvImg) (lr' : BitVec 64) (o' : O.O) :
    (DeclCells S d ∗ VW O S B σ' (instAfter O g img2 e2 lr' o')) =
      (⌜PureW O S B σ' (instAfter O g img2 e2 lr' o')⌝ ∗
        ((vcells S B img2 e2 g.w.hs lr' ∗ DeclCells S d) ∗
          (ConLecheX86.F2.Prove.View.wT.cells S g.w.tv ∗ keptNoLit S g.w.kept ∗ ((S + 56#64) ↦₆₄ g.lim) ∗
            ConLecheX86.Prove.F7.FuelCell S g.phi ∗ ConLecheX86.Prove.F7.TowerCell S false ∗
            O.cells S B σ' o'))) := by
  rw [v_whole]
  simp only [WholeCells, wEnvCells, RestW, keptNoLit, keptLitRestW, keptCellsW,
    ConLecheX86.Prove.Store.LitCell,
    ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.F2.Prove.F9.Arms.WholeRead.words32_eq, instAfter,
    envCells_off, vcells]
  ac_rfl

/-- **The cells after the install, with the frame, are the view of the installed state.** The counterpart of
`post_cells` for the four wrappers. -/
theorem post_inst_cells {S B : BitVec 64} (d : DeclImg) (σ σ' : St L2) (g : DG O) (img2 : StoreImg2)
    (e2 : EnvImg) (lr' : BitVec 64) (o' : O.O) (M : SepProp)
    (hP' : PureW O S B σ' (instAfter O g img2 e2 lr' o'))
    (hoc : O.cells S B σ g.o ⊢ O.cells S B σ' o') :
    ((vcells S B img2 e2 g.w.hs lr' ∗ DeclCells S d) ∗ frameI O S B σ g) ∗ M ⊢
      (DeclCells S d ∗ VW O S B σ' (instAfter O g img2 e2 lr' o')) ∗ M := by
  rw [view_inst_after]
  refine sepConj_mono_left ?_
  refine entails_trans ?_ (pure_intro hP')
  refine sepConj_mono_right ?_
  simp only [frameI, frameQ]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right hoc))))

theorem outer_inst {O' : Outer L2}
    (hK : ConLecheX86.F2.Compose.OuterAll.KeepAcross O' ConLecheX86.F2.Compose.OuterAll.PinsSame)
    (S B : BitVec 64) {σ σ' : St L2} {c : CInfoH} (o : O'.O)
    (hi : installH (CW L2) c σ = .ok ((), σ')) :
    ∃ o' : O'.O, O'.grows σ o σ' o' ∧ (O'.cells S B σ o ⊢ O'.cells S B σ' o') :=
  hK S B σ σ' o (ConLecheX86.F2.Compose.OuterAll.installH_same hi)

end ConLecheX86.F2.Compose.Supply.InstCells
