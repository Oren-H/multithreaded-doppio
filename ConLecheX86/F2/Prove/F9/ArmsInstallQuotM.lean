import ConLecheX86.F2.Prove.F9.ArmsBridgeEnvM
import ConLecheX86.Prove.F9.ArmsBridgeEnv
import ConLecheX86.Compose.Bridge.InstallQuotWhole
import ConLecheX86.Prove.View.WholeLaws
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.Prove.F9.IfaceWhole (AccW sat_pure_ofW)

namespace ConLecheX86.F2.Prove.F9.Arms.InstallQuotM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Arms

open ConLecheX86.F2.Prove.F9.Arms.Whole
open ConLecheX86.Prove.View hiding WholeImg WholeCells WholeRep WholeAcc WholeLaws wholeKView wEnvCells wEnvOK
  wEnvAcc wEnv wT wTGeom KeptW keptCellsW keptAccW keptGeomW KeptOKW keptOKW
open_if_ns ConLecheX86.F2.Prove.View
open ConLecheX86.Prove.Kept
open ConLecheX86.Prove.Store (StoreCells2 StoreImgOK2 StoreAcc2 StoreImg2)
open ConLecheX86.Prove.Env (EnvCells CRecAt EnvAcc EnvImg)
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F9.Arms.BridgeEnv (quotAfter qX qC qC_meets q_ex0 q_pure2 q_ex q_pure3 envCells_off
  install_ok InstallQuotOuterGap wTq amC_post_intro)
open ConLecheX86.F2.Prove.F9.Arms.BridgeEnvM (keptNoLit frameQ split_quot pre_quot acc_quot pureW_of_pre)

variable [XHost] {L2 : Lim2} (O : Outer L2) (M : LMap) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) {l : Int64}

/-- **G3 over the map: DECL does not wrap** at a call of `env_install_quot` from the arms. -/
def DeclNoWrapGapM : Prop :=
  ∀ (x : AArgsR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) QRec) (t : MachineData),
    (installQuotCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).args x t →
    x.d.db.toNat + 8 * x.d.dw.length < 2 ^ 64

theorem declNoWrapGapM_holds : DeclNoWrapGapM O M L := by
  intro x t hargs
  obtain ⟨-, -, ⟨-, -, ⟨-, hS, -⟩, -⟩, -⟩ := hargs
  exact hS.2.2.2.2.2.2

/-- **The post step of env_install_quot over the map**: the native post's ghost and facts, then its cells with the
map's frame. -/
theorem post_quot {S B r14 r15 : BitVec 64} (h14 : r14 = S) (h15 : r15 = B) (d : DeclImg) (σ : St L2) (g : DG O)
    (a : QRec) (N Q : SepProp)
    (hQ : ∀ (c : CInfoH) (st1 : Store) (img1 : StoreImg2) (vi1 : ConLecheX86.Prove.Store.StoreTImg)
      (img2 : StoreImg2) (e2 : EnvImg),
      quotAtHF2 σ.rs.store a.q a.cv = some (c, st1) → StoreImgOK2 st1 img1 → wT.ok st1 img1 vi1 → wT.acc S vi1 →
      wTGeom g.w.tv vi1 → ConLecheX86.F2.Compose.Bridge.FreshFrom σ.rs.store st1 img1 →
      ConLecheX86.Prove.Store.Grow2 g.w.img img1 → σ.env.declared st1 c.cv.name = false →
      EnvRep st1 (EnvV.ofT σ.env σ.wk) img1 g.w.env →
      ConLecheX86.F2.Prove.Env.InstallQuot.PushOK img1 g.w.env c img2 e2 →
      ((StoreCells2 B S img2 ∗ wT.cells S vi1 ∗ EnvCells S e2 ∗
          ((S + 704#64) ↦₆₄ ConLecheX86.F2.Prove.Env.LitRes.litWord g.w.kept.lr img2.us g.w.hs c.cv.name) ∗
          X86WP.Heap.pointsToWords32 (S + 8192#64) g.w.hs ∗ DeclCells S d) ∗ frameQ O M S B σ g) ∗ N ⊢ Q) :
    (ConLecheX86.F2.Prove.Env.InstallQuot.QPost (wTq g.w.tv σ.rs.store) (qX O σ g d a) r15 r14 ∗
      frameQ O M S B σ g) ∗ N ⊢ Q := by
  rw [h14, h15]
  unfold ConLecheX86.F2.Prove.Env.InstallQuot.QPost
  refine q_ex0 fun c => q_ex0 fun st1 => q_ex0 fun img1 => q_ex0 fun vi1 => ?_
  refine q_pure2 fun hφ => ?_
  obtain ⟨hq, hok1, ⟨⟨hokT, hgeo⟩, hfr⟩, hacc1, hgr, hdecl, hrep⟩ := hφ
  unfold ConLecheX86.F2.Prove.Env.InstallQuot.installPostL
  refine q_ex fun img2 => q_ex fun e2 => ?_
  refine q_pure3 fun hpush => ?_
  change ((wT.cells S vi1 ∗ (DeclCells S d ∗ (StoreCells2 B S img2 ∗ EnvCells S e2 ∗
      ((S + 704#64) ↦₆₄ ConLecheX86.F2.Prove.Env.LitRes.litWord g.w.kept.lr img2.us g.w.hs c.cv.name) ∗
      X86WP.Heap.pointsToWords32 (S + 8192#64) g.w.hs))) ∗ frameQ O M S B σ g) ∗ N ⊢ Q
  refine entails_trans ?_ (hQ c st1 img1 vi1 img2 e2 hq hok1 hokT hacc1 hgeo hfr hgr hdecl hrep hpush)
  exact Entails.of_eq

/-- The view over the map of the installed state at the layout `quotAfter`: the cells the native post leaves, the
frame with the outer areas at the new state, the view's pure part. -/
theorem view_after (S B : BitVec 64) (d : DeclImg) (σ' : St L2) (g : DG O) (img2 : StoreImg2)
    (vi1 : ConLecheX86.Prove.Store.StoreTImg) (e2 : EnvImg) (lr' : BitVec 64) (o' : O.O) :
    (DeclCells S d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ' (quotAfter O g img2 vi1 e2 lr' o')) =
      (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ' (quotAfter O g img2 vi1 e2 lr' o')⌝ ∗
        ((StoreCells2 B S img2 ∗ wT.cells S vi1 ∗ EnvCells S e2 ∗ ((S + 704#64) ↦₆₄ lr') ∗
          X86WP.Heap.pointsToWords32 (S + 8192#64) g.w.hs ∗ DeclCells S d) ∗
          (keptNoLit M S g.w.kept ∗ ((S + 56#64) ↦₆₄ g.lim) ∗ ConLecheX86.Prove.F7.FuelCell S g.phi ∗
            ConLecheX86.Prove.F7.TowerCell S false ∗ O.cells S B σ' o'))) := by
  rw [ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole]
  simp only [ConLecheX86.F2.Prove.View.WholeM.WholeCells, wEnvCells, ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW,
    keptNoLit, ConLecheX86.F2.Prove.View.WholeM.keptCellsW, ConLecheX86.Prove.Store.LitCell,
    ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, WholeRead.words32_eq, quotAfter, envCells_off]
  ac_rfl

/-- The cells after the install with the map's frame are the view over the map of the installed state. -/
theorem post_cells {S B : BitVec 64} (d : DeclImg) (σ σ' : St L2) (g : DG O) (img2 : StoreImg2)
    (vi1 : ConLecheX86.Prove.Store.StoreTImg) (e2 : EnvImg) (lr' : BitVec 64) (o' : O.O) (N : SepProp)
    (hP' : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ' (quotAfter O g img2 vi1 e2 lr' o'))
    (hoc : O.cells S B σ g.o ⊢ O.cells S B σ' o') :
    ((StoreCells2 B S img2 ∗ wT.cells S vi1 ∗ EnvCells S e2 ∗ ((S + 704#64) ↦₆₄ lr') ∗
        X86WP.Heap.pointsToWords32 (S + 8192#64) g.w.hs ∗ DeclCells S d) ∗ frameQ O M S B σ g) ∗ N ⊢
      (DeclCells S d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ' (quotAfter O g img2 vi1 e2 lr' o')) ∗ N := by
  rw [view_after]
  refine sepConj_mono_left ?_
  refine entails_trans ?_ (pure_intro hP')
  refine sepConj_mono_right ?_
  simp only [frameQ]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right hoc)))

end ConLecheX86.F2.Prove.F9.Arms.InstallQuotM
