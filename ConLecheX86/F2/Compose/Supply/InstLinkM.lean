import ConLecheX86.F2.Compose.Supply.InstCellsM
import ConLecheX86.F2.Compose.Supply.InstLink
import ConLecheX86.F2.Compose.Supply.InstWholeM
import ConLecheX86.F2.Compose.Supply.InstWhole
import ConLecheX86.F2.Compose.Supply.Edges
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Prove.F9.ArmsBridgeEnvM
import ConLecheX86.F2.Prove.Env.InstallVW
import ConLecheX86.Compose.Bridge.InstBridgeWhole
import ConLecheX86.Prove.View.LitInstall
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole (St St.rs Outer DG CW IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F9.Arms (AArgs AArgsR RecK installC installCR InstallFresh InstallFreshR installCI)
open ConLecheX86.F2.Prove.F9.Arms.WholeM (armsWhole)
open ConLecheX86.F2.Prove.Env.InstallV (installVC IVArgs)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.Supply.InstCellsM (frameI pre_inst acc_inst post_inst_cells)

namespace ConLecheX86.F2.Compose.Supply.InstLinkM

variable [XHost] {L2 : Lim2} (O : Outer L2) (M : LMap) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

/-- **The view's ghost values of an install call at the map**, read off the arms' ghost. -/
def instY (x : AArgsR (armsWhole M O L) RecK) : IVArgs :=
  { st := x.σ.core.store, E := x.σ.env, wk := x.σ.wk, img := x.g.w.img, e := x.g.w.env, hs := x.g.w.hs,
    lr := x.g.w.kept.lr, d := x.d, k := x.a.k, r := x.a.r, c := (installCI x.a.r).getD default }

theorem cvPre_of_pureW {S B : BitVec 64} {σ : St L2} {g : DG O} {ls : List (BitVec 32)} {c : CInfoH}
    (hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g)
    (hnode : ∃ v, σ.rs.store.node? c.cv.name = some (.n v))
    (hdecl : σ.env.declared σ.rs.store c.cv.name = false) :
    ConLecheX86.F2.Prove.Env.InstallV.CvPre
      ⟨σ.rs.store, σ.env, σ.wk, g.w.img, g.w.env, g.w.hs, g.w.kept.lr, ls, c⟩ := by
  obtain ⟨⟨hok, -, hE, hH, hK⟩, -, -, -⟩ := hP
  have hwk := ConLecheX86.Compose.Bridge.InstBridgeWhole.h_wk_whole hH
  exact ⟨hok, hE.rep, hnode, hdecl, hwk.1, hwk.2.1, hwk.2.2,
    ConLecheX86.Prove.View.litView_of_litResOK hK.2.lit.2 hK.2.lrHi⟩

/-! ## Three of the bundle's four fields -/

/-- **The frame of an install call at the map.** -/
def instF (x : AArgsR (armsWhole M O L) RecK) (t : MachineData) : SepProp :=
  frameI O M x.S x.B x.σ x.g ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)

/-- **The pre field at the map**. -/
theorem pre_field (K : ConLecheX86.Prove.Env.InstallW.Kind) (tag : Nat)
    (x : AArgsR (armsWhole M O L) RecK) (t : MachineData)
    (hargs : (installCR (armsWhole M O L) tag).args x t) :
    (installCR (armsWhole M O L) tag).pre x t ⊢
      (installVC K tag).pre (instY O M L x) t ∗ instF O M L x t := by
  show (ConLecheX86.F2.Prove.F9.Arms.ACellsR (armsWhole M O L) x.S x.B x.d x.σ x.g ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ⊢ _
  refine entails_trans (sepConj_mono_left (pre_inst O M hargs.1 hargs.2.1 x.d x.σ x.g)) ?_
  rw [instF, sepConj_assoc]
  exact entails_refl _

/-- **The acc field at the map** (`acc_inst` over the map; the pure part read off the caller's pre by
`BridgeEnvM.pureW_of_pre`, whose entailment frame is `N` there). -/
theorem acc_field (K : ConLecheX86.Prove.Env.InstallW.Kind) (tag : Nat)
    (x : AArgsR (armsWhole M O L) RecK) (t : MachineData)
    (m : Mem 64) (R : SepProp) (hargs : (installCR (armsWhole M O L) tag).args x t)
    (hacc : (installCR (armsWhole M O L) tag).acc x t)
    (hm : m ⊨ (installCR (armsWhole M O L) tag).pre x t ∗ R) :
    (installVC K tag).acc (instY O M L x) t := by
  have hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M x.S x.B x.σ x.g :=
    ConLecheX86.F2.Prove.F9.Arms.BridgeEnvM.pureW_of_pre O M (S := x.S) (B := x.B) (d := x.d) (σ := x.σ)
      (g := x.g) (N := memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) (R := R) (m := m) hm
  exact acc_inst O M hargs.1 hargs.2.1 hP hacc.1.1 hacc.1.2

/-- **The args field at the map**: the wrapper's register fact, its tag, and `IVPre`. -/
theorem args_field (K : ConLecheX86.Prove.Env.InstallW.Kind) (tag : Nat)
    (htag4 : tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4)
    (x : AArgsR (armsWhole M O L) RecK) (t : MachineData) (m : Mem 64) (R : SepProp)
    (hargs : (installCR (armsWhole M O L) tag).args x t)
    (hfresh : InstallFreshR (armsWhole M O L) x)
    (hm : m ⊨ (installCR (armsWhole M O L) tag).pre x t ∗ R) :
    (installVC K tag).args (instY O M L x) t := by
  obtain ⟨-, -, ⟨⟨hdi, -, hkn, hshape, hat, hlv⟩, htag, -, -⟩, -, -⟩ := hargs
  have hc := ConLecheX86.F2.Compose.Supply.InstLink.installCI_eq_some_of_declTag htag htag4
  obtain ⟨hnode, htype⟩ := ConLecheX86.F2.Compose.Supply.InstLink.ccv_live hc hlv
  have hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M x.S x.B x.σ x.g :=
    ConLecheX86.F2.Prove.F9.Arms.BridgeEnvM.pureW_of_pre O M (S := x.S) (B := x.B) (d := x.d) (σ := x.σ)
      (g := x.g) (N := memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) (R := R) (m := m) hm
  refine ⟨hdi, htag, hat, ?_, htype, ?_, hshape.2.2.2.2.1, hshape.2.2.2.2.2.1,
    cvPre_of_pureW O M hP hnode (hfresh _ hc)⟩
  · rw [← ConLecheX86.F2.Compose.Supply.InstLink.installCI_eq_recCI]; exact hc
  · show 4 * x.a.k + 4 ≤ x.d.dw.length
    have h1 := hshape.1
    have h2 := hshape.2.1
    omega

/-- **The post field at the map**: the arms' post of the installed state, from the wrapper's post, the frame and
the model. -/
theorem post_field (K : ConLecheX86.Prove.Env.InstallW.Kind) (tag : Nat)
    (hKA : ConLecheX86.F2.Compose.OuterAll.KeepAcross O ConLecheX86.F2.Compose.OuterAll.PinsSame)
    (x : AArgsR (armsWhole M O L) RecK) (t s : MachineData) (m : Mem 64) (R : SepProp)
    (hargs : (installCR (armsWhole M O L) tag).args x t)
    (hc : installCI x.a.r = some (instY O M L x).c)
    (hci : ∃ ci, x.σ.core.store.decCI ((installCI x.a.r).getD default) = some ci)
    (hfresh : InstallFreshR (armsWhole M O L) x)
    (hres : (installVC K tag).res (instY O M L x) t s)
    (hm : m ⊨ (installCR (armsWhole M O L) tag).pre x t ∗ R) :
    (installVC K tag).post (instY O M L x) t s ∗ instF O M L x t ⊢
      (installCR (armsWhole M O L) tag).post x t s := by
  obtain ⟨ci, hci⟩ := hci
  obtain ⟨h14, h15, -, -, -⟩ := hargs
  have hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M x.S x.B x.σ x.g :=
    ConLecheX86.F2.Prove.F9.Arms.BridgeEnvM.pureW_of_pre O M (S := x.S) (B := x.B) (d := x.d) (σ := x.σ)
      (g := x.g) (N := memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) (R := R) (m := m) hm
  have hinst := ConLecheX86.Prove.Env.Block.installH_eq (CW L2) (instY O M L x).c x.σ
  obtain ⟨o', hog, hoc⟩ :=
    ConLecheX86.F2.Compose.Supply.InstCells.outer_inst (O' := O) hKA x.S x.B x.g.o hinst
  obtain ⟨hP', hgrow⟩ := ConLecheX86.F2.Compose.Supply.InstWholeM.install_whole O
    ConLecheX86.F2.Compose.Supply.InstWhole.lit_install M hP hci
    (hfresh _ hc) hres.2.2.2.2 hinst hog
  refine entails_trans ?_ (ConLecheX86.F2.Prove.F9.Arms.BridgeEnv.amC_post_intro
    (A := armsWhole M O L) (y := x) (t := t) (s := s) () _ _ ?_ trivial hgrow)
  ·
    have hv : (installVC K tag).post (instY O M L x) t s =
        ConLecheX86.F2.Prove.Env.InstallBlock.vcells x.S x.B (instY O M L x).cvy.img'
            { (instY O M L x).e' K with off := (instY O M L x).e.off } (instY O M L x).hs
            (instY O M L x).cvy.lr' ∗
          DeclCells x.S (instY O M L x).d := by
      simp only [installVC, h14, h15, ConLecheX86.F2.Prove.Env.InstallBlock.vcells,
        ConLecheX86.F2.Prove.Env.InstallBlock.envCells_off]
    rw [instF, ← sepConj_assoc, hv]
    exact post_inst_cells O M x.d x.σ _ x.g _ _ _ o' _ hP' hoc
  · simp only [hc]
    exact hinst

/-! ## The bundle -/

def instLinkWhole (K : ConLecheX86.Prove.Env.InstallW.Kind) (tag : Nat)
    (htag4 : tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4)
    (hKA : ConLecheX86.F2.Compose.OuterAll.KeepAcross O ConLecheX86.F2.Compose.OuterAll.PinsSame) :
    ConLecheX86.F2.Compose.Supply.Edges.InstallLink (armsWhole M O L) K tag where
  y x _ := instY O M L x
  F := instF O M L
  pre x t hargs _ := pre_field O M L K tag x t hargs
  args x t m R hargs _ hfresh hm := args_field O M L K tag htag4 x t m R hargs hfresh hm
  acc x t m R hargs hacc hm := acc_field O M L K tag x t m R hargs hacc hm
  post x t s m R hargs _ hres hm :=
    post_field O M L K tag hKA x t s m R hargs
      (ConLecheX86.F2.Compose.Supply.InstLink.installCI_eq_some_of_declTag hargs.2.2.1.2.1 htag4)
      (ConLecheX86.F2.Compose.Supply.InstWhole.decCI_of_decD hargs.2.2.1.2.2.2
        (ConLecheX86.F2.Compose.Supply.InstLink.installCI_eq_some_of_declTag hargs.2.2.1.2.1 htag4))
      hargs.2.2.1.2.2.1 hres hm

end ConLecheX86.F2.Compose.Supply.InstLinkM
