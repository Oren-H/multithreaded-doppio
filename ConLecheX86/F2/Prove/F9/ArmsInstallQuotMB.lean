import ConLecheX86.F2.Prove.F9.ArmsInstallQuotM
import ConLecheX86.F2.Compose.Bridge.InstallQuotWholeM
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

theorem installQuot_bridge_DM
    (h : ∀ tv0 st0,
      (ConLecheX86.F2.Prove.Env.InstallQuot.installQuotC (wTq tv0 st0)).Meets ConLecheX86.Prove.Env.InstallQuot.D l)
    (hW : ConLecheX86.F2.Compose.Bridge.InstallQuotWholeM.InstallQuotWholeGapM L2 M) (hO : InstallQuotOuterGap O)
    (hN : DeclNoWrapGapM O M L) :
    (installQuotCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets 0 l := by
  refine Room.meets_of_room (qC_meets h) (fun y => y.lo)
    (fun y _ => ACellsR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) y.S y.B y.d y.σ y.g) (fun _ _ => rfl)
    ?_ ?_ ?_
  · intro y t hargs
    obtain ⟨-, -, -, -, hn⟩ := hargs
    have hn' : y.lo.toNat + 2048 ≤ t.regs.rsp.toBitVec.toNat := hn
    show y.lo.toNat + 96 ≤ _
    omega
  · intro y t hacc
    exact hacc.2
  intro y t m R hargs hacc hsat
  have hN' := hN y t.noMem hargs
  obtain ⟨h14, h15, ⟨hdi, -, ⟨hkn, ⟨hnc, hdw, -, hbw, htop, -⟩, hrec, hlive⟩, hsi, hkind, hpin, hpreds, hform⟩, -, -⟩ :=
    hargs
  have hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M y.S y.B y.σ y.g :=
    pureW_of_pre O M (S := y.S) (B := y.B) (d := y.d) (σ := y.σ) (g := y.g)
      (N := memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) (R := R) (m := m) hsat
  obtain ⟨⟨hA, hD⟩, -⟩ := hacc
  have hkn' : y.a.k < y.d.n := hkn
  have hcv : CVLiveR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) y.σ y.a.cv := by
    rcases hkind with hr | ⟨-, hr⟩ <;> (rw [hr] at hlive; exact hlive)
  refine ⟨⟨((y.g : DG O).w.tv, (St.rs y.σ).store), qX O y.σ y.g y.d y.a⟩, frameQ O M y.S y.B y.σ y.g, ?_, ?_, ?_,
    ?_, fun _ _ => trivial, fun _ _ h => h⟩
  · exact pre_quot O M h14 h15 y.d y.σ y.g
  · refine ⟨hdi, hsi, ?_⟩
    exact
      { img := hP.1.1
        vok := ⟨⟨hP.1.2.1, rfl, rfl, rfl⟩, ConLecheX86.F2.Compose.Bridge.FreshFrom.refl _ _⟩
        env := hP.1.2.2.1.rep
        wk := hP.1.2.2.2.1.wkOK
        hok := hP.1.2.2.2.1.wk
        rcd := hrec
        kind := hkind
        hit := hpin
        jlt := by show 4 * y.a.k + 4 ≤ y.d.dw.length; omega
        dgeom := hN'
        top_le := htop
        bw_cap := hbw }
  · exact acc_quot O M h14 h15 hP hA hD
  · intro s _
    refine post_quot O M h14 h15 y.d y.σ y.g y.a _ _ ?_
    intro c st1 img1 vi1 img2 e2 hq hok1 hokT hacc1 hgeo hfr hgr hdecl hrep hpush
    obtain ⟨σ', hib⟩ := install_ok hdecl
    obtain ⟨o', hog, hoc⟩ := hO y.S y.B y.σ σ' (y.g : DG O).o y.a.q y.a.cv c st1 hP.1.1.wf hq hib
    obtain ⟨hP', hG'⟩ := hW O y.S y.B y.σ σ' y.g o' y.a.q y.a.cv c st1 img1 vi1 img2 e2 hP hA hcv.1 hcv.2
      hpin hpreds hform hq hok1 hokT hacc1 hgeo hfr hgr hdecl hrep hpush hib hog
    refine entails_trans (post_cells O M y.d y.σ σ' y.g img2 vi1 e2 _ o' _ hP' hoc) ?_
    refine amC_post_intro (A := ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) (y := y) (t := t.noMem) (s := s) ()
      σ' (quotAfter O y.g img2 vi1 e2
        (ConLecheX86.F2.Prove.Env.LitRes.litWord (y.g : DG O).w.kept.lr img2.us (y.g : DG O).w.hs c.cv.name) o')
      ?_ trivial hG'
    dsimp only
    rw [show (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).K.quotAtH
      (stOR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) y.σ) y.a.q y.a.cv = some (c, st1) from hq]
    exact hib

theorem installQuot_bridgeM
    (h : ∀ tv0 st0,
      (ConLecheX86.F2.Prove.Env.InstallQuot.installQuotC (wTq tv0 st0)).Meets ConLecheX86.Prove.Env.InstallQuot.D l)
    (hO : InstallQuotOuterGap O) :
    (installQuotCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets 0 l :=
  installQuot_bridge_DM O M L h (ConLecheX86.F2.Compose.Bridge.InstallQuotWholeM.installQuotWholeGapM_holds L2 M) hO (declNoWrapGapM_holds O M L)

end ConLecheX86.F2.Prove.F9.Arms.InstallQuotM
