import ConLecheX86.F2.Prove.F9.ArmsBridgeAx
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole (St St.rs fvW Outer DG IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.View (wT wEnvCells)
open ConLecheX86.Prove.Store (StoreCells2 StoreImgOK2)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc LpsAt)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F9.Arms.BridgeAx (meets_refine_res sat_pure_mid pull_pure resZ_of_resB decCV_some okv_of
  DeclRest HGap hGap)

namespace ConLecheX86.F2.Prove.F9.Arms.BridgeAxM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Arms

open ConLecheX86.F2.Prove.F9.Arms.Whole (growsW_refl)

section
variable [XHost] {L2 : Lim2} (O : Outer L2) (M : LMap)

def FrC (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) : SepProp :=
  DeclRest S d ∗ wT.cells S g.w.tv ∗ ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B g.w.kept ∗
    ConLecheX86.Prove.F7.TowerCell S false ∗ O.cells S B σ g.o

/-- **The arms' cells are the native cells, BLOCK's words, the stack area, the pure part and the frame**, over the
map. -/
theorem pre_eq (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (k : Nat) :
    (DeclCells S d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g) ∗ memRegion lo k =
      ((StoreCells2 B S g.w.img ∗ ConLecheX86.Prove.Env.EnvCells S g.w.env ∗
          ConLecheX86.Prove.Env.FuelCell S g.phi ∗ PinsB.LimitCell S g.lim ∗ PinsB.HCells S g.w.hs) ∗
        (d.bb ↦₆₄* d.bw) ∗ memRegion lo k) ∗
        (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝ ∗ FrC O M S B d σ g) := by
  simp only [ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole, ConLecheX86.F2.Prove.View.WholeM.WholeCells,
    ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW, wEnvCells, DeclCells, ConLecheX86.Prove.Env.FuelCell,
    ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
    ConLecheX86.Prove.F7.FuelCell, PinsB.LimitCell, PinsB.HCells, WholeRead.words32_eq, FrC, DeclRest]
  ac_rfl

/-- The view's pure part over the map, read off a memory that holds the arms' cells. -/
theorem pureW_of_sat {S B : BitVec 64} {d : DeclImg} {σ : St L2} {g : DG O} {lo : BitVec 64} {k : Nat} {R : SepProp}
    {m : Mem 64} (h : m ⊨ ((DeclCells S d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g) ∗ memRegion lo k) ∗ R) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g := by
  rw [pre_eq] at h
  exact sat_pure_mid h

/-- **The native cells after the call, with the frame, are the arms' cells** of the same state laid out with the
fuel word `f' ≤` the old one, over the map. -/
theorem post_ent (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (k f' : Nat)
    (hf : f' ≤ g.phi) :
    ((StoreCells2 B S g.w.img ∗ ConLecheX86.Prove.Env.EnvCells S g.w.env ∗
          ConLecheX86.Prove.Env.FuelCell S f' ∗ PinsB.LimitCell S g.lim ∗ PinsB.HCells S g.w.hs) ∗
        (d.bb ↦₆₄* d.bw) ∗ memRegion lo k) ∗
        (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝ ∗ FrC O M S B d σ g) ⊢
      (DeclCells S d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ (⟨g.w, g.lim, f', g.o⟩ : DG O)) ∗
        memRegion lo k := by
  refine pull_pure fun hP => ?_
  have hP' : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ (⟨g.w, g.lim, f', g.o⟩ : DG O) :=
    ⟨hP.1, hP.2.1, Nat.le_trans hf hP.2.2.1, hP.2.2.2⟩
  refine entails_trans (pure_intro hP') (Entails.of_eq ?_)
  simp only [ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole, ConLecheX86.F2.Prove.View.WholeM.WholeCells,
    ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW, wEnvCells, DeclCells, ConLecheX86.Prove.Env.FuelCell,
    ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
    ConLecheX86.Prove.F7.FuelCell, PinsB.LimitCell, PinsB.HCells, WholeRead.words32_eq, FrC, DeclRest]
  ac_rfl

end

variable [XHost] {L2 : Lim2} (O : Outer L2) (M : LMap) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) {l : Int64}

theorem cv_bridge (Mf : Store → EnvV → CValH → Bool) {n : Nat} (hn : n ≤ calleeNeed) (hH : HGap)
    (h : (PinsB.pC (PinsB.cvSig n) (fun x a => some (Mf x.st x.V a.cv))).Meets 0 l) :
    (amCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)
      { regs := regsNLTR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L), res := resZ, need := calleeNeed }
      (fun x => pureChk (some (Mf (stOR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) x.σ)
        (fvxR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) x) x.a.cv)) x.σ)).Meets 0 l := by
  refine meets_refine_res h ?_
  intro y t m R hargs hacc hsat
  obtain ⟨h14, h15, hregs, hlo, hneed⟩ := hargs
  obtain ⟨hdi, hsi, hdx, ⟨⟨lw, hL, hA⟩, hB32, hT, hnw⟩, ⟨⟨⟨-, hn32⟩, hnode⟩, ⟨⟨-, ht32⟩, htdec⟩⟩, hdn⟩ := hregs
  obtain ⟨⟨hAcc, hDAcc⟩, hstk⟩ := hacc
  have hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M y.S y.B y.σ y.g :=
    pureW_of_sat O M (S := y.S) (B := y.B) (d := y.d) (σ := y.σ) (g := y.g) hsat
  have hW : ConLecheX86.F2.Prove.F7.EnvOKW (fvW y.σ) (St.rs y.σ).store (DG.w y.g).img (DG.w y.g).env := hP.1.2.2.1
  have hwf : (St.rs y.σ).store.WF := hP.1.1.wf
  obtain ⟨hwk, hpins⟩ := hH _ _ _ hP.1.2.2.2.1
  obtain ⟨env, hokv⟩ := okv_of (σ := y.σ) hwf (ConLecheX86.F2.Prove.F7.EnvOKW.rep hW)
    (ConLecheX86.F2.Prove.F7.EnvOKW.envDec hW) hwk
  have hname : ((St.rs y.σ).store.decodeN y.a.cv.name).isSome = true := hwf.decodes_node hnode.choose_spec
  have hneed' : y.lo.toNat + calleeNeed ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  refine ⟨⟨⟨y.S, y.B, stOR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) y.σ, (DG.w y.g).img,
      fvxR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) y, env, (DG.w y.g).env,
      (DG.w y.g).hs, DG.phi y.g, DG.lim y.g, y.lo⟩, ⟨⟨y.d.bb, y.d.bw, lw⟩, y.a.cv⟩⟩,
    ⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M y.S y.B y.σ y.g⌝ ∗ FrC O M y.S y.B y.d y.σ y.g,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    exact Entails.of_eq (pre_eq O M y.S y.B y.d y.σ y.g y.lo _)
  ·
    refine ⟨h14, h15, ⟨hdi, hsi.trans hL, hdx, ⟨⟨Nat.le_trans hA.1 hT, hA.2.1, hA.2.2⟩, hnw,
      Nat.lt_of_le_of_lt hB32 (by decide)⟩, hn32, ht32, decCV_some hname hdn htdec⟩,
      ⟨hP.1.1, ConLecheX86.F2.Prove.F7.EnvOKW.rep hW, hokv, hpins,
        ConLecheX86.F2.Prove.F9.IfaceWholeM.phi_lt_of_pureW O hP, hlo⟩, ?_⟩
    show y.lo.toNat + n ≤ t.noMem.regs.rsp.toBitVec.toNat
    omega
  ·
    obtain ⟨hsa, -, hea, -⟩ := hP.2.1 hAcc
    exact ⟨⟨hsa, hea, (RdOK.of_wr hAcc.1).sub 8192 _ hP.2.2.2.1⟩, RdOK.of_wr hDAcc.2.2, hstk⟩
  ·
    intro s hr
    obtain ⟨b, hb, hrb⟩ := hr
    have hbe : Mf (stOR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) y.σ)
        (fvxR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) y) y.a.cv = b := Option.some.inj hb
    subst hbe
    refine entails_trans (Entails.of_eq (sepExists_sepConj _ _)) (sepExists_elim fun f' => ?_)
    refine entails_trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_elim fun hf => ?_)
    refine entails_trans ?_ (sepExists_intro (Mf (stOR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) y.σ)
      (fvxR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) y) y.a.cv))
    refine entails_trans ?_
      (sepExists_intro ((y.σ, (⟨DG.w y.g, DG.lim y.g, f', DG.o y.g⟩ : DG O)) :
        DS (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).C ×
          (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).G))
    refine entails_trans ?_ (pure_intro ?hφ)
    case hφ => exact ⟨rfl, resZ_of_resB (u := y.σ) hrb, growsW_refl O O.grows_refl y.σ y.g⟩
    exact post_ent O M y.S y.B y.d y.σ y.g y.lo _ f' hf
  ·
    intro _ _
    trivial
  ·
    intro _ _ he
    exact he

/-! ## The three value checks over the map -/

/-- **`std_axiom_ok`'s bridge over the map**. -/
theorem stdAxiom_bridge (h : ConLecheX86.F2.Prove.F9.PinsB.StdAxiom.stdAxiomC.Meets 0 l) :
    (stdAxCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets 0 l :=
  cv_bridge O M L ConLecheX86.Model.stdAxiomOkH (by decide) hGap h

/-- **`trust_compiler_ok`'s bridge over the map**. -/
theorem trustCompiler_bridge (h : ConLecheX86.F2.Prove.F9.PinsB.TrustCompiler.trustCompilerC.Meets 0 l) :
    (trustCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets 0 l :=
  cv_bridge O M L ConLecheX86.Model.trustCompilerOkH (by decide) hGap h

/-- **`of_reduce_ax_ok`'s bridge over the map**. -/
theorem ofReduceAx_bridge (h : ConLecheX86.F2.Prove.F9.PinsB.OfReduceAx.ofReduceAxC.Meets 0 l) :
    (ofRedCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets 0 l :=
  cv_bridge O M L ConLecheX86.Model.ofReduceAxOkH (by decide) hGap h

end ConLecheX86.F2.Prove.F9.Arms.BridgeAxM
