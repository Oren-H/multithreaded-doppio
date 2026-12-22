import ConLecheX86.F2.Prove.F9.ArmsBridgeEnv
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.Prove.F9.IfaceWhole (AccW sat_pure_ofW)

namespace ConLecheX86.F2.Prove.F9.Arms.BridgeEnvM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Arms

open ConLecheX86.F2.Prove.F9.Arms.Whole
open ConLecheX86.Prove.View hiding WholeImg WholeCells WholeRep WholeAcc WholeLaws wholeKView wEnvCells wEnvOK
  wEnvAcc wEnv wT wTGeom KeptW keptCellsW keptAccW keptGeomW KeptOKW keptOKW
open_if_ns ConLecheX86.F2.Prove.View
open ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.F9.Arms.BridgeEnv (meets_refine_res amC_post_intro withPhi growsW_phi findX acc_env
  resNZ_of_find words3 declRest declCells_split getD_slice resZ_of_if lpsX)
open ConLecheX86.Prove.Store (StoreCells2 StoreImgOK2 StoreAcc2 StoreImg2 T1MCells T2MCells)
open ConLecheX86.Prove.Env (EnvCells CRecAt EnvAcc EnvImg)
open ConLecheX86.F2.Prove.Env (EnvRep FindArgs)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc LpsAt u32At lpsWords)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

variable [XHost] {L2 : Lim2} (O : Outer L2) (M : LMap) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) {l : Int64}

/-! ## The view's pure part, read off the pre -/

/-- The view's pure part at the map, read off a memory that holds the view. As `BridgeEnv.pureW_of_sat`, with
the map's own unfolding equation. -/
theorem pureW_of_sat {S B : BitVec 64} {σ : St L2} {g : DG O} {m : Mem 64} {F : SepProp}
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

/-- The same from the arms' pre (DECL / BLOCK, the view, the stack area `N`, a frame `R`). -/
theorem pureW_of_pre {S B : BitVec 64} {d : DeclImg} {σ : St L2} {g : DG O} {N R : SepProp} {m : Mem 64}
    (h : m ⊨ ((DeclCells S d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g) ∗ N) ∗ R) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g := by
  have e : (((DeclCells S d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g) ∗ N) ∗ R) =
      (ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g ∗ ((DeclCells S d ∗ N) ∗ R)) := by ac_rfl
  rw [e] at h
  exact pureW_of_sat O M h

/-! ## env_install_quot -/

/-- The kept tables but `S_LIT_RES`, over the map: `View.keptLitRestW` with the map's limb word. The whole
side reaches this through `keptNoLit`, an alias of `View.keptLitRestW`; there is no `keptLitRestW` at the map,
so the body stands here. -/
def keptNoLit (Mp : LMap) (S : BitVec 64) (k : KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ DCells S oRuleB oRuleM oRuleS k.rule ∗
    DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
    ((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk) ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW Mp.toLMap S) k.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗ k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ ConLecheX86.F2.Prove.View.irTailW S k

/-- **The frame of env_install_quot at the map**: the kept tables but `S_LIT_RES`, the stack limit, the fuel
word, the tower word, the outer areas. -/
def frameQ (S B : BitVec 64) (σ : St L2) (g : DG O) : SepProp :=
  keptNoLit M S g.w.kept ∗ ((S + 56#64) ↦₆₄ g.lim) ∗ ConLecheX86.Prove.F7.FuelCell S g.phi ∗
    ConLecheX86.Prove.F7.TowerCell S false ∗ O.cells S B σ g.o

/-- The arms' view at the map is env_install_quot's cells, the frame and the view's pure part. -/
theorem split_quot (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) :
    (DeclCells S d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g) =
      (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝ ∗
        ((StoreCells2 B S g.w.img ∗ wT.cells S g.w.tv ∗ EnvCells S g.w.env ∗
          ((S + 704#64) ↦₆₄ g.w.kept.lr) ∗ X86WP.Heap.pointsToWords32 (S + 8192#64) g.w.hs ∗
            DeclCells S d) ∗ frameQ O M S B σ g)) := by
  rw [ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole]
  simp only [ConLecheX86.F2.Prove.View.WholeM.WholeCells, wEnvCells, ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW,
    frameQ, keptNoLit, ConLecheX86.F2.Prove.View.WholeM.keptCellsW, ConLecheX86.Prove.Store.LitCell,
    ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, WholeRead.words32_eq]
  ac_rfl

/-- The pre step of env_install_quot at the map. -/
theorem pre_quot {S B r14 r15 : BitVec 64} (h14 : r14 = S) (h15 : r15 = B) (d : DeclImg) (σ : St L2) (g : DG O) :
    (DeclCells S d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g) ⊢
      (StoreCells2 r15 r14 g.w.img ∗ wT.cells r14 g.w.tv ∗ EnvCells r14 g.w.env ∗
        ((r14 + 704#64) ↦₆₄ g.w.kept.lr) ∗ X86WP.Heap.pointsToWords32 (r14 + 8192#64) g.w.hs ∗
          DeclCells r14 d) ∗ frameQ O M S B σ g := by
  rw [h14, h15, split_quot]
  exact pure_elim fun _ => entails_refl _

/-- The access facts env_install_quot asks, at the registers and at the map. The last conjunct is the view's
own bound (`PureW`'s fourth component, `8192 + 4 * |hs| ≤ M.endB`), so no hypothesis on the map is needed. -/
theorem acc_quot {S B r14 r15 : BitVec 64} (h14 : r14 = S) (h15 : r15 = B) {d : DeclImg} {σ : St L2} {g : DG O}
    (hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g)
    (hA : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B) (hD : DeclAcc S d) :
    StoreAcc2 r15 r14 g.w.img ∧ wT.acc r14 g.w.tv ∧ EnvAcc g.w.env ∧ DeclAcc r14 d ∧
      X86WP.RdOK (r14 + 8192#64) (4 * g.w.hs.length) := by
  rw [h14, h15]
  have hW := hP.2.1 hA
  have hH := hP.2.2.2
  exact ⟨hW.1, hW.2.1, hW.2.2.1, hD, (X86WP.RdOK.of_wr hA.1).sub 8192 (4 * g.w.hs.length) (by omega)⟩

/-! ## env_find -/

/-- **The frame of env_find at the map**: DECL / BLOCK, the stack area `N`, the store's other tables, the H
area, the kept tables, the `S_STACK_LIMIT` word, the tower word, the outer areas. -/
def frameE (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (N : SepProp) : SepProp :=
  DeclCells S d ∗ N ∗ wT.cells S g.w.tv ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B g.w.kept ∗ ((S + 56#64) ↦₆₄ g.lim) ∗
    ConLecheX86.Prove.F7.TowerCell S false ∗ O.cells S B σ g.o

/-- The arms' pre at the map is env_find's cells, the frame and the view's pure part. -/
theorem split_env (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (N : SepProp) :
    ((DeclCells S d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g) ∗ N) =
      (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝ ∗
        ((StoreCells2 B S g.w.img ∗ EnvCells S g.w.env ∗ ConLecheX86.Prove.Env.FuelCell S g.phi) ∗
          frameE O M S B d σ g N)) := by
  rw [ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole]
  simp only [ConLecheX86.F2.Prove.View.WholeM.WholeCells, wEnvCells, ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW,
    frameE, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
    ConLecheX86.Prove.Env.FuelCell]
  ac_rfl

/-- The pre step of env_find at the map. -/
theorem pre_env {S B r14 r15 : BitVec 64} (h14 : r14 = S) (h15 : r15 = B) (d : DeclImg) (σ : St L2) (g : DG O)
    (N : SepProp) :
    ((DeclCells S d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g) ∗ N) ⊢
      (StoreCells2 r15 r14 g.w.img ∗ EnvCells r14 g.w.env ∗ ConLecheX86.Prove.Env.FuelCell r14 g.phi) ∗
        frameE O M S B d σ g N := by
  rw [h14, h15, split_env]
  exact pure_elim fun _ => entails_refl _

/-- The post step of env_find at the map: the cells it gives back (with a fuel `f' ≤ g.phi`) and the frame are
the view of the same state at the layout `withPhi g f'`. -/
theorem post_env {S B r14 r15 : BitVec 64} (h14 : r14 = S) (h15 : r15 = B) (d : DeclImg) (σ : St L2) (g : DG O)
    (N : SepProp) (hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g) :
    (∃∗ f' : Nat, ⌜f' ≤ g.phi⌝ ∗ (StoreCells2 r15 r14 g.w.img ∗ EnvCells r14 g.w.env ∗
        ConLecheX86.Prove.Env.FuelCell r14 f')) ∗ frameE O M S B d σ g N ⊢
      ∃∗ f' : Nat, ⌜f' ≤ g.phi⌝ ∗ ((DeclCells S d ∗
        ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ
          (ConLecheX86.F2.Prove.F9.Arms.BridgeEnv.withPhi O g f')) ∗ N) := by
  rw [h14, h15, sepExists_sepConj]
  refine sepExists_elim fun f' => ?_
  rw [sepConj_assoc]
  refine pure_elim fun hf' => ?_
  refine entails_trans ?_ (sepExists_intro f')
  refine entails_trans ?_ (pure_intro hf')
  have hP' : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ
      (ConLecheX86.F2.Prove.F9.Arms.BridgeEnv.withPhi O g f') :=
    ⟨hP.1, hP.2.1, Nat.le_trans hf' hP.2.2.1, hP.2.2.2⟩
  rw [split_env O M S B d σ (ConLecheX86.F2.Prove.F9.Arms.BridgeEnv.withPhi O g f') N]
  exact pure_intro hP'

/-- **`env_find` at the map.** The whole side's bridge with the map's cell steps underneath: the pure part is
read off the caller's memory by `pureW_of_pre` here, and the pre, post and access steps are `pre_env`,
`post_env` and `split_env` of this file. The ghost, the answer's register fact and the fuel step are the whole
side's, unchanged. -/
theorem envFind_bridge (h : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 l) :
    (envFindCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets 0 l := by
  refine meets_refine_res h ?_
  intro y t m R hargs hacc hsat
  obtain ⟨h14, h15, ⟨hdi, hlive⟩, -, -⟩ := hargs
  have hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M y.S y.B y.σ y.g :=
    pureW_of_pre O M (S := y.S) (B := y.B) (d := y.d) (σ := y.σ) (g := y.g)
      (N := memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) (R := R) (m := m) hsat
  have hrep : EnvRep (findX O y.σ y.g y.a).st (findX O y.σ y.g y.a).V (findX O y.σ y.g y.a).img
      (findX O y.σ y.g y.a).e := ConLecheX86.F2.Prove.F7.EnvOKW.rep hP.1.2.2.1
  refine ⟨findX O y.σ y.g y.a,
    frameE O M y.S y.B y.d y.σ y.g (memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)),
    ?_, ⟨⟨hP.1.1, hrep, hlive.2, hdi⟩, ConLecheX86.F2.Prove.F9.IfaceWholeM.phi_lt_of_pureW O hP⟩,
    ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  · exact pre_env O M h14 h15 y.d y.σ y.g _
  · obtain ⟨⟨hA, -⟩, -⟩ := hacc
    have hW := hP.2.1 hA
    exact acc_env h14 h15 ⟨hW.1, hW.2.2.1⟩
  · intro s hres
    have hnz := resNZ_of_find (x := findX O y.σ y.g y.a) hrep hres
    refine entails_trans (post_env O M h14 h15 y.d y.σ y.g _ hP) ?_
    refine sepExists_elim fun f' => pure_elim fun _ => ?_
    refine amC_post_intro (A := ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) (y := y)
      (t := t.noMem) (s := s) (((fvW y.σ).findV (St.rs y.σ).store y.a).isSome) y.σ (withPhi O y.g f') ?_ ?_ ?_
    · rfl
    · exact hnz
    · exact growsW_phi O _ _ _

/-- **The arms' pre at the map is the slice, DECL / BLOCK's rest, the view and the stack area.** -/
theorem lps_eq (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (N : SepProp) (l k : Nat)
    (hl : l ≤ d.bw.length) :
    ((DeclCells S d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g) ∗ N) =
      (((d.bb + BitVec.ofNat 64 (8 * l)) ↦₆₄* (d.bw.drop l).take k) ∗
        (declRest S d l k ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g ∗ N)) := by
  rw [declCells_split S d l k hl]; ac_rfl

theorem lps_pre (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (N : SepProp) (l k : Nat)
    (hl : l ≤ d.bw.length) :
    ((DeclCells S d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g) ∗ N) ⊢
      (((d.bb + BitVec.ofNat 64 (8 * l)) ↦₆₄* (d.bw.drop l).take k) ∗
        (declRest S d l k ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g ∗ N)) :=
  Entails.of_eq (lps_eq O M S B d σ g N l k hl)

theorem lps_post (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (N : SepProp) (l k : Nat)
    (hl : l ≤ d.bw.length) :
    (((d.bb + BitVec.ofNat 64 (8 * l)) ↦₆₄* (d.bw.drop l).take k) ∗
        (declRest S d l k ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g ∗ N)) ⊢
      ((DeclCells S d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g) ∗ N) :=
  Entails.of_eq (lps_eq O M S B d σ g N l k hl).symm

/-- **`lps_nodup` at the map.** The native word list is the slice of BLOCK that holds the counted list, and
every step of the old proof -- the slice's length, the register facts, the words read back, the read-access
fact and the answer -- speaks of DECL / BLOCK and of the registers, not of the view. Only the pre and post
steps carry the view, and those are `lps_pre` and `lps_post` of this file. -/
theorem lpsNodup_bridge (h : ConLecheX86.Prove.F9.LpsNodup.lpsNodupC.Meets 0 l) :
    (lpsNodupCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets 0 l := by
  refine meets_refine_res h ?_
  intro y t m R hargs hacc _
  obtain ⟨-, -, ⟨hdi, hsi, ⟨⟨j, hL, hA⟩, hT'⟩, -⟩, -, -⟩ := hargs
  have hT : y.d.top ≤ y.d.bw.length := by first | exact hT' | exact hT'.2.1
  have hlen : y.a.cv.lps.length < 2 ^ 32 := lps_len_L y.S y.B y.d y.a.L y.a.cv.lps ⟨j, hL, hA⟩
  have hjk : j + lpsWords y.a.cv.lps.length ≤ y.d.bw.length := Nat.le_trans hA.1 hT
  have hlw : ((y.d.bw.drop j).take (lpsWords y.a.cv.lps.length)).length
      = lpsWords y.a.cv.lps.length := by
    rw [List.length_take, List.length_drop]; omega
  refine ⟨lpsX y.d j y.a.cv.lps,
    declRest y.S y.d j (lpsWords y.a.cv.lps.length) ∗
      ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M y.S y.B y.σ y.g ∗
      memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat),
    ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => False.elim h⟩
  · exact lps_pre O M y.S y.B y.d y.σ y.g _ j _ (by omega)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show t.noMem.regs.rdi.toBitVec = y.d.bb + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 (8 * 0) + 4#64
      rw [hdi, hL]; simp
    · show t.noMem.regs.rsi.toBitVec = BitVec.ofNat 64 y.a.cv.lps.length
      have h64 : y.a.cv.lps.length < 2 ^ 64 := by omega
      apply BitVec.eq_of_toNat_eq
      rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
    · intro i hi
      have hi' : i < y.a.cv.lps.length := hi
      show u32At ((y.d.bw.drop j).take (lpsWords y.a.cv.lps.length)) 0 (i + 1) = y.a.cv.lps[i]'hi'
      have e := hA.2.2 i hi'
      have hk : (i + 1) / 2 < lpsWords y.a.cv.lps.length := by unfold lpsWords; omega
      unfold u32At at e ⊢
      rw [Nat.zero_add, getD_slice _ _ _ _ hk]
      exact e
    · show 0 + lpsWords y.a.cv.lps.length
        ≤ ((y.d.bw.drop j).take (lpsWords y.a.cv.lps.length)).length
      rw [hlw]; omega
    · show ((y.d.bw.drop j).take (lpsWords y.a.cv.lps.length)).length < 2 ^ 58
      rw [hlw]; unfold lpsWords; omega
  · obtain ⟨⟨-, hDA⟩, -⟩ := hacc
    show X86WP.RdOK (y.d.bb + BitVec.ofNat 64 (8 * j))
      (8 * ((y.d.bw.drop j).take (lpsWords y.a.cv.lps.length)).length)
    rw [hlw]
    exact (RdOK.of_wr hDA.2.2).sub (8 * j) (8 * lpsWords y.a.cv.lps.length) (by omega)
  · intro s hres
    refine entails_trans (lps_post O M y.S y.B y.d y.σ y.g _ j _ (by omega)) ?_
    refine amC_post_intro (A := ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) (y := y)
      (t := t.noMem) (s := s) (ConLecheX86.Model.nodupH y.a.cv.lps) y.σ y.g ?_ ?_ ?_
    · rfl
    · exact resZ_of_if hres.1
    · exact growsW_refl O O.grows_refl _ _

end ConLecheX86.F2.Prove.F9.Arms.BridgeEnvM
