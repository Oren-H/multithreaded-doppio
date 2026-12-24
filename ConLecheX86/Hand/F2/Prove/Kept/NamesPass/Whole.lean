import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.PassC
import ConLecheX86.Hand.F2.Prove.Kept.NamesPass.WholeC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model
open ConLecheX86.Model.Store (PassGround)
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F9.Lp (PsOK names)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View (WholeImg KeptW wT wEnvCells wEnvOK)
open ConLecheX86.F2.Prove.View.WholeM (WholeCells WholeRep WholeAcc)
open ConLecheX86.F2.Prove.Kept.Fresh (FreshWords FreshW RwRes)
open ConLecheX86.Prove.Store (StoreImg2 StoreCells2 StoreImgOK2 Tiles2 LitCell HotCellsApp2 HotCellsLam2 HotCellsPi2)
open ConLecheX86.Hand.Kept
open ConLecheX86.Hand.Lp (usedN)
open ConLecheX86.Hand.Prove.Lpu (RCells tOff tWords)
open ConLecheX86.Hand.Prove.Lpu.Top (rOff RInv)
open ConLecheX86.Hand.Prove.Lpu2 (R2Cells)
open ConLecheX86.Hand.Prove.Lpu2.Top (RInv2)
open ConLecheX86.Hand.Compose.LpuKept (hiCell hi2Cell irTailU irTailW_split keptU imgOf keptOK_U ok_lpu acc_lpu rinv_of_ok rinv2_of_ok acc_of acc2_of fit_lpu fit2_lpu ok_imgOf same_imgOf length_lt length2_lt
  dict_imgOf hi_imgOf dict2_imgOf hi2_imgOf)
open ConLecheX86.Prove.Kept.Fresh (nodes_of_viewE viewE_of_decodeE dec_bin)
open ConLecheX86.Hand.F2.Prove.Kept.NamesConsts
open ConLecheX86.Hand.F2.Prove.Kept.NamesLater (Tabs LArgs LCells LOK LAcc PLArgs passLaterC)
open ConLecheX86.Hand.Compose.LaterKept (keptL keptOK_L ok_later acc_later irTailUL irTailU_later)

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesPass

variable [XHost]

/-! ## The cells -/

/-- The whole image's cells but the arena's words, the word of the literals and the level names' two tables. -/
def wrestP (M : LMap) (S B : BitVec 64) (x : WholeImg) (hi hi2 : BitVec 32) : SepProp :=
  ((S + 536#64) ↦₆₄ BitVec.ofNat 64 x.env.n) ∗ ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗ HotCellsLam2 S x.img.tlam ∗ HotCellsPi2 S x.img.tpi ∗ ConLecheX86.F2.Prove.View.restW S B x.tv x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    keptRestN M S x.kept ∗ hiCell S hi ∗ hi2Cell S hi2 ∗ ConLecheX86.F2.Prove.View.walkCellsW S x.kept

omit [XHost] in
theorem wrest_split (M : LMap) (S B : BitVec 64) (x : WholeImg) (hi : BitVec 32) (D2 : List Handle) (dw2 : List (BitVec 32)) (ws2 : List (BitVec 64)) (hi2 : BitVec 32) :
    (((S + 536#64) ↦₆₄ BitVec.ofNat 64 x.env.n) ∗ wrest M S B x hi D2 dw2 ws2 hi2) = (R2Cells (S + rOff) D2 dw2 ws2 ∗ wrestP M S B x hi hi2) := by
  unfold wrest wrestP
  ac_rfl

theorem pcells_split (M : LMap) (S B : BitVec 64) (x : WholeImg) :
    WholeCells M S B x = (X86WP.Heap.pointsToWords32 B x.img.us) ∗ (((S + 704#64) ↦₆₄ x.kept.lr) ∗ (RCells (S + rOff) (FrLpu.dict x.kept.mem.fr.lpu) x.kept.mem.fr.lpu.dw x.kept.mem.fr.lpu.ws ∗
      (R2Cells (S + rOff) (FrLpu.dict2 x.kept.mem.fr.lpu) x.kept.mem.fr.lpu.dw2 x.kept.mem.fr.lpu.ws2 ∗ wrestP M S B x (x.kept.mem.fr.lpu.cw.extractLsb' 32 32) (x.kept.mem.fr.lpu.cw2.extractLsb' 32 32)))) := by
  rw [wcells_split, ← wrest_split]
  ac_rfl

/-- The kept tables' cells of `keptRestN` but the list. -/
def keptRestNL (M : LMap) (S : BitVec 64) (k : KeptW) : SepProp :=
  ConLecheX86.Prove.Kept.XCells S k.x ∗ ConLecheX86.Prove.Kept.PairCells S k.p ∗ ConLecheX86.Prove.Kept.LGCells S k.l ∗
    ConLecheX86.Prove.Kept.DCells S ConLecheX86.Prove.View.oRuleB ConLecheX86.Prove.View.oRuleM ConLecheX86.Prove.View.oRuleS k.rule ∗
    ConLecheX86.Prove.Kept.DCells S ConLecheX86.Prove.View.oLeqvB ConLecheX86.Prove.View.oLeqvM ConLecheX86.Prove.View.oLeqvS k.leqv ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗ ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗ ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗ k.lbvI.cells S ∗
    ConLecheX86.Prove.Store.T1MCells S k.t1m ∗ ConLecheX86.Prove.Store.T2MCells S k.t2m ∗ irTailUL S k

omit [XHost] in
theorem keptRestN_later (M : LMap) (S : BitVec 64) (k : KeptW) : keptRestN M S k = (keptRestNL M S k ∗ FrLater.cells S k.mem.fr.later) := by
  unfold keptRestN keptRestNL
  rw [irTailU_later]
  ac_rfl

/-- The whole image's cells but the arena's words, the level names' two tables and the list. -/
def wrestL (M : LMap) (S B : BitVec 64) (x : WholeImg) (hi hi2 : BitVec 32) : SepProp :=
  ((S + 704#64) ↦₆₄ x.kept.lr) ∗ ((S + 536#64) ↦₆₄ BitVec.ofNat 64 x.env.n) ∗ ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗
    ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗ HotCellsApp2 S x.img.tapp ∗ HotCellsLam2 S x.img.tlam ∗ HotCellsPi2 S x.img.tpi ∗ ConLecheX86.F2.Prove.View.restW S B x.tv x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ keptRestNL M S x.kept ∗ hiCell S hi ∗ hi2Cell S hi2 ∗ ConLecheX86.F2.Prove.View.walkCellsW S x.kept

/-- **The cells split**: the arena's words, the two tables, the list, the rest. -/
theorem lcells_split (M : LMap) (S B : BitVec 64) (x : WholeImg) :
    WholeCells M S B x = (X86WP.Heap.pointsToWords32 B x.img.us) ∗ (RCells (S + rOff) (FrLpu.dict x.kept.mem.fr.lpu) x.kept.mem.fr.lpu.dw x.kept.mem.fr.lpu.ws ∗
      (R2Cells (S + rOff) (FrLpu.dict2 x.kept.mem.fr.lpu) x.kept.mem.fr.lpu.dw2 x.kept.mem.fr.lpu.ws2 ∗ (FrLater.cells S x.kept.mem.fr.later ∗
        wrestL M S B x (x.kept.mem.fr.lpu.cw.extractLsb' 32 32) (x.kept.mem.fr.lpu.cw2.extractLsb' 32 32)))) := by
  rw [pcells_split]
  unfold wrestP wrestL
  rw [keptRestN_later]
  ac_rfl

/-- The cells after a call. -/
theorem lcells_after (M : LMap) (S B : BitVec 64) (x : WholeImg) {v : Tabs} (l' : FrLater.Img) {st : Store} (hv : v.OK st) :
    WholeCells M S B (nlImg x (imgOf v.D v.dw v.ws (x.kept.mem.fr.lpu.cw.extractLsb' 32 32) v.D2 v.dw2 v.ws2 (x.kept.mem.fr.lpu.cw2.extractLsb' 32 32)) l') =
      (X86WP.Heap.pointsToWords32 B x.img.us) ∗ (RCells (S + rOff) v.D v.dw v.ws ∗ (R2Cells (S + rOff) v.D2 v.dw2 v.ws2 ∗ (FrLater.cells S l' ∗
        wrestL M S B x (x.kept.mem.fr.lpu.cw.extractLsb' 32 32) (x.kept.mem.fr.lpu.cw2.extractLsb' 32 32)))) := by
  have hD := length_lt hv.1
  have hD2 := length2_lt hv.2
  obtain ⟨f, hf⟩ : ∃ f, imgOf v.D v.dw v.ws (x.kept.mem.fr.lpu.cw.extractLsb' 32 32) v.D2 v.dw2 v.ws2 (x.kept.mem.fr.lpu.cw2.extractLsb' 32 32) = f := ⟨_, rfl⟩
  have e1 : FrLpu.dict f = v.D := by rw [← hf]; exact dict_imgOf v.ws _ hv.1.1 hD
  have e2 : f.cw.extractLsb' 32 32 = x.kept.mem.fr.lpu.cw.extractLsb' 32 32 := by rw [← hf]; exact hi_imgOf v.dw v.ws _ hD
  have e3 : FrLpu.dict2 f = v.D2 := by rw [← hf]; exact dict2_imgOf _ _ hv.2.1 hD2
  have e4 : f.cw2.extractLsb' 32 32 = x.kept.mem.fr.lpu.cw2.extractLsb' 32 32 := by rw [← hf]; exact hi2_imgOf _ _ _ hD2
  have e5 : f.dw = v.dw ∧ f.ws = v.ws ∧ f.dw2 = v.dw2 ∧ f.ws2 = v.ws2 := by rw [← hf]; exact ⟨rfl, rfl, rfl, rfl⟩
  rw [hf, lcells_split]
  show _ ∗ (RCells _ (FrLpu.dict f) f.dw f.ws ∗ (R2Cells _ (FrLpu.dict2 f) f.dw2 f.ws2 ∗ (FrLater.cells S l' ∗ wrestL M S B _ (f.cw.extractLsb' 32 32) (f.cw2.extractLsb' 32 32)))) = _
  rw [e1, e2, e3, e4, e5.1, e5.2.1, e5.2.2.1, e5.2.2.2]
  rfl

/-! ## The bridge -/

/-- The ghost of the routine over the walks' cells. -/
def plOf (y : PWArgs) : PLArgs where
  S := y.w.S
  B := y.w.B
  st := y.w.σ.store
  us := y.w.x.img.us
  lim := y.w.lim
  lo := y.w.lo
  v := ⟨FrLpu.dict y.w.x.kept.mem.fr.lpu, y.w.x.kept.mem.fr.lpu.dw, y.w.x.kept.mem.fr.lpu.ws, FrLpu.dict2 y.w.x.kept.mem.fr.lpu, y.w.x.kept.mem.fr.lpu.dw2, y.w.x.kept.mem.fr.lpu.ws2⟩
  q := y.w.x.kept.mem.fr.later
  t := y.t
  v' := y.v

theorem pass_whole_pre (M : LMap) {L2 : Lim2} (y : PWArgs) (t : MachineData) (hargs : (passWholeC M L2).args y t.noMem) (hacc : (passWholeC M L2).acc y t.noMem) :
    ∃ (x : PLArgs) (F : SepProp), ((passWholeC M L2).pre y t.noMem ⊢ passLaterC.pre x t.noMem ∗ F) ∧ passLaterC.args x t.noMem ∧ passLaterC.acc x t.noMem ∧
      (∀ s, passLaterC.res x t.noMem s → (passLaterC.post x t.noMem s ∗ F ⊢ (passWholeC M L2).post y t.noMem s)) ∧ (∀ s, passLaterC.res x t.noMem s → (passWholeC M L2).res y t.noMem s) ∧
      (∀ a s, passLaterC.ends x t.noMem a s → (passWholeC M L2).ends y t.noMem a s) := by
  obtain ⟨h14, h15, ⟨hdx, hcx, h8⟩, hrep, hdt, hdv, hlim, hroom⟩ := hargs
  obtain ⟨hwa, harea⟩ := hacc
  obtain ⟨himg, hT, henv, hH, hkept⟩ := id hrep
  obtain ⟨hsa, -, -, hka⟩ := id hwa
  have hwf := himg.wf2
  have hok := ok_lpu hkept
  have hla : FrLpu.Acc y.w.S y.w.x.kept.mem.fr.lpu := acc_lpu hka
  have hRI := rinv_of_ok hok hwf.toWF
  have hRI2 := rinv2_of_ok hok hwf.toWF
  refine ⟨plOf y, wrestL M y.w.S y.w.B y.w.x (y.w.x.kept.mem.fr.lpu.cw.extractLsb' 32 32) (y.w.x.kept.mem.fr.lpu.cw2.extractLsb' 32 32), ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h.1⟩
  ·
    show PWCells M y y.w.x _ ⊢ LCells (plOf y).toLArgs _ _ _ ∗ _
    unfold PWCells LCells
    rw [lcells_split]
    exact Entails.of_eq (by simp only [plOf]; ac_rfl)
  · exact ⟨h14, h15, ⟨⟨hwf, himg.arena, ⟨hRI, hRI2⟩, ok_later hkept, fit2_lpu hla, hlim⟩, hdt, hdv⟩, ⟨hdx, hcx, h8⟩, hroom⟩
  · exact ⟨hsa.2.1, RdOK.of_wr (WrOK.sub hsa.1 56 8 (by decide)), (acc_of hla hok).1, (acc_of hla hok).2, (acc2_of hla hok).1, (acc2_of hla hok).2, acc_later hka, harea⟩
  ·
    intro s _
    show (∃∗ b : Bool, ∃∗ v' : Tabs, ∃∗ q' : FrLater.Img, _) ∗ _ ⊢ _
    rw [sepExists_sepConj]
    refine sepExists_elim fun b => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun v' => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun q' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun hφ => ?_
    obtain ⟨⟨⟨hv', -⟩, hq', hqs⟩, h1, hax⟩ := hφ
    obtain ⟨f', hf'⟩ : ∃ f', imgOf v'.D v'.dw v'.ws (y.w.x.kept.mem.fr.lpu.cw.extractLsb' 32 32) v'.D2 v'.dw2 v'.ws2 (y.w.x.kept.mem.fr.lpu.cw2.extractLsb' 32 32) = f' := ⟨_, rfl⟩
    have hokf : FrLpu.OK y.w.fe y.w.σ f' := by rw [← hf']; exact ok_imgOf _ _ hv'.1 hv'.2
    have hleft : PwLeft M L2 y f' q' :=
      ⟨⟨himg, hT, henv, hH, keptOK_L (keptOK_U hkept hkept.1.walkLen hkept.1.stamps hokf) hq'⟩, by rw [← hf']; exact same_imgOf _ _ hok hv'.1 hv'.2, hqs⟩
    refine entails_trans ?_ (sepExists_intro b)
    refine entails_trans ?_ (sepExists_intro ((f', q') : FrLpu.Img × FrLater.Img))
    refine entails_trans ?_ (pure_intro ⟨hleft, h1, hax⟩)
    show LCells (plOf y).toLArgs v' q' _ ∗ _ ⊢ PWCells M y (nlImg y.w.x f' q') _
    unfold PWCells LCells
    rw [← hf', lcells_after M y.w.S y.w.B y.w.x q' hv']
    exact Entails.of_eq (by simp only [plOf]; ac_rfl)

/-- **`names_pass` over the whole image**, from its contract over the walks' cells. -/
theorem pass_whole_meets (M : LMap) {L2 : Lim2} {l : Int64} (h : passLaterC.Meets 0 l) : (passWholeC M L2).Meets 0 l :=
  ConLecheX86.Compose.Bridge.RefineRes.meets_refine_res h fun y t _ _ hargs hacc _ => pass_whole_pre M y t hargs hacc

end ConLecheX86.Hand.F2.Prove.Kept.NamesPass
