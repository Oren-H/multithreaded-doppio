import ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.Lend
import ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.Model
import ConLecheX86.Hand.Compose.LpuKept
import ConLecheX86.F2.Prove.View.Laws.FreshEnvCells
import ConLecheX86.F2.Prove.F9.UcLinkWhole
import ConLecheX86.Compose.Bridge.RefineRes
import ConLecheX86.Compose.Bridge.KeptPut
import ConLecheX86.Hand.Lp.Used2Grow
import ConLecheX86.F2.Compose.Bridge.KeptLit
import ConLecheX86.F2.Prove.F9.CrModel
import ConLecheX86.F2.Prove.Kept.FreshMeets

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F9.Lp (PsOK names)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View (WholeImg KeptW wT wEnvCells wEnvOK)
open ConLecheX86.F2.Prove.View.WholeM (WholeCells WholeRep WholeAcc)
open ConLecheX86.F2.Prove.Kept.Fresh (FreshWords FreshW RwRes)
open ConLecheX86.Prove.Store (StoreImg2 StoreCells2 StoreImgOK2 LitCell HotCellsApp2 HotCellsLam2 HotCellsPi2)
open ConLecheX86.Hand.Kept
open ConLecheX86.Hand.Lp (usedN)
open ConLecheX86.Hand.Prove.Lpu (RCells tOff tWords)
open ConLecheX86.Hand.Prove.Lpu.Top (rOff RInv)
open ConLecheX86.Hand.Prove.Lpu2 (R2Cells)
open ConLecheX86.Hand.Prove.Lpu2.Top (RInv2)
open ConLecheX86.Hand.Compose.LpuKept (hiCell hi2Cell irTailU irTailW_split keptU imgOf keptOK_U ok_lpu acc_lpu rinv_of_ok rinv2_of_ok acc_of fit_lpu ok_imgOf same_imgOf length_lt length2_lt dict_imgOf hi_imgOf
  dict2_imgOf hi2_imgOf)

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesConsts

variable [XHost]

/-! ## The marks, whatever the answer -/

/-- **The map's whole representation after a marking walk**, whatever it answered. -/
theorem wholeRep_mark (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {fe : EnvV} {x : WholeImg} {σ : RState} {h : Handle} {b : Bool} {st' : Store} {img' : StoreImg2}
    (hk : WholeRep M L2 fe x σ) (hd : (σ.store.decodeE h).isSome) (hr : markAt σ.store fe h = some (b, st')) (hok' : StoreImgOK2 st' img') (hfw : FreshWords σ.store x.img img') :
    WholeRep M L2 fe { x with img := img' } { σ with store := st' } := by
  obtain ⟨himg, hT, henv, hH, hK, hM⟩ := hk
  have hst := ConLecheX86.F2.Compose.Bridge.KeptMark.mark_store hr
  have hext : σ.store.Ext st' := by rw [hst]; exact ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩
  have hput : ConLecheX86.F2.Compose.Bridge.Kept.StorePut σ.store st' x.img img' := ⟨hst, hfw.1, ConLecheX86.F2.Compose.Bridge.Kept.putWords_of_freshW hfw.2⟩
  have hstep : ConLecheX86.F2.Compose.Bridge.Kept.PutStep σ { σ with store := st' } x.img img' := ⟨hput, rfl⟩
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
  have hR := ConLecheX86.F2.Compose.Bridge.KeptMark.mark_rbase himg.wf hM.res hM.lit he hr
  obtain ⟨hkrel, hlrel, hlive, hllive⟩ := ConLecheX86.F2.Compose.Bridge.KeptMark.mark_rels himg.wf2 hst hfw.2 hK.krel hK.lrel hM.live hM.llive
  exact ⟨hok', ConLecheX86.F2.Prove.View.law_t_put_of_freshW hT himg hok' hput hfw.2, ConLecheX86.F2.Prove.View.law_env_put henv himg hok' hput, L.h_step hH hext,
    ConLecheX86.F2.Compose.Bridge.Kept.keptOKW_putStep (t := x.kept.x) (p := x.kept.p) (h := x.kept.mem.fr.home) (l := x.kept.l) (m1 := x.kept.t1m) (m2 := x.kept.t2m) hK himg hstep hkrel hlrel rfl rfl rfl rfl rfl rfl rfl rfl hK.hbound.1,
    ConLecheX86.F2.Compose.Bridge.KeptM.keptMore_putStepM (t := x.kept.x) (p := x.kept.p) (h := x.kept.mem.fr.home) (l := x.kept.l) (m1 := x.kept.t1m) (m2 := x.kept.t2m) hM hstep hlive hllive hR himg.wf⟩

/-! ## The contract -/

/-- The ghost of a call: the image, the model's state, the list's words, the stack. -/
structure WArgsN where
  S : BitVec 64
  B : BitVec 64
  fe : EnvV
  x : WholeImg
  σ : RState
  lim : BitVec 64
  lo : BitVec 64
  pv : List (BitVec 32)
  h : Handle

/-- The image after the call: the arena `img'`, the level names' table `f'`. -/
def ncImg (x : WholeImg) (img' : StoreImg2) (f' : FrLpu.Img) : WholeImg := { x with img := img', kept := keptU x.kept x.kept.gen x.kept.walk f' }

/-- **What the call leaves**, with its answer `b`. -/
structure NcLeft (M : LMap) (L2 : Lim2) (y : WArgsN) (b : Bool) (st' : Store) (img' : StoreImg2) (f' : FrLpu.Img) : Prop where
  rep : WholeRep M L2 y.fe (ncImg y.x img' f') { y.σ with store := st' }
  same : FrLpu.Same y.x.kept.mem.fr.lpu f'
  fresh : FreshWords y.σ.store y.x.img img'
  store : st' = { y.σ.store with res := st'.res }
  says : NcStore y.fe y.σ.store (names y.pv) y.h b st'

/-- The cells of a call at the image `x`. -/
def WCells (ro : Bool) (M : LMap) (y : WArgsN) (x : WholeImg) (Lp p : BitVec 64) : SepProp :=
  WholeCells M y.S y.B x ∗ (((y.S + 56#64) ↦₆₄ y.lim) ∗ (memRegion y.lo (p.toNat - y.lo.toNat) ∗ lst ro Lp y.pv))

/-- **The contract of `names_consts`** over the whole image, at the map `M`. -/
def namesWholeC (ro : Bool) (M : LMap) (L2 : Lim2) : Contract WArgsN where
  pre y t := WCells ro M y y.x t.regs.rdi.toBitVec t.regs.rsp.toBitVec
  args y t := t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsi.toBitVec.toNat = y.h ∧ WholeRep M L2 y.fe y.x y.σ ∧ (y.σ.store.decodeE y.h).isSome = true ∧ PsOK y.pv ∧
    y.lo.toNat + 80 ≤ y.lim.toNat ∧ y.lo.toNat + 80 ≤ t.regs.rsp.toBitVec.toNat
  post y t s := ∃∗ b : Bool, ∃∗ p : Store × StoreImg2 × FrLpu.Img, ⌜NcLeft M L2 y b p.1 p.2.1 p.2.2 ∧ s.regs.rax.toBitVec.toNat = b.toNat⌝ ∗
    WCells ro M y (ncImg y.x p.2.1 p.2.2) t.regs.rdi.toBitVec t.regs.rsp.toBitVec
  ends _ t a s := GiveUpAt t a s
  acc y t := WholeAcc M y.S y.B y.x ∧ StackArea y.lo t.regs.rsp.toBitVec ∧ RdOK t.regs.rdi.toBitVec (4 * y.pv.length)

/-! ## The cells -/

/-- The kept tables' cells but the walk's three, the word of the literals and the level names' table. -/
def keptRestN (M : LMap) (S : BitVec 64) (k : KeptW) : SepProp :=
  ConLecheX86.Prove.Kept.XCells S k.x ∗ ConLecheX86.Prove.Kept.PairCells S k.p ∗ ConLecheX86.Prove.Kept.LGCells S k.l ∗
    ConLecheX86.Prove.Kept.DCells S ConLecheX86.Prove.View.oRuleB ConLecheX86.Prove.View.oRuleM ConLecheX86.Prove.View.oRuleS k.rule ∗
    ConLecheX86.Prove.Kept.DCells S ConLecheX86.Prove.View.oLeqvB ConLecheX86.Prove.View.oLeqvM ConLecheX86.Prove.View.oLeqvS k.leqv ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗ ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗ ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗ k.lbvI.cells S ∗
    ConLecheX86.Prove.Store.T1MCells S k.t1m ∗ ConLecheX86.Prove.Store.T2MCells S k.t2m ∗ irTailU S k

omit [XHost] in
theorem keptRestLM_lpu (M : LMap) (S : BitVec 64) (k : KeptW) : ConLecheX86.F2.Compose.Bridge.KeptLit.keptRestLM M S k = (keptRestN M S k ∗ FrLpu.cells S k.mem.fr.lpu) := by
  unfold keptRestN
  simp only [ConLecheX86.F2.Compose.Bridge.KeptLit.keptRestLM, irTailW_split, sepConj_assoc]

/-- The whole image's cells but the arena's words, the word of the literals, the overlay's word and the first tier of the level names' table. -/
def wrest (M : LMap) (S B : BitVec 64) (x : WholeImg) (hi : BitVec 32) (D2 : List Handle) (dw2 : List (BitVec 32)) (ws2 : List (BitVec 64)) (hi2 : BitVec 32) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗ HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗ HotCellsPi2 S x.img.tpi ∗ ConLecheX86.F2.Prove.View.restW S B x.tv x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    keptRestN M S x.kept ∗ hiCell S hi ∗ R2Cells (S + rOff) D2 dw2 ws2 ∗ hi2Cell S hi2 ∗ ConLecheX86.F2.Prove.View.walkCellsW S x.kept

theorem wcells_split (M : LMap) (S B : BitVec 64) (x : WholeImg) :
    WholeCells M S B x = (X86WP.Heap.pointsToWords32 B x.img.us) ∗ (((S + 704#64) ↦₆₄ x.kept.lr) ∗ (((S + 536#64) ↦₆₄ BitVec.ofNat 64 x.env.n) ∗
      (RCells (S + rOff) (FrLpu.dict x.kept.mem.fr.lpu) x.kept.mem.fr.lpu.dw x.kept.mem.fr.lpu.ws ∗
        wrest M S B x (x.kept.mem.fr.lpu.cw.extractLsb' 32 32) (FrLpu.dict2 x.kept.mem.fr.lpu) x.kept.mem.fr.lpu.dw2 x.kept.mem.fr.lpu.ws2 (x.kept.mem.fr.lpu.cw2.extractLsb' 32 32)))) := by
  have h1 := ConLecheX86.F2.Prove.View.whole_fresh_cells S B x.tv x.env
  have h2 : ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B x.kept = ((((S + 704#64) ↦₆₄ x.kept.lr) ∗ (keptRestN M S x.kept ∗ FrLpu.cells S x.kept.mem.fr.lpu)) ∗ ConLecheX86.F2.Prove.View.walkCellsW S x.kept) := by
    rw [ConLecheX86.F2.Prove.View.WholeM.keptCellsW_split, ConLecheX86.F2.Compose.Bridge.KeptLit.keptRestW_lit, keptRestLM_lpu]
    rfl
  unfold WholeCells wrest
  rw [h2, ConLecheX86.Hand.Compose.LpuKept.cells_split, ← sepConj_assoc (wT.cells S x.tv), h1]
  show StoreCells2 B S x.img ∗ ((((S + 536#64) ↦₆₄ BitVec.ofNat 64 x.env.n) ∗ _) ∗ _) = _
  unfold StoreCells2
  ac_rfl

/-- The cells after a call. -/
theorem wcells_after (M : LMap) (S B : BitVec 64) (x : WholeImg) (us' : List (BitVec 32)) {D' : List Handle} {dw' : List (BitVec 32)} {ws' : List (BitVec 64)} {st : Store}
    (hR : RInv st D' dw' ws') (hR2 : RInv2 st D' (FrLpu.dict2 x.kept.mem.fr.lpu) x.kept.mem.fr.lpu.dw2 x.kept.mem.fr.lpu.ws2) :
    WholeCells M S B (ncImg x { x.img with us := us' } (imgOf D' dw' ws' (x.kept.mem.fr.lpu.cw.extractLsb' 32 32) (FrLpu.dict2 x.kept.mem.fr.lpu) x.kept.mem.fr.lpu.dw2 x.kept.mem.fr.lpu.ws2
        (x.kept.mem.fr.lpu.cw2.extractLsb' 32 32))) =
      (X86WP.Heap.pointsToWords32 B us') ∗ (((S + 704#64) ↦₆₄ x.kept.lr) ∗ (((S + 536#64) ↦₆₄ BitVec.ofNat 64 x.env.n) ∗ (RCells (S + rOff) D' dw' ws' ∗
        wrest M S B x (x.kept.mem.fr.lpu.cw.extractLsb' 32 32) (FrLpu.dict2 x.kept.mem.fr.lpu) x.kept.mem.fr.lpu.dw2 x.kept.mem.fr.lpu.ws2 (x.kept.mem.fr.lpu.cw2.extractLsb' 32 32)))) := by
  have hD := length_lt hR
  have hD2 := length2_lt hR2
  rw [wcells_split]
  have e1 : FrLpu.dict (ncImg x { x.img with us := us' } (imgOf D' dw' ws' (x.kept.mem.fr.lpu.cw.extractLsb' 32 32) (FrLpu.dict2 x.kept.mem.fr.lpu) x.kept.mem.fr.lpu.dw2 x.kept.mem.fr.lpu.ws2
        (x.kept.mem.fr.lpu.cw2.extractLsb' 32 32))).kept.mem.fr.lpu = D' := dict_imgOf ws' _ hR.1 hD
  have e2 : (ncImg x { x.img with us := us' } (imgOf D' dw' ws' (x.kept.mem.fr.lpu.cw.extractLsb' 32 32) (FrLpu.dict2 x.kept.mem.fr.lpu) x.kept.mem.fr.lpu.dw2 x.kept.mem.fr.lpu.ws2
        (x.kept.mem.fr.lpu.cw2.extractLsb' 32 32))).kept.mem.fr.lpu.cw.extractLsb' 32 32 = x.kept.mem.fr.lpu.cw.extractLsb' 32 32 := hi_imgOf dw' ws' _ hD
  have e3 : FrLpu.dict2 (ncImg x { x.img with us := us' } (imgOf D' dw' ws' (x.kept.mem.fr.lpu.cw.extractLsb' 32 32) (FrLpu.dict2 x.kept.mem.fr.lpu) x.kept.mem.fr.lpu.dw2 x.kept.mem.fr.lpu.ws2
        (x.kept.mem.fr.lpu.cw2.extractLsb' 32 32))).kept.mem.fr.lpu = FrLpu.dict2 x.kept.mem.fr.lpu := dict2_imgOf _ _ hR2.1 hD2
  have e4 : (ncImg x { x.img with us := us' } (imgOf D' dw' ws' (x.kept.mem.fr.lpu.cw.extractLsb' 32 32) (FrLpu.dict2 x.kept.mem.fr.lpu) x.kept.mem.fr.lpu.dw2 x.kept.mem.fr.lpu.ws2
        (x.kept.mem.fr.lpu.cw2.extractLsb' 32 32))).kept.mem.fr.lpu.cw2.extractLsb' 32 32 = x.kept.mem.fr.lpu.cw2.extractLsb' 32 32 := hi2_imgOf _ _ _ hD2
  rw [e1, e2, e3, e4]
  rfl

/-! ## The bridge -/

/-- The ghost of the routine over the walk's cells. -/
def nxOf (y : WArgsN) : TArgs :=
  ⟨⟨⟨y.σ.store, y.σ.store.res, y.x.img.us, { y.fe with ovl := [] }, y.x.kept.lr.getLsbD 0, (y.x.kept.lr.getLsbD 1, y.x.kept.lr.getLsbD 2), y.x.kept.lr, y.lim, y.lo, y.h⟩, y.S + rOff, usedN y.σ.store,
    FrLpu.dict y.x.kept.mem.fr.lpu, y.x.kept.mem.fr.lpu.dw, y.x.kept.mem.fr.lpu.ws⟩, y.pv, BitVec.ofNat 64 y.x.env.n⟩

theorem names_whole_pre (ro : Bool) (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (y : WArgsN) (t : MachineData) (hargs : (namesWholeC ro M L2).args y t.noMem)
    (hacc : (namesWholeC ro M L2).acc y t.noMem) :
    ∃ (x : TArgs) (F : SepProp), ((namesWholeC ro M L2).pre y t.noMem ⊢ (namesConstsB ro).pre x t.noMem ∗ F) ∧ (namesConstsB ro).args x t.noMem ∧ (namesConstsB ro).acc x t.noMem ∧
      (∀ s, (namesConstsB ro).res x t.noMem s → ((namesConstsB ro).post x t.noMem s ∗ F ⊢ (namesWholeC ro M L2).post y t.noMem s)) ∧ (∀ s, (namesConstsB ro).res x t.noMem s → (namesWholeC ro M L2).res y t.noMem s) ∧
      (∀ a s, (namesConstsB ro).ends x t.noMem a s → (namesWholeC ro M L2).ends y t.noMem a s) := by
  obtain ⟨h14, h15, hsi, hrep, hd, hps, hlim, hroom⟩ := hargs
  obtain ⟨hwa, harea, hrP⟩ := hacc
  obtain ⟨himg, hT, henv, hH, hkept⟩ := id hrep
  obtain ⟨hsa, -, -, hka⟩ := id hwa
  have hwf := himg.wf2
  have hok := ok_lpu hkept
  have hla : FrLpu.Acc y.S y.x.kept.mem.fr.lpu := acc_lpu hka
  have hRI := rinv_of_ok hok hwf.toWF
  have hRI2 := rinv2_of_ok hok hwf.toWF
  have hfr := ConLecheX86.F2.Prove.View.whole_fresh_ok himg hT henv
  have hres : ({ y.σ.store with res := y.σ.store.res } : Store) = y.σ.store := rfl
  have hG0 : Good (nxOf y).a (nxOf y).a.st0 := ⟨himg.arena, FreshW.refl _ _, List.prefix_rfl, hRI.1, hRI.2.1, hRI.2.2⟩
  refine ⟨nxOf y, wrest M y.S y.B y.x (y.x.kept.mem.fr.lpu.cw.extractLsb' 32 32) (FrLpu.dict2 y.x.kept.mem.fr.lpu) y.x.kept.mem.fr.lpu.dw2 y.x.kept.mem.fr.lpu.ws2
    (y.x.kept.mem.fr.lpu.cw2.extractLsb' 32 32), ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h.1⟩
  ·
    show WCells ro M y y.x _ _ ⊢ (lst ro _ _ ∗ TRest t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec (nxOf y) (nxOf y).a.st0 _) ∗ _
    rw [h14, h15]
    unfold WCells TRest NCells ConLecheX86.F2.Prove.Kept.Fresh.rwCells
    rw [wcells_split]
    exact Entails.of_eq (by simp only [nxOf, NArgs.st0]; ac_rfl)
  ·
    refine ⟨hsi, ?_, hG0, hd, hps, by rw [h14]; rfl, hroom⟩
    rw [h14, h15]
    exact ⟨hwf, hfr.2, rfl, rfl, ConLecheX86.Hand.Lp.usedN_spec hwf.toWF, hlim, fit_lpu hla, hsa.2.1, RdOK.of_wr hsa.1, (acc_of hla hok).1, (acc_of hla hok).2, hsa.nodes himg⟩
  · exact ⟨harea, hrP⟩
  ·
    intro s _
    show (∃∗ b : Bool, ∃∗ v : NSt, ⌜NTop (nxOf y) b v ∧ s.regs.rax.toBitVec.toNat = b.toNat⌝ ∗ (lst ro _ _ ∗ TRest t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec (nxOf y) v _)) ∗ _ ⊢ _
    rw [sepExists_sepConj]
    refine sepExists_elim fun b => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun v => ?_
    rw [sepConj_assoc]
    refine pure_elim fun hφ => ?_
    obtain ⟨⟨hG, hyes, hno⟩, hax⟩ := hφ
    have hR' : RInv y.σ.store v.D v.dw v.ws := ⟨hG.dict, hG.len, hG.inv⟩
    have hR2' : RInv2 y.σ.store v.D (FrLpu.dict2 y.x.kept.mem.fr.lpu) y.x.kept.mem.fr.lpu.dw2 y.x.kept.mem.fr.lpu.ws2 := ⟨hRI2.1, hRI2.2.1, hRI2.2.2.prefix1 hG.grow hG.inv.nodup⟩
    let f' := imgOf v.D v.dw v.ws (y.x.kept.mem.fr.lpu.cw.extractLsb' 32 32) (FrLpu.dict2 y.x.kept.mem.fr.lpu) y.x.kept.mem.fr.lpu.dw2 y.x.kept.mem.fr.lpu.ws2 (y.x.kept.mem.fr.lpu.cw2.extractLsb' 32 32)
    let st' : Store := { y.σ.store with res := v.vis }
    let img' : StoreImg2 := { y.x.img with us := v.us }
    have hfw : FreshWords y.σ.store y.x.img img' := ⟨rfl, hG.fr⟩
    have hok' : StoreImgOK2 st' img' := ConLecheX86.F2.Prove.Kept.Fresh.StoreImgOK2_res himg v.vis v.us hG.ar hG.fr
    have hrep1 : WholeRep M L2 y.fe { y.x with kept := keptU y.x.kept y.x.kept.gen y.x.kept.walk f' } y.σ :=
      ⟨himg, hT, henv, hH, keptOK_U hkept hkept.1.walkLen hkept.1.stamps (ok_imgOf _ _ hR' hR2')⟩
    have hmark : (nxOf y).ovl = 0#64 → ∀ r, RwRes (nxOf y).a.r r v.vis → y.fe.ovl = [] ∧ markAt y.σ.store y.fe y.h = some (r, st') := by
      intro h0 r hr
      have hV := hfr.1.mp h0
      have hl := ConLecheX86.F2.Prove.F9.Cr.litWord_flags (ConLecheX86.F2.Prove.F9.Uc.hnames_of_hOKW hH hkept.2.lit.1) (ConLecheX86.F2.Prove.F9.Uc.hwk_of_hOKW hH) hV
      refine ⟨hV, markAt_of hV ?_⟩
      have hr' : crGo { y.σ.store with res := {} } { y.fe with ovl := [] } (y.x.kept.lr.getLsbD 0) (y.x.kept.lr.getLsbD 1, y.x.kept.lr.getLsbD 2) {} y.h y.σ.store.res = some (r, v.vis) := hr
      rw [ConLecheX86.Compose.Bridge.Kept.envV_ovl_nil hV, hl.1, hl.2] at hr'
      exact hr'
    have hsay : NcStore y.fe y.σ.store (names y.pv) y.h b st' := by
      refine ⟨fun hb => ?_, fun hb => ?_⟩
      · obtain ⟨g1, g2, N, hN, hNP⟩ := hyes hb
        refine ⟨?_, (hmark g2 _ g1).2⟩
        obtain ⟨ve, hve⟩ := ConLecheX86.Prove.Kept.Fresh.viewE_of_decodeE hd
        rw [ConLecheX86.Hand.Lp.allLP_of_usedN hve hN]
        congr 1
        rw [decide_eq_true_iff]
        intro n hn
        exact List.contains_iff_mem.mpr (hNP n hn)
      · rcases hno hb with rfl | ⟨h0, r, hr⟩
        · exact .inl rfl
        · obtain ⟨hV, hm⟩ := hmark h0 r hr
          exact .inr ⟨hV, r, hm⟩
    have hleft : NcLeft M L2 y b st' img' f' := by
      refine ⟨?_, same_imgOf _ _ hok hR' hR2', hfw, rfl, hsay⟩
      cases b
      · rcases hno rfl with hv | ⟨h0, r, hr⟩
        · have e1 : st' = y.σ.store := by show ({ y.σ.store with res := v.vis } : Store) = _; rw [hv]; rfl
          have e2 : img' = y.x.img := by show ({ y.x.img with us := v.us } : StoreImg2) = _; rw [hv]; rfl
          show WholeRep M L2 y.fe (ncImg y.x img' f') { y.σ with store := st' }
          rw [e1, e2]
          exact hrep1
        · exact wholeRep_mark M L hrep1 hd (hmark h0 r hr).2 hok' hfw
      · obtain ⟨g1, g2, -⟩ := hyes rfl
        exact wholeRep_mark M L hrep1 hd (hmark g2 _ g1).2 hok' hfw
    refine entails_trans ?_ (sepExists_intro b)
    refine entails_trans ?_ (sepExists_intro ((st', img', f') : Store × StoreImg2 × FrLpu.Img))
    refine entails_trans ?_ (pure_intro ⟨hleft, hax⟩)
    show _ ⊢ WCells ro M y (ncImg y.x img' f') _ _
    rw [h14, h15]
    unfold WCells TRest NCells ConLecheX86.F2.Prove.Kept.Fresh.rwCells
    rw [wcells_after M y.S y.B y.x v.us hR' hR2']
    exact Entails.of_eq (by simp only [nxOf]; ac_rfl)

/-- **`names_consts` over the whole image**, from its contract over the walk's cells. -/
theorem names_whole_meets (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {l : Int64} (h : namesConstsC.Meets 0 l) (ro : Bool) : (namesWholeC ro M L2).Meets 0 l :=
  ConLecheX86.Compose.Bridge.RefineRes.meets_refine_res (namesConstsB_meets h ro) fun y t _ _ hargs hacc _ => names_whole_pre ro M L y t hargs hacc

end ConLecheX86.Hand.F2.Prove.Kept.NamesConsts
