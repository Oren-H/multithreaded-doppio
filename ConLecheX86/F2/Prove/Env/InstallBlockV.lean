import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Store.Acc2
import X86WP.Mech.Conseq
import ConLecheX86.Prove.Env.InstallBlockV

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.Store (StoreImg2 StoreImgOK2 StoreCells2 StoreAcc2 HotCells HotCellsApp2 HotCellsLam2 HotCellsPi2)
open ConLecheX86.Prove.Env
open ConLecheX86.Prove.Env.Block (chainOffs nameAt BlockAt Fresh envAfter blockTabs instAll WkSlots LitView
  WkLitNames hsl_wk chainOffs_length)
open ConLecheX86.Prove.Env.LitRes (litSlots hsl)
open ConLecheX86.F2.Prove.Env.InstallBlock (Args ArgsOK blockMC cells)

namespace ConLecheX86.F2.Prove.Env.InstallBlock

/-- The ghost values of a call at the view. -/
structure VArgs where
  st : Store
  E : EnvT
  wk : Wk
  img : StoreImg2
  e : EnvImg
  L : List CInfoH
  j0 : Nat
  hs : List (BitVec 32)
  lr : BitVec 64

namespace VArgs
/-- The block's CREC offsets. -/
def offs (y : VArgs) : List Nat := chainOffs y.e.ews y.j0 y.L.length
/-- The store after the installs (M4a's `installH` folded). -/
def st' (y : VArgs) : Store := (instAll y.wk y.L (y.st, y.E)).1
/-- The table after the installs and the block's tables (M4b's `indArmH`). -/
def E' (y : VArgs) : EnvT := envAfter y.wk y.st y.E y.L (blockTabs y.e.ews y.offs y.L)
/-- The store image with the block's name words written (units `name + 4`). -/
def img' (y : VArgs) : StoreImg2 := { y.img with us := ConLecheX86.F2.Prove.Env.Block.nwFold y.e.ews y.img.us y.offs }
/-- The ENV image with the block's ghost offsets. -/
def e' (y : VArgs) : EnvImg := { y.e with off := y.e.off ++ y.offs }
/-- The word at `S + 704` after the block. -/
def lr' (y : VArgs) : BitVec 64 := (ConLecheX86.F2.Prove.Env.Block.foldM y.e.ews y.hs y.img.us y.lr y.offs).2
end VArgs

/-- The cells at the view: the store, the environment, the H cells, the word at `S + 704`. -/
def vcells (S B : BitVec 64) (img : StoreImg2) (e : EnvImg) (hs : List (BitVec 32)) (lr : BitVec 64) : SepProp :=
  StoreCells2 B S img ∗ EnvCells S e ∗ ((S + 8192#64) ↦₃₂* hs) ∗ ((S + 704#64) ↦₆₄ lr)

/-- What the caller establishes (F11's `ib_install_prefix` after `ovl_pop_to(0)` and the block's CRECs). -/
def VPre (y : VArgs) : Prop :=
  StoreImgOK2 y.st y.img ∧ ConLecheX86.F2.Prove.Env.EnvRep y.st (EnvV.ofT y.E y.wk) y.img { y.e with et := y.j0 } ∧
    y.e.et ≤ y.e.ews.length ∧ BlockAt y.e.ews y.e.et y.j0 y.L ∧ Fresh y.st y.L ∧ WkSlots y.hs y.wk ∧
    WkLitNames y.st y.wk ∧ 101 ≤ y.hs.length ∧ LitView y.st y.lr

variable [XHost]

/-- **The contract of `env_install_block` at the view** (System V; `rdi` = `j0`, `rsi` = `|L|`; `r14` = S,
`r15` = B). -/
def blockC : Contract VArgs where
  pre y t := vcells t.regs.r14.toBitVec t.regs.r15.toBitVec y.img y.e y.hs y.lr
  args y t := t.regs.rdi.toBitVec.toNat = y.j0 ∧ t.regs.rsi.toBitVec.toNat = y.L.length ∧ VPre y
  post y t _ := vcells t.regs.r14.toBitVec t.regs.r15.toBitVec y.img' y.e' y.hs y.lr'
  res y _ _ := StoreImgOK2 y.st' y.img' ∧
    ConLecheX86.F2.Prove.Env.EnvRep y.st' (EnvV.ofT y.E' y.wk) y.img' y.e' ∧ LitView y.st' y.lr'
  acc y t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.img ∧ EnvAcc y.e ∧
    RdOK (t.regs.r14.toBitVec + 8192#64) (4 * y.hs.length)

/-- The machine contract's ghost values for a view call. -/
def VArgs.mx (y : VArgs) : Args := ⟨y.img.us, y.hs, y.lr, y.e.eb, y.e.ews, y.j0, y.L.length⟩

def rest (S : BitVec 64) (img : StoreImg2) (e : EnvImg) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi ∗
    ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)

set_option maxRecDepth 4096 in
omit [XHost] in
/-- The view's cells are the machine contract's and the rest. -/
theorem vcells_split (S B : BitVec 64) (img : StoreImg2) (e : EnvImg) (hs : List (BitVec 32)) (lr : BitVec 64)
    (j n : Nat) : vcells S B img e hs lr = cells ⟨img.us, hs, lr, e.eb, e.ews, j, n⟩ S B img.us lr ∗ rest S img e := by
  unfold vcells cells rest StoreCells2 EnvCells
  dsimp only
  ac_rfl

omit [XHost] in
/-- The ghost offsets do not change the environment's cells. -/
theorem envCells_off (S : BitVec 64) (e : EnvImg) (off : List Nat) :
    EnvCells S { e with off := off } = EnvCells S e := rfl

omit [XHost] in
/-- The machine contract's per-CREC facts from the view's pre. -/
theorem argsOK_of {y : VArgs} (h : VPre y) : ArgsOK y.mx := by
  obtain ⟨hok, hR, het, hB, hF, hW, hWn, hhs, -⟩ := h
  have hcap := hR.ews_cap
  simp only at hcap
  refine ⟨hhs, fun i hi => ?_, fun o ho => ?_⟩
  ·
    simp only [VArgs.mx]
    obtain ⟨k, hk, hki⟩ : ∃ k : WkN, k.idx = i ∧ k.idx ∈ litSlots := by
      simp only [litSlots, List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨.natName, rfl, by decide⟩
      · exact ⟨.natZeroName, rfl, by decide⟩
      · exact ⟨.natSuccName, rfl, by decide⟩
      · exact ⟨.byteArrayName, rfl, by decide⟩
      · exact ⟨.byteArrayMkName, rfl, by decide⟩
      · exact ⟨.arrayName, rfl, by decide⟩
      · exact ⟨.arrayMkName, rfl, by decide⟩
      · exact ⟨.uint8Name, rfl, by decide⟩
      · exact ⟨.uint8OfNatName, rfl, by decide⟩
      · exact ⟨.listName, rfl, by decide⟩
      · exact ⟨.listNilName, rfl, by decide⟩
      · exact ⟨.listConsName, rfl, by decide⟩
      · exact ⟨.stringName, rfl, by decide⟩
      · exact ⟨.stringOfByteArrayName, rfl, by decide⟩
      · exact ⟨.charOfNatName, rfl, by decide⟩
    obtain ⟨v, hv⟩ := hWn _ hki k rfl
    rw [← hk, hsl_wk hW]
    have := ConLecheX86.F2.Prove.Env.name_word_lt hok hv
    simp only [Handle] at this
    omega
  ·
    simp only [VArgs.mx, Args.offs] at ho ⊢
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ho
    have hil : i < y.L.length := by
      have := (List.getElem?_eq_some_iff.mp hi).1; rw [chainOffs_length] at this; exact this
    obtain ⟨c, hc⟩ : ∃ c, y.L[i]? = some c := ⟨y.L[i], List.getElem?_eq_getElem hil⟩
    have hcr := hB.crec i c o hc hi
    obtain ⟨v, hv⟩ := hF.names c (List.mem_of_getElem? hc)
    have hn : nameAt y.e.ews o = c.cv.name := hcr.2.1
    have := hcr.1
    have hw := ConLecheX86.F2.Prove.Env.name_word_lt hok hv
    simp only [Handle] at hw
    refine ⟨by omega, by omega, by rw [hn]; omega⟩

/-- **`env_install_block` meets its view contract** whenever it meets its machine contract. -/
theorem blockC_of_blockMC {d : Nat} {entry : Int64} (h : blockMC.Meets d entry) : blockC.Meets d entry := by
  refine Contract.Meets.refine h ?_
  intro y t m R hargs hacc hm
  obtain ⟨hdi, hsi, hpre⟩ := hargs
  obtain ⟨hsa, hea, hrH⟩ := hacc
  refine ⟨y.mx, rest t.regs.r14.toBitVec y.img y.e, ?_, ⟨hdi, hsi, argsOK_of hpre⟩, ?_, ?_, ?_, ?_⟩
  ·
    show vcells _ _ y.img y.e y.hs y.lr ⊢ cells y.mx _ _ y.img.us y.lr ∗ _
    rw [vcells_split _ _ _ _ _ _ y.j0 y.L.length]
    exact Entails.refl _
  ·
    show RdOK _ (4 * y.img.us.length) ∧ RdOK _ (4 * y.hs.length) ∧ WrOK _ 8 ∧ RdOK _ 8 ∧ RdOK y.e.eb (8 * y.e.ews.length) ∧
      ∀ o ∈ y.offs, WrOK (t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * nameAt y.e.ews o + 16)) 4
    refine ⟨hsa.2.1, hrH, ?_, ?_, RdOK.of_wr hea.1, fun o ho => ?_⟩
    rotate_left 2
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ho
      have hil : i < y.L.length := by
        have := (List.getElem?_eq_some_iff.mp hi).1; rw [VArgs.offs, chainOffs_length] at this; exact this
      have hcr := hpre.2.2.2.1.crec i y.L[i] o (List.getElem?_eq_getElem hil) hi
      obtain ⟨v, hv⟩ := hpre.2.2.2.2.1.names y.L[i] (List.mem_of_getElem? (List.getElem?_eq_getElem hil))
      have hn : nameAt y.e.ews o = y.L[i].cv.name := hcr.2.1
      rw [hn]
      exact hsa.nodes hpre.1 _ (.n v) hv
    · exact hsa.1.sub 704 8 (by omega)
    · exact RdOK.of_wr (hsa.1.sub 1248 8 (by omega))
  ·
    intro s
    have e1 : (ConLecheX86.F2.Prove.Env.Block.foldM y.e.ews y.hs y.img.us y.lr y.offs).1 = y.img'.us := by
      rw [ConLecheX86.F2.Prove.Env.Block.foldM_fst]; rfl
    show cells y.mx _ _ (ConLecheX86.F2.Prove.Env.Block.foldM y.e.ews y.hs y.img.us y.lr y.offs).1
      (ConLecheX86.F2.Prove.Env.Block.foldM y.e.ews y.hs y.img.us y.lr y.offs).2 ∗ _ ⊢
      vcells _ _ y.img' y.e' y.hs y.lr'
    rw [e1, vcells_split _ _ _ _ _ _ y.j0 y.L.length]
    exact Entails.refl _
  ·
    intro s _
    obtain ⟨hok, hR, het, hB, hF, hW, hWn, hhs, hL⟩ := hpre
    have hrep := ConLecheX86.F2.Prove.Env.Block.blockRep (wk := y.wk) hok hR het hB hF
    exact ⟨hrep.1, hrep.2, ConLecheX86.F2.Prove.Env.Block.blockLit hok hR het hB hF hW hWn hL⟩
  · intro a s h; exact h.elim

end ConLecheX86.F2.Prove.Env.InstallBlock
