import ConLecheX86.F2.Prove.Walk.WnRest
import ConLecheX86.F2.Prove.Walk.LrModel
import ConLecheX86.F2.Prove.Walk.WholeCall
import ConLecheX86.F2.Prove.Walk.GoMBase
import ConLecheX86.Prove.F0.GiveUp

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.F5c (LvOK)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW)
open ConLecheX86.F2.Prove.Walk.GoN (MemN)
open ConLecheX86.F2.Prove.Walk.Wn (NumOK NInvQ OldOK keyN oWn wnWords)
open ConLecheX86.Hand.Kept.WkTab (WkAcc)

/-- **The level side of the walk**: the names' and the levels' handles, the cells of the level walk and what holds of
them at a store and its image; `pin` is the address the walk keeps in `r12`. -/
structure LvSide where
  ks : List Handle
  us : List Handle
  pin : BitVec 64
  Img : Type
  cells : BitVec 64 → BitVec 64 → Img → SepProp
  ok : Store → StoreImg2 → Img → Prop
  acc : BitVec 64 → BitVec 64 → Img → Prop
  lv : ∀ {st img i}, ok st img i → LvOK ks us st = true
  grow : ∀ {st st' img img' i}, ok st img i → StoreImgOK2 st img → StoreImgOK2 st' img' → Ext st st' →
    Grow2 img img' → ok st' img' i

/-- The ghost values of a call: those of `inst_rev_go_n`, and the level side's image. -/
structure LrArgs (V : Tables2) (Λ : LvSide) extends GoN.GoMArgs V where
  li : Λ.Img

/-- A stage of the walk. -/
structure LSt (V : Tables2) (Λ : LvSide) where
  st : Store
  img : StoreImg2
  vi : V.Img
  ws : MemN
  li : Λ.Img

/-- The stage at the entry. -/
def LSt.init {V : Tables2} {Λ : LvSide} (x : LrArgs V Λ) : LSt V Λ := ⟨x.st, x.img, x.vi, x.ws, x.li⟩

/-- The walk's cells at a stage. -/
def lrCells {V : Tables2} {Λ : LvSide} (x : LrArgs V Λ) (B S : BitVec 64) (c : LSt V Λ) : SepProp :=
  StoreCells2 B S c.img ∗ V.cells S c.vi ∗ GoN.WalkCellsM S x.toGoMArgs x.gen c.ws ∗ Λ.cells B S c.li

def lrCellsW {V : Tables2} {Λ : LvSide} (x : LrArgs V Λ) (B S : BitVec 64) (c : LSt V Λ) : SepProp :=
  StoreCells2 B S c.img ∗ V.cells S c.vi ∗
    (GoN.StateCells S x.lim x.top x.k ∗ GoN.OldPart S x.wbase c.ws ∗ ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs) ∗ Λ.cells B S c.li

def LrArgs.marked {V : Tables2} {Λ : LvSide} (x : LrArgs V Λ) (m : BitVec 64) : LrArgs V Λ := { x with mark := m }

theorem lrCells_law {V : Tables2} {Λ : LvSide} (x : LrArgs V Λ) (m B S : BitVec 64) (c : LSt V Λ) :
    lrCells (x.marked m) B S c = GoN.MarkLaw m x.lim c.ws ∗ lrCellsW x B S c := by
  show StoreCells2 B S c.img ∗ V.cells S c.vi ∗ (GoN.StateCells S x.lim x.top x.k ∗ GoN.OldPart S x.wbase c.ws ∗
    ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ GoN.MarkLaw m x.lim c.ws) ∗ Λ.cells B S c.li = _
  unfold lrCellsW
  ac_rfl

/-- **What a stage keeps of the entry.** -/
structure LOK {V : Tables2} {Λ : LvSide} (x : LrArgs V Λ) (B S : BitVec 64) (c : LSt V Λ) : Prop where
  ok : StoreImgOK2 c.st c.img
  vok : V.ok c.st c.img c.vi
  vacc : V.acc S c.vi
  grow : Grow2 x.img c.img
  wlen : c.ws.length = aWords
  memo : GoN.MemoInv (lrRest Λ.ks Λ.us x.args x.vs.length) x.q x.args x.vs.length c.st x.gen c.ws
  stamps : GoN.StampsLe x.gen c.ws
  ext : Ext x.st c.st
  args : ArgsDec c.st x.args x.As
  lok : Λ.ok c.st c.img c.li
  lacc : Λ.acc B S c.li

/-- What holds at an entry of either routine besides the visited node. -/
structure LPre {V : Tables2} {Λ : LvSide} (x : LrArgs V Λ) (t : MachineData) : Prop where
  ok : StoreImgOK2 x.st x.img
  vok : V.ok x.st x.img x.vi
  args : ArgsDec x.st x.args x.As
  closed : ∀ (j : Nat) (w : Handle), x.args[j]? = some w → lbrCut x.st w 0 = true
  kn : x.k = x.vs.length
  kok : GoN.KOK x.vs.length x.k
  top : 4 * x.vs.length ≤ x.top.toNat
  wlen : x.ws.length = aWords
  wbase : x.wbase.toNat + 8 * aWords ≤ 2 ^ 64
  memo : GoN.MemoInv (lrRest Λ.ks Λ.us x.args x.vs.length) x.q x.args x.vs.length x.st x.gen x.ws
  stamps : GoN.StampsLe x.gen x.ws
  lok : Λ.ok x.st x.img x.li
  r12 : t.regs.r12.toBitVec = Λ.pin
  /-- the table of the running number is asked for nodes with at most this many values in sight -/
  q : x.q = x.vs.length
  /-- every variable of the visited node that is not bound inside names a value -/
  fits : x.E.looseBVarsBounded (t.regs.rbp.toBitVec.toNat + x.vs.length) = true

/-- The access facts of an entry. -/
def LAcc [XHost] {V : Tables2} {Λ : LvSide} (x : LrArgs V Λ) (t : MachineData) : Prop :=
  StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ WrOK x.wbase (8 * aWords) ∧
    RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) ∧ (WrOK (t.regs.r14.toBitVec + oWn) (8 * wnWords) ∧ WkAcc t.regs.r14.toBitVec) ∧
    Λ.acc t.regs.r15.toBitVec t.regs.r14.toBitVec x.li

/-- What both routines leave: the answer `f` gives from the entry's store, which stands, and a stage. -/
def LPost {V : Tables2} {Λ : LvSide} (x : LrArgs V Λ) (f : Store → Option (Handle × Store)) (t s : MachineData) : SepProp :=
  ∃∗ c : LSt V Λ,
    ⌜f x.st = some (s.regs.rax.toBitVec.toNat, c.st) ∧ Fix f c.st s.regs.rax.toBitVec.toNat ∧
      (c.st.decodeE s.regs.rax.toBitVec.toNat).isSome ∧ LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c⌝ ∗
    lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c

def LPostW {V : Tables2} {Λ : LvSide} (x : LrArgs V Λ) (f : Store → Option (Handle × Store)) (t s : MachineData) : SepProp :=
  ∃∗ c : LSt V Λ,
    ⌜(f x.st = some (s.regs.rax.toBitVec.toNat, c.st) ∧ Fix f c.st s.regs.rax.toBitVec.toNat ∧
      (c.st.decodeE s.regs.rax.toBitVec.toNat).isSome ∧ LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c) ∧ c.ws.nst.wk.mark = x.ws.nst.wk.mark⌝ ∗
    lrCellsW x t.regs.r15.toBitVec t.regs.r14.toBitVec c

variable [XHost]

/-- **The contract of `inst_lr_lc`** (`rdi` = a closed node with level names, `r12` = the pins), entered behind the walk's stack guard, or from
`inst_lr_go_b`, which has none and is at most 14 levels of 48 bytes below the last guard: so the limit is at most 48 + 672 above the stack pointer. -/
noncomputable def lcC (V : Tables2) (Λ : LvSide) (dm dd : Nat) : Contract (LrArgs V Λ) where
  pre x t := lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec (LSt.init x)
  args x t := LPre x t ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ x.st.decodeE t.regs.rdi.toBitVec.toNat = some x.E ∧
    x.st.hasLP t.regs.rdi.toBitVec.toNat = true ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat + 720 ∧ 48 + dm ≤ x.lim.toNat ∧
    t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat
  post x t s := LPost x (lpGo Λ.ks Λ.us t.regs.rdi.toBitVec.toNat) t s
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUp a ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s
  acc x t := LAcc x t

/-- **The contract of `inst_lr_go`** (`rdi` = a node open at the depth `rbp`, with level names; `r13` = the number and the depth). It asks the node's class before it looks at the
stack, so its room is there at the call: every caller has looked, at most 48 bytes above. -/
noncomputable def lrGoC (V : Tables2) (Λ : LvSide) (dm dd : Nat) : Contract (LrArgs V Λ) where
  pre x t := lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec (LSt.init x)
  args x t := LPre x t ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ x.st.decodeE t.regs.rdi.toBitVec.toNat = some x.E ∧
    x.st.hasLP t.regs.rdi.toBitVec.toNat = true ∧ t.regs.rbp.toBitVec.toNat < satLbr ∧
    lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat = false ∧
    t.regs.r13.toBitVec = keyN 0 t.regs.rbp.toBitVec.toNat x.gen.toNat ∧ 48 + dm ≤ x.lim.toNat ∧
    x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat + 48 ∧ t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat
  post x t s := LPost x (go Λ.ks Λ.us x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat) t s
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUp a ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s
  acc x t := LAcc x t

def LrBackX {V : Tables2} {Λ : LvSide} (x : LrArgs V Λ) (dd : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = Kraken.Labels.label! "wk_back" ∧ st.data.regs.r14 = t.regs.r14 ∧ st.data.regs.r15 = t.regs.r15 ∧ st.data.df = false ∧
    ∃ c : LSt V Λ, LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∧
      go Λ.ks Λ.us x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat c.st = go Λ.ks Λ.us x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat x.st ∧
      st.data.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R))

abbrev lrX {V : Tables2} {Λ : LvSide} (dd : Nat) : LrArgs V Λ → SepProp → Int64 → MachineData → MachineState → Prop := fun x => LrBackX x dd

noncomputable def lrWC (V : Tables2) (Λ : LvSide) (dm dd : Nat) : Contract (LrArgs V Λ) :=
  { lrGoC V Λ dm dd with
    pre := fun x t => lrCellsW x t.regs.r15.toBitVec t.regs.r14.toBitVec (LSt.init x)
    post := fun x t s => LPostW x (go Λ.ks Λ.us x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat) t s }

section
omit [XHost]

theorem LPre.marked {V : Tables2} {Λ : LvSide} {x : LrArgs V Λ} {t : MachineData} (h : LPre x t) (m : BitVec 64) : LPre (x.marked m) t :=
  ⟨h.ok, h.vok, h.args, h.closed, h.kn, h.kok, h.top, h.wlen, h.wbase, h.memo, h.stamps, h.lok, h.r12, h.q, h.fits⟩

theorem LOK.of_marked {V : Tables2} {Λ : LvSide} {x : LrArgs V Λ} {m B S : BitVec 64} {c : LSt V Λ} (h : LOK (x.marked m) B S c) : LOK x B S c :=
  ⟨h.ok, h.vok, h.vacc, h.grow, h.wlen, h.memo, h.stamps, h.ext, h.args, h.lok, h.lacc⟩

end

theorem lrW_pre {V : Tables2} {Λ : LvSide} {dm dd : Nat} {x : LrArgs V Λ} {t : MachineData} (h : x.lim.toNat ≤ x.ws.nst.wk.mark.toNat) :
    (lrWC V Λ dm dd).pre x t = (lrGoC V Λ dm dd).pre (x.marked x.ws.nst.wk.mark) t := by
  show lrCellsW x _ _ _ = lrCells (x.marked _) _ _ _
  rw [lrCells_law, GoN.MarkLaw, pure_sepConj_of_true ⟨rfl, h⟩]
  rfl

theorem lrW_post {V : Tables2} {Λ : LvSide} {dm dd : Nat} {x : LrArgs V Λ} {t s : MachineData} :
    (lrGoC V Λ dm dd).post (x.marked x.ws.nst.wk.mark) t s ⊢ (lrWC V Λ dm dd).post x t s := by
  refine SepProp.sepExists_elim fun c => SepProp.pure_elim fun h => ?_
  rw [lrCells_law]
  exact SepProp.pure_elim fun hl => Entails.sepExists_right c (SepProp.pure_intro ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.of_marked⟩, hl.1⟩)

/-- The walk at every smaller reservation (the induction hypothesis). -/
def LrBelow (V : Tables2) (Λ : LvSide) (dm dd : Nat) : Prop :=
  ∀ dd', dd' < dd → MeetsW (lrGoC V Λ dm dd') (lrX dd') dd' (Kraken.Labels.label! "inst_lr_go")

def LrTBelow (V : Tables2) (Λ : LvSide) (dm dd : Nat) : Prop :=
  ∀ dd', dd' < dd → MeetsW (lrGoC V Λ dm dd') (lrX dd') dd' (Kraken.Labels.label! "inst_lr_go_t")

def SilentT (V : Tables2) (Λ : LvSide) (dm : Nat) : Prop :=
  ∀ dd, (∀ dd', dd' ≤ dd → MeetsW (lrGoC V Λ dm dd') (lrX dd') dd' (Kraken.Labels.label! "inst_lr_go")) → MeetsW (lrGoC V Λ dm dd) (lrX dd) dd (Kraken.Labels.label! "inst_lr_go_t")

theorem SilentT.below {V : Tables2} {Λ : LvSide} {dm dd : Nat} (h : SilentT V Λ dm) (ih : LrBelow V Λ dm dd) : LrTBelow V Λ dm dd :=
  fun dd' hd => h dd' fun dd'' h' => ih dd'' (Nat.lt_of_le_of_lt h' hd)

end ConLecheX86.F2.Prove.Walk.Lr
