import ConLecheX86.Prove.Pins.View
import ConLecheX86.Prove.Pins.Fresh
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86.Prove.F1.PsStr
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Pins.ReadSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins

/-! ## The readers' memory besides the store -/

/-- The ghost values of the readers' other cells. -/
structure Env where
  W : BitVec 64
  scr : Scratch
  slot : List (BitVec 64)
  sbase : BitVec 64
  sbuf : List (BitVec 8)
  lr : BitVec 64
  cap : Nat

/-- The sizes. -/
def EnvOK (e : Env) : Prop :=
  ScratchOK e.scr ∧ e.slot.length = 2 ∧ (e.sbuf.length = e.cap ∧ 0 < e.cap ∧ e.cap ≤ 2 ^ 28) ∧
    e.W.toNat + 2 ^ 23 < 2 ^ 64

/-- What a reader below `pn_blob` keeps of them: all but PNLL and the slot. -/
def EnvKeep (e e' : Env) : Prop :=
  e'.W = e.W ∧ e'.scr.tmp = e.scr.tmp ∧ e'.sbase = e.sbase ∧ e'.sbuf = e.sbuf ∧ e'.lr = e.lr ∧ e'.cap = e.cap

/-- What `pn_blob` keeps: all but PNLL, PNTMP and the slot. -/
def EnvKeepB (e e' : Env) : Prop :=
  e'.W = e.W ∧ e'.sbase = e.sbase ∧ e'.sbuf = e.sbuf ∧ e'.lr = e.lr ∧ e'.cap = e.cap

variable [XHost]

/-- The cells. -/
def EnvCells (S : BitVec 64) (e : Env) : SepProp :=
  ((S + 840#64) ↦₆₄ e.W) ∗ ScratchCells e.W e.scr ∗ ((S + 864#64) ↦₆₄* e.slot) ∗
    ((S + 1616#64) ↦₆₄ᵣ e.sbase) ∗ (e.sbase ↦ₛ e.sbuf) ∗ (F1.PsStr.clsAddr ↦ᵣ F1.PsStr.clsBytes) ∗
    LitCell S e.lr ∗ ((S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 e.cap)

/-- Their access facts. -/
def EnvAcc (S : BitVec 64) (e : Env) : Prop :=
  RdOK (S + 840#64) 8 ∧ WrOK (e.W + 16384#64) (4 * 4096) ∧ WrOK (e.W + 32768#64) (8 * 131072) ∧
    WrOK (S + 864#64) 16 ∧ RdOK (S + 1616#64) 8 ∧ WrOK e.sbase e.cap ∧ RdOK F1.PsStr.clsAddr 512 ∧
    RdOK (S + 704#64) 8

/-- A declared handle is below the arena top (true of the real stores: a declared handle is a name node). With
it, a maker that makes a NEW name node (at the old top, word 2 zero) keeps `DeclWordOK`. -/
def DeclLive (st : Store) : Prop :=
  ∀ h : Handle, st.declOf h ≠ 0 → h < st.top

/-- The store facts every reader keeps besides `StoreOK`: the literal word, the declaration words, and that
declared handles are nodes below the top. -/
def StoreEnvOK (st : Store) (w : WholeImg) (e : Env) : Prop :=
  LitResOK st e.lr ∧ DeclWordOK st w.img.ws ∧ DeclLive st

/-- Every handle of a blob's table decodes at its sort (M6's link carries it as `TRel`). -/
def TabDec (st : Store) (tab : Array HVal) : Prop :=
  ∀ j (hj : j < tab.size), match tab[j] with
    | .n h => (st.decodeN h).isSome = true
    | .l h => (st.decodeL h).isSome = true
    | .e h => (st.decodeE h).isSome = true

/-! ## `pn_entry`: one entry line, read, checked and made -/

/-- The ghost values of a call of `pn_entry` (and of `pn_idname`). -/
structure EntArgs where
  p : BitVec 64
  L : List (BitVec 8)
  i : Nat
  st : Store
  w : WholeImg
  anonH : Handle
  lzH : Handle
  e : Env
  tab : Array HVal

/-- The facts of the entry: M6 reads the entry `en` from the line's front (`rdEntry`) in `n` bytes, and its
handle-level step `entH` gives `hv` and the store `st'`; the machine's result is `hv`'s slot word. -/
def EntRes (x : EntArgs) (st' : Store) (rax rdx : BitVec 64) : Prop :=
  ∃ n en hv, rdEntry (F1.line x.L) = some (en, (F1.line x.L).drop n) ∧ n ≤ x.L.length ∧
    0x0A#8 ∉ x.L.take n ∧ entH x.anonH x.lzH x.tab en x.st = some (hv, st') ∧ hdlOf hv < 2 ^ 32 ∧
    TabDec st' (x.tab.push hv) ∧ rax = slotOf hv ∧ rdx = x.p + BitVec.ofNat 64 n

def pnEntryC : Contract EntArgs where
  pre x t := (x.p ↦ᵣ x.L) ∗ WholeCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.w ∗
    EnvCells t.regs.r14.toBitVec x.e
  args x t := t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec.toNat = x.i ∧ F1.LineInv x.L ∧
    StoreOK x.st x.w x.anonH x.lzH ∧ StoreEnvOK x.st x.w x.e ∧ EnvOK x.e ∧ TmpOK x.e.scr.tmp x.tab ∧
    x.tab.size = x.i ∧ TabDec x.st x.tab
  post x t s := ∃∗ st' : Store, ∃∗ w' : WholeImg, ∃∗ e' : Env,
    ⌜EntRes x st' s.regs.rax.toBitVec s.regs.rdx.toBitVec ∧ StoreOK st' w' x.anonH x.lzH ∧
      StoreEnvOK st' w' e' ∧ WGrow x.w w' ∧ WholeAcc t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∧
      EnvOK e' ∧ EnvKeep x.e e' ∧ Store.Ext x.st st' ∧ ConLecheX86.Compose.Bridge.FreshFrom x.st st' w'.img ∧ WGeo x.w w'⌝ ∗
    ((x.p ↦ᵣ x.L) ∗ WholeCells t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∗ EnvCells t.regs.r14.toBitVec e')
  res _ _ _ := True
  ends _ t a s := F1.GiveUpAt t a s
  acc x t := RdOK x.p x.L.length ∧ WholeAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.w ∧
    EnvAcc t.regs.r14.toBitVec x.e

/-! ## `pn_idname`: the name of a type pin -/

/-- `pn_idname`'s facts: M6 reads the string `s` at the cursor (`rdStr`), `nameOfStr s` is a name `nm`, and
M1's `encodeN nm` (M6's `nameH`) gives the handle `rax` and the store `st'`. -/
def IdRes (x : EntArgs) (st' : Store) (rax rdx : BitVec 64) : Prop :=
  ∃ n s nm h, rdStr (F1.line x.L) = some (s, (F1.line x.L).drop n) ∧ n ≤ x.L.length ∧
    0x0A#8 ∉ x.L.take n ∧ nameOfStr s = some nm ∧ nameH nm x.st = some (h, st') ∧
    rax = BitVec.ofNat 64 h ∧ rdx = x.p + BitVec.ofNat 64 n

def pnIdnameC : Contract EntArgs where
  pre x t := (x.p ↦ᵣ x.L) ∗ WholeCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.w ∗
    EnvCells t.regs.r14.toBitVec x.e ∗
    ((Kraken.Labels.label! "pn_idname__cls").toBitVec ↦ᵣ Tabs.idnameCls)
  args x t := t.regs.rdi.toBitVec = x.p ∧ F1.LineInv x.L ∧ StoreOK x.st x.w x.anonH x.lzH ∧
    StoreEnvOK x.st x.w x.e ∧ EnvOK x.e
  post x t s := ∃∗ st' : Store, ∃∗ w' : WholeImg, ∃∗ e' : Env,
    ⌜IdRes x st' s.regs.rax.toBitVec s.regs.rdx.toBitVec ∧ StoreOK st' w' x.anonH x.lzH ∧
      StoreEnvOK st' w' e' ∧ WGrow x.w w' ∧ WholeAcc t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∧
      EnvOK e' ∧ EnvKeep x.e e' ∧ Store.Ext x.st st' ∧ ConLecheX86.Compose.Bridge.FreshFrom x.st st' w'.img ∧ WGeo x.w w'⌝ ∗
    ((x.p ↦ᵣ x.L) ∗ WholeCells t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∗
      EnvCells t.regs.r14.toBitVec e' ∗ ((Kraken.Labels.label! "pn_idname__cls").toBitVec ↦ᵣ Tabs.idnameCls))
  res _ _ _ := True
  ends _ t a s := F1.GiveUpAt t a s
  acc x t := RdOK x.p x.L.length ∧ WholeAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.w ∧
    EnvAcc t.regs.r14.toBitVec x.e ∧ RdOK (Kraken.Labels.label! "pn_idname__cls").toBitVec 256

/-! ## `pn_blob`: one share table, entry by entry -/

/-- The ghost values of a call of `pn_blob` (and of the line readers above it). -/
structure BlobArgs where
  p : BitVec 64
  L : List (BitVec 8)
  m : Nat
  st : Store
  w : WholeImg
  anonH : Handle
  lzH : Handle
  e : Env

/-- `pn_blob`'s facts: the bytes it read are whole lines `ls0` that M6's `rdBlob` reads exactly, to the blob
`bl`, and M6's `blobH` interns it on the store to the root's handle `rax`. -/
def BlobRes (x : BlobArgs) (st' : Store) (rax rdx : BitVec 64) : Prop :=
  ∃ n ls0 bl h, n ≤ x.m ∧ LinesAt x.L n ls0 ∧ Reads rdBlob ls0 bl ∧ blobH x.anonH x.lzH bl x.st = some (h, st') ∧
    rax = BitVec.ofNat 64 h ∧ rdx = x.p + BitVec.ofNat 64 n

def pnBlobC : Contract BlobArgs where
  pre x t := (x.p ↦ᵣ x.L) ∗ WholeCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.w ∗
    EnvCells t.regs.r14.toBitVec x.e ∗
    ((Kraken.Labels.label! "pn_blob__lits").toBitVec ↦ᵣ Tabs.blobLits)
  args x t := t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec = x.p + BitVec.ofNat 64 x.m ∧ EndInv x.L x.m ∧
    StoreOK x.st x.w x.anonH x.lzH ∧ StoreEnvOK x.st x.w x.e ∧ EnvOK x.e
  post x t s := ∃∗ st' : Store, ∃∗ w' : WholeImg, ∃∗ e' : Env,
    ⌜BlobRes x st' s.regs.rax.toBitVec s.regs.rdx.toBitVec ∧ StoreOK st' w' x.anonH x.lzH ∧
      StoreEnvOK st' w' e' ∧ WGrow x.w w' ∧ WholeAcc t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∧
      EnvOK e' ∧ EnvKeepB x.e e' ∧ Store.Ext x.st st' ∧ ConLecheX86.Compose.Bridge.FreshFrom x.st st' w'.img ∧ WGeo x.w w'⌝ ∗
    ((x.p ↦ᵣ x.L) ∗ WholeCells t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∗
      EnvCells t.regs.r14.toBitVec e' ∗ ((Kraken.Labels.label! "pn_blob__lits").toBitVec ↦ᵣ Tabs.blobLits))
  res _ _ _ := True
  ends _ t a s := F1.GiveUpAt t a s
  acc x t := RdOK x.p (x.m + 16) ∧ WholeAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.w ∧
    EnvAcc t.regs.r14.toBitVec x.e ∧ RdOK (Kraken.Labels.label! "pn_blob__lits").toBitVec 27

end ConLecheX86.Prove.PinsC16
