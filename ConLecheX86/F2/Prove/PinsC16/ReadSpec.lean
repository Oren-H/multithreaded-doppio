import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86.Prove.F1.PsStr
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Pins.ReadSpec
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Store.PadsN2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.PinsC16
open_if_ns ConLecheX86.Prove.PinsC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins
open_if_ns ConLecheX86.F2.Prove.Pins

/-! ## The readers' memory besides the store -/

variable [XHost]

/-- The store facts every reader keeps besides `StoreOK`: the literal word, the declaration words, and that
declared handles are nodes below the top. -/
def StoreEnvOK (st : Store) (w : WholeImg2) (e : ConLecheX86.Prove.PinsC16.Env) : Prop :=
  LitResOK st e.lr ∧ DeclWordOK2 st w.img.us ∧ ConLecheX86.Prove.PinsC16.DeclLive st

/-! ## `pn_entry`: one entry line, read, checked and made -/

/-- The ghost values of a call of `pn_entry` (and of `pn_idname`). -/
structure EntArgs where
  p : BitVec 64
  L : List (BitVec 8)
  i : Nat
  st : Store
  w : WholeImg2
  anonH : Handle
  lzH : Handle
  e : ConLecheX86.Prove.PinsC16.Env
  tab : Array HVal

/-- The facts of the entry: M6 reads the entry `en` from the line's front (`rdEntry`) in `n` bytes, and its
handle-level step `entH` gives `hv` and the store `st'`; the machine's result is `hv`'s slot word. -/
def EntRes (x : EntArgs) (st' : Store) (rax rdx : BitVec 64) : Prop :=
  ∃ n en hv, rdEntry (F1.line x.L) = some (en, (F1.line x.L).drop n) ∧ n ≤ x.L.length ∧
    0x0A#8 ∉ x.L.take n ∧ entHMkF2 x.anonH x.lzH x.tab en x.st = some (hv, st') ∧ hdlOf hv < 2 ^ 32 ∧
    ConLecheX86.Prove.PinsC16.TabDec st' (x.tab.push hv) ∧ rax = slotOf hv ∧ rdx = x.p + BitVec.ofNat 64 n

def pnEntryC : Contract EntArgs where
  pre x t := (x.p ↦ᵣ x.L) ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.w ∗
    ConLecheX86.Prove.PinsC16.EnvCells t.regs.r14.toBitVec x.e
  args x t := t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec.toNat = x.i ∧ F1.LineInv x.L ∧
    StoreOK x.st x.w x.anonH x.lzH ∧ StoreEnvOK x.st x.w x.e ∧ ConLecheX86.Prove.PinsC16.EnvOK x.e ∧ TmpOK x.e.scr.tmp x.tab ∧
    x.tab.size = x.i ∧ ConLecheX86.Prove.PinsC16.TabDec x.st x.tab
  post x t s := ∃∗ st' : Store, ∃∗ w' : WholeImg2, ∃∗ e' : ConLecheX86.Prove.PinsC16.Env,
    ⌜EntRes x st' s.regs.rax.toBitVec s.regs.rdx.toBitVec ∧ StoreOK st' w' x.anonH x.lzH ∧
      StoreEnvOK st' w' e' ∧ WGrow2 x.w w' ∧ WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∧
      ConLecheX86.Prove.PinsC16.EnvOK e' ∧ ConLecheX86.Prove.PinsC16.EnvKeep x.e e' ∧ Store.Ext x.st st' ∧ F2.Compose.Bridge.FreshFrom x.st st' w'.img ∧ WGeo x.w w' ∧
      (ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st' w'.img.us)⌝ ∗
    ((x.p ↦ᵣ x.L) ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∗ ConLecheX86.Prove.PinsC16.EnvCells t.regs.r14.toBitVec e')
  res _ _ _ := True
  ends _ t a s := F1.GiveUpAt t a s
  acc x t := RdOK x.p x.L.length ∧ WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.w ∧
    ConLecheX86.Prove.PinsC16.EnvAcc t.regs.r14.toBitVec x.e

/-! ## `pn_idname`: the name of a type pin -/

/-- `pn_idname`'s facts: M6 reads the string `s` at the cursor (`rdStr`), `nameOfStr s` is a name `nm`, and
M1's `encodeN nm` (M6's `nameH`) gives the handle `rax` and the store `st'`. -/
def IdRes (x : EntArgs) (st' : Store) (rax rdx : BitVec 64) : Prop :=
  ∃ n s nm h, rdStr (F1.line x.L) = some (s, (F1.line x.L).drop n) ∧ n ≤ x.L.length ∧
    0x0A#8 ∉ x.L.take n ∧ nameOfStr s = some nm ∧ nameHMkF2 nm x.st = some (h, st') ∧
    rax = BitVec.ofNat 64 h ∧ rdx = x.p + BitVec.ofNat 64 n

def pnIdnameC : Contract EntArgs where
  pre x t := (x.p ↦ᵣ x.L) ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.w ∗
    ConLecheX86.Prove.PinsC16.EnvCells t.regs.r14.toBitVec x.e ∗
    ((Kraken.Labels.label! "pn_idname__cls").toBitVec ↦ᵣ Tabs.idnameCls)
  args x t := t.regs.rdi.toBitVec = x.p ∧ F1.LineInv x.L ∧ StoreOK x.st x.w x.anonH x.lzH ∧
    StoreEnvOK x.st x.w x.e ∧ ConLecheX86.Prove.PinsC16.EnvOK x.e
  post x t s := ∃∗ st' : Store, ∃∗ w' : WholeImg2, ∃∗ e' : ConLecheX86.Prove.PinsC16.Env,
    ⌜IdRes x st' s.regs.rax.toBitVec s.regs.rdx.toBitVec ∧ StoreOK st' w' x.anonH x.lzH ∧
      StoreEnvOK st' w' e' ∧ WGrow2 x.w w' ∧ WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∧
      ConLecheX86.Prove.PinsC16.EnvOK e' ∧ ConLecheX86.Prove.PinsC16.EnvKeep x.e e' ∧ Store.Ext x.st st' ∧ F2.Compose.Bridge.FreshFrom x.st st' w'.img ∧ WGeo x.w w' ∧
      (ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st' w'.img.us)⌝ ∗
    ((x.p ↦ᵣ x.L) ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∗
      ConLecheX86.Prove.PinsC16.EnvCells t.regs.r14.toBitVec e' ∗ ((Kraken.Labels.label! "pn_idname__cls").toBitVec ↦ᵣ Tabs.idnameCls))
  res _ _ _ := True
  ends _ t a s := F1.GiveUpAt t a s
  acc x t := RdOK x.p x.L.length ∧ WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.w ∧
    ConLecheX86.Prove.PinsC16.EnvAcc t.regs.r14.toBitVec x.e ∧ RdOK (Kraken.Labels.label! "pn_idname__cls").toBitVec 256

/-! ## `pn_blob`: one share table, entry by entry -/

/-- The ghost values of a call of `pn_blob` (and of the line readers above it). -/
structure BlobArgs where
  p : BitVec 64
  L : List (BitVec 8)
  m : Nat
  st : Store
  w : WholeImg2
  anonH : Handle
  lzH : Handle
  e : ConLecheX86.Prove.PinsC16.Env

/-- `pn_blob`'s facts: the bytes it read are whole lines `ls0` that M6's `rdBlob` reads exactly, to the blob
`bl`, and M6's `blobH` interns it on the store to the root's handle `rax`. -/
def BlobRes (x : BlobArgs) (st' : Store) (rax rdx : BitVec 64) : Prop :=
  ∃ n ls0 bl h, n ≤ x.m ∧ LinesAt x.L n ls0 ∧ Reads rdBlob ls0 bl ∧ blobHF2 x.anonH x.lzH bl x.st = some (h, st') ∧
    rax = BitVec.ofNat 64 h ∧ rdx = x.p + BitVec.ofNat 64 n

def pnBlobC : Contract BlobArgs where
  pre x t := (x.p ↦ᵣ x.L) ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.w ∗
    ConLecheX86.Prove.PinsC16.EnvCells t.regs.r14.toBitVec x.e ∗
    ((Kraken.Labels.label! "pn_blob__lits").toBitVec ↦ᵣ Tabs.blobLits)
  args x t := t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec = x.p + BitVec.ofNat 64 x.m ∧ EndInv x.L x.m ∧
    StoreOK x.st x.w x.anonH x.lzH ∧ StoreEnvOK x.st x.w x.e ∧ ConLecheX86.Prove.PinsC16.EnvOK x.e ∧ x.p.toNat + x.m + 16 ≤ 2 ^ 64
  post x t s := ∃∗ st' : Store, ∃∗ w' : WholeImg2, ∃∗ e' : ConLecheX86.Prove.PinsC16.Env,
    ⌜BlobRes x st' s.regs.rax.toBitVec s.regs.rdx.toBitVec ∧ StoreOK st' w' x.anonH x.lzH ∧
      StoreEnvOK st' w' e' ∧ WGrow2 x.w w' ∧ WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∧
      ConLecheX86.Prove.PinsC16.EnvOK e' ∧ ConLecheX86.Prove.PinsC16.EnvKeepB x.e e' ∧ Store.Ext x.st st' ∧ F2.Compose.Bridge.FreshFrom x.st st' w'.img ∧ WGeo x.w w' ∧
      (ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st' w'.img.us)⌝ ∗
    ((x.p ↦ᵣ x.L) ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∗
      ConLecheX86.Prove.PinsC16.EnvCells t.regs.r14.toBitVec e' ∗ ((Kraken.Labels.label! "pn_blob__lits").toBitVec ↦ᵣ Tabs.blobLits))
  res _ _ _ := True
  ends _ t a s := F1.GiveUpAt t a s
  acc x t := RdOK x.p (x.m + 16) ∧ WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.w ∧
    ConLecheX86.Prove.PinsC16.EnvAcc t.regs.r14.toBitVec x.e ∧ RdOK (Kraken.Labels.label! "pn_blob__lits").toBitVec 27

end ConLecheX86.F2.Prove.PinsC16
