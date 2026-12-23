import ConLecheX86.Prove.F11.ReplacePure
import ConLecheX86.Prove.F11.View
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.GenMakersVC
import ConLecheX86.Prove.Store.MakerC
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.F11.RfvC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F11.Rapp

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace

variable [XHost]

/-! ## The memo of `ib_replace_apps` (T14 kind 11) -/

/-- The T14 kind of `ib_replace_apps` (R0 `WM_OFF_RAPP` = 11 * C_WALK_BYTES). -/
abbrev rappKind : Nat := 11

/-- **What a live slot of kind 11 holds** at the store `st`, for the call's `(names, us, n)`: for the handle `h`
its key is, the memo-free walk returns the slot's result from `st`, leaving `st` as it is. -/
def RappP (names : List Handle) (us : Handle) (n : Nat) (st : Store) (key : BitVec 64) (res : BitVec 32) : Prop :=
  ∀ h, h < 2 ^ 32 → key = BitVec.ofNat 64 h → rapp names us 0 n h st = some (res.toNat, st)

/-! ## `ib_ph_app` (a leaf) -/

/-! ## `ib_canon_sub` -/

/-! ## `ib_replace_apps_go` -/

/-- The ghost values of a call of `ib_replace_apps_go`: the store, its image, the other tables' image, the names,
`us`, `n`, the T14 area, its base, the generation, the stack limit. -/
structure PA (V : Tables) where
  st : Store
  img : StoreImg
  vi : V.Img
  names : List Handle
  us : Handle
  n : Nat
  ws : List (BitVec 64)
  wbase : BitVec 64
  gen : BitVec 32
  lim : BitVec 64

/-- The memory of a call of the cycle at `S` (`r14`), `B` (`r15`), the names at `P` (`rbx`). -/
def PCells {V : Tables} (S B P : BitVec 64) (x : PA V) (img : StoreImg) (vi : V.Img) (ws : List (BitVec 64)) :
    SepProp :=
  StoreCells B S img ∗ V.cells S vi ∗ WalkCells S x.lim x.gen x.wbase ws ∗ HsRO P x.names

/-- What `ib_replace_apps_go` asks at its entry `t` (besides `rdi`). -/
def PEntry {V : Tables} (dm dd : Nat) (x : PA V) (t : MachineData) : Prop :=
  StoreImgOK x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.rbp.toBitVec.toNat = x.names.length ∧ t.regs.r12.toBitVec.toNat = x.us ∧ x.us < 2 ^ 32 ∧
    t.regs.r13.toBitVec.toNat = x.n ∧ x.n + x.names.length ≤ 2 ^ 64 ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧
    MemoOK (RappP x.names x.us x.n x.st) rappKind x.gen x.ws ∧ StampsLe x.gen x.ws ∧ 48 + dm ≤ x.lim.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat)

def PAfter {V : Tables} (S : BitVec 64) (x : PA V) (st' : Store) (img' : StoreImg) (vi' : V.Img)
    (ws' : List (BitVec 64)) : Prop :=
  StoreImgOK st' img' ∧ V.ok st' img' vi' ∧ V.acc S vi' ∧ Grow x.img img' ∧
    ws'.length = aWords ∧ MemoOK (RappP x.names x.us x.n st') rappKind x.gen ws' ∧ StampsLe x.gen ws' ∧
    ∀ k, k < 16 → k ≠ rappKind → LiveFrom k x.gen x.ws x.gen ws'

/-- The access facts of `ib_replace_apps_go`. -/
def PAcc {V : Tables} (x : PA V) (t : MachineData) : Prop :=
  StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧ WrOK (t.regs.r14.toBitVec + 532#64) 4 ∧
    RdOK (t.regs.r14.toBitVec + 928#64) 8 ∧ WrOK x.wbase (8 * aWords)

/-- **`ib_replace_apps_go(rdi h)`** at the reservation `dd`: the memo-free walk `rapp names us 0 n h`. -/
def rgoC (V : Tables) (dm dd : Nat) : Contract (PA V) where
  pre x t := PCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x x.img x.vi x.ws
  args x t := PEntry dm dd x t ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
    (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg, ∃∗ vi' : V.Img, ∃∗ ws' : List (BitVec 64),
    ⌜rapp x.names x.us 0 x.n t.regs.rdi.toBitVec.toNat x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
      PAfter t.regs.r14.toBitVec x st' img' vi' ws'⌝ ∗
    PCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x img' vi' ws'
  ends _ t a s := GiveUpAt t a s
  acc x t := PAcc x t

/-! ## The top: `ib_replace_apps(rdi p, rsi k, rdx us, rcx n, r8 e)` -/

end ConLecheX86.Prove.F11.Rapp
