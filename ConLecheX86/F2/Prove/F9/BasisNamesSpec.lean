import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.Prove.F9.PinListLink
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.BasisNamesSpec

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open_if_ns ConLecheX86.Model.Builtin
open ConLecheX86.Link
open ConLecheX86.Prove.Store (StoreCells2 StoreImg2 StoreImgOK2)
open ConLecheX86.Prove.F9.Pin
open_if_ns ConLecheX86.Prove.F9.PinsB
open_if_ns ConLecheX86.F2.Prove.F9.PinsB
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells RecAt)

namespace ConLecheX86.F2.Prove.F9.BasisNames
open_if_ns ConLecheX86.Prove.F9.BasisNames
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9

/-! ## The code -/

/-- **The hand-written blocks are the first 123 directives of the reader's reading of `basis_names_ok.s`**; `basis_hit_at` and `basis_reserved` follow. -/
theorem code_eq_text : ConLecheX86.Prove.F9.BasisNames.code = ConLecheX86.Text.F2.fn.basis_names_ok.take 123 := by rfl

variable [XHost]

/-- A placement of the file places `basis_names_ok`'s blocks at its start. -/
theorem infix_of_file {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.basis_names_ok k) : XInfixAt ConLecheX86.Prove.F9.BasisNames.code k := by
  rw [← List.take_append_drop 123 ConLecheX86.Text.F2.fn.basis_names_ok, ← code_eq_text] at hk
  exact hk.append_left

/-! ## The contract -/

structure BArgs where
  S : BitVec 64
  B : BitVec 64
  st : Store
  img : StoreImg2
  hs : List (BitVec 32)
  d : DeclImg
  k : Nat
  r : DeclH
  D : Declaration
  lo : BitVec 64
  lim : BitVec 64

/-- The memory of a call (the same as `PinList.LCells`): the store, the declaration area, the limit word, the H
area, and the stack area from `lo` up to the entry's `rsp`. -/
def BCells (x : BArgs) (rsp : BitVec 64) : SepProp :=
  StoreCells2 x.B x.S x.img ∗ DeclCells x.S x.d ∗ LimitCell x.S x.lim ∗ HCells x.S x.hs ∗
    memRegion x.lo (rsp.toNat - x.lo.toNat)

structure Facts (x : BArgs) : Prop where
  kn : x.k < x.d.n
  recAt : RecAt x.d.dw x.d.bw x.d.top x.k x.r
  dec : x.st.decD x.r = some x.D
  img : StoreImgOK2 x.st x.img
  pins : PinsOK x.st x.hs
  dlen : x.d.dw.length = 4 * x.d.cap
  nle : x.d.n ≤ x.d.cap
  cap58 : x.d.cap < 2 ^ 58
  tle : x.d.top ≤ x.d.bw.length
  blen : x.d.bw.length < 2 ^ 58
  slack : x.lo.toNat + 48 ≤ x.lim.toNat

variable [XHost]

def basisNamesC : Contract BArgs where
  pre x t := BCells x t.regs.rsp.toBitVec
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rdi.toBitVec = BitVec.ofNat 64 x.k ∧
    Facts x ∧ x.lo.toNat + 128 ≤ t.regs.rsp.toBitVec.toNat
  post x t _ := BCells x t.regs.rsp.toBitVec
  res x _ s := ∃ b, basisNamesOkH x.st x.r = some b ∧ s.regs.rax.toBitVec = if b then 1#64 else 0#64
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := X86WP.RdOK x.B (4 * x.img.us.length) ∧ X86WP.RdOK (x.S + 1080#64) 8 ∧
    X86WP.RdOK (x.S + 1112#64) 8 ∧ X86WP.RdOK x.d.db (8 * x.d.dw.length) ∧ X86WP.RdOK x.d.bb (8 * x.d.bw.length) ∧
    X86WP.RdOK (x.S + 8192#64) (4 * x.hs.length) ∧ X86WP.RdOK (x.S + 56#64) 8 ∧ StackArea x.lo t.regs.rsp.toBitVec

/-! The definitions above, as `rfl` lemmas for the modules that import this one. -/

theorem basisNamesC_pre (x : BArgs) (t : MachineData) : basisNamesC.pre x t = BCells x t.regs.rsp.toBitVec := rfl

theorem basisNamesC_post (x : BArgs) (t s : MachineData) :
    basisNamesC.post x t s = BCells x t.regs.rsp.toBitVec := rfl

end ConLecheX86.F2.Prove.F9.BasisNames
