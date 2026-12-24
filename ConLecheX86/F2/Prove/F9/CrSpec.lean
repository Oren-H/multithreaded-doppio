import ConLecheX86.F2.Prove.F7.LitIface
import ConLecheX86.F2.Prove.F9.CrCode
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.Prove.View.RBitsDef
import ConLecheX86.M4a.Names
import ConLecheX86.M4a.ResWalk
import ConLecheX86.Prove.F9.LpSpec
import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.Walk.KeyMemo
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store X86WP.Heap X86WP.Mech X86WP.Loop ConLecheX86.Prove.Walk
open ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7.LitOk (slotsOf slotH NamesAt LitBasis)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc)
open ConLecheX86.F2.Prove.Walk
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

open ConLecheX86.Prove.F9.Lp (andA)

/-! ## The answers -/

/-- A name is found at the view. -/
def findB (st : Store) (V : EnvV) (n : Handle) : Bool := (V.findV st n).isSome

/-- The `c` names at H slots `i, i + 1, ..` are all found (`cr_names`). -/
def allF (st : Store) (V : EnvV) (hs : List (BitVec 32)) (i c : Nat) : Bool :=
  (List.range c).all fun j => findB st V (hs.getD (i + j) 0#32).toNat

/-- The machine's `Nat` literal flag: the three names at H slots 3, 4, 5 (`BI_N_NAT` = 8204 = 8192 + 4 * 3). -/
def litN (st : Store) (V : EnvV) (hs : List (BitVec 32)) : Bool := allF st V hs 3 3

/-- The machine's flags of a string literal and of a byte array literal: the names of `lit_ok`'s masks 2 and 4. -/
abbrev litS (st : Store) (V : EnvV) (hs : List (BitVec 32)) : Bool × Bool := ConLecheX86.F2.Prove.F7.LitC.flags st V hs

/-- One level of the walk at an expression node, from the children's answers (the model's order). -/
def stepC (st : Store) (V : EnvV) (ln : Bool) (ls : Bool × Bool) (ans : Handle → Option Bool) : NodeE → Option Bool
  | .bvar _ | .sort _ => some true
  | .natLit _ => some ln
  | .strLit w => some (litFlagAt ls w)
  | .const n _ => some (findB st V n)
  | .fvar _ ty => ans ty
  | .app f a => andA (ans f) (ans a)
  | .lam t b | .forallE t b => andA (ans t) (ans b)
  | .letE t w b => andA (ans t) (andA (ans w) (ans b))
  | .proj sn _ e => if findB st V sn then ans e else some false

def CrSpec (st : Store) (V : EnvV) (ln : Bool) (ls : Bool × Bool) (ans : Handle → Option Bool) : Prop :=
  (∀ h v, st.node? h = some (.e v) →
    ans h = if V.ovl.isEmpty && st.resBit h then some true else stepC st V ln ls ans v) ∧
  ∀ h v, st.node? h = some (.e v) → st.resBit h = true → ans h = some true

/-! ## The memo -/

def CrP (ans : Handle → Option Bool) (e _d : Nat) (_r : BitVec 32) : Prop := ans e = some true

def MOK (ans : Handle → Option Bool) (c : NumSt) : Prop := Wn.Key.Memo (Wn.Key.Says (2 ^ 32) 65535 c.num (CrP ans)) c.num c

def SameNum (c c' : NumSt) : Prop := c'.num = c.num ∧ c'.old = c.old ∧ c'.wk.mark = c.wk.mark

theorem SameNum.refl (c : NumSt) : SameNum c c := ⟨rfl, rfl, rfl⟩

theorem SameNum.trans {a b c : NumSt} (h : SameNum a b) (h' : SameNum b c) : SameNum a c := ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

/-! ## The ghost record and the cells -/

/-- The ghost values of a call of any of the four functions. `h` is the argument (`cr_go`, `consts_resolve`: the
expression handle; `cr_find`: the name handle; `cr_names`: the first H slot), `c` the count of `cr_names`. -/
structure CArgs where
  S : BitVec 64
  B : BitVec 64
  st : Store
  img : StoreImg2
  V : EnvV
  e : EnvImg
  f : Nat
  lr : BitVec 64
  hs : List (BitVec 32)
  lim : BitVec 64
  gen : BitVec 32
  A : BitVec 64
  aws : List (BitVec 64)
  lo : BitVec 64
  h : Handle
  c : Nat

structure GArgs extends CArgs where
  nst : NumSt

/-- The value of `r12` during the walk: 1 iff `S_OVL_N` = 0 (the overlay is empty). -/
def baseW (e : EnvImg) : BitVec 64 := if e.n = 0 then 1#64 else 0#64

/-- The cells of `cr_find`: the store, the environment, the fuel word (`env_find`'s), the stack area. -/
def FindCells (x : CArgs) (f : Nat) (rsp : BitVec 64) : SepProp :=
  StoreCells2 x.B x.S x.img ∗ EnvCells x.S x.e ∗ FuelCell x.S f ∗ memRegion x.lo (rsp.toNat - x.lo.toNat)

/-- The cells of `cr_names`: `cr_find`'s and the H area (u32 cells at `S + 8192`). -/
def NamesCells (x : CArgs) (f : Nat) (rsp : BitVec 64) : SepProp :=
  StoreCells2 x.B x.S x.img ∗ EnvCells x.S x.e ∗ FuelCell x.S f ∗ (ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.hs) ∗
    memRegion x.lo (rsp.toNat - x.lo.toNat)

def CrCells (x : GArgs) (nst : NumSt) (f : Nat) (rsp : BitVec 64) : SepProp :=
  StoreCells2 x.B x.S x.img ∗ EnvCells x.S x.e ∗ FuelCell x.S f ∗ LitCell x.S x.lr ∗
    (ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.hs) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ NumCells x.S nst ∗
    memRegion x.lo (rsp.toNat - x.lo.toNat)

/-- What the literals' flags stand on: the H area has its full length, its slots of the literal names hold their
handles, and the word `S_LIT_RES` holds the flags of the table. -/
def HNames (st : Store) (V : EnvV) (lr : BitVec 64) (hs : List (BitVec 32)) : Prop :=
  hs.length = 4096 ∧ NamesAt st hs (slotsOf 2) ∧ LitBasis st V lr hs

/-- The names the literal flags read. -/
def litWk : List WkN :=
  [.natName, .natZeroName, .natSuccName, .byteArrayName, .byteArrayMkName, .arrayName, .arrayMkName, .uint8Name,
    .uint8OfNatName, .listName, .listNilName, .listConsName, .stringName, .stringOfByteArrayName, .charOfNatName]

/-- The H slots of the literal names are the view's well-known names (`bi_init`'s H table). -/
def HWk (hs : List (BitVec 32)) (wk : Wk) : Prop := ∀ k ∈ litWk, slotH hs k.idx = wk.get k

def AOK (ans : Handle → Option Bool) (x : GArgs) (nst : NumSt) : Prop := MOK ans nst ∧ SameNum x.nst nst

variable [XHost]

/-! ## The contracts -/

/-- **The contract of `cr_find`** (`rdi` = a name handle, zero-extended; `r12` = `baseW`). -/
def crFindC : Contract CArgs where
  pre x t := FindCells x x.f t.regs.rsp.toBitVec
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.r12.toBitVec = baseW x.e ∧
    t.regs.rdi.toBitVec.toNat = x.h ∧ StoreImgOK2 x.st x.img ∧ ConLecheX86.F2.Prove.Env.EnvRep x.st x.V x.img x.e ∧
    (∃ v, x.st.node? x.h = some (.n v)) ∧ x.f < 2 ^ 64 ∧ x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat
  post x t _ := ∃∗ f' : Nat, ⌜f' ≤ x.f⌝ ∗ FindCells x f' t.regs.rsp.toBitVec
  res x _ s := s.regs.rax.toBitVec = if findB x.st x.V x.h then 1#64 else 0#64
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := StoreAcc2 x.B x.S x.img ∧ EnvAcc x.e ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- **The contract of `cr_names`** (`rdi` = `8192 + 4 i`, the H slot `i` as an offset of `S`; `rsi` = the count). -/
def crNamesC : Contract CArgs where
  pre x t := NamesCells x x.f t.regs.rsp.toBitVec
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.r12.toBitVec = baseW x.e ∧
    t.regs.rdi.toBitVec.toNat = 8192 + 4 * x.h ∧ t.regs.rsi.toBitVec.toNat = x.c ∧ 1 ≤ x.c ∧
    x.h + x.c ≤ x.hs.length ∧ StoreImgOK2 x.st x.img ∧ ConLecheX86.F2.Prove.Env.EnvRep x.st x.V x.img x.e ∧
    (∀ j, j < x.c → ∃ v, x.st.node? (x.hs.getD (x.h + j) 0#32).toNat = some (.n v)) ∧ x.f < 2 ^ 64 ∧
    x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat
  post x t _ := ∃∗ f' : Nat, ⌜f' ≤ x.f⌝ ∗ NamesCells x f' t.regs.rsp.toBitVec
  res x _ s := s.regs.rax.toBitVec = if allF x.st x.V x.hs x.h x.c then 1#64 else 0#64
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := StoreAcc2 x.B x.S x.img ∧ EnvAcc x.e ∧ RdOK (x.S + 8192#64) (4 * x.hs.length) ∧
    StackArea x.lo t.regs.rsp.toBitVec

def crGoC (ans : Handle → Option Bool) : Contract GArgs where
  pre x t := CrCells x x.nst x.f t.regs.rsp.toBitVec
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧
    t.regs.r12.toBitVec = baseW x.e ∧ t.regs.rdi.toBitVec.toNat = x.h ∧ StoreImgOK2 x.st x.img ∧ ConLecheX86.F2.Prove.Env.EnvRep x.st x.V x.img x.e ∧
    (∃ v, x.st.node? x.h = some (.e v)) ∧ HNames x.st x.V x.lr x.hs ∧
    CrSpec x.st x.V (litN x.st x.V x.hs) (litS x.st x.V x.hs) ans ∧
    MOK ans x.nst ∧ x.lo.toNat + 64 ≤ x.lim.toNat ∧ x.f < 2 ^ 64
  post x t _ := ∃∗ nst' : NumSt, ∃∗ f' : Nat,
    ⌜AOK ans x nst' ∧ f' ≤ x.f⌝ ∗ CrCells x nst' f' t.regs.rsp.toBitVec
  res x _ s := ∃ b, ans x.h = some b ∧ s.regs.rax.toBitVec = if b then 1#64 else 0#64
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := StoreAcc2 x.B x.S x.img ∧ EnvAcc x.e ∧ RdOK (x.S + 8192#64) (4 * x.hs.length) ∧
    RdOK (x.S + 56#64) 8 ∧ NumAcc x.S ∧ StackArea x.lo t.regs.rsp.toBitVec

def TopCells (x : CArgs) (gen : BitVec 32) (aws : List (BitVec 64)) (f : Nat) (rsp : BitVec 64) : SepProp :=
  StoreCells2 x.B x.S x.img ∗ EnvCells x.S x.e ∗ FuelCell x.S f ∗ LitCell x.S x.lr ∗
    (ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.hs) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 532#64) ↦₃₂ gen) ∗ ((x.S + 928#64) ↦₆₄ x.A) ∗ (x.A ↦₆₄* aws) ∗
    memRegion x.lo (rsp.toNat - x.lo.toNat)

def crTopC : Contract GArgs where
  pre x t := CrCells x x.nst x.f t.regs.rsp.toBitVec
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rdi.toBitVec.toNat = x.h ∧
    StoreImgOK2 x.st x.img ∧ ConLecheX86.F2.Prove.Env.EnvRep x.st x.V x.img x.e ∧ (∃ v, x.st.node? x.h = some (.e v)) ∧
    HNames x.st x.V x.lr x.hs ∧ HWk x.hs x.V.wk ∧ NumOK x.nst ∧
    x.lo.toNat + 64 ≤ x.lim.toNat ∧ x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat ∧ x.f < 2 ^ 64 ∧ ConLecheX86.Prove.View.RBase x.st x.V
  post x t _ := ∃∗ nst' : NumSt, ∃∗ f' : Nat,
    ⌜NumOK nst' ∧ nst'.wk.mark = x.nst.wk.mark ∧ f' ≤ x.f⌝ ∗ CrCells x nst' f' t.regs.rsp.toBitVec
  res x _ s := ∃ b, constsResolveH x.st x.V (natLitH x.st x.V x.V.wk) (litFlagsH x.st x.V x.V.wk) x.h = some b ∧
    s.regs.rax.toBitVec = if b then 1#64 else 0#64
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := StoreAcc2 x.B x.S x.img ∧ EnvAcc x.e ∧ RdOK (x.S + 8192#64) (4 * x.hs.length) ∧
    RdOK (x.S + 56#64) 8 ∧ NumAcc x.S ∧ StackArea x.lo t.regs.rsp.toBitVec

/-! ## The X forms: the same contracts, the give-up named (`cl_exhausted`) -/

/-- `env_find`'s contract `envFindC` with its one end named. -/
def envFindXL : Contract ConLecheX86.F2.Prove.Env.FindArgs :=
  { ConLecheX86.F2.Prove.Env.envFindC with
    ends := fun _ t a s => ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted" }

/-- **`cr_find`'s contract, X form.** -/
def crFindX : Contract CArgs :=
  { crFindC with ends := fun _ t a s => ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted" }

/-- **`cr_names`' contract, X form.** -/
def crNamesX : Contract CArgs :=
  { crNamesC with ends := fun _ t a s => ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted" }

/-- **`cr_go`'s contract, X form.** -/
def crGoX (ans : Handle → Option Bool) : Contract GArgs :=
  { crGoC ans with ends := fun _ t a s => ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted" }

/-- The X form for handles below `n`. -/
def crGoBelowX (ans : Handle → Option Bool) (n : Nat) : Contract GArgs :=
  { crGoX ans with args := fun x t => (crGoX ans).args x t ∧ x.h < n }

def NotBase (x : GArgs) : Prop := (x.V.ovl.isEmpty && x.st.resBit x.h) = false

/-- **`cr_go_set`'s contract, X form**: `cr_go`'s, at a node that the base test does not answer. -/
def crGoSetX (ans : Handle → Option Bool) : Contract GArgs :=
  { crGoX ans with args := fun x t => (crGoX ans).args x t ∧ NotBase x }

/-- `cr_go_set`'s X form for handles below `n`. -/
def crGoSetBelowX (ans : Handle → Option Bool) (n : Nat) : Contract GArgs :=
  { crGoX ans with args := fun x t => (crGoSetX ans).args x t ∧ x.h < n }

/-- **`consts_resolve`'s contract, X form**. -/
def crTopX : Contract GArgs :=
  { crTopC with ends := fun _ t a s => ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted" }

end ConLecheX86.F2.Prove.F9.Cr
