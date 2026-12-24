-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.F11.StreamForm
import ConLecheX86.Prove.F11.View
import ConLecheX86.M4b.StructParts
import ConLecheX86.M4b.StructInstall
import ConLecheX86.M4b.BlockInstall
import ConLecheX86.M4b.Positivity
open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Leaf

/-! ## Handles of the other kinds -/

/-- A live level node. -/
def LiveL (st : Store) (h : Handle) : Prop := (st.viewL? h).isSome

/-- A name handle that decodes. -/
def LiveNm (st : Store) (h : Handle) : Prop := (st.decodeN h).isSome

/-- A level-list handle that decodes. -/
def LiveLs (st : Store) (h : Handle) : Prop := (st.decodeLs h).isSome

/-- A list of handles as u32 cells. -/
abbrev u32s (hs : List Handle) : List (BitVec 32) := hs.map (BitVec.ofNat 32)

theorem LiveL.ext {st st' : Store} {h : Handle} (hx : st.Ext st') (hl : LiveL st h) : LiveL st' h := by
  unfold LiveL at hl ⊢
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  rw [hx.viewL? hv]
  rfl

theorem LiveNm.ext {st st' : Store} {h : Handle} (hx : st.Ext st') (hl : LiveNm st h) : LiveNm st' h := by
  unfold LiveNm at hl ⊢
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  rw [ConLecheX86.Link.decodeN_ext hx hv]
  rfl

theorem LiveLs.ext {st st' : Store} {h : Handle} (hx : st.Ext st') (hl : LiveLs st h) : LiveLs st' h := by
  unfold LiveLs at hl ⊢
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  rw [ConLecheX86.Link.decodeLs_ext hx hv]
  rfl

/-! ## Answers -/

/-- A level handle answer. -/
def resLv (v : Handle) (σ' : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v ∧ LiveL σ'.store v

/-- A level-list handle answer. -/
def resLs (v : Handle) (σ' : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v ∧ LiveLs σ'.store v

/-! ## Arguments of the callees -/

/-- No argument (`st_mk_lzero()`). -/
structure U0 where

/-- `(rdi p, rsi k)`: `k` level handles as u32 at `p` (`st_mk_llist`); the buffer handed over and back. -/
structure PL where
  p : BitVec 64
  hs : List Handle

/-- `(rdi idx, rsi ty)`: an fvar index (any 64-bit value) and a live type (`st_mk_fvar`). -/
def NHf.regs (σ : RState) (x : NH) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.i ∧ t.regs.rsi.toBitVec.toNat = x.h ∧ LiveE σ.store x.h

/-- `abs_range(rdi e, rsi d, rdx k, rcx c)`. -/
structure HNNN where
  e : Handle
  d : Nat
  k : Nat
  c : Nat

def HNNN.regs (σ : RState) (x : HNNN) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec.toNat = x.d ∧ t.regs.rdx.toBitVec.toNat = x.k ∧
    t.regs.rcx.toBitVec.toNat = x.c ∧ LiveE σ.store x.e

/-- `lps_has(rdi X, rsi n, edx h)`: the u32 list `xs` at `X` (handed over and back), the handle looked for. -/
structure XH where
  X : BitVec 64
  xs : List Handle
  h : Handle

def XH.regs (_ : RState) (x : XH) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.X ∧ t.regs.rsi.toBitVec.toNat = x.xs.length ∧
    (t.regs.rdx.toBitVec.setWidth 32).toNat = x.h ∧ x.xs.length < 2 ^ 32 ∧ (∀ h ∈ x.xs, h < 2 ^ 32)

section Callees

variable [XHost] (T : TierI)

end Callees

/-- **The walk of `ib_check_struct_doms`**: for `j = n-1` down to `0`, `defeq(fvarTypeD fvs[j], doms[j])` at depth
`off + j`; the first `false` answers `false`. -/
def structDomsB {σ : Type} [IndCtx σ] (mode : ConLeche.CheckMode) (fe : EnvV) (off : Nat) (fvs doms : List Handle) :
    Nat → AM σ Bool
  | 0 => pure true
  | j + 1 => do
    let a ← unwrapOr fvs[j]? (.internal "direct structure: domain index")
    let b ← unwrapOr doms[j]? (.internal "direct structure: domain index")
    let aT ← fvarTypeD a
    if ← isDefEqCore mode fe checkFuel (off + j) aT b then structDomsB mode fe off fvs doms j
    else pure false

/-- **The model of `ib_check_struct_doms(F, G, n, off)`**: the domains are `fvarTypeDs gs`, then the walk. -/
def structDomsM {σ : Type} [IndCtx σ] (mode : ConLeche.CheckMode) (fe : EnvV) (off : Nat) (fvs gs : List Handle)
    (n : Nat) : AM σ Bool := do
  let doms ← fvarTypeDs gs
  structDomsB mode fe off fvs doms n

/-! ## One added entry condition -/

/-- A contract with one more entry condition `p` on the ghost and the entry registers. The forms below that call the knot (`whnf`, `infer`, `defeq`) ask the plain tower with it
(`a.e = false`): their model is the M4b function at `T.I`, whose knot is the plain tower's
(`TierI.whnf_eq`, ...), while the knot entry a call reaches follows the tower word. -/
def xa {α : Type} (c : Contract α) (p : α → MachineData → Prop) : Contract α :=
  { c with args := fun a t => c.args a t ∧ p a t }

/-! ## The contracts of the six -/

section Own

variable [XHost] (T : TierI)

/-- The ghost of `ib_param_levels(rdi L)`: the counted level-parameter list `lps` at `L`, in the chunks `R`. -/
structure PLvA where
  R : RO
  L : BitVec 64
  lps : List Handle

def PLvA.regs (σ : RState) (x : PLvA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.L ∧ LpsIn x.R x.L x.lps ∧ ∀ n ∈ x.lps, LiveNm σ.store n

/-- The ghost of `ib_struct_ctor_resid(edi T, rsi L, rdx nP, rcx o, r8 nIdx, r9d cbody)`. -/
structure ResA where
  R : RO
  T : Handle
  L : BitVec 64
  lps : List Handle
  nP : Nat
  o : Nat
  nIdx : Nat
  cbody : Handle

def ResA.regs (σ : RState) (x : ResA) (t : MachineData) : Prop :=
  (t.regs.rdi.toBitVec.setWidth 32).toNat = x.T ∧ t.regs.rsi.toBitVec = x.L ∧ t.regs.rdx.toBitVec.toNat = x.nP ∧
    t.regs.rcx.toBitVec.toNat = x.o ∧ t.regs.r8.toBitVec.toNat = x.nIdx ∧
    (t.regs.r9.toBitVec.setWidth 32).toNat = x.cbody ∧
    LpsIn x.R x.L x.lps ∧ (∀ n ∈ x.lps, LiveNm σ.store n) ∧ LiveNm σ.store x.T ∧ LiveE σ.store x.cbody ∧
    x.nP < 2 ^ 32 ∧ x.o < 2 ^ 32 ∧ x.nIdx < 2 ^ 32

/-- The ghost of `ib_check_struct_doms(rdi F, rsi G, rdx n, rcx off)`: two W_IB lists (read, handed back). -/
structure DomsA where
  mode : ConLeche.CheckMode
  F : BitVec 64
  G : BitVec 64
  fvs : List Handle
  gs : List Handle
  n : Nat
  off : Nat

def DomsA.regs (σ : RState) (x : DomsA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.F ∧ t.regs.rsi.toBitVec = x.G ∧ t.regs.rdx.toBitVec.toNat = x.n ∧
    t.regs.rcx.toBitVec.toNat = x.off ∧ x.n ≤ x.fvs.length ∧ x.n ≤ x.gs.length ∧
    (∀ h ∈ x.fvs, LiveE σ.store h) ∧ (∀ h ∈ x.gs, LiveE σ.store h) ∧ x.off + x.n < 2 ^ 62

/-- The ghost of `ib_field_sorts(rdi F, rsi nF, rdx nP, ecx s, r8 mode, r9 X)`. -/
structure FieldA where
  mode : ConLeche.CheckMode
  F : BitVec 64
  fvs : List Handle
  nF : Nat
  nP : Nat
  s : Handle
  isProp : Bool
  large : Bool
  X : BitVec 64
  idx : List Handle

/-- `r8` = `isProp | large << 1 | nIdx << 32`. -/
def FieldA.modeWord (x : FieldA) : Nat := x.isProp.toNat + 2 * x.large.toNat + x.idx.length * 2 ^ 32

def FieldA.regs (σ : RState) (x : FieldA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.F ∧ t.regs.rsi.toBitVec.toNat = x.nF ∧ t.regs.rdx.toBitVec.toNat = x.nP ∧
    (t.regs.rcx.toBitVec.setWidth 32).toNat = x.s ∧ t.regs.r8.toBitVec.toNat = x.modeWord ∧
    t.regs.r9.toBitVec = x.X ∧ x.nF ≤ x.fvs.length ∧ (∀ h ∈ x.fvs, LiveE σ.store h) ∧ LiveL σ.store x.s ∧
    x.idx.length < 2 ^ 32 ∧ (∀ h ∈ x.idx, h < 2 ^ 32) ∧ x.nP + x.nF < 2 ^ 62

/-- The ghost of `ib_close_tele(rdi L, rsi n, rdx i, ecx body)`: the `n` domains `ds` at `L` (read, handed back). -/
structure ClA where
  L : BitVec 64
  ds : List Handle
  i : Nat
  body : Handle

def ClA.regs (σ : RState) (x : ClA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.L ∧ t.regs.rsi.toBitVec.toNat = x.ds.length ∧ t.regs.rdx.toBitVec.toNat = x.i ∧
    (t.regs.rcx.toBitVec.setWidth 32).toNat = x.body ∧ (∀ h ∈ x.ds, LiveE σ.store h) ∧ LiveE σ.store x.body ∧
    x.ds.length < 2 ^ 61

/-- The ghost of `ib_whnf_tele(edi e, rsi n, rdx i)`: the W_IB room at the call (state block `S`, base `rb`, top
`rt`, limit `rl`). -/
structure WtA where
  mode : ConLeche.CheckMode
  e : Handle
  n : Nat
  i : Nat
  S : BitVec 64
  rb : BitVec 64
  rt : BitVec 64
  rl : BitVec 64

/-- The answer of `ib_whnf_tele`: `rax` the final sort's level (a live level node), the domains live. -/
def resTele (v : List Handle × Handle) (σ' : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v.2 ∧ LiveL σ'.store v.2 ∧ ∀ d ∈ v.1, LiveE σ'.store d

def wtTop (x : WtA) : BitVec 64 := x.rt + BitVec.ofNat 64 (round8 (4 * x.n))

/-- The signature of `ib_whnf_tele`: it takes the room (`inc`) and hands back the room at the new top with the `n`
domains as a W_IB list at the old top `rt` (`rdx`), in the `round8 (4n)` bytes `ib_alloc(4n)` gave (`outc`). -/
def whnfTeleSig (nd : Nat) : KSigO WtA (List Handle × Handle) where
  regs σ x t := (t.regs.rdi.toBitVec.setWidth 32).toNat = x.e ∧ t.regs.rsi.toBitVec.toNat = x.n ∧
    t.regs.rdx.toBitVec.toNat = x.i ∧ LiveE σ.store x.e ∧ x.i + x.n < 2 ^ 62 ∧ t.regs.r14.toBitVec = x.S ∧
    IbRoomOK x.rb x.rt x.rl
  res := resTele
  need := nd
  inc x := IbRoom x.S x.rb x.rt x.rl
  incAcc x := IbRoomAcc x.S x.rt x.rl
  outc x v s := ⌜v.1.length = x.n ∧ s.regs.rdx.toBitVec = x.rt ∧ x.rt.toNat + round8 (4 * x.n) ≤ x.rl.toNat⌝ ∗
    (IbRoom x.S x.rb (wtTop x) x.rl ∗ IbList x.rt (u32s v.1) ∗
      memRegion (x.rt + BitVec.ofNat 64 (4 * x.n)) (round8 (4 * x.n) - 4 * x.n))

end Own

end ConLecheX86.Prove.F11.Leaf
