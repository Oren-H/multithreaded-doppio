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

/-- The code of an `Option Bool` (`eax` of the level compares): 1 `some true`, 0 `some false`, 2 `none`. -/
def obCode : Option Bool → Nat
  | some true => 1
  | some false => 0
  | none => 2

def resOB (v : Option Bool) (_ : RState) (s : MachineData) : Prop := s.regs.rax.toBitVec.toNat = obCode v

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

/-- **`st_mk_lzero()`**: M4b's `zeroLevel` (`internLNode .zero`). -/
def mkLZeroK (nd : Nat) : Contract (KArgs T.V U0) :=
  rmC T.V { regs := fun _ _ _ => True, res := resLv, need := nd }
    (fun _ _ _ => @zeroLevel RState T.I) fuelTop

/-- **`st_mk_lparam(rdi n)`**: M4b's `internLNode (.param n)`, `n` a name handle. -/
def mkLParamK (nd : Nat) : Contract (KArgs T.V N1) :=
  rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.v ∧ LiveNm σ.store x.v, res := resLv, need := nd }
    (fun x _ _ => @internLNode RState T.I (.param x.v)) fuelTop

/-- **`st_mk_llist(rdi p, rsi k)`**: M4b's `internLsNode hs`, the `k` level handles read (not changed) at `p`. -/
def mkLListK (nd : Nat) : Contract (KArgs T.V PL) :=
  rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec.toNat = x.hs.length ∧
              (∀ h ∈ x.hs, LiveL σ.store h),
            res := resLs, xcells := fun x => IbList x.p (u32s x.hs), xacc := fun x => RdOK x.p (4 * x.hs.length),
            need := nd }
    (fun x _ _ => @internLsNode RState T.I x.hs) fuelTop

/-- **`st_mk_pi(rdi t, rsi b)`**: M4b's `internForallEE t b`. -/
def mkPiK (nd : Nat) : Contract (KArgs T.V HH) :=
  rmC T.V { regs := HH.regs, res := resH, need := nd }
    (fun x _ _ => @internForallEE RState T.I x.a x.b) fuelTop

/-- **`st_mk_fvar(rdi idx, rsi ty)`**: M4b's `internFVarE idx ty`. -/
def mkFVarIK (nd : Nat) : Contract (KArgs T.V NH) :=
  rmC T.V { regs := NHf.regs, res := resH, need := nd }
    (fun x _ _ => @internFVarE RState T.I x.i x.h) fuelTop

/-- **`inst1(rdi e, rsi v, rdx d)`**: M4b's `instantiate1Fast coreWalkFuel e v d`. -/
def inst1IK (nd : Nat) : Contract (KArgs T.V HHN) :=
  rmC T.V { regs := HHN.regs, res := resH, need := nd }
    (fun x _ _ => @instantiate1Fast RState T.I coreWalkFuel x.e x.v x.d) fuelTop

/-- **`abs1(rdi e, rsi d, rdx 0)`**: M4b's `abstract1Fast coreWalkFuel e d 0`. It is a different definition from `Infer.abs1I`'s model (M3a's `abstract1H`), but not
a different function at a tier's context: there `runStoreW` is `Red.runW` (`InstPis.tier_runStoreW`), and the
walk `abs1W` gives the same result under any memo policy (`Walk.abs1W_policy_indep`), so a contract of
`Infer.abs1I` transfers to this one. `absRangeK` below is
a different function (four arguments, `absRangeW`). -/
def abs1IK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F7.HD) :=
  rmC T.V { regs := ConLecheX86.Prove.F7.HD.regs0, res := ConLecheX86.Prove.F7.resH, need := nd }
    (fun x _ _ => @abstract1Fast RState T.I coreWalkFuel x.i x.d 0) fuelTop

/-- **`abs_range(rdi e, rsi d, rdx k, rcx c)`**: M4b's `abstractRangeFast coreWalkFuel e d k c`. -/
def absRangeK (nd : Nat) : Contract (KArgs T.V HNNN) :=
  rmC T.V { regs := HNNN.regs, res := resH, need := nd }
    (fun x _ _ => @abstractRangeFast RState T.I coreWalkFuel x.e x.d x.k x.c) fuelTop

/-- **`lvl_leq(rdi u, rsi v)`**: M4b's `lvlLeq? u v` (the context's `leqL`), coded `0 / 1 / 2` in `eax`. -/
def lvlLeqK (nd : Nat) : Contract (KArgs T.V LuArgs) :=
  rmC T.V { regs := LuArgs.regs, res := resOB3K, need := nd } (fun x _ _ => @lvlLeq? RState T.I x.u x.v) fuelTop

/-- **`lps_has(rdi X, rsi n, edx h)`**: `xs.contains h` (a pure read; the state unchanged). -/
def lpsHasK (nd : Nat) : Contract (KArgs T.V XH) :=
  rmC T.V { regs := XH.regs, res := resB, xcells := fun x => IbList x.X (u32s x.xs),
            xacc := fun x => RdOK x.X (4 * x.xs.length), need := nd }
    (fun x _ _ => pure (x.xs.contains x.h)) fuelTop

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

/-- **`ib_param_levels(rdi L) → rax`**: M4b's `paramLevels lps`, a level list. The text's frame: three
pushes; its buffer of `k` u32 below them is tested against the limit word. -/
def paramLevelsG (nd : Nat) : Contract (KArgs T.V PLvA) :=
  rmC T.V { regs := PLvA.regs, res := resLs, xcells := fun x => ROCells x.R, xacc := fun x => ROAcc x.R,
            need := nd }
    (fun x _ _ => @paramLevels RState T.I x.lps) fuelTop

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

/-- **`ib_struct_ctor_resid(...) → eax`**: M4b's `structCtorResidOk T lps nP o nIdx cbody`. -/
def ctorResidG (nd : Nat) : Contract (KArgs T.V ResA) :=
  rmC T.V { regs := ResA.regs, res := resB, xcells := fun x => ROCells x.R, xacc := fun x => ROAcc x.R,
            need := nd }
    (fun x _ _ => @structCtorResidOk RState T.I x.T x.lps x.nP x.o x.nIdx x.cbody) fuelTop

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

/-- **`ib_check_struct_doms(...) → eax`**: `structDomsM mode fe off fvs gs n`. -/
def structDomsG (nd : Nat) : Contract (KArgs T.V DomsA) :=
  xa (rmC T.V { regs := DomsA.regs, res := resB,
                xcells := fun x => IbList x.F (u32s x.fvs) ∗ IbList x.G (u32s x.gs),
                xacc := fun x => RdOK x.F (4 * x.fvs.length) ∧ RdOK x.G (4 * x.gs.length), need := nd }
    (fun x fe _ => @structDomsM RState T.I x.mode fe x.off x.fvs x.gs x.n) fuelTop) (fun a _ => a.e = false)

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

/-- **`ib_field_sorts(...)`**: M4b's `checkStructFieldSortsI mode fe isProp large s nP fvs idx nF`. -/
def fieldSortsG (nd : Nat) : Contract (KArgs T.V FieldA) :=
  xa (rmC T.V { regs := FieldA.regs, res := resU,
                xcells := fun x => IbList x.F (u32s x.fvs) ∗ IbList x.X (u32s x.idx),
                xacc := fun x => RdOK x.F (4 * x.fvs.length) ∧ RdOK x.X (4 * x.idx.length), need := nd }
    (fun x fe _ => @checkStructFieldSortsI RState T.I x.mode fe x.isProp x.large x.s x.nP x.fvs x.idx x.nF)
    fuelTop) (fun a _ => a.e = false)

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

/-- **`ib_close_tele(...) → rax`**: M4b's `closeTelescope ds i body`. The text's frame: 40 bytes; its
buffer of `n + 1` u32 below them is tested against the limit word. -/
def closeTeleG (nd : Nat) : Contract (KArgs T.V ClA) :=
  rmC T.V { regs := ClA.regs, res := resH, xcells := fun x => IbList x.L (u32s x.ds),
            xacc := fun x => RdOK x.L (4 * x.ds.length), need := nd }
    (fun x _ _ => @closeTelescope RState T.I x.ds x.i x.body) fuelTop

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

/-- **`ib_whnf_tele(edi e, rsi n, rdx i) → rax s, rdx L`**, in the knot form that takes from the room: M4b's `whnfTelescope mode fe i n e []`. -/
def whnfTeleK (nd : Nat) : Contract (KArgs T.V WtA) :=
  xa (rmCO T.V (whnfTeleSig nd) (fun x fe _ => @whnfTelescope RState T.I x.mode fe x.i x.n x.e []) fuelTop)
    (fun a _ => a.e = false)

end Own

end ConLecheX86.Prove.F11.Leaf
