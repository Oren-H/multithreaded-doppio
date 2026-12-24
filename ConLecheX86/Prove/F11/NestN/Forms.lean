import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.NestState
import ConLecheX86.Prove.F11.NestC
import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.M4b.Positivity
import ConLecheX86.M4b.Shim

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.NestN

open ConLecheX86.Prove.F11.Nest (NctxFix NsCells NsAcc nsOutR KeyRO KeyPRO ProgRO OutsCells nkCode)

/-! ## The callees in the knot form -/

/-- `inst_lparams(rdi ks, rsi vs, rdx n, rcx e)` with `ks` the names of a counted level-parameter list at `L`
(`rdi = L + LPL_FIRST`), `vs` the payload of the level-list node `us` (`rsi = B + 8 us + OFF_PAYLOAD`), `n` the
number of pairs (`min |ks| |us|`). -/
structure ILPA where
  b : Blk
  L : BitVec 64
  ks : List Handle
  us : Handle
  e : Handle

/-- Its registers; the term live, the names and the level list decode. -/
def ILPA.regs (σ : RState) (x : ILPA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.L + 4#64 ∧ x.b.LpsL x.L x.ks ∧
    t.regs.rsi.toBitVec = t.regs.r15.toBitVec + BitVec.ofNat 64 (8 * x.us) + 16#64 ∧
    (∃ usL, σ.store.viewLs? x.us = some usL ∧ t.regs.rdx.toBitVec.toNat = min x.ks.length usL.length) ∧
    t.regs.rcx.toBitVec.toNat = x.e ∧ LiveE σ.store x.e ∧ ∀ k ∈ x.ks, (σ.store.decodeN k).isSome

/-- `ib_walk_fuel(rdi e)`: the term (as KCallees' `E1`). -/
structure WFA where
  e : Handle

/-- Its registers: the term, live. -/
def WFA.regs (σ : RState) (x : WFA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.e ∧ LiveE σ.store x.e

/-- `ib_nest_canon_crest(rdi names, rsi k, rdx us, rcx n, r8 cty)`: the names list (read-only), the level list, the
parameter count, the type. -/
structure CCA where
  nA : BitVec 64
  hs : List Handle
  us : Handle
  n : Nat
  cty : Handle

/-- Its registers. -/
def CCA.regs (σ : RState) (x : CCA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.nA ∧ t.regs.rsi.toBitVec.toNat = x.hs.length ∧ t.regs.rdx.toBitVec.toNat = x.us ∧
    t.regs.rcx.toBitVec.toNat = x.n ∧ t.regs.r8.toBitVec.toNat = x.cty ∧ LiveE σ.store x.cty ∧
    (σ.store.decodeLs x.us).isSome

/-- `ib_nest_occ(rdi names, rsi n, rdx lo, rcx hi, r8 e)`: the names list (read-only), the window, the term. -/
structure NOA where
  nA : BitVec 64
  hs : List Handle
  lo : Nat
  hi : Nat
  e : Handle

def NOA.regs (σ : RState) (x : NOA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.nA ∧ t.regs.rsi.toBitVec.toNat = x.hs.length ∧ t.regs.rdx.toBitVec.toNat = x.lo ∧
    t.regs.rcx.toBitVec.toNat = x.hi ∧ t.regs.r8.toBitVec.toNat = x.e ∧ LiveE σ.store x.e ∧ x.hs.length < 2 ^ 60

section Callees

variable [XHost] (T : TierI)

end Callees

/-! ## `ib_pi_doms_occ` (the helper in ib_nest_uniform.s) -/

/-- The ghost of `ib_pi_doms_occ(rdi p, rsi k, rdx lo, rcx hi, r8 m, r9 e)`: the names list (read-only), the window,
the binder count, the term. -/
structure PdA where
  nA : BitVec 64
  hs : List Handle
  lo : Nat
  hi : Nat
  m : Nat
  e : Handle

/-- Its registers: the list and its length, the window, the count, the term (zero-extended, live). -/
def PdA.regs (σ : RState) (x : PdA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.nA ∧ t.regs.rsi.toBitVec.toNat = x.hs.length ∧ t.regs.rdx.toBitVec.toNat = x.lo ∧
    t.regs.rcx.toBitVec.toNat = x.hi ∧ t.regs.r8.toBitVec.toNat = x.m ∧ t.regs.r9.toBitVec.toNat = x.e ∧
    LiveE σ.store x.e ∧ x.hs.length < 2 ^ 60

section Own

variable [XHost] (T : TierI)

/-! ## `ib_nest_uniform` -/

/-- The ghost of `ib_nest_uniform(rdi X, rsi C, rdx n)`: BLOCK (the constructors' LPS lists), the NCTX and its holes, the walk's context, the CS array's
address, the members' constructor groups (flat in the CS array, 24 bytes apart). -/
structure UA where
  b : Blk
  X : BitVec 64
  ctx : NestCtx
  holes : List Handle
  C : BitVec 64
  css : List (List (CValH × Nat))

/-- The handles the constructors hand on: types live, level-parameter names decode; the block's level list decodes. -/
def CtorsLive (st : Store) (ctx : NestCtx) (cs : List (CValH × Nat)) : Prop :=
  (∀ c ∈ cs, LiveE st c.1.type ∧ ∀ k ∈ c.1.lps, (st.decodeN k).isSome) ∧ (st.decodeLs ctx.lvls).isSome

/-- Its registers: `rdi = X`, `rsi = C`, `rdx = |css.flatten|`; the handles live. -/
def UA.regs (σ : RState) (x : UA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.X ∧ t.regs.rsi.toBitVec = x.C ∧ t.regs.rdx.toBitVec.toNat = x.css.flatten.length ∧
    CtorsLive σ.store x.ctx x.css.flatten

/-! ## `ib_nest_root` -/

/-- The ghost of `ib_nest_root(rdi X, rsi C, rdx n, rcx O)`: the check mode, the NCTX and its holes, the walk's
context, the CS array and the constructor groups (flat), the OUTS array's address, the state on entry. -/
structure RtA where
  mode : ConLeche.CheckMode
  X : BitVec 64
  ctx : NestCtx
  holes : List Handle
  C : BitVec 64
  css : List (List (CValH × Nat))
  O : BitVec 64
  ns : NestState
  /-- BLOCK, where the CS entries' LPS lists lie. -/
  b : Blk

def RtA.regs (σ : RState) (x : RtA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.X ∧ t.regs.rsi.toBitVec = x.C ∧ t.regs.rdx.toBitVec.toNat = x.css.flatten.length ∧
    t.regs.rcx.toBitVec = x.O ∧ x.css.flatten.length < 2 ^ 32 ∧ CtorsLive σ.store x.ctx x.css.flatten ∧
    (∀ d ∈ x.ctx.params, LiveE σ.store d) ∧ ConLecheX86.Prove.F11.Replace.FvMapOK σ.store (.holeImg x.ctx [] 0) ∧
    (∀ h ∈ x.holes, (σ.store.decodeE h).isSome) ∧
    Leaf.LiveL σ.store x.ctx.sort

/-! ## `ib_nest_seeds` -/

/-- The seeds from `A` on, one KEY (24 bytes) each. -/
def SeedsAt : BitVec 64 → List (NestKey × Nat) → SepProp
  | _, [] => emp
  | A, s :: ss => KeyPRO A s.1 s.2 ∗ SeedsAt (A + 24#64) ss

/-- **A SEEDS record at `Q`** (R0 `SEEDS_*`, read-only): `SEEDS_N` (word 0) the count, the KEYs from `SEEDS_FIRST`. -/
def SeedsRO (Q : BitVec 64) (seeds : List (NestKey × Nat)) : SepProp :=
  ∃∗ w : BitVec 64, ⌜w.toNat = seeds.length ∧ RdOK Q 8⌝ ∗ (Q ↦₆₄ᵣ w) ∗ SeedsAt (Q + 8#64) seeds

/-- The ghost of `ib_nest_seeds(rdi X, rsi Q)`: the check mode, the NCTX and its holes, the walk's context, the
SEEDS record and the seeds, the state on entry. -/
structure SdA where
  mode : ConLeche.CheckMode
  X : BitVec 64
  ctx : NestCtx
  holes : List Handle
  Q : BitVec 64
  seeds : List (NestKey × Nat)
  ns : NestState

/-- What a KEY's handles must be for `ib_nest_inst_type`: the container's name a NAME node
(`IsNameN`, env_find's pre), the levels an L_LIST, the parameters live expression nodes. -/
def KeyLive (st : Store) (key : NestKey) : Prop :=
  (∃ v, st.node? key.cname = some (.n v)) ∧ (st.lsLen? key.lvls).isSome ∧ ∀ d ∈ key.ds, LiveE st d

def SdA.regs (σ : RState) (x : SdA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.X ∧ t.regs.rsi.toBitVec = x.Q ∧ (∀ s ∈ x.seeds, KeyLive σ.store s.1) ∧
    x.ctx.nP + x.ctx.names.length < 2 ^ 32 ∧ Leaf.LiveL σ.store x.ctx.sort ∧
    ConLecheX86.Prove.F11.Replace.FvMapOK σ.store (.holeImg x.ctx [] 0)

/-- `ib_nest_seeds`: the NCTX and the seeds handed back, the state written. -/
def seedsSig : ISig SdA NestState where
  regs := SdA.regs
  res _ _ _ := True
  xcells x := NctxFix x.X x.ctx x.holes ∗ SeedsRO x.Q x.seeds
  xacc x := NsAcc x.X
  out x v _ rt rt' := nsOutR x.X v rt rt' ∗ ⌜Nest.NsRoomOK v rt'⌝

end Own

end ConLecheX86.Prove.F11.NestN
