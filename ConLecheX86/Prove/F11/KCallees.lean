import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.M4b.Shim
import ConLecheX86.Prove.F11.Records
import ConLecheX86.M4b.Positivity
import ConLecheX86.M4b.RecCheck
import ConLecheX86.M3b.ProjGuard
import ConLecheX86.Prove.F9.Words32RO

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11

/-! ## The read-only records -/

/-- Read-only chunks of memory: `(base, words)`. -/
abbrev RO := List (BitVec 64 × List (BitVec 64))

/-- The chunks' cells. -/
def ROCells : RO → SepProp
  | [] => emp
  | c :: R => (c.1 ↦₆₄ᵣ* c.2) ∗ ROCells R

/-- The chunks are readable. -/
def ROAcc [XHost] : RO → Prop
  | [] => True
  | c :: R => RdOK c.1 (8 * c.2.length) ∧ ROAcc R

/-- **A record in the chunks**: the words `rec` at `a` are a run of one chunk of `R`. -/
def InRO (R : RO) (a : BitVec 64) (rec : List (BitVec 64)) : Prop :=
  ∃ c ∈ R, ∃ o : Nat, a = c.1 + BitVec.ofNat 64 (8 * o) ∧ o + rec.length ≤ c.2.length ∧
    rec = (c.2.drop o).take rec.length

/-! ## Arguments of the callees -/

/-- `(rdi n, rsi e)`: a number and a live handle (`lift_loose`'s amount is `rsi`; see each signature). -/
structure NE where
  n : Nat
  e : Handle

/-- `(rdi e)`: one live handle. -/
structure E1 where
  e : Handle

def E1.regs (σ : RState) (x : E1) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.e ∧ LiveE σ.store x.e

/-- A level handle answer (`ensure_sort`): `rax` is the handle. -/
def resL (v : Handle) (_ : RState) (s : MachineData) : Prop := s.regs.rax.toBitVec.toNat = v

/-- No answer. -/
def resU (_ : Unit) (_ : RState) (_ : MachineData) : Prop := True

/-! ## A counted level-parameter list (all_lparams_defined's `ps`) -/

/-- The `i`-th u32 of a word list (byte `4i`). -/
def u32At (ws : List (BitVec 64)) (i : Nat) : BitVec 32 :=
  if i % 2 = 0 then lo32 ws (i / 2) else hi32 ws (i / 2)

/-- **A counted u32 list of name handles** in the words `lw`: the count at byte 0, the handles from byte 4. -/
def LpsAt (lps : List Handle) (lw : List (BitVec 64)) : Prop :=
  lw.length = (lps.length + 2) / 2 ∧ (u32At lw 0).toNat = lps.length ∧
    ∀ j (hj : j < lps.length), (u32At lw (j + 1)).toNat = lps[j]

/-- The arguments of a function that reads a counted level-parameter list at `L` (in the chunks `R`) and a term. -/
structure LpsE where
  R : RO
  L : BitVec 64
  lps : List Handle
  e : Handle

/-- A counted level-parameter list of `lps` at `L`, in the chunks. -/
def LpsIn (R : RO) (L : BitVec 64) (lps : List Handle) : Prop :=
  ∃ lw, InRO R L lw ∧ LpsAt lps lw

/-! ## The walks and makers, in the knot form at `fuelTop` -/

section Callees

variable [XHost] (T : TierI)

/-- **`ensure_sort(rdi e, rsi d)`**: at the ghost's tower `e`, `ensureSortK` of
the knot at `fuelTop` and tower `true` for `e = true` (the eager run writes the memo slot `whnfE` where the plain run
writes `whnfP`, so the two states differ), the tier's `ensureSort` (= `ensureSortK` of the knot at `fuelTop` and
tower `false`, `T.ensureSort_eq`) for `e = false`, the tower of every F11 call (`ensureSortKC_model_false`). -/
def ensureSortKC (nd : Nat) : Contract (KArgs T.V HD) :=
  rmC T.V { regs := HD.regs, res := resL, need := nd }
    (fun x fe e => bif e then ensureSortK (T.K fe fuelTop true) x.d x.i else T.I.ensureSort fe x.d x.i) fuelTop

omit [XHost] in
/-- At the plain tower the model of `ensureSortKC` is the tier's `ensureSort`, by definition. -/
theorem ensureSortKC_model_false (x : HD) (fe : EnvV) :
    (bif false then ensureSortK (T.K fe fuelTop true) x.d x.i else T.I.ensureSort fe x.d x.i) =
      T.I.ensureSort fe x.d x.i := rfl

def allLPK (nd : Nat) : Contract (KArgs T.V LpsE) :=
  rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec = x.L ∧ t.regs.rsi.toBitVec.toNat = x.e ∧
              LiveE σ.store x.e ∧ LpsIn x.R x.L x.lps ∧ (σ.store.decNs x.lps).isSome,
            res := resB, xcells := fun x => ROCells x.R, xacc := fun x => ROAcc x.R, need := nd }
    (fun x _ _ => @allLevelParamsDefined RState T.I x.lps x.e) fuelTop

/-- **`ib_walk_fuel(edi e)`**: M4b's `whnfWalkFuel e`
(`depth e + fuelSlack`) in `eax`. -/
def walkFuelK (nd : Nat) : Contract (KArgs T.V E1) :=
  rmC T.V { regs := E1.regs, res := fun v _ s => s.regs.rax.toBitVec.toNat = v, need := nd }
    (fun x _ _ => @whnfWalkFuel RState T.I x.e) fuelTop

/-- **`consts_resolve(rdi e)`**: M4b's `constsResolveFFast fe e` at the view in hand. -/
def constsResolveK (nd : Nat) : Contract (KArgs T.V E1) :=
  rmC T.V { regs := E1.regs, res := resB, need := nd } (fun x fe _ => @constsResolveFFast RState T.I fe x.e) fuelTop

/-- `lift_loose(rdi e, rsi n, rdx 0)`. -/
def NE.regsLift (σ : RState) (x : NE) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec.toNat = x.n ∧ t.regs.rdx.toBitVec.toNat = 0 ∧
    LiveE σ.store x.e

/-- **`lift_loose(rdi e, rsi n, rdx 0)`**: M4b's `liftLooseBVarsFast coreWalkFuel n 0 e`. -/
def liftLooseK (nd : Nat) : Contract (KArgs T.V NE) :=
  rmC T.V { regs := NE.regsLift, res := resH, need := nd }
    (fun x _ _ => @liftLooseBVarsFast RState T.I coreWalkFuel x.n 0 x.e) fuelTop

/-- **`st_mk_bvar(rdi i)`**: M4b's `internBVarE i`. -/
def mkBVarK (nd : Nat) : Contract (KArgs T.V N1) :=
  rmC T.V { regs := N1.regs, res := resH, need := nd } (fun x _ _ => @internBVarE RState T.I x.v) fuelTop

/-- The answer of `spine_len`: `rax` the argument count, `rdx` the head, a live node. -/
def resSpine (v : Nat × Handle) (σ' : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v.1 ∧ s.regs.rdx.toBitVec.toNat = v.2 ∧ LiveE σ'.store v.2

/-- **`spine_len(rdi e)`**: M4b's `getAppArgs` count and `getAppFn` head. -/
def spineLenK (nd : Nat) : Contract (KArgs T.V E1) :=
  rmC T.V { regs := E1.regs, res := resSpine, need := nd }
    (fun x _ _ => do
      let h ← @getAppFn RState T.I coreWalkFuel x.e
      let as ← @getAppArgs RState T.I coreWalkFuel x.e
      pure (as.length, h)) fuelTop

end Callees

structure RfeArgs where
  mA : BitVec 64
  mws : List (BitVec 64)
  e : Handle

def FvEraseMap (mws : List (BitVec 64)) : Prop := mws.length = 5 ∧ mws.getD 0 0#64 = 2#64

def RfeArgs.regs (σ : RState) (x : RfeArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.mA ∧ t.regs.rsi.toBitVec.toNat = x.e ∧ LiveE σ.store x.e ∧ FvEraseMap x.mws

def RfeArgs.cells (x : RfeArgs) : SepProp := x.mA ↦₆₄* x.mws

def RfeArgs.acc [XHost] (x : RfeArgs) : Prop := RdOK x.mA (8 * x.mws.length)

/-- `st_mk_const(rdi n, rsi us)`: a name handle and a level-list handle. -/
structure NuArgs where
  n : Handle
  us : Handle

/-- Its registers: the two handles zero-extended, a name and a level list of the store. -/
def NuArgs.regs (σ : RState) (x : NuArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec.toNat = x.us ∧ (σ.store.decodeN x.n).isSome ∧
    (σ.store.decodeLs x.us).isSome

/-- `lvl_equiv(rdi u, rsi v)`: two level handles. -/
structure LuArgs where
  u : Handle
  v : Handle

/-- Its registers: the two handles zero-extended, each a level of the store. -/
def LuArgs.regs (σ : RState) (x : LuArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.u ∧ t.regs.rsi.toBitVec.toNat = x.v ∧ (σ.store.decodeL x.u).isSome ∧
    (σ.store.decodeL x.v).isSome

def ob3K : Option Bool → Nat
  | some true => 1
  | some false => 0
  | none => 2

/-- An `Option Bool` answer coded in `eax` (the low 32 bits of `rax`). -/
def resOB3K (v : Option Bool) (_ : RState) (s : MachineData) : Prop :=
  (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = ob3K v

/-- `has_loose_bvar_in(rdi d, rsi w, rdx e)`: the cutoff, the window, the term. -/
structure HlbArgs where
  d : Nat
  w : Nat
  e : Handle

def HlbArgs.regs (σ : RState) (x : HlbArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.d ∧ t.regs.rsi.toBitVec.toNat = x.w ∧ t.regs.rdx.toBitVec.toNat = x.e ∧
    LiveE σ.store x.e

/-- `ib_nest_occ(rdi names, rsi n, rdx lo, rcx hi, r8 e)`: the W_IB names list
(address and u32 handles), the window `lo, hi`, the term. -/
structure NestOccRArgs where
  nA : BitVec 64
  vs : List (BitVec 32)
  lo : Nat
  hi : Nat
  e : Handle

/-- Its registers: the list and its length, the window, the term (zero-extended, live); the list shorter than `2^60`. -/
def NestOccRArgs.regs (σ : RState) (x : NestOccRArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.nA ∧ t.regs.rsi.toBitVec.toNat = x.vs.length ∧ t.regs.rdx.toBitVec.toNat = x.lo ∧
    t.regs.rcx.toBitVec.toNat = x.hi ∧ t.regs.r8.toBitVec.toNat = x.e ∧ LiveE σ.store x.e ∧
    x.vs.length < 2 ^ 60

/-- Its argument cells: the names list, OWNED (the caller made it in W_IB), handed back unchanged. -/
def NestOccRArgs.cells (x : NestOccRArgs) : SepProp := IbList x.nA x.vs

/-- Read access to the names list. -/
def NestOccRArgs.acc [XHost] (x : NestOccRArgs) : Prop := RdOK x.nA (4 * x.vs.length)

section Part114

variable [XHost] (T : TierI)

/-- **`ib_nest_occ(rdi names, rsi n, rdx lo, rcx hi, r8 e)`**: M4b's `nestOcc names lo hi e` at
`T.I`, `eax` 0/1; the names list owned and handed back unchanged. -/
def nestOccRK (nd : Nat) : Contract (KArgs T.V NestOccRArgs) :=
  rmC T.V { regs := NestOccRArgs.regs, res := resB, xcells := NestOccRArgs.cells,
            xacc := NestOccRArgs.acc, need := nd }
    (fun x _ _ => @nestOcc RState T.I (IbList.hs x.vs) x.lo x.hi x.e) fuelTop

def nestOccROK (nd : Nat) : Contract (KArgs T.V NestOccRArgs) :=
  rmC T.V { regs := NestOccRArgs.regs, res := resB, xcells := fun x => HsRO x.nA (IbList.hs x.vs),
            xacc := NestOccRArgs.acc, need := nd }
    (fun x _ _ => @nestOcc RState T.I (IbList.hs x.vs) x.lo x.hi x.e) fuelTop

def replaceEraseK (nd : Nat) : Contract (KArgs T.V RfeArgs) :=
  rmC T.V { regs := RfeArgs.regs, res := resH, xcells := RfeArgs.cells, xacc := RfeArgs.acc, need := nd }
    (fun x _ _ => @eraseFVarTys RState T.I x.e) fuelTop

/-- **`st_mk_const(rdi n, rsi us)`**: M4b's `internConstE n us` at `T.I`. -/
def mkConstK (nd : Nat) : Contract (KArgs T.V NuArgs) :=
  rmC T.V { regs := NuArgs.regs, res := resH, need := nd } (fun x _ _ => @internConstE RState T.I x.n x.us) fuelTop

/-- **`lvl_equiv(rdi u, rsi v)`**: M4b's `lvlEq? u v` at `T.I` (`IndCtx.isEquivL`), coded `0 / 1 / 2`
in `eax`. -/
def lvlEquivK (nd : Nat) : Contract (KArgs T.V LuArgs) :=
  rmC T.V { regs := LuArgs.regs, res := resOB3K, need := nd } (fun x _ _ => @lvlEq? RState T.I x.u x.v) fuelTop

/-- **`has_loose_bvar_in(rdi d, rsi w, rdx e)`**: M3b's
`hasLooseBVarInH d w e`, `eax` 0/1. -/
def hasLooseBVarInK (nd : Nat) : Contract (KArgs T.V HlbArgs) :=
  rmC T.V { regs := HlbArgs.regs, res := resB, need := nd } (fun x _ _ => hasLooseBVarInH x.d x.w x.e) fuelTop

end Part114

/-- `lvl_equiv_list(rdi us, rsi vs)`: two level-list handles. -/
structure LLArgs where
  us : Handle
  vs : Handle

/-- Its registers: the two handles zero-extended, each a level list of the store. -/
def LLArgs.regs (σ : RState) (x : LLArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.us ∧ t.regs.rsi.toBitVec.toNat = x.vs ∧
    (σ.store.decodeLs x.us).isSome ∧ (σ.store.decodeLs x.vs).isSome

def ob3 : Option Bool → Nat
  | some true => 1
  | some false => 0
  | none => 2

/-- An `Option Bool` answer coded in `eax` (the low 32 bits of `rax`). -/
def resOB3 (v : Option Bool) (_ : RState) (s : MachineData) : Prop :=
  (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = ob3 v

structure RfcArgs where
  mA : BitVec 64
  mws : List (BitVec 64)
  pfvs : List (BitVec 32)
  e : Handle

def CanonMap (mws : List (BitVec 64)) (pfvs : List (BitVec 32)) : Prop :=
  mws.length = 5 ∧ mws.getD 0 0#64 = 3#64 ∧ (mws.getD 2 0#64).toNat = pfvs.length

def RfcArgs.regs (σ : RState) (x : RfcArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.mA ∧ t.regs.rsi.toBitVec.toNat = x.e ∧ LiveE σ.store x.e ∧
    (∀ v ∈ x.pfvs, LiveE σ.store v.toNat) ∧ CanonMap x.mws x.pfvs

section CalleesMatch

variable [XHost] (T : TierI)

/-- The record and the list it names, read-only. -/
def RfcArgs.cells (x : RfcArgs) : SepProp :=
  (x.mA ↦₆₄ᵣ* x.mws) ∗ ConLecheX86.Prove.F9.pointsToWords32RO (x.mws.getD 1 0#64) x.pfvs

def RfcArgs.acc (x : RfcArgs) : Prop :=
  RdOK x.mA (8 * x.mws.length) ∧ RdOK (x.mws.getD 1 0#64) (4 * x.pfvs.length)

def lvlEqListK (nd : Nat) : Contract (KArgs T.V LLArgs) :=
  rmC T.V { regs := LLArgs.regs, res := resOB3, need := nd } (fun x _ _ => @lvlsEq? RState T.I x.us x.vs) fuelTop

def hlbInK (nd : Nat) : Contract (KArgs T.V HlbArgs) :=
  rmC T.V { regs := HlbArgs.regs, res := resB, need := nd } (fun x _ _ => hasLooseBVarInH x.d x.w x.e) fuelTop

def fvarRangeK (nd : Nat) : Contract (KArgs T.V E1) :=
  rmC T.V { regs := E1.regs, res := resL, need := nd } (fun x _ _ => @fvarB RState T.I coreWalkFuel x.e) fuelTop

def replaceCanonK (nd : Nat) : Contract (KArgs T.V RfcArgs) :=
  rmC T.V { regs := RfcArgs.regs, res := resH, xcells := RfcArgs.cells, xacc := RfcArgs.acc, need := nd }
    (fun x _ _ => @targetCanonParams RState T.I (x.pfvs.map BitVec.toNat) x.e) fuelTop

end CalleesMatch

/-- The UTF-8 bytes of a string, as the machine's bytes. -/
abbrev strBytes (x : String) : List (BitVec 8) := (utf8Bytes x).map UInt8.toBitVec

/-- `st_intern_str(rdi bytes, rsi len)`: the bytes' address and the string they spell. -/
structure StrA where
  p : BitVec 64
  x : String

def StrA.regs (_ : RState) (a : StrA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = a.p ∧ t.regs.rsi.toBitVec.toNat = (strBytes a.x).length

/-- `st_mk_nstr(rdi p, rsi s)`: a name handle and a string handle, both live. -/
structure NS where
  p : Handle
  s : Handle

def NS.regs (σ : RState) (a : NS) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = a.p ∧ t.regs.rsi.toBitVec.toNat = a.s ∧ (σ.store.decodeN a.p).isSome ∧
    (σ.store.decodeS a.s).isSome

def resStr (v : Handle) (σ' : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v ∧ (σ'.store.decodeS v).isSome

def resName (v : Handle) (σ' : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v ∧ (σ'.store.decodeN v).isSome

section PinsMakers

variable [XHost] (T : TierI)

def internStrK (nd : Nat) : Contract (KArgs T.V StrA) :=
  rmC T.V { regs := StrA.regs, res := resStr, xcells := fun a => a.p ↦ₛ strBytes a.x,
            xacc := fun a => RdOK a.p (strBytes a.x).length, need := nd }
    (fun a _ _ => Red.runW (·.internS a.x)) fuelTop

def mkNStrK (nd : Nat) : Contract (KArgs T.V NS) :=
  rmC T.V { regs := NS.regs, res := resName, need := nd } (fun a _ _ => Red.runW (·.mkNStr a.p a.s)) fuelTop

def mkNAnonK (nd : Nat) : Contract (KArgs T.V Unit) :=
  rmC T.V { regs := fun _ _ _ => True, res := resName, need := nd } (fun _ _ _ => Red.runW (·.mkNAnon)) fuelTop

end PinsMakers

end ConLecheX86.Prove.F11
