import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86.Prove.F11.TierKeep
import ConLecheX86.Prove.F11.TierKeepW
import ConLecheX86.M4b.Install
import ConLecheX86.M4b.BlockTail
import ConLecheX86.M4b.StructInstall
import ConLecheX86.M4b.StructParts
import ConLecheX86.M3b.ProjGuard

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G2
open ConLecheX86.Prove.F11.Leaf (u32s LiveNm)

namespace ConLecheX86.Prove.F11.Tbl

/-! ## The table record `TQ` -/

/-- **A projection table `t` in the words `tw`**: the constructor's name (byte 0),
`numFields` (byte 4), `numParams` (word 1, u64), the `numFields` bodies as u32 from byte 16 (a final u32 when
`numFields` is odd, not read). `structName` and `levelParams` are not in the table: they are the member's name and
the SHAPE's level parameters (`TQAt`). -/
def TabAt (t : ProjTableH) (tw : List (BitVec 64)) : Prop :=
  tw.length = 2 + (t.numFields + 1) / 2 ∧ (lo32 tw 0).toNat = t.ctor ∧ (hi32 tw 0).toNat = t.numFields ∧
    (tw.getD 1 0#64).toNat = t.numParams ∧ t.bodies.size = t.numFields ∧
    ∀ j (hj : j < t.bodies.size), (u32At tw (4 + j)).toNat = t.bodies[j]

/-- The number of words of a table of `nF` fields. -/
def tabWords (nF : Nat) : Nat := 2 + (nF + 1) / 2

def TQEntry (p : BlockShape) (q : BitVec 64) (ws : List (BitVec 64)) (i : Nat) : Option ProjTableH → Prop
  | none => ws.getD (1 + i) 0#64 = 0#64
  | some t => t.structName = (p.members.getD i default).declared.name ∧ t.levelParams = p.lps ∧
      t.numParams = p.nP ∧ ∃ o : Nat, ws.getD (1 + i) 0#64 = q + BitVec.ofNat 64 (8 * o) ∧
        p.members.length + 1 ≤ o ∧ o + tabWords t.numFields ≤ ws.length ∧
        TabAt t ((ws.drop o).take (tabWords t.numFields))

/-- **THE TABLE RECORD**: the words `ws` at `q` hold `ib_block_tables`' record of the block `p` at the SHAPE `pa`
(word 0 `TQ_P` = `pa`, word `1 + i` (`TQ_FIRST + 8 i`) member `i`'s entry) and its tables; `ts` (the model's list)
is the entries' tables in member order. -/
def TQAt (pa : BitVec 64) (p : BlockShape) (ts : List ProjTableH) (q : BitVec 64) (ws : List (BitVec 64)) :
    Prop :=
  ∃ es : List (Option ProjTableH), es.length = p.members.length ∧ ts = es.filterMap id ∧
    p.members.length + 1 ≤ ws.length ∧ q.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ ws.getD 0 0#64 = pa ∧
    ∀ i (hi : i < es.length), TQEntry p q ws i es[i]

abbrev TQCells (q : BitVec 64) (ws : List (BitVec 64)) : SepProp := q ↦₆₄* ws

/-- The members' names agree (`MS_NAME` is `cvT.name`; the model's tables are named `declared.name`). -/
def NamesAgree (p : BlockShape) : Prop := ∀ ms ∈ p.members, ms.cvT.name = ms.declared.name

/-! ## The RS entry `ib_rec_fire` reads -/

/-- **The RS entry of `rc` at `a`** (R0 `RS_*`), the fields `ib_rec_fire` reads: `RS_TYPE`, `RS_MI`, `RS_RP`,
`RS_TGT` (lo32 of word 2). -/
def RsFire (R : RO) (a : BitVec 64) (rc : RecShape) : Prop :=
  ∃ e, InRO R a e ∧ e.length = rsWords ∧ RsType rc e ∧ RsMI rc e ∧ RsRP rc e ∧ (lo32 e 2).toNat = rc.tgt

section Callees

variable [XHost] (T : TierI)

/-- **`ib_drop_vars(rdi n, rsi e)`**: M4b's
`exprDropVars n e`, in `ibC` (it calls makers and `inst1`); the room as it was or grown (contents any). -/
def dropVarsIC (nd : Nat) : Contract (IArgs T NE) :=
  ibC T { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec.toNat = x.e ∧
            LiveE σ.store x.e,
          res := resH, need := nd }
    (fun x _ => @exprDropVars RState T.I x.n x.e)

def stripPisBodySig (nd : Nat) : ISig NE (Option Handle) where
  regs σ x t := t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec.toNat = x.e ∧ LiveE σ.store x.e
  res := resOH
  need := nd

def stripPisBodyKW (nd : Nat) : Contract (IArgs T NE) :=
  ibKW T (stripPisBodySig nd)
    (fun x _ => do
      let r ← @stripPis RState T.I x.n x.e
      pure (r.map (·.2)))
    (fun _ => True)

abbrev FlA := G2.FlA

def flagsProjG (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) : Contract (KArgs T.V FlA) :=
  rmC T.V { regs := fun _ x t => t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec.toNat = x.i ∧ FA x.R x.pa x.p ∧
              x.i < 2 ^ 32,
            res := fun v _ s => s.regs.rax.toBitVec.getLsbD 11 = v,
            xcells := fun x => ROCells x.R, xacc := fun x => ROAcc x.R, need := nd }
    (fun x _ _ => pure (x.p.flagsAt x.i).hasProjections) fuelTop

/-- The arguments of `st_mk_proj(edi T, rsi i, edx e)`. -/
structure ProjA where
  T : Handle
  i : Nat
  e : Handle

def mkProjK (nd : Nat) : Contract (KArgs T.V ProjA) :=
  rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.T ∧ t.regs.rsi.toBitVec.toNat = x.i ∧
              t.regs.rdx.toBitVec.toNat = x.e ∧ (σ.store.decodeN x.T).isSome ∧ LiveE σ.store x.e ∧
              x.i < 2 ^ 32,
            res := resH, need := nd }
    (fun x _ _ => @internE RState T.I (.proj x.T x.i x.e)) fuelTop

/-- The arguments of `inst_lift(edi e, rsi top, rdx k, rcx d)`: the term, the u32 list `vs` of the `k` values
ending at `top` (in PUSH order: `vs[k-1]` at `top - 4` replaces `bvar d`), the cutoff. -/
structure ILA where
  e : Handle
  top : BitVec 64
  vs : List Handle
  d : Nat

def instLiftK (nd : Nat) : Contract (KArgs T.V ILA) :=
  rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec = x.top ∧
              t.regs.rdx.toBitVec.toNat = x.vs.length ∧ t.regs.rcx.toBitVec.toNat = x.d ∧ LiveE σ.store x.e ∧
              (∀ h ∈ x.vs, LiveE σ.store h) ∧ 4 * x.vs.length ≤ x.top.toNat ∧ x.d < 2 ^ 32,
            res := resH,
            xcells := fun x => IbList (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (u32s x.vs),
            xacc := fun x => RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length), need := nd }
    (fun x _ _ => @instantiateLiftFast RState T.I coreWalkFuel x.e x.vs.toArray x.d) fuelTop

structure HlbA where
  d : Nat
  w : Nat
  e : Handle

/-- Its registers: three numbers, `e` a live expression node of the store. -/
def HlbA.regs (σ : RState) (x : HlbA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.d ∧ t.regs.rsi.toBitVec.toNat = x.w ∧ t.regs.rdx.toBitVec.toNat = x.e ∧
    LiveE σ.store x.e

def hlbInK (nd : Nat) : Contract (KArgs T.V HlbA) :=
  rmC T.V { regs := HlbA.regs, res := resB, need := nd } (fun x _ _ => hasLooseBVarInH x.d x.w x.e) fuelTop

/-- A lookup's answer as the callers here test it: `rax = 0` iff none. -/
def resSomeZ {γ : Type} (v : Option γ) (_ : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec = 0#64 ↔ v = none

/-- **`env_find(rdi n)`**: M4b's `fe.find? n` at the view in hand. -/
def envFindK (nd : Nat) : Contract (KArgs T.V N1) :=
  rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.v ∧ (σ.store.decodeN x.v).isSome,
            res := resSomeZ, need := nd }
    (fun x fe _ => @EnvV.find? RState T.I fe x.v) fuelTop

/-- **`env_find_table(rdi n)`**: M4b's `fe.findTable? n`. -/
def envFindTableK (nd : Nat) : Contract (KArgs T.V N1) :=
  rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.v ∧ (σ.store.decodeN x.v).isSome,
            res := resSomeZ, need := nd }
    (fun x fe _ => @EnvV.findTable? RState T.I fe x.v) fuelTop

end Callees

/-! ## The four contracts -/

section Own

variable [XHost] (T : TierI)

/-! ### `ib_struct_proj_bodies` -/

/-- The arguments of `ib_struct_proj_bodies(edi T, rsi nP, rdx nF, ecx cty, r8 dst)`. -/
structure SpbA where
  T : Handle
  nP : Nat
  nF : Nat
  cty : Handle
  dst : BitVec 64

/-- What it leaves: at `some bodies` the `nF` bodies as u32 at `dst`, else the slots any; the room's new bytes any
(the value buffer `V`). -/
def spbOut (x : SpbA) (v : Option (Array Handle)) (_ : MachineData) (rt rt' : BitVec 64) : SepProp :=
  (match v with
    | some bs => ⌜bs.size = x.nF⌝ ∗ IbList x.dst (u32s bs.toList)
    | none => memRegion x.dst (4 * x.nF)) ∗ memRegion rt (rt'.toNat - rt.toNat)

def spbSig (nd : Nat) : ISig SpbA (Option (Array Handle)) where
  regs σ x t := (t.regs.rdi.toBitVec.setWidth 32).toNat = x.T ∧ t.regs.rsi.toBitVec.toNat = x.nP ∧
    t.regs.rdx.toBitVec.toNat = x.nF ∧ (t.regs.rcx.toBitVec.setWidth 32).toNat = x.cty ∧
    t.regs.r8.toBitVec = x.dst ∧ (σ.store.decodeN x.T).isSome ∧ LiveE σ.store x.cty ∧ x.nP < 2 ^ 32 ∧
    x.nF < 2 ^ 32 ∧ x.dst.toNat % 4 = 0 ∧ x.dst.toNat + 4 * x.nF ≤ 2 ^ 64
  res v σ' s := s.regs.rax.toBitVec.toNat = (if v.isSome then 1 else 0) ∧
    ∀ bs, v = some bs → ∀ b ∈ bs.toList, LiveE σ'.store b
  xacc x := WrOK x.dst (4 * x.nF)
  out := spbOut
  need := 64 + nd

/-- **`ib_struct_proj_bodies(edi T, rsi nP, rdx nF, ecx cty, r8 dst) → eax`**: M4b's `structProjBodies T nP nF cty`;
`eax` 1 (some) / 0 (none); the bodies at `dst` (the `nF` u32 slots the caller reserved, any bytes before). -/
def spbC (nd : Nat) : Contract (IArgs T SpbA) :=
  ibWC T (spbSig nd) (fun x => memRegion x.dst (4 * x.nF))
    (fun x _ => @structProjBodies RState T.I x.T x.nP x.nF x.cty)

def spbKC (nd : Nat) : Contract (IArgs T SpbA) :=
  ibKWC T (spbSig nd) (fun x => memRegion x.dst (4 * x.nF))
    (fun x _ => @structProjBodies RState T.I x.T x.nP x.nF x.cty) (fun _ => True)

/-- The keep form gives `spbC`. -/
theorem spbC_of_spbKC {nd : Nat} {l : Int64} (h : (spbKC T nd).Meets 0 l) : (spbC T nd).Meets 0 l :=
  ibKWC.toWC T h

/-! ### `ib_block_tables` -/

/-- What it leaves in the room: at `some ts` the table record at the old top `rt`, all the bytes `[rt, rt')` as its
words; at `none` the bytes any. -/
def btOut (x : ShA) (v : Option (List ProjTableH)) (s : MachineData) (rt rt' : BitVec 64) : SepProp :=
  match v with
  | some ts => ∃∗ ws : List (BitVec 64), ⌜TQAt x.pa x.p ts rt ws ∧ 8 * ws.length = rt'.toNat - rt.toNat ∧
      s.regs.rax.toBitVec = rt⌝ ∗ TQCells rt ws
  | none => memRegion rt (rt'.toNat - rt.toNat)

def btSig (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) : ISig ShA (Option (List ProjTableH)) where
  regs σ x t := x.regs σ t ∧ FA x.R x.pa x.p ∧ NamesAgree x.p
  res v σ' s := (v = none → s.regs.rax.toBitVec = 0#64) ∧
    ∀ ts, v = some ts → ∀ t ∈ ts, ∀ b ∈ t.bodies.toList, LiveE σ'.store b
  xcells x := ROCells x.R
  xacc x := ROAcc x.R
  out := btOut
  need := 48 + nd

/-- **`ib_block_tables(rdi p0) → rax`**: M4b's `blockTables p0 p0.projMembers`; `rax` = `0` at
`none`, at `some ts` the table record (`TQAt`) at the room's old top. `FA` is what `ib_flags_at` reads of the
SHAPE. -/
def blockTablesC (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) : Contract (IArgs T ShA) :=
  ibC T (btSig FA nd) (fun x _ => @blockTables RState T.I x.p x.p.projMembers)

/-- **`ib_block_tables` in the keep form**: `blockTablesC` whose post also says the environment's image is kept (`x'.env = a.x.env`) - the function
pushes no overlay entry, so its caller can carry a CREC address read off the image across the call. The plain form
follows from it (`ibKW.toC`), so one proof serves both kinds of caller. -/
def blockTablesKW (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) : Contract (IArgs T ShA) :=
  ibKW T (btSig FA nd) (fun x _ => @blockTables RState T.I x.p x.p.projMembers) (fun _ => True)

/-! ### `ib_check_tables` -/

structure CtA extends ShA where
  q : BitVec 64
  ws : List (BitVec 64)
  ts : List ProjTableH

def ctSig (nd : Nat) : ISig CtA Unit where
  regs σ x t := t.regs.rdi.toBitVec = x.q ∧ ShapeIn x.R x.b x.pa x.p ∧ ShapeLive σ.store x.p ∧ NamesAgree x.p ∧
    TQAt x.pa x.p x.ts x.q x.ws ∧ ∀ t ∈ x.ts, ∀ b ∈ t.bodies.toList, LiveE σ.store b
  res := resU
  xcells x := ROCells x.R ∗ TQCells x.q x.ws
  xacc x := ROAcc x.R ∧ RdOK x.q (8 * x.ws.length)
  need := 64 + nd

def checkTablesC (nd : Nat) : Contract (IArgs T CtA) :=
  ibC T (ctSig nd) (fun x fe => @checkBlockTables RState T.I fe x.ts)

/-! ### `ib_rec_fire` -/

/-- The arguments of `ib_rec_fire(rdi p, rsi R)`: the SHAPE, the RS entry's address and recursor. -/
structure RfA extends ShA where
  rs : BitVec 64
  rc : RecShape

def rfOut (_ : RfA) (v : RecRuleFireH) (s : MachineData) (rt rt' : BitVec 64) : SepProp :=
  match v with
  | .nested _ _ => RoomWith rt rt' s.regs.rax.toBitVec (fireBytes v)
      (∃∗ fw : List (BitVec 64), ⌜FireAt v fw ∧ s.regs.rax.toBitVec.toNat % 8 = 0⌝ ∗ (s.regs.rax.toBitVec ↦₆₄* fw))
  | _ => memRegion rt (rt'.toNat - rt.toNat)

def rfSig (nd : Nat) : ISig RfA RecRuleFireH where
  regs σ x t := x.toShA.regs σ t ∧ t.regs.rsi.toBitVec = x.rs ∧ RsFire x.R x.rs x.rc ∧
    LiveE σ.store x.rc.cvR.type
  res v σ' s := (v = .plain → s.regs.rax.toBitVec = 0#64) ∧ ∀ lvls ps, v = .nested lvls ps → ∀ h ∈ ps, LiveE σ'.store h
  xcells x := ROCells x.R
  xacc x := ROAcc x.R
  out := rfOut
  need := 80 + nd

/-- **`ib_rec_fire(rdi p, rsi R) → rax`**: M4b's `recFire p rc`; `rax` = `0` at `.plain`, at
`.nested lvls ps` the FIRE record made at the room's old top. -/
def recFireC (nd : Nat) : Contract (IArgs T RfA) :=
  ibC T (rfSig nd) (fun x _ => @recFire RState T.I x.p x.rc)

end Own

end ConLecheX86.Prove.F11.Tbl
