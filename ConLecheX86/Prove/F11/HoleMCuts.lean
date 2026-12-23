import ConLecheX86.Prove.F11.HoleMStable
import Kraken.X64.Parser
import X86WP.Core
import AsmRead
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.Prove.F11.Rfv.HoleM

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace ConLecheX86.Prove.F11.Rfv

/-- The buffer of `nds` u32 results, rounded up to 16 bytes (the text's `(4 nds + 15) & -16`). -/
def bufSz (nds : Nat) : Nat := (4 * nds + 15) / 16 * 16

variable [XHost]

/-- The facts of the opened read-only copy of the records (the table's parameters `mw cw nvs pvs`). -/
structure Recs (ctx : NestCtx) (N : Nat) (M : BitVec 64) (mw cw : List (BitVec 64)) (nvs pvs : List (BitVec 32)) :
    Prop where
  mlen : mw.length = 5
  m0 : mw.getD 0 0#64 = 0#64
  m3 : (mw.getD 3 0#64).toNat = N
  mrd : RdOK M 40
  clen : cw.length = 11
  k : (lo32 cw 0).toNat = ctx.names.length
  np : (hi32 cw 0).toNat = ctx.nP
  plen : ctx.params.length = ctx.nP
  lv : (hi32 cw 7).toNat = ctx.lvls
  crd : RdOK (mw.getD 1 0#64) 88
  nv : nvs.map BitVec.toNat = ctx.names
  nrd : RdOK (cw.getD 1 0#64) (4 * nvs.length)
  pv : pvs.map BitVec.toNat = ctx.params
  prd : RdOK (cw.getD 4 0#64) (4 * pvs.length)

/-- The caller's read-only copy of the records, opened: FVMAP words, NCTX words, the names, the parameters, the
holes. -/
def Mine (M : BitVec 64) (prog : List NestHole) (mw cw : List (BitVec 64)) (nvs pvs : List (BitVec 32)) :
    SepProp :=
  (M ↦₆₄ᵣ* mw) ∗ ((mw.getD 1 0#64) ↦₆₄ᵣ* cw) ∗ ((cw.getD 1 0#64) ↦₃₂ᵣ* nvs) ∗ ((cw.getD 4 0#64) ↦₃₂ᵣ* pvs) ∗
    HolesRO (mw.getD 2 0#64 + 8#64) prog

/-- The rest of the copy beside the hole `m'`. -/
def Junk (M : BitVec 64) (prog : List NestHole) (mw cw : List (BitVec 64)) (nvs pvs : List (BitVec 32)) (m' : Nat) :
    SepProp :=
  (M ↦₆₄ᵣ* mw) ∗ ((mw.getD 1 0#64) ↦₆₄ᵣ* cw) ∗ ((cw.getD 1 0#64) ↦₃₂ᵣ* nvs) ∗ ((cw.getD 4 0#64) ↦₃₂ᵣ* pvs) ∗
    HolesRO (mw.getD 2 0#64 + 8#64) (prog.take m') ∗
    HolesRO (mw.getD 2 0#64 + 8#64 + BitVec.ofNat 64 (32 * m') + 32#64) (prog.drop (m' + 1))

/-- The address of the hole `m'` (`PROG + 8 + 32 m'`). -/
def holeAt (mw : List (BitVec 64)) (m' : Nat) : BitVec 64 := mw.getD 2 0#64 + 8#64 + BitVec.ofNat 64 (32 * m')

/-- The facts of the opened hole record `hw` with its argument list `dvs`. -/
structure HoleOK (hl : NestHole) (H : BitVec 64) (hw : List (BitVec 64)) (dvs : List (BitVec 32)) : Prop where
  len : hw.length = 4
  cn : (lo32 hw 0).toNat = hl.key.cname
  lv : (hi32 hw 0).toNat = hl.key.lvls
  nds : (hw.getD 2 0#64).toNat = hl.key.ds.length
  rd : RdOK H 32
  dv : dvs.map BitVec.toNat = hl.key.ds
  drd : RdOK (hw.getD 1 0#64) (4 * dvs.length)
  small : 4 * hl.key.ds.length + 15 < 2 ^ 64

/-- The three words pushed at the entry, below the return cell. -/
def P3 (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec)

/-- The buffer's size at the hole `m'`. -/
abbrev szAt (prog : List NestHole) (m' : Nat) : Nat := bufSz (prog.getD m' default).key.ds.length

end ConLecheX86.Prove.F11.Rfv.HoleM
