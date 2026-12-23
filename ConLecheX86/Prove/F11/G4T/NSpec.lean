import ConLecheX86.Prove.F11.G4T.NCallees
import ConLecheX86.Prove.F11.G4T.MinorSlotSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T

open ConLecheX86.Prove.F11

/-! ## `ib_target_major_nfs` -/

namespace MajorNfs

/-- The ghost of a call of `ib_target_major_nfs`: the check mode, the block `p` and its SHAPE record (`SH_LVLS` =
`lv`), the formers' types (`SH_K` handles at `ftA`), the class's TMAJ record (`M`, its words `tm`), the table of NFS
cells at `tA` for the entries `es`, the table's words `tas` (the cells' addresses). -/
structure Args where
  mode : ConLeche.CheckMode
  p : BlockShape
  lv : Handle
  pA : BitVec 64
  hdr : List (BitVec 64)
  mw : List (BitVec 64)
  ftA : BitVec 64
  fts : List Handle
  mA : BitVec 64
  M : TargetMajor
  tm : List (BitVec 64)
  tA : BitVec 64
  es : List NestCtorNf
  tas : List (BitVec 64)

/-- The argument records, read-only: SHAPE, the formers' types, the TMAJ (with its CS array), the table at its words
`tas` with its NFS cells (`NfsTblRO` at the words `tas`). -/
def cells [XHost] (a : Args) : SepProp :=
  ShapeRO a.pA a.hdr a.mw ∗ HsRO a.ftA a.fts ∗ TmajROw a.mA a.M a.tm ∗
    ⌜a.tas.length = a.es.length ∧ RdOK a.tA (8 * a.tas.length)⌝ ∗ (a.tA ↦₆₄ᵣ* a.tas) ∗ nfsCellsRO a.tas a.es

/-- The registers (System V: `rdi` p, `rsi` formerTys, `rdx` M, `rcx` tbl, `r8` n as a 64-bit count, `8 n` below
`2^64`) and what the class matches ask (`TargetClassMatch.regs`) at every entry, in the model state of the entry
(each fact survives the store's growth). -/
def regs (σ : RState) (a : Args) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = a.pA ∧ t.regs.rsi.toBitVec = a.ftA ∧ t.regs.rdx.toBitVec = a.mA ∧
    t.regs.rcx.toBitVec = a.tA ∧ t.regs.r8.toBitVec.toNat = a.es.length ∧ a.es.length < 2 ^ 61 ∧
    a.hdr.length = shWords ∧ ShK a.p a.hdr ∧ ShLvls a.lv a.hdr ∧ MsNames a.p a.mw ∧ a.fts.length = a.p.k ∧
    ParamLvlsAt σ.store a.p.lps a.lv ∧ (σ.store.decodeLs a.M.lvls).isSome ∧
    AllLiveH σ.store a.fts ∧ AllLiveH σ.store a.M.pfvs ∧ AllLiveH σ.store a.M.ds ∧
    ∀ e ∈ a.es, (σ.store.decodeLs e.lvls).isSome ∧ AllLiveH σ.store e.ds

/-- The return registers: `rdx` the count of the kept entries (`rax` is in `out`: it is an address of the room). -/
def res (v : List NestCtorNf) (_ : RState) (s : MachineData) : Prop := s.regs.rdx.toBitVec.toNat = v.length

/-- The records made in the room `[rt, rt')`: `8 n` bytes, the first `8 (n - m)` any, then at `rax` the `m`
addresses `as'` of the kept cells; the kept addresses with their entries `v` are a sublist of the table's (in the
table's order). -/
def out [XHost] (a : Args) (v : List NestCtorNf) (s : MachineData) (rt rt' : BitVec 64) : SepProp :=
  ∃∗ as' : List (BitVec 64), ⌜rt'.toNat = rt.toNat + 8 * a.es.length ∧
    s.regs.rax.toBitVec.toNat = rt.toNat + 8 * (a.es.length - v.length) ∧ as'.length = v.length ∧
    List.Sublist (as'.zip v) (a.tas.zip a.es)⌝ ∗
    memRegion rt (8 * (a.es.length - v.length)) ∗ (s.regs.rax.toBitVec ↦₆₄* as')

/-- The model: M4b's `targetMajorNfs` at `T.I`, the class's `(pfvs, us, ds, ctors)` read off its TMAJ. -/
def model (T : TierI) (a : Args) (fe : EnvV) : RM (List NestCtorNf) :=
  @targetMajorNfs RState T.I a.mode fe a.p a.fts a.M.pfvs a.M.lvls a.M.ds a.M.ctors a.es

variable [XHost]

/-- The signature (`need` = `nd`). -/
def sig (nd : Nat) : ISig Args (List NestCtorNf) where
  regs := regs
  res := res
  xcells := cells
  out := out
  need := nd

def majorNfsC (T : TierI) (nd : Nat) : Contract (IArgs T Args) := ibC T (sig nd) (model T)

end MajorNfs

/-! ## `ib_class_fields_of` -/

namespace FieldsOf

def IhRO [XHost] (P : BitVec 64) (ihs : List (Nat × Nat)) : SepProp :=
  ⌜RdOK P (8 * ihs.length)⌝ ∗ MinorSlot.IhCellsRO P ihs

/-- The ghost of a call of `ib_class_fields_of`: the block `p` and its SHAPE record, the ih pairs at `ihA`, the
datum's fields (u32 expression handles at `fvA`). -/
structure Args where
  p : BlockShape
  pA : BitVec 64
  hdr : List (BitVec 64)
  mw : List (BitVec 64)
  ihA : BitVec 64
  ihs : List (Nat × Nat)
  fvA : BitVec 64
  fvs : List Handle

/-- The argument records, read-only: SHAPE, the ih pairs, the fields. -/
def cells [XHost] (a : Args) : SepProp := ShapeRO a.pA a.hdr a.mw ∗ IhRO a.ihA a.ihs ∗ HsRO a.fvA a.fvs

/-- The registers (System V: `rdi` p, `rsi` ihs, `rdx` nihs, `rcx` fvs, `r8` nF, the counts as 64-bit values) and
what the function asks: the SHAPE fields it reads (`SH_K`, the members' names), fewer than `2^32` fields (the field
index is compared as a u32), every pair's halves fit (`IH_CLS + 1` too: the KIND word's low half), every field a
live expression node. -/
def regs (σ : RState) (a : Args) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = a.pA ∧ t.regs.rsi.toBitVec = a.ihA ∧ t.regs.rdx.toBitVec.toNat = a.ihs.length ∧
    t.regs.rcx.toBitVec = a.fvA ∧ t.regs.r8.toBitVec.toNat = a.fvs.length ∧
    a.hdr.length = shWords ∧ ShK a.p a.hdr ∧ MsNames a.p a.mw ∧ a.fvs.length < 2 ^ 32 ∧ a.ihs.length < 2 ^ 32 ∧
    (∀ q ∈ a.ihs, q.1 < 2 ^ 32 ∧ q.2 + 1 < 2 ^ 32) ∧ AllLiveH σ.store a.fvs

/-- The records made in the room `[rt, rt')`: at `rax = rt` the KIND words of the answer (owned), one per field,
then the other bytes the function used (any contents). -/
def out [XHost] (a : Args) (v : List ClassField) (s : MachineData) (rt rt' : BitVec 64) : SepProp :=
  ⌜s.regs.rax.toBitVec = rt ∧ v.length = a.fvs.length ∧ KindsOK v ∧ rt.toNat + 8 * a.fvs.length ≤ rt'.toNat⌝ ∗
    (rt ↦₆₄* v.map kindWord) ∗
    memRegion (rt + BitVec.ofNat 64 (8 * a.fvs.length)) (rt'.toNat - rt.toNat - 8 * a.fvs.length)

/-- The model: M4b's `classFieldsOf p ihs 0 fvs` at `T.I`. -/
def model (T : TierI) (a : Args) (_fe : EnvV) : RM (List ClassField) :=
  @classFieldsOf RState T.I a.p a.ihs 0 a.fvs

variable [XHost]

/-- The signature (`need` = `nd`; no return register besides `rax`, which is in `out`). -/
def sig (nd : Nat) : ISig Args (List ClassField) where
  regs := regs
  res := fun _ _ _ => True
  xcells := cells
  out := out
  need := nd

def fieldsOfC (T : TierI) (nd : Nat) : Contract (IArgs T Args) := ibC T (sig nd) (model T)

end FieldsOf

end ConLecheX86.Prove.F11.G4T
