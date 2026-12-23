import ConLecheX86.Prove.F11.DmatchRecords
import ConLecheX86.Prove.F11.DmatchLvls
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.F11.DabsSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11

namespace TargetParamsDefeq

/-- The ghost of a call of `ib_target_params_defeq`: the check mode, the block `p` and its SHAPE record (address,
header words, member-array words; `SH_LVLS` = `lv`), the holes' list (address, u32 words), the class `M` and its
TMAJ's address, the recorded parameters `eds` and their list's address. -/
structure Args where
  mode : ConLeche.CheckMode
  p : Ind.BlockShape
  lv : Handle
  pA : BitVec 64
  hdr : List (BitVec 64)
  msw : List (BitVec 64)
  hA : BitVec 64
  hv : List (BitVec 32)
  mA : BitVec 64
  M : TargetMajor
  edsA : BitVec 64
  eds : List Handle

variable [XHost]

/-- The argument cells: SHAPE (header and member array) read-only, the holes OWNED, TMAJ and `eds` read-only. -/
def cells (a : Args) : SepProp :=
  (a.pA ↦₆₄ᵣ* a.hdr) ∗ (shMembers a.hdr ↦₆₄ᵣ* a.msw) ∗ IbList a.hA a.hv ∗ TmajRO a.mA a.M ∗ HsRO a.edsA a.eds

/-- The registers (System V: `rdi` p, `rsi` holes, `rdx` M, `rcx` eds, `r8` neds as a 64-bit count) and what the
function asks of the records and the model state: the SHAPE fields `ib_target_abs` reads (PART abs's
`TargetAbs.ShapeOK`), one hole per member, every handle of the four lists a live expression node. -/
def regs (σ : RState) (a : Args) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = a.pA ∧ t.regs.rsi.toBitVec = a.hA ∧ t.regs.rdx.toBitVec = a.mA ∧
    t.regs.rcx.toBitVec = a.edsA ∧ t.regs.r8.toBitVec.toNat = a.eds.length ∧
    TargetAbs.ShapeOK a.p a.lv a.hdr a.msw ∧ a.hv.length = a.p.k ∧
    AllLive σ.store a.hv ∧ AllLiveH σ.store a.M.pfvs ∧ AllLiveH σ.store a.M.ds ∧ AllLiveH σ.store a.eds

/-- Read access to the SHAPE cells and the holes (TMAJ's and `eds`' are in their views). -/
def acc (a : Args) : Prop :=
  RdOK a.pA (8 * a.hdr.length) ∧ RdOK (shMembers a.hdr) (8 * a.msw.length) ∧ RdOK a.hA (4 * a.hv.length)

/-- The signature (`need` = `nd`; the room untouched: its top at the return is the entry's). -/
def sig (nd : Nat) : ISig Args Bool where
  regs := regs
  res := resB
  xcells := cells
  xacc := acc
  out := fun _ _ _ rt rt' => ⌜rt' = rt⌝
  need := nd

end TargetParamsDefeq

namespace TargetClassMatch

/-- The ghost of a call of `ib_target_class_match`: the check mode, the block `p` and its SHAPE record (`SH_LVLS` =
`lv`), the formers' types (`SH_K` handles) and their list's address, the class `M` and its TMAJ's address, the
recorded instantiation `(lvls, eds)`. -/
structure Args where
  mode : ConLeche.CheckMode
  p : Ind.BlockShape
  lv : Handle
  pA : BitVec 64
  hdr : List (BitVec 64)
  msw : List (BitVec 64)
  ftA : BitVec 64
  fts : List Handle
  mA : BitVec 64
  M : TargetMajor
  lvls : Handle
  edsA : BitVec 64
  eds : List Handle

variable [XHost]

/-- The argument cells, all read-only: SHAPE (header and member array), the formers' types, TMAJ, `eds`. -/
def cells (a : Args) : SepProp :=
  (a.pA ↦₆₄ᵣ* a.hdr) ∗ (shMembers a.hdr ↦₆₄ᵣ* a.msw) ∗ HsRO a.ftA a.fts ∗ TmajRO a.mA a.M ∗ HsRO a.edsA a.eds

/-- The registers (System V: `rdi` p, `rsi` formerTys, `rdx` M, `ecx` lvls (the low 32 bits), `r8` eds, `r9` neds
as a 64-bit count) and what the function asks of the records and the model state: the SHAPE fields, one former per
member, SHAPE's `SH_LVLS` the interned `paramLevels p.lps` (the deviation's hypothesis), the two level lists decode,
every handle of the four lists a live expression node. -/
def regs (σ : RState) (a : Args) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = a.pA ∧ t.regs.rsi.toBitVec = a.ftA ∧ t.regs.rdx.toBitVec = a.mA ∧
    (BitVec.setWidth 32 t.regs.rcx.toBitVec).toNat = a.lvls ∧ t.regs.r8.toBitVec = a.edsA ∧
    t.regs.r9.toBitVec.toNat = a.eds.length ∧
    TargetAbs.ShapeOK a.p a.lv a.hdr a.msw ∧ a.fts.length = a.p.k ∧ ParamLvlsAt σ.store a.p.lps a.lv ∧
    (σ.store.decodeLs a.M.lvls).isSome ∧ (σ.store.decodeLs a.lvls).isSome ∧
    AllLiveH σ.store a.fts ∧ AllLiveH σ.store a.M.pfvs ∧ AllLiveH σ.store a.M.ds ∧ AllLiveH σ.store a.eds

/-- Read access to the SHAPE cells (the lists' are in their views). -/
def acc (a : Args) : Prop :=
  RdOK a.pA (8 * a.hdr.length) ∧ RdOK (shMembers a.hdr) (8 * a.msw.length)

/-- The signature (`need` = `nd`; the room given back: its top at the return is the entry's, `S_IB_TOP` restored). -/
def sig (nd : Nat) : ISig Args Bool where
  regs := regs
  res := resB
  xcells := cells
  xacc := acc
  out := fun _ _ _ rt rt' => ⌜rt' = rt⌝
  need := nd

end TargetClassMatch

end ConLecheX86.Prove.F11
