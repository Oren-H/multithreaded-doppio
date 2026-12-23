import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F11.Tier

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T

open ConLecheX86.Prove.F11

/-- Every handle of a list is a live expression node of the store. -/
def AllLiveH (st : Store) (hs : List Handle) : Prop := ∀ h ∈ hs, LiveE st h

def ParamLvlsAt (st : Store) (lps : List Handle) (lv : Handle) : Prop :=
  ∃ us : List Handle, us.length = lps.length ∧ (∀ q ∈ lps.zip us, st.node? q.2 = some (.l (.param q.1))) ∧
    st.node? lv = some (.ls us)

/-- **The SHAPE read-only**: the header words `hdr` at `pA` and the member array `mw` at `SH_MEMBERS`, with their
access facts. -/
def ShapeRO [XHost] (pA : BitVec 64) (hdr mw : List (BitVec 64)) : SepProp :=
  ⌜RdOK pA (8 * hdr.length) ∧ RdOK (shMembers hdr) (8 * mw.length)⌝ ∗ (pA ↦₆₄ᵣ* hdr) ∗ (shMembers hdr ↦₆₄ᵣ* mw)

/-! ## `ib_target_class_match` -/

namespace TargetClassMatch

/-- The ghost of a call of `ib_target_class_match`: the check mode, the block `p` and its SHAPE record (`SH_LVLS` =
`lv`), the formers' types (`SH_K` handles at `ftA`), the class's TMAJ record (`M`, its words `tm`), the recorded
instantiation `(lvls, eds)` (`eds` at `edsA`). -/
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
  lvls : Handle
  edsA : BitVec 64
  eds : List Handle

/-- The argument records, read-only: SHAPE, the formers' types, the TMAJ, the recorded parameters. -/
def cells [XHost] (a : Args) : SepProp :=
  ShapeRO a.pA a.hdr a.mw ∗ HsRO a.ftA a.fts ∗ TmajROw a.mA a.M a.tm ∗ HsRO a.edsA a.eds

/-- The registers (System V: `rdi` p, `rsi` formerTys, `rdx` M, `ecx` lvls (the low 32 bits), `r8` eds, `r9` neds
as a 64-bit count) and what the function asks of the records and the model state: the SHAPE fields
it and its callees read, one former per member, SHAPE's `SH_LVLS` the interned `paramLevels p.lps` (the
deviation's hypothesis), the two level lists decode, every handle of the four lists a live expression node. -/
def regs (σ : RState) (a : Args) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = a.pA ∧ t.regs.rsi.toBitVec = a.ftA ∧ t.regs.rdx.toBitVec = a.mA ∧
    (BitVec.setWidth 32 t.regs.rcx.toBitVec).toNat = a.lvls ∧ t.regs.r8.toBitVec = a.edsA ∧
    t.regs.r9.toBitVec.toNat = a.eds.length ∧
    a.hdr.length = shWords ∧ ShK a.p a.hdr ∧ ShLvls a.lv a.hdr ∧ MsNames a.p a.mw ∧ a.fts.length = a.p.k ∧
    ParamLvlsAt σ.store a.p.lps a.lv ∧ (σ.store.decodeLs a.M.lvls).isSome ∧ (σ.store.decodeLs a.lvls).isSome ∧
    AllLiveH σ.store a.fts ∧ AllLiveH σ.store a.M.pfvs ∧ AllLiveH σ.store a.M.ds ∧ AllLiveH σ.store a.eds

/-- The model: M4b's `targetClassMatch` at `T.I`, the class's `(pfvs, us, ds)` read off its TMAJ. -/
def model (T : TierI) (a : Args) (fe : EnvV) : RM Bool :=
  @targetClassMatch RState T.I a.mode fe a.p a.fts a.M.pfvs a.M.lvls a.M.ds a.lvls a.eds

variable [XHost]

/-- The signature (`need` = `nd`; the room given back: its top at the return is the entry's). -/
def sig (nd : Nat) : ISig Args Bool where
  regs := regs
  res := resB
  xcells := cells
  out := fun _ _ _ rt rt' => ⌜rt' = rt⌝
  need := nd

def tcmC (T : TierI) (nd : Nat) : Contract (IArgs T Args) := ibC T (sig nd) (model T)

end TargetClassMatch

end ConLecheX86.Prove.F11.G4T
