import ConLecheX86.Prove.F11.G4T.NCallees
import ConLecheX86.M4b.RecCheck

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T

open ConLecheX86.Prove.F11

namespace K53Erase

/-- The ghost of a call of `ib_target_k53_erase`: the source list's address and its handles. -/
structure Args where
  src : BitVec 64
  hs : List Handle

/-- The argument cells: the source list, read-only. -/
def cells [XHost] (a : Args) : SepProp := HsRO a.src a.hs

/-- The registers (System V: `rdi` src, `rsi` n as a 64-bit count, below `2^32`: a u32 count, so `4 n` does not
wrap): every handle a live expression node. -/
def regs (σ : RState) (a : Args) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = a.src ∧ t.regs.rsi.toBitVec.toNat = a.hs.length ∧ a.hs.length < 2 ^ 32 ∧
    AllLiveH σ.store a.hs

/-- The answer: every erasure a live expression node of the returned store. -/
def res (v : List Handle) (σ' : RState) (_ : MachineData) : Prop := AllLiveH σ'.store v

def out (a : Args) (v : List Handle) (s : MachineData) (rt rt' : BitVec 64) : SepProp :=
  ⌜s.regs.rax.toBitVec = rt ∧ v.length = a.hs.length ∧ rt'.toNat = rt.toNat + round8 (4 * a.hs.length)⌝ ∗
    (IbList rt (v.map (BitVec.ofNat 32)) ∗
      memRegion (rt + BitVec.ofNat 64 (4 * a.hs.length)) (round8 (4 * a.hs.length) - 4 * a.hs.length))

variable [XHost]

/-- The signature (`need` = `nd`). -/
def sig (nd : Nat) : ISig Args (List Handle) where
  regs := regs
  res := res
  xcells := cells
  out := out
  need := nd

/-- The model: M4b's `src.mapM eraseFVarTys` at `T.I`. -/
def model (T : TierI) (a : Args) (_ : EnvV) : RM (List Handle) :=
  a.hs.mapM (fun b => @eraseFVarTys RState T.I b)

def eraseC (T : TierI) (nd : Nat) : Contract (IArgs T Args) := ibC T (sig nd) (model T)

end K53Erase

namespace K53

/-- The ghost of a call of `ib_target_k53`: the check mode, the block `p` with its SHAPE record (header `hdr`,
member array `mw`, `SH_LVLS` = `lv`), the formers' types, the class `Mc` with its TMAJ words `tm`, the telescope,
the major's domain and the field's type. -/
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
  Mc : TargetMajor
  tm : List (BitVec 64)
  teleA : BitVec 64
  tele : List Handle
  majDom : Handle
  f : Handle

def ShapeOK (p : BlockShape) (lv : Handle) (hdr mw : List (BitVec 64)) : Prop :=
  hdr.length = shWords ∧ ShK p hdr ∧ ShLvls lv hdr ∧ MsNames p mw

/-- The argument cells, all read-only: SHAPE, the formers' types, the class's TMAJ, the telescope. -/
def cells [XHost] (a : Args) : SepProp :=
  ShapeRO a.pA a.hdr a.mw ∗ HsRO a.ftA a.fts ∗ TmajROw a.mA a.Mc a.tm ∗ HsRO a.teleA a.tele

/-- The registers (System V: `rdi` p, `rsi` formerTys, `rdx` Mc, `rcx` tele, `r8` n as a 64-bit count, `r9` majDom
in the low half and `f` in the high half) and what the function and its callees ask of the records and the model
state. -/
def regs (σ : RState) (a : Args) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = a.pA ∧ t.regs.rsi.toBitVec = a.ftA ∧ t.regs.rdx.toBitVec = a.mA ∧
    t.regs.rcx.toBitVec = a.teleA ∧ t.regs.r8.toBitVec.toNat = a.tele.length ∧ a.tele.length < 2 ^ 32 ∧
    (BitVec.setWidth 32 t.regs.r9.toBitVec).toNat = a.majDom ∧ (t.regs.r9.toBitVec >>> 32).toNat = a.f ∧
    ShapeOK a.p a.lv a.hdr a.mw ∧ a.fts.length = a.p.k ∧ ParamLvlsAt σ.store a.p.lps a.lv ∧
    (σ.store.decodeLs a.Mc.lvls).isSome ∧ LiveE σ.store a.majDom ∧ LiveE σ.store a.f ∧
    AllLiveH σ.store a.tele ∧ AllLiveH σ.store a.fts ∧ AllLiveH σ.store a.Mc.pfvs ∧ AllLiveH σ.store a.Mc.ds

variable [XHost]

/-- The signature (`need` = `nd`; the room given back: its top at the return is the entry's). -/
def sig (nd : Nat) : ISig Args Bool where
  regs := regs
  res := resB
  xcells := cells
  out := fun _ _ _ rt rt' => ⌜rt' = rt⌝
  need := nd

/-- The model: M4b's `targetK53` at `T.I`. -/
def model (T : TierI) (a : Args) (fe : EnvV) : RM Bool :=
  @targetK53 RState T.I a.mode fe a.p a.fts a.Mc a.tele a.majDom a.f

def k53C (T : TierI) (nd : Nat) : Contract (IArgs T Args) := ibC T (sig nd) (model T)

end K53

end ConLecheX86.Prove.F11.G4T
