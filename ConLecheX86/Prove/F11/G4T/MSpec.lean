import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.Nest.Contracts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T.IbTargetMajorOf

open ConLecheX86.Prove.F11

/-! ## The facts of the records the function reads -/

def ParamLvlsAt (st : Store) (lps : List Handle) (lv : Handle) : Prop :=
  ∃ us : List Handle, us.length = lps.length ∧ (∀ q ∈ lps.zip us, st.node? q.2 = some (.l (.param q.1))) ∧
    st.node? lv = some (.ls us)

/-- `MS_NCTORS` of each member (byte 20 of the entry): its constructor count. -/
def MsNCtors (p : BlockShape) (mw : List (BitVec 64)) : Prop :=
  mw.length = 5 * p.k ∧ ∀ t (ht : t < p.members.length), (msNCtors mw t).toNat = (p.members[t]).ctors.length

/-- The SHAPE header's facts the function reads: 9 words, `SH_K`, `SH_NP`, `SH_RESSORT`, `SH_LVLS`. -/
def ShapeHdrOK (p : BlockShape) (lv : Handle) (hdr : List (BitVec 64)) : Prop :=
  hdr.length = shWords ∧ ShK p hdr ∧ ShNP p hdr ∧ ShResSort p hdr ∧ ShLvls lv hdr

/-! ## The arguments -/

/-- The ghost of a call of `ib_target_major_of`: the check mode, the block `p`, its SHAPE record at `pA` (header
words `hdr`, `SH_LVLS = lv`, member array words `mw`), the recursor prefix's openers `pfvs` at `pfA`, the opened
variables `fvs` at `fvA`, the major's opened type `mty`. -/
structure Args where
  mode : ConLeche.CheckMode
  p : BlockShape
  lv : Handle
  pA : BitVec 64
  hdr : List (BitVec 64)
  mw : List (BitVec 64)
  pfA : BitVec 64
  pfvs : List Handle
  fvA : BitVec 64
  fvs : List Handle
  mty : Handle
  /-- the environment's image at the call: an
  outside class's CTS entries' `CS_LPS` words point into it -/
  E : ConLecheX86.Prove.Env.EnvImg

/-- The registers (System V: `rdi` p, `rsi` pfvs, `rdx` npfvs, `rcx` fvs, `r8` nfvs, `r9` mty, counts as 64-bit
numbers, `mty` zero-extended) and what the function asks of the records and the model state: the fields it reads,
`nfvs ≥ SH_NP` (its one caller: `fvs = pfvs` = the block's parameters), `npfvs < 2^32` (stored as a u32),
`SH_LVLS` the interned `paramLevels p.lps` (the deviation's hypothesis), the result sort a level of the store
(`lvl_equiv`'s pre), `mty` a live expression node. -/
def regs (σ : RState) (a : Args) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = a.pA ∧ t.regs.rsi.toBitVec = a.pfA ∧ t.regs.rdx.toBitVec.toNat = a.pfvs.length ∧
    t.regs.rcx.toBitVec = a.fvA ∧ t.regs.r8.toBitVec.toNat = a.fvs.length ∧ t.regs.r9.toBitVec.toNat = a.mty ∧
    ShapeHdrOK a.p a.lv a.hdr ∧ MsNames a.p a.mw ∧ MsNIdx a.p a.mw ∧ MsNCtors a.p a.mw ∧
    a.p.nP ≤ a.fvs.length ∧ a.pfvs.length < 2 ^ 32 ∧
    ParamLvlsAt σ.store a.p.lps a.lv ∧ (σ.store.decodeL a.p.resSort).isSome ∧ LiveE σ.store a.mty ∧
    (∀ ms ∈ a.p.members, ∃ D, ms.nIdx ≤ D ∧ 3 * D < 2 ^ 32)

variable [XHost]

/-- The argument records, read-only: the SHAPE header, the member array, the `fvs` list. -/
def cells (a : Args) : SepProp :=
  (a.pA ↦₆₄ᵣ* a.hdr) ∗ (shMembers a.hdr ↦₆₄ᵣ* a.mw) ∗ HsRO a.fvA a.fvs

/-- Their access facts (the `fvs` list's are in `HsRO`'s pure part). -/
def acc (a : Args) : Prop :=
  RdOK a.pA (8 * a.hdr.length) ∧ RdOK (shMembers a.hdr) (8 * a.mw.length)

/-- **Where a made TMAJ's lists are**, after its 8 words at `rt` (`r = rt + 64`), up to the room's top `rt'`. -/
def MajRest (a : Args) (v : TargetMajor) (tm : List (BitVec 64)) (r rt' : BitVec 64) : SepProp :=
  match v.member with
  | some t => ⌜rt' = r ∧ ∃ ms : MemberShape, a.p.members[t]? = some ms ∧ v.ctors = ms.ctors ∧
      v.ds = a.fvs.take a.p.nP ∧ tmDs tm = a.fvA ∧
      tmCtors tm = shCtors a.hdr + BitVec.ofNat 64 (24 * (msCtor0 a.mw t).toNat)⌝
  | none => ∃∗ avs : List (BitVec 32), ∃∗ c : BitVec 64,
      ⌜v.ds = (avs.map BitVec.toNat).take v.nPc ∧ tmDs tm = r ∧ tmCtors tm = c + 8#64 ∧
        r.toNat + 4 * avs.length ≤ c.toNat⌝ ∗
      (IbList r avs ∗ Nest.CtsOut (Nest.LpsEnv a.E) (r + BitVec.ofNat 64 (4 * avs.length)) rt' c v.ctors)

/-- **The room's bytes at the return**: the TMAJ's 8 words at `rt = rax` with `TmOK M` and its `pfvs`, `nfs` fields,
then `MajRest`; the TMAJ's 8 words lie in the room without wrapping (`rt.toNat + 64 ≤ rt'.toNat`). -/
def out (a : Args) (v : TargetMajor) (s : MachineData) (rt rt' : BitVec 64) : SepProp :=
  ∃∗ tm : List (BitVec 64),
    ⌜TmOK v tm ∧ s.regs.rax.toBitVec = rt ∧ tmPfvs tm = a.pfA ∧ tmNfs tm = 0#64 ∧ v.pfvs = a.pfvs ∧ v.nfs = [] ∧
      rt.toNat + 64 ≤ rt'.toNat⌝ ∗
      ((rt ↦₆₄* tm) ∗ MajRest a v tm (rt + 64#64) rt')

def sig (nd : Nat) : ISig Args TargetMajor where
  regs := regs
  res v _ _ := (∃ D, v.nIdx ≤ D ∧ 3 * D < 2 ^ 32) ∧
    (v.member = none → ∀ c ∈ v.ctors, 3 * c.2 < 2 ^ 32)
  xcells := cells
  xacc := acc
  out := out
  need := nd

end ConLecheX86.Prove.F11.G4T.IbTargetMajorOf
