import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.DreadRecords

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s)

namespace ConLecheX86.Prove.F11.Dread

open ConLecheX86.Prove.F11

variable (T : TierI)

/-! ## `ib_class_read_minor` -/

/-- The ghost arguments of `ib_class_read_minor`: nP, the motive positions' address and u32 cells, the depth `d`,
the domain `dom`, the SLOT's address `out`. -/
structure MinorArgs where
  nP : Nat
  mp : BitVec 64
  ms : List (BitVec 32)
  d : Nat
  dom : Handle
  out : BitVec 64

/-- The motive positions as numbers (`ClassOfMotiveVar.posOf`). -/
abbrev posOf (ms : List (BitVec 32)) : List Nat := ms.map BitVec.toNat

/-- `rdi` nP, `rsi` motPos, `rdx` nmot (a 64-bit count), `rcx` d, `r8` dom (a live expression node, zero-extended),
`r9` out; the counts below `2^32`. -/
def MinorArgs.regs (σ : RState) (x : MinorArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.nP ∧ t.regs.rsi.toBitVec = x.mp ∧
    t.regs.rdx.toBitVec = BitVec.ofNat 64 x.ms.length ∧ t.regs.rcx.toBitVec.toNat = x.d ∧
    t.regs.r8.toBitVec.toNat = x.dom ∧ t.regs.r9.toBitVec = x.out ∧ LiveE σ.store x.dom ∧
    x.nP < 2 ^ 32 ∧ x.d < 2 ^ 32 ∧ x.ms.length < 2 ^ 32

/-- `eax` = 1 on `some`, 0 on `none` (the high half 0). -/
def resSome {γ : Type} (v : Option γ) (_ : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = if v.isSome then 1 else 0

/-- **What `ib_class_read_minor` leaves**: on `some (.minor c cn ihs)` the SLOT at `o` and the room's new bytes
`[rt, rt')` holding the ih pairs at the SLOT's `CSL_P`; otherwise `o` untouched (any bytes) and the room's new bytes
any (none: `rt' = rt`). -/
def minorOut (o : BitVec 64) (v : Option ClassSlot) (rt rt' : BitVec 64) : SepProp :=
  match v with
  | some sl@(.minor _ _ _) => ∃∗ P : BitVec 64, slotCells o sl P ∗ chunk sl rt rt' P
  | _ => memRegion o 24 ∗ memRegion rt (rt'.toNat - rt.toNat)

/-- The signature of `ib_class_read_minor` (stack `nd`). -/
def minorSig [XHost] (nd : Nat) : ISig MinorArgs (Option ClassSlot) where
  regs := MinorArgs.regs
  res := resSome
  xcells x := x.mp ↦₃₂ᵣ* x.ms
  xacc x := RdOK x.mp (4 * x.ms.length) ∧ WrOK x.out 24
  out x v _ rt rt' := minorOut x.out v rt rt'
  need := nd

/-! ## `ib_class_read_slots` -/

/-- The ghost arguments of `ib_class_read_slots`: the block, the SHAPE's address and header words, the MS array's
words (at `SH_MEMBERS`), the binder count `n`, the residual `e`. -/
structure SlotsArgs where
  p : BlockShape
  pa : BitVec 64
  hdr : List (BitVec 64)
  mws : List (BitVec 64)
  n : Nat
  e : Handle

def SlotsArgs.regs (σ : RState) (x : SlotsArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec.toNat = x.n ∧ t.regs.rdx.toBitVec.toNat = x.e ∧
    LiveE σ.store x.e ∧ x.n < 2 ^ 32 ∧ x.hdr.length = shWords ∧ ShK x.p x.hdr ∧ ShNP x.p x.hdr ∧
    MsNames x.p x.mws ∧ x.p.nP + x.n ≤ 2 ^ 32

/-- `rax` = 0, `rdx` = 0, `rcx` = 0 on `none`; `rcx` = the count of the motive slots on `some` (`rax`, `rdx`: in
the out, they are room addresses). -/
def slotsRes (v : Option (List ClassSlot)) (_ : RState) (s : MachineData) : Prop :=
  match v with
  | none => s.regs.rax.toBitVec = 0#64 ∧ s.regs.rdx.toBitVec = 0#64 ∧ s.regs.rcx.toBitVec = 0#64
  | some sls => s.regs.rcx.toBitVec.toNat = (motPosOf sls).length

/-- **What `ib_class_read_slots` leaves** in the room's new bytes `[rt, rt')`: on `some sls`, `rax = rt` (the SLOT
array) and `rdx` = the motive positions' address, `SlotsReg`; on `none` nothing (any bytes; `rt' = rt`). -/
def slotsOut (v : Option (List ClassSlot)) (s : MachineData) (rt rt' : BitVec 64) : SepProp :=
  match v with
  | some sls => ⌜s.regs.rax.toBitVec = rt⌝ ∗ SlotsReg sls rt s.regs.rdx.toBitVec rt'
  | none => memRegion rt (rt'.toNat - rt.toNat)

/-- The signature of `ib_class_read_slots` (stack `nd`). -/
def slotsSig [XHost] (nd : Nat) : ISig SlotsArgs (Option (List ClassSlot)) where
  regs := SlotsArgs.regs
  res := slotsRes
  xcells x := (x.pa ↦₆₄ᵣ* x.hdr) ∗ (shMembers x.hdr ↦₆₄ᵣ* x.mws)
  xacc x := RdOK x.pa (8 * x.hdr.length) ∧ RdOK (shMembers x.hdr) (8 * x.mws.length)
  out _ v s rt rt' := slotsOut v s rt rt'
  need := nd

/-! ## `ib_class_read` -/

/-- The ghost arguments of `ib_class_read`: the block, the SHAPE's address and header words, the MS and RS arrays'
words, the RD's address. -/
structure ReadArgs where
  p : BlockShape
  pa : BitVec 64
  hdr : List (BitVec 64)
  mws : List (BitVec 64)
  rs : List (BitVec 64)
  out : BitVec 64

/-- `rdi` p, `rsi` out; the SHAPE fields read: `SH_K`, `SH_NR`, `SH_NP`, `SH_MEMBERS`, `SH_RECS`, the members'
`MS_NAME`, the recursors' `RS_TYPE` (live expression nodes), `RS_MI`, `RS_RP`. -/
def ReadArgs.regs (σ : RState) (x : ReadArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec = x.out ∧ x.hdr.length = shWords ∧ ShK x.p x.hdr ∧
    ShNR x.p x.hdr ∧ ShNP x.p x.hdr ∧ MsNames x.p x.mws ∧ RsRead x.p x.rs ∧
    ∀ rc ∈ x.p.recs, LiveE σ.store rc.cvR.type

/-- **What `ib_class_read` leaves**: on `some ⟨sls, recCls⟩` the RD's first 24 bytes at `o` and, in the room's new
bytes `[rt, rt')`: any bytes (the first recursor's opened parameters), the slots (`SlotsReg`, from `SA` to `M2`),
the classes `recCls` as u32 cells at `RC`, any bytes (the recursors' opened telescopes); on `none` `o` untouched
and the room's new bytes any (`rt' = rt`). -/
def readOut (o : BitVec 64) (v : Option ClassRead) (rt rt' : BitVec 64) : SepProp :=
  match v with
  | some cr => ∃∗ SA : BitVec 64, ∃∗ M : BitVec 64, ∃∗ RC : BitVec 64,
      ⌜rt.toNat ≤ SA.toNat ∧ RC.toNat + 4 * cr.recCls.length ≤ rt'.toNat ∧ (motPosOf cr.slots).length < 2 ^ 32 ∧
        ∀ c ∈ cr.recCls, c < 2 ^ 32⌝ ∗
      (RdCells o cr.slots.length (motPosOf cr.slots).length SA RC ∗ memRegion rt (SA.toNat - rt.toNat) ∗
        SlotsReg cr.slots SA M RC ∗ IbList RC (u32s cr.recCls) ∗
        memRegion (RC + BitVec.ofNat 64 (4 * cr.recCls.length)) (rt'.toNat - RC.toNat - 4 * cr.recCls.length))
  | none => memRegion o 24 ∗ memRegion rt (rt'.toNat - rt.toNat)

/-- The signature of `ib_class_read` (stack `nd`). -/
def readSig [XHost] (nd : Nat) : ISig ReadArgs (Option ClassRead) where
  regs := ReadArgs.regs
  res := resSome
  xcells x := (x.pa ↦₆₄ᵣ* x.hdr) ∗ (shMembers x.hdr ↦₆₄ᵣ* x.mws) ∗ (shRecs x.hdr ↦₆₄ᵣ* x.rs)
  xacc x := RdOK x.pa (8 * x.hdr.length) ∧ RdOK (shMembers x.hdr) (8 * x.mws.length) ∧
    RdOK (shRecs x.hdr) (8 * x.rs.length) ∧ WrOK x.out 24
  out x v _ rt rt' := readOut x.out v rt rt'
  need := nd

end ConLecheX86.Prove.F11.Dread
