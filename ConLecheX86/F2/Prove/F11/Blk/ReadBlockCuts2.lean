import ConLecheX86.F2.Prove.F11.Blk.ReadBlockBase2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockCode2
import X86WP.Loop.Cuts
import ConLecheX86.F2.Gen.OpenIf

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE)
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 TierI IArgs ISig ibC RO InRO
  shRecs)

namespace ConLecheX86.F2.Prove.F11.Blk.RbCut
open_if_ns ConLecheX86.Prove.F11.Blk.RbCut ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

section Consts

variable {T : TierI} (a : IArgs T RbA)

abbrev cvTs : List CValH := (parts a.a.block).1
abbrev ctors : List (CValH × Nat × Nat) := (parts a.a.block).2.1
abbrev recs : List (CValH × Nat × Nat × Bool × List RecRuleH) := (parts a.a.block).2.2
/-- The member names (`names` of `readBlockShape`). -/
abbrev names : List Handle := (cvTs a).map (·.name)
/-- The block's level parameters (member 0's). -/
abbrev lps0 : List Handle := ((cvTs a).head?.map (·.levelParams)).getD []

/-- TYPE record `m` of the entry (word `1 + 4 m`). -/
abbrev typeA (m : Nat) : BitVec 64 := a.a.a + BitVec.ofNat 64 (8 + 32 * m)
/-- CTOR record `j` of the entry (word `1 + 4 nT + 4 j`). -/
abbrev ctorA (j : Nat) : BitVec 64 := a.a.a + BitVec.ofNat 64 (8 + 32 * a.a.nT + 32 * j)
/-- REC record `j` of the entry. -/
abbrev recA (j : Nat) : BitVec 64 := a.a.a + BitVec.ofNat 64 (8 * recW (recs a) a.a.nT a.a.nC j)

/-- The five arrays `ib_alloc` makes at the room's top `a.rt`: SHAPE (72), MS (40 nT), CS (24 nC), RS (48 nR), the
names (`round8 (4 nT)`); `rt5` the top after them. -/
abbrev hA : BitVec 64 := a.rt
abbrev msA : BitVec 64 := a.rt + 72#64
abbrev csA : BitVec 64 := a.rt + BitVec.ofNat 64 (72 + 40 * a.a.nT)
abbrev rsA : BitVec 64 := a.rt + BitVec.ofNat 64 (72 + 40 * a.a.nT + 24 * a.a.nC)
abbrev nmA : BitVec 64 := a.rt + BitVec.ofNat 64 (72 + 40 * a.a.nT + 24 * a.a.nC + 48 * a.a.nR)
abbrev rt5 : BitVec 64 :=
  a.rt + BitVec.ofNat 64 (72 + 40 * a.a.nT + 24 * a.a.nC + 48 * a.a.nR + round8 (4 * a.a.nT))

end Consts

/-! ## The record words -/

structure W (T : TierI) where
  hdr : List (BitVec 64)
  mw : List (BitVec 64)
  rw : List (BitVec 64)
  nw : List (BitVec 32)
  x : KImg T.V
  φ : Nat

section Recs

variable {T : TierI} (a : IArgs T RbA)

/-- **The SHAPE header after the five allocs**: `SH_K = nT`, `SH_NC = 0`, `SH_NR = nR`, `SH_NP = nPd`,
`SH_BLOCK` the entry, `SH_MEMBERS`, `SH_CTORS`, `SH_RECS` the arrays. -/
structure HdrA (hdr : List (BitVec 64)) : Prop where
  len : hdr.length = 9
  k : (lo32 hdr 0).toNat = a.a.nT
  nc0 : (hi32 hdr 0).toNat = 0
  nr : (lo32 hdr 1).toNat = a.a.nR
  np : (hi32 hdr 1).toNat = a.a.nPd
  blk : hdr.getD 5 0#64 = a.a.a
  ms : hdr.getD 6 0#64 = msA a
  cs : hdr.getD 7 0#64 = csA a
  rs : hdr.getD 8 0#64 = rsA a

structure HdrL (hdr : List (BitVec 64)) : Prop extends HdrA a hdr where
  lps : a.a.b.LpsL (hdr.getD 4 0#64) (lps0 a)

structure MsW (mw : List (BitVec 64)) (m : Nat) (cv : CValH) : Prop where
  name : (lo32 mw (5 * m)).toNat = cv.name
  type : (hi32 mw (5 * m)).toNat = cv.type
  dtype : (lo32 mw (5 * m + 1)).toNat = cv.type
  lps : a.a.b.LpsL (mw.getD (5 * m + 3) 0#64) cv.levelParams
  flags : (mw.getD (5 * m + 4) 0#64).toNat = F1.Decl.flagBits (tyFlags a.a.block m)

/-- **The MS array after `m` members**: `5 nT` words, the entries before `m` written. -/
def MsUpTo (mw : List (BitVec 64)) (m : Nat) : Prop :=
  mw.length = 5 * a.a.nT ∧ ∀ m' cv, m' < m → (cvTs a)[m']? = some cv → MsW a mw m' cv

/-- **The names after `m` members**: `nT` u32 cells, the names before `m` written. -/
def NmUpTo (nw : List (BitVec 32)) (m : Nat) : Prop :=
  nw.length = a.a.nT ∧ ∀ m' cv, m' < m → (cvTs a)[m']? = some cv → (nw.getD m' 0#32).toNat = cv.name

/-- `MS_NIDX` of every member is its count `ns` (after `ib_member_counts`). -/
def MsNIdx (mw : List (BitVec 64)) (ns : List Nat) : Prop :=
  ∀ m', m' < a.a.nT → (hi32 mw (5 * m' + 1)).toNat = ns.getD m' 0

structure RsW (T : TierI) (a : IArgs T RbA) (rw : List (BitVec 64)) (j : Nat)
    (r : CValH × Nat × Nat × Bool × List RecRuleH) : Prop where
  name : (lo32 rw (6 * j)).toNat = r.1.name
  type : (hi32 rw (6 * j)).toNat = r.1.type
  mI : (lo32 rw (6 * j + 1)).toNat = r.2.1
  rP : (hi32 rw (6 * j + 1)).toNat = r.2.2.1
  tgt : @recTargetOf RState T.I (names a) r.2.1 r.1.type a.σ = .ok ((lo32 rw (6 * j + 2)).toNat, a.σ)
  nrules : (hi32 rw (6 * j + 2)).toNat = r.2.2.2.2.length
  lps : a.a.b.LpsL (rw.getD (6 * j + 3) 0#64) r.1.levelParams
  rules : rw.getD (6 * j + 4) 0#64 = recA a j + 32#64
  isK : (rw.getD (6 * j + 5) 0#64).toNat = r.2.2.2.1.toNat

/-- **The RS array after `j` recursors**: `6 nR` words, the entries before `j` written. -/
def RsUpTo (rw : List (BitVec 64)) (j : Nat) : Prop :=
  rw.length = 6 * a.a.nR ∧ ∀ j' r, j' < j → (recs a)[j']? = some r → RsW T a rw j' r

/-- `ib_member_counts` answered: the model's `blockMemberCounts` gives the counts `ns`, the state kept. -/
def CountsOK (T : TierI) (a : IArgs T RbA) (ns : List Nat) : Prop :=
  @blockMemberCounts RState T.I a.a.nPd a.a.nT a.a.nC (names a) (recs a) 0 (cvTs a) a.σ = .ok (.ok ns, a.σ)

/-- The `.all` tests of `readBlockShape` over the records before `i` / `j`. -/
def TlUpTo (i : Nat) : Prop := ((cvTs a).take i).all (fun c => c.levelParams == lps0 a) = true
def CpUpTo (j : Nat) : Prop := ((ctors a).take j).all (fun c => c.2.1 == a.a.nPd) = true
def ClUpTo (j : Nat) : Prop := ((ctors a).take j).all (fun c => c.1.levelParams == lps0 a) = true

end Recs

/-! ## The frame -/

section Frame

variable [XHost] (T : TierI) (nd : Nat)

structure Fx (a : IArgs T RbA) (t s : MachineData) (x : KImg T.V) (φ : Nat) : Prop where
  sp : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = false
  kept : Kept t s
  ent : (readBlockIC T nd).args a t ∧ (readBlockIC T nd).acc a t
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  nT0 : a.a.nT ≠ 0
  nR0 : a.a.nR ≠ 0
  fit : (rt5 a).toNat =
    a.rt.toNat + 72 + 40 * a.a.nT + 24 * a.a.nC + 48 * a.a.nR + round8 (4 * a.a.nT)
  room : IbRoomOK a.rb (rt5 a) a.rl
  rep : KRep T.V a.fe x a.σ
  geo : IGeom T a.x x
  kacc : KAcc T.V a.S a.B x
  φle : φ ≤ a.φ
  φle_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store a.σ.store a.x.img x.img

/-- **The stack frame at `sp = rsp`**: the return cell, the four saved registers (`rbx`, `rbp`, `r12`, `r13` of the
call), the slots `0` (the entry `a`), `8` (`nPd`), `16` (the names), the slots `24` and `32` as `s24`, `s32`, the
stack area below. -/
def Frm (a : IArgs T RbA) (t : MachineData) (ra : Int64) (sp : BitVec 64) (s24 s32 : SepProp) : SepProp :=
  ((sp + 72#64) ↦₆₄ ra.toBitVec) ∗ ((sp + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((sp + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((sp + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((sp + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (sp ↦₆₄ a.a.a) ∗ ((sp + 8#64) ↦₆₄ BitVec.ofNat 64 a.a.nPd) ∗
    ((sp + 16#64) ↦₆₄ nmA a) ∗ s24 ∗ s32 ∗ memRegion a.lo (sp.toNat - a.lo.toNat)

/-- **The core state's bytes at a cut**: the knot image `x`, the fuel word `φ`, the room at top `rt`, BLOCK and the
BLOCK base word (read only). -/
def Core (a : IArgs T RbA) (x : KImg T.V) (φ : Nat) (rt : BitVec 64) : SepProp :=
  KCells T.V a.S a.B x ∗ KnotWords a.S a.lim φ false ∗ IbRoom a.S a.rb rt a.rl ∗ (rbSig T nd).xcells a.a

def RecsM (a : IArgs T RbA) (w : W T) : SepProp :=
  (hA a ↦₆₄* w.hdr) ∗ (msA a ↦₆₄* w.mw) ∗ memRegion (csA a) (24 * a.a.nC) ∗ memRegion (rsA a) (48 * a.a.nR) ∗
    IbList (nmA a) w.nw ∗
    memRegion (nmA a + BitVec.ofNat 64 (4 * a.a.nT)) (round8 (4 * a.a.nT) - 4 * a.a.nT)

def RecsR (a : IArgs T RbA) (w : W T) : SepProp :=
  (hA a ↦₆₄* w.hdr) ∗ (msA a ↦₆₄* w.mw) ∗ memRegion (csA a) (24 * a.a.nC) ∗ (rsA a ↦₆₄* w.rw) ∗
    IbList (nmA a) w.nw ∗
    memRegion (nmA a + BitVec.ofNat 64 (4 * a.a.nT)) (round8 (4 * a.a.nT) - 4 * a.a.nT)

def presW (a : IArgs T RbA) : BitVec 64 :=
  BitVec.ofNat 64 (if presUpTo a.a.block a.a.nT then 256 else 0)

/-- **The memory of a loop cut** (`ms` .. `clEnd`) at `sp = rsp`: the frame, the core state after the allocs (image
`x`, fuel `φ`, room top `rt5`), the records `rc`, the caller's frame `R`. -/
def MemL (a : IArgs T RbA) (t : MachineData) (ra : Int64) (R : SepProp) (sp : BitVec 64) (s24 : SepProp)
    (rc : SepProp) (x : KImg T.V) (φ : Nat) : SepProp :=
  Frm T a t ra sp s24 (memRegion (sp + 32#64) 8) ∗ Core T nd a x φ (rt5 a) ∗ rc ∗ R

end Frame

/-! ## The cuts -/

structure GT (T : TierI) where
  ns : List Nat
  w : W T
  cw : List (BitVec 64)
  σz : RState
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  sv : Handle
  ip : Bool
  lvls : Handle
  large : Bool
  elim : Handle

inductive Cut (T : TierI)
  | entry
  | ms (m : Nat) (w : W T)
  | msEnd (w : W T)
  | rs (j : Nat) (w : W T)
  | rsEnd (w : W T)
  | tl (i : Nat) (ns : List Nat) (w : W T)
  | tlEnd (ns : List Nat) (w : W T)
  | cp (j : Nat) (ns : List Nat) (w : W T)
  | cpEnd (ns : List Nat) (w : W T)
  | cl (j : Nat) (ns : List Nat) (w : W T)
  | clEnd (ns : List Nat) (w : W T)
  | s0 (g : GT T)
  | z (g : GT T)
  | small (g : GT T)
  | flags (g : GT T)

/-- The measure's phase step: above every loop count (`< 2^16`). -/
abbrev ph : Nat := 2 ^ 17

section Table

variable [XHost] (T : TierI) (nd : Nat)

structure MsPre (a : IArgs T RbA) (t s : MachineData) (m : Nat) (w : W T) : Prop extends Fx T nd a t s w.x w.φ where
  le : m ≤ a.a.nT
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 m
  rsi : s.regs.rsi.toBitVec = typeA a m
  rdi : s.regs.rdi.toBitVec = msA a + BitVec.ofNat 64 (40 * m)
  r8 : s.regs.r8.toBitVec = nmA a
  r9 : s.regs.r9.toBitVec = BitVec.ofNat 64 a.a.nT
  r10 : s.regs.r10.toBitVec = BitVec.ofNat 64 (if presUpTo a.a.block m then 256 else 0)
  r11 : s.regs.r11.toBitVec = a.a.b.bb
  rbx : s.regs.rbx.toBitVec = hA a
  rbp : s.regs.rbp = t.regs.rbp
  r12 : s.regs.r12.toBitVec = a.a.a
  r13 : s.regs.r13.toBitVec = a.a.hw
  hdr : HdrA a w.hdr
  ms : MsUpTo a w.mw m
  nm : NmUpTo a w.nw m

structure MsEndPre (a : IArgs T RbA) (t s : MachineData) (w : W T) : Prop extends Fx T nd a t s w.x w.φ where
  r10 : s.regs.r10.toBitVec = presW T a
  rbx : s.regs.rbx.toBitVec = hA a
  rbp : s.regs.rbp = t.regs.rbp
  r13 : s.regs.r13.toBitVec = a.a.hw
  hdr : HdrA a w.hdr
  ms : MsUpTo a w.mw a.a.nT
  nm : NmUpTo a w.nw a.a.nT

structure RsPre (a : IArgs T RbA) (t s : MachineData) (j : Nat) (w : W T) : Prop extends Fx T nd a t s w.x w.φ where
  le : j ≤ a.a.nR
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (a.a.nR - j)
  r12 : s.regs.r12.toBitVec = recA a j
  r13 : s.regs.r13.toBitVec = rsA a + BitVec.ofNat 64 (48 * j)
  rbx : s.regs.rbx.toBitVec = hA a
  hdr : HdrL a w.hdr
  ms : MsUpTo a w.mw a.a.nT
  nm : NmUpTo a w.nw a.a.nT
  rs : RsUpTo a w.rw j

structure RsEndPre (a : IArgs T RbA) (t s : MachineData) (w : W T) : Prop extends Fx T nd a t s w.x w.φ where
  rbx : s.regs.rbx.toBitVec = hA a
  hdr : HdrL a w.hdr
  ms : MsUpTo a w.mw a.a.nT
  nm : NmUpTo a w.nw a.a.nT
  rs : RsUpTo a w.rw a.a.nR

/-- The facts every cut after `ib_member_counts` shares: the counts `ns` the model's, `MS_NIDX` written. -/
structure CntPre (a : IArgs T RbA) (t s : MachineData) (ns : List Nat) (w : W T) : Prop extends Fx T nd a t s w.x w.φ where
  rbx : s.regs.rbx.toBitVec = hA a
  hdr : HdrL a w.hdr
  ms : MsUpTo a w.mw a.a.nT
  nidx : MsNIdx a w.mw ns
  nm : NmUpTo a w.nw a.a.nT
  rs : RsUpTo a w.rw a.a.nR
  cnt : CountsOK T a ns

structure TlPre (a : IArgs T RbA) (t s : MachineData) (i : Nat) (ns : List Nat) (w : W T) : Prop
    extends CntPre T nd a t s ns w where
  le : i ≤ a.a.nT
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (a.a.nT - i)
  r12 : s.regs.r12.toBitVec = msA a + BitVec.ofNat 64 (40 * i)
  tl : TlUpTo a i

structure CpPre (a : IArgs T RbA) (t s : MachineData) (j : Nat) (ns : List Nat) (w : W T) : Prop
    extends CntPre T nd a t s ns w where
  le : j ≤ a.a.nC
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (a.a.nC - j)
  r12 : s.regs.r12.toBitVec = ctorA a j
  r13 : s.regs.r13.toBitVec = ctorA a 0
  tl : TlUpTo a a.a.nT
  cp : CpUpTo a j

structure ClPre (a : IArgs T RbA) (t s : MachineData) (j : Nat) (ns : List Nat) (w : W T) : Prop
    extends CntPre T nd a t s ns w where
  le : j ≤ a.a.nC
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (a.a.nC - j)
  r12 : s.regs.r12.toBitVec = ctorA a j
  tl : TlUpTo a a.a.nT
  cp : CpUpTo a a.a.nC
  cl : ClUpTo a j

abbrev memR (a : IArgs T RbA) (t : MachineData) (ra : Int64) (R : SepProp) (s : MachineData) (w : W T) :
    SepProp :=
  MemL T nd a t ra R s.regs.rsp.toBitVec ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ presW T a) (RecsR T a w) w.x w.φ

/-- **The cut table** (the tail cuts `s0` .. `flags`: placeholders `False` in this version; RB's). -/
def cuts (a : IArgs T RbA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_read_block"
    | .ms .. => "ib_read_block__ms"
    | .msEnd .. => "ib_read_block__ms_end"
    | .rs .. => "ib_read_block__rs"
    | .rsEnd .. => "ib_read_block__rs_end"
    | .tl .. => "ib_read_block__tl"
    | .tlEnd .. => "ib_read_block__tl_end"
    | .cp .. => "ib_read_block__cp"
    | .cpEnd .. => "ib_read_block__cp_end"
    | .cl .. => "ib_read_block__cl"
    | .clEnd .. => "ib_read_block__cl_end"
    | .s0 .. => "ib_read_block__s0"
    | .z .. => "ib_read_block__z"
    | .small .. => "ib_read_block__small"
    | .flags .. => "ib_read_block__flags"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (readBlockIC T nd).args a s ∧ (readBlockIC T nd).acc a s ∧
        (readBlockIC T nd).args a t ∧ (readBlockIC T nd).acc a t
    | .ms m w => fun s => MsPre T nd a t s m w
    | .msEnd w => fun s => MsEndPre T nd a t s w
    | .rs j w => fun s => RsPre T nd a t s j w
    | .rsEnd w => fun s => RsEndPre T nd a t s w
    | .tl i ns w => fun s => TlPre T nd a t s i ns w
    | .tlEnd ns w => fun s => TlPre T nd a t s a.a.nT ns w
    | .cp j ns w => fun s => CpPre T nd a t s j ns w
    | .cpEnd ns w => fun s => CpPre T nd a t s a.a.nC ns w
    | .cl j ns w => fun s => ClPre T nd a t s j ns w
    | .clEnd ns w => fun s => ClPre T nd a t s a.a.nC ns w
    | .s0 _ => fun _ => False
    | .z _ => fun _ => False
    | .small _ => fun _ => False
    | .flags _ => fun _ => False
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((readBlockIC T nd).pre a t.noMem ∗ R))
    | .ms _ w => fun s => SepProp.Satisfies (MemL T nd a t ra R s.regs.rsp.toBitVec
        (memRegion (s.regs.rsp.toBitVec + 24#64) 8) (RecsM T a w) w.x w.φ)
    | .msEnd w => fun s => SepProp.Satisfies (MemL T nd a t ra R s.regs.rsp.toBitVec
        (memRegion (s.regs.rsp.toBitVec + 24#64) 8) (RecsM T a w) w.x w.φ)
    | .rs _ w => fun s => SepProp.Satisfies (memR T nd a t ra R s w)
    | .rsEnd w => fun s => SepProp.Satisfies (memR T nd a t ra R s w)
    | .tl _ _ w => fun s => SepProp.Satisfies (memR T nd a t ra R s w)
    | .tlEnd _ w => fun s => SepProp.Satisfies (memR T nd a t ra R s w)
    | .cp _ _ w => fun s => SepProp.Satisfies (memR T nd a t ra R s w)
    | .cpEnd _ w => fun s => SepProp.Satisfies (memR T nd a t ra R s w)
    | .cl _ _ w => fun s => SepProp.Satisfies (memR T nd a t ra R s w)
    | .clEnd _ w => fun s => SepProp.Satisfies (memR T nd a t ra R s w)
    | .s0 _ => fun _ _ => False
    | .z _ => fun _ _ => False
    | .small _ => fun _ _ => False
    | .flags _ => fun _ _ => False
  meas
    | .entry => fun _ => 15 * ph
    | .ms m _ => fun _ => 14 * ph + (a.a.nT - m)
    | .msEnd _ => fun _ => 13 * ph
    | .rs j _ => fun _ => 12 * ph + (a.a.nR - j)
    | .rsEnd _ => fun _ => 11 * ph
    | .tl i _ _ => fun _ => 10 * ph + (a.a.nT - i)
    | .tlEnd _ _ => fun _ => 9 * ph
    | .cp j _ _ => fun _ => 8 * ph + (a.a.nC - j)
    | .cpEnd _ _ => fun _ => 7 * ph
    | .cl j _ _ => fun _ => 6 * ph + (a.a.nC - j)
    | .clEnd _ _ => fun _ => 5 * ph
    | .s0 _ => fun _ => 4 * ph
    | .z _ => fun _ => 3 * ph
    | .small _ => fun _ => 2 * ph
    | .flags _ => fun _ => ph

end Table

end ConLecheX86.F2.Prove.F11.Blk.RbCut
