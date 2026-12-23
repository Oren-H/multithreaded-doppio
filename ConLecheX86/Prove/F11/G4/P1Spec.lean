import ConLecheX86.Prove.F11.GenView
import ConLecheX86.Prove.F11.G4Callees
import X86WP.Heap.Store
import ConLecheX86.M4b.GenRec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P1

open ConLecheX86.Prove.F11

/-! ## Owned u32 lists (what a leaf makes in the room) -/

/-- A list of u32 handles OWNED at `L` standing for `hs`, with its read access. -/
def HsOut [XHost] (L : BitVec 64) (hs : List Handle) : SepProp :=
  ∃∗ vs : List (BitVec 32), ⌜vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)⌝ ∗ X86WP.Heap.pointsToWords32 L vs

/-- A TMAJ's name and level list decode in the store (what `st_mk_const` asks of `ind.{lvls}`). -/
def TmLive (st : Store) (M : TargetMajor) : Prop :=
  (st.decodeN M.ind).isSome ∧ (st.decodeLs M.lvls).isSome

/-! ## `ib_gen_get_d` -/

/-- The ghost of `ib_gen_get_d`: the list's address and handles, the index. -/
structure GetDA where
  L : BitVec 64
  xs : List Handle
  i : Nat

variable [XHost]

/-- `ib_gen_get_d(rdi L, rsi n = |xs|, rdx i) -> rax`: every element a live expression; the answer a live
expression; frame 8, return slot 8, `st_mk_bvar`'s `nb`. -/
def getDSig (nb : Nat) : ISig GetDA Handle where
  regs σ x t := t.regs.rdi.toBitVec = x.L ∧ t.regs.rsi.toBitVec.toNat = x.xs.length ∧
    t.regs.rdx.toBitVec.toNat = x.i ∧ ∀ h ∈ x.xs, LiveE σ.store h
  res := resH
  xcells x := HsRO x.L x.xs
  need := nb + 16

variable (T : TierI)

/-- **The contract of `ib_gen_get_d`**: M4b's `exprGetD xs i` at `T.I`. -/
def getDC (nb : Nat) : Contract (IArgs T GetDA) :=
  ibC T (getDSig nb) (fun x _ => @exprGetD RState T.I x.xs x.i)

/-! ## `ib_gen_binders` -/

/-- The ghost of `ib_gen_binders`: the list's address and handles. -/
structure BindA where
  L : BitVec 64
  xs : List Handle

def bindSig : ISig BindA (List Handle) where
  regs σ x t := t.regs.rdi.toBitVec = x.L ∧ t.regs.rsi.toBitVec.toNat = x.xs.length ∧ x.xs.length < 2 ^ 32 ∧
    ∀ h ∈ x.xs, LiveE σ.store h
  res v σ' _ := ∀ h ∈ v, LiveE σ'.store h
  xcells x := HsRO x.L x.xs
  out x v s rt rt' := ⌜s.regs.rax.toBitVec = rt ∧ rt'.toNat = rt.toNat + round8 (4 * x.xs.length)⌝ ∗
    HsOut rt v ∗ memRegion (rt + BitVec.ofNat 64 (4 * x.xs.length)) (round8 (4 * x.xs.length) - 4 * x.xs.length)
  need := 32

/-- **The contract of `ib_gen_binders`**: M4b's `xs.mapM classBinder` (= `xs.mapM g.binder`) at `T.I`. -/
def bindC : Contract (IArgs T BindA) :=
  ibC T bindSig (fun x _ => @List.mapM (AM RState) _ Handle Handle (@classBinder RState T.I) x.xs)

/-! ## `ib_gen_slot_var` -/

/-- The ghost of a function reading a G: its address, the model's `ClassGen`, the G's ghost, a number. -/
structure GA where
  G : BitVec 64
  g : ClassGen
  q : GGhost
  n : Nat

/-- `ib_gen_slot_var(rdi G, rsi s) -> rax`: `s < 2^32`; the answer a live expression; frame 8, return slot 8, the
makers' `nm`. -/
def slotVarSig (nm : Nat) : ISig GA Handle where
  regs _ x t := t.regs.rdi.toBitVec = x.G ∧ t.regs.rsi.toBitVec.toNat = x.n ∧ x.n < 2 ^ 32
  res := resH
  xcells x := GRO x.G x.g x.q
  need := nm + 16

/-- **The contract of `ib_gen_slot_var`**: M4b's `g.slotVar s` at `T.I`. -/
def slotVarC (nm : Nat) : Contract (IArgs T GA) :=
  ibC T (slotVarSig nm) (fun x _ => @ClassGen.slotVar RState T.I x.g x.n)

/-! ## `ib_gen_mot_var` -/

/-- `ib_gen_mot_var(rdi G, rsi c) -> rax`: the answer a live expression; frame 8, return slot 8, `ib_gen_slot_var`'s
`ns`. -/
def motVarSig (ns : Nat) : ISig GA Handle where
  regs _ x t := t.regs.rdi.toBitVec = x.G ∧ t.regs.rsi.toBitVec.toNat = x.n
  res := resH
  xcells x := GRO x.G x.g x.q
  need := ns + 16

/-- **The contract of `ib_gen_mot_var`**: M4b's `g.motVar c` at `T.I`. -/
def motVarC (ns : Nat) : Contract (IArgs T GA) :=
  ibC T (motVarSig ns) (fun x _ => @ClassGen.motVar RState T.I x.g x.n)

/-! ## `ib_tmaj_at` -/

/-- The ghost of `ib_tmaj_at`: the MS's address and classes, the index. -/
structure TmA where
  MS : BitVec 64
  ms : List TargetMajor
  c : Nat

/-- The words of the default TMAJ (`targetMajorDefault`) at the name `a` and the level list `ls`: ind | lvls, 0,
member `TMAJ_NONE` | 0, the four addresses 0, nctors 0 | nnfs 0. -/
def tmDefaultWords (a ls : Handle) : List (BitVec 64) :=
  [BitVec.ofNat 64 (a + ls * 2 ^ 32), 0#64, 0xFFFFFFFF#64, 0#64, 0#64, 0#64, 0#64, 0#64]

/-- `ib_tmaj_at(rdi MS, rsi n = |ms|, rdx c) -> rax`: every class's name and level list decode (`TmLive`); the
answer's do too. In range (`c < |ms|`): `rax = MS + 64 c` (the c-th TMAJ of the MS, read-only, the caller's), the
room unchanged. Out of range: a NEW TMAJ owned at the room's old top (`rax = rt`, top + 64), its words those of the
answer (`TmOK`, the default's words); frame 40, return slot 8, the makers' `nm`. -/
def tmajAtSig (nm : Nat) : ISig TmA TargetMajor where
  regs σ x t := t.regs.rdi.toBitVec = x.MS ∧ t.regs.rsi.toBitVec.toNat = x.ms.length ∧
    t.regs.rdx.toBitVec.toNat = x.c ∧ ∀ M ∈ x.ms, TmLive σ.store M
  res v σ' _ := TmLive σ'.store v
  xcells x := msRO x.MS x.ms
  out x v s rt rt' :=
    if x.c < x.ms.length then ⌜s.regs.rax.toBitVec = x.MS + BitVec.ofNat 64 (64 * x.c) ∧ rt' = rt⌝
    else ⌜s.regs.rax.toBitVec = rt ∧ rt'.toNat = rt.toNat + 64 ∧ TmOK v (tmDefaultWords v.ind v.lvls)⌝ ∗
      (rt ↦₆₄* tmDefaultWords v.ind v.lvls)
  need := nm + 48

/-- **The contract of `ib_tmaj_at`**: M4b's `targetMajorAt ms c` at `T.I`. -/
def tmajAtC (nm : Nat) : Contract (IArgs T TmA) :=
  ibC T (tmajAtSig nm) (fun x _ => @targetMajorAt RState T.I x.ms x.c)

end ConLecheX86.Prove.F11.G4.P1
