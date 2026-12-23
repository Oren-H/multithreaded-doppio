import ConLecheX86.Prove.F11.G4.Calls
import ConLecheX86.Prove.F11.G4.P2Spec
import ConLecheX86.Prove.F11.G4.P0bCode

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P0b

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4

/-! ## `ib_close_lams(rdi L, rsi n, rdx i, rcx body) -> rax` -/

/-- The ghost of `ib_close_lams`: the `n` u32 domains at `L`, the first index, the body. -/
structure ClA where
  L : BitVec 64
  bs : List Handle
  i : Nat
  body : Handle

/-- Its registers: `rdi = L`, `rsi = |bs|` (`|bs| < 2^62`: `4 n` does not wrap), `rdx = i`, `rcx = body`; the body
and every domain live expressions. -/
def ClA.regs (σ : RState) (x : ClA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.L ∧ t.regs.rsi.toBitVec.toNat = x.bs.length ∧ t.regs.rdx.toBitVec.toNat = x.i ∧
    t.regs.rcx.toBitVec.toNat = x.body ∧ x.bs.length < 2 ^ 62 ∧ LiveE σ.store x.body ∧
    ∀ b ∈ x.bs, LiveE σ.store b

variable [XHost] (T : TierI)

/-- The signature of `ib_close_lams`: the domains read-only; the answer a live expression; the room GIVEN BACK
(`S_IB_TOP := t0` at the end: the temporary `d'` buffer of `ib_alloc (4 n)` is the only room use, `rt' = rt`); stack:
48 bytes of frame and saved registers, 8 for the pushes' alignment slot, the return slot of each call, the callees'
`nd` (`abs_range`, `st_mk_lam`; `ib_alloc` a leaf). -/
def closeLamsSig (nd : Nat) : ISig ClA Handle where
  regs := ClA.regs
  res := resH
  xcells x := HsRO x.L x.bs
  out _ _ _ rt rt' := ⌜rt'.toNat = rt.toNat⌝
  need := nd + 64

/-- **The contract of `ib_close_lams`**: M4b's `closeLams bs i body` at `T.I`. -/
def closeLamsC (nd : Nat) : Contract (IArgs T ClA) :=
  ibC T (closeLamsSig nd) (fun x _ => @closeLams RState T.I x.bs x.i x.body)

/-! ## `ib_class_gen_rule(rdi G, rsi names, rdx n, rcx rlvls, r8 c, r9 x) -> rax = rhs | 0` -/

/-- The ghost of `ib_class_gen_rule`: the G (address, model, its words and RD ghost), the generated constants
`cvGs` (only their names are read: the `n` u32 names at `namesA`), the level list `rlvls`, the class `c`, the CCT
(address `xA`, model `x`). `recCls` is the G's RD's `RD_RECCLS` (`q.rd.recCls`, the u32 array at `q.RC`). -/
structure GrA where
  G : BitVec 64
  g : ClassGen
  q : GGhost
  namesA : BitVec 64
  cvGs : List CValH
  rlvls : Handle
  c : Nat
  xA : BitVec 64
  x : ClassCtor

def GrA.regs (σ : RState) (a : GrA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = a.G ∧ t.regs.rsi.toBitVec = a.namesA ∧ t.regs.rdx.toBitVec.toNat = a.cvGs.length ∧
    t.regs.rcx.toBitVec.toNat = a.rlvls ∧ t.regs.r8.toBitVec.toNat = a.c ∧ t.regs.r9.toBitVec = a.xA ∧
    a.cvGs.length ≤ a.q.rd.recCls.length ∧ a.cvGs.length < 2 ^ 32 ∧ (σ.store.decodeLs a.rlvls).isSome ∧
    P2.GLive σ.store a.g ∧
    P2.CctLive σ.store a.x ∧ ∀ cv ∈ a.cvGs, (σ.store.decodeN cv.name).isSome

/-- The signature of `ib_class_gen_rule`: the G (`GRO`, with the RD and its slots), the names, `recCls` and the CCT
read-only; the answer `resOH` (0 = none); the room grown by what it made (the fvars, the domains, `P`, `H`, `A`, the
pieces' records: junk to the caller, the default `out`); stack: 152 bytes of frame, the return slot, the callees'
greatest need (`ib_gen_ih_parts` and `ib_close_lams`: `nd + 64`). -/
def genRuleSig (nd : Nat) : ISig GrA (Option Handle) where
  regs := GrA.regs
  res := resOH
  xcells a := GRO a.G a.g a.q ∗ HsRO a.namesA (a.cvGs.map (·.name)) ∗ HsRO a.q.RC a.q.rd.recCls ∗ CctRO a.xA a.x
  need := nd + 224

/-- **The contract of `ib_class_gen_rule`**: M4b's `classGenRule g recCls cvGs rlvls c x` at `T.I`, `recCls` the
G's RD's. -/
def genRuleC (nd : Nat) : Contract (IArgs T GrA) :=
  ibC T (genRuleSig nd) (fun a _ => @classGenRule RState T.I a.g a.q.rd.recCls a.cvGs a.rlvls a.c a.x)

end ConLecheX86.Prove.F11.G4.P0b
