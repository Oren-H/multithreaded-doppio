import ConLecheX86.Prove.F11.NestState
import ConLecheX86.Prove.F11.NestState.RoomOut
import ConLecheX86.Prove.F11.ReplacePure
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.F11.Nest.Contracts
import ConLecheX86.Prove.F7.EnvKView
import ConLecheX86.Prove.F11.TierKeepW

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Nest

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace

variable [XHost]

variable (T : TierI)

def nestW {α : Type} (ns : α → NestState) (a : IArgs T α) : Prop := 0 < a.rb.toNat ∧ NsRoomOK (ns a.a) a.rt

/-! ## `ib_nest_pos(rdi ctx, rsi fuel, rdx prog, rcx dep, r8 kb, r9 e) -> rax kind, rdx nd` -/

/-- The ghost of `ib_nest_pos` (and the common part of the cycle's): the mode, the NCTX `C` for `ctx` with the
hole fvars `nh`, the PROG `P` for `prog`, the fuel, the depth, `kb`, the expression, the state. -/
structure NPA where
  mode : ConLeche.CheckMode
  C : BitVec 64
  ctx : NestCtx
  nh : List Handle
  P : BitVec 64
  prog : List NestHole
  fuel : Nat
  dep : Nat
  kb : Nat
  e : Handle
  ns : NestState

def npSig (nd : Nat) : ISig NPA (NestFieldKind × Handle × NestState) where
  regs σ x t := t.regs.rdi.toBitVec = x.C ∧ t.regs.rsi.toBitVec.toNat = x.fuel ∧ t.regs.rdx.toBitVec = x.P ∧
    t.regs.rcx.toBitVec.toNat = x.dep ∧ t.regs.r8.toBitVec.toNat = x.kb ∧ t.regs.r9.toBitVec.toNat = x.e ∧
    LiveE σ.store x.e ∧
    x.kb + x.fuel < 2 ^ 64 ∧
    x.ctx.nP + x.ctx.names.length + x.prog.length < 2 ^ 64 ∧
    FvMapOK σ.store (.holeImg x.ctx x.prog x.prog.length) ∧ Leaf.LiveL σ.store x.ctx.sort
  res v σ' s := s.regs.rax.toBitVec.toNat = nkCode v.1 ∧ s.regs.rdx.toBitVec.toNat = v.2.1 ∧ LiveE σ'.store v.2.1
  xcells x := NctxFix x.C x.ctx x.nh ∗ ProgRO x.P x.prog
  xacc x := NsAcc x.C
  out x v _ rt rt' := nsOutR x.C v.2.2 rt rt' ∗ ⌜NsRoomOK v.2.2 rt'⌝
  need := nd

/-- **`ib_nest_pos`**: M4b's `nestPos mode fe ctx fuel prog dep kb e ns`. -/
def npC (nd : Nat) : Contract (IArgs T NPA) :=
  ibKWC T (npSig nd) (fun x => NsCells x.C x.ns)
    (fun x fe => @nestPos RState T.I x.mode fe x.ctx x.fuel x.prog x.dep x.kb x.e x.ns) (nestW T (·.ns))

/-! ## `ib_nest_cont(rdi ctx, rsi fuel, rdx prog, rcx kb, r8 hd, r9 D) -> rax kind` -/

structure NCA where
  mode : ConLeche.CheckMode
  C : BitVec 64
  ctx : NestCtx
  nh : List Handle
  P : BitVec 64
  prog : List NestHole
  fuel : Nat
  kb : Nat
  hd : Handle
  n : Handle
  us : Handle
  D : BitVec 64
  /-- the address of the u32 arguments (`ib_nest_pos`' spine buffer), named so that the caller gets its own buffer
  back -/
  A : BitVec 64
  args : List Handle
  ns : NestState

def ncSig (nd : Nat) : ISig NCA (NestFieldKind × NestState) where
  regs σ x t := t.regs.rdi.toBitVec = x.C ∧ t.regs.rsi.toBitVec.toNat = x.fuel ∧ t.regs.rdx.toBitVec = x.P ∧
    t.regs.rcx.toBitVec.toNat = x.kb ∧ t.regs.r8.toBitVec.toNat = x.hd ∧ t.regs.r9.toBitVec = x.D ∧
    σ.store.viewE? x.hd = some (.const x.n x.us) ∧ (∀ a ∈ x.args, LiveE σ.store a) ∧
    x.ctx.nP + x.ctx.names.length + x.prog.length < 2 ^ 64 ∧
    FvMapOK σ.store (.holeImg x.ctx x.prog x.prog.length) ∧ Leaf.LiveL σ.store x.ctx.sort ∧
    (σ.store.lsLen? x.us).isSome
  res v _ s := s.regs.rax.toBitVec.toNat = nkCode v.1
  xcells x := NctxFix x.C x.ctx x.nh ∗ ProgRO x.P x.prog ∗ ArgsOwn x.D x.A x.args
  xacc x := NsAcc x.C
  out x v _ rt rt' := nsOutR x.C v.2 rt rt' ∗ ⌜NsRoomOK v.2 rt'⌝
  need := nd

/-- **`ib_nest_cont`**: M4b's `nestCont mode fe ctx fuel prog kb n us args ns` (`hd` the const node `n.{us}`). -/
def ncC (nd : Nat) : Contract (IArgs T NCA) :=
  ibKWC T (ncSig nd) (fun x => NsCells x.C x.ns)
    (fun x fe => @nestCont RState T.I x.mode fe x.ctx x.fuel x.prog x.kb x.n x.us x.args x.ns) (nestW T (·.ns))

structure NKA where
  mode : ConLeche.CheckMode
  C : BitVec 64
  ctx : NestCtx
  nh : List Handle
  P : BitVec 64
  prog : List NestHole
  fuel : Nat
  kb : Nat
  K : BitVec 64
  key : NestKey
  nPc : Nat
  cty : Handle
  ns : NestState

def nkSig (nd : Nat) : ISig NKA (NestFieldKind × NestState) where
  regs σ x t := t.regs.rdi.toBitVec = x.C ∧ t.regs.rsi.toBitVec.toNat = x.fuel ∧ t.regs.rdx.toBitVec = x.P ∧
    t.regs.rcx.toBitVec.toNat = x.kb ∧ t.regs.r8.toBitVec = x.K ∧ t.regs.r9.toBitVec.toNat = x.cty ∧
    LiveE σ.store x.cty ∧ (∀ h ∈ x.key.ds, LiveE σ.store h) ∧
    IsNameN σ.store x.key.cname ∧ x.key.cname < 2 ^ 32 ∧ (σ.store.lsLen? x.key.lvls).isSome ∧
    x.cty < 2 ^ 32 ∧ x.ctx.hiAt x.prog.length < 2 ^ 64 ∧
    FvMapOK σ.store (.holeImg x.ctx x.prog x.prog.length) ∧ Leaf.LiveL σ.store x.ctx.sort
  res v _ s := s.regs.rax.toBitVec.toNat = nkCode v.1
  xcells x := NctxFix x.C x.ctx x.nh ∗ ProgRO x.P x.prog ∗ KeyPRO x.K x.key x.nPc
  xacc x := NsAcc x.C
  out x v _ rt rt' := nsOutR x.C v.2 rt rt' ∗ ⌜NsRoomOK v.2 rt'⌝
  need := nd

/-! ## `ib_nest_frame(rdi ctx, rsi fuel, rdx prog, rcx hi, r8 KEY, r9 GRP)` -/

structure NFA where
  mode : ConLeche.CheckMode
  C : BitVec 64
  ctx : NestCtx
  nh : List Handle
  P : BitVec 64
  prog : List NestHole
  fuel : Nat
  hi : Nat
  K : BitVec 64
  key : NestKey
  nPc : Nat
  G : BitVec 64
  grp : List (Handle × Handle)
  ns : NestState

def nfSig (nd : Nat) : ISig NFA NestState where
  regs σ x t := t.regs.rdi.toBitVec = x.C ∧ t.regs.rsi.toBitVec.toNat = x.fuel ∧ t.regs.rdx.toBitVec = x.P ∧
    t.regs.rcx.toBitVec.toNat = x.hi ∧ t.regs.r8.toBitVec = x.K ∧ t.regs.r9.toBitVec = x.G ∧
    (∀ g ∈ x.grp, LiveE σ.store g.2) ∧
    (∀ h ∈ x.key.ds, LiveE σ.store h) ∧ (σ.store.viewLs? x.key.lvls).isSome ∧
    (∀ g ∈ x.grp, ∃ v, σ.store.node? g.1 = some (.n v)) ∧
    (x.prog.length ≤ x.hi ∧ x.grp.length < 2 ^ 58) ∧
    FvMapOK σ.store (.holeImg x.ctx x.prog x.prog.length) ∧ Leaf.LiveL σ.store x.ctx.sort
  res _ _ _ := True
  xcells x := NctxFix x.C x.ctx x.nh ∗ ProgRO x.P x.prog ∗ KeyPRO x.K x.key x.nPc ∗ GrpRO x.G x.grp
  xacc x := NsAcc x.C
  out x v _ rt rt' := nsOutR x.C v rt rt' ∗ ⌜NsRoomOK v rt'⌝
  need := nd

/-! ## `ib_nest_ctors(rdi FRAME, rsi CS, rdx n, rcx OUTS)` -/

inductive NLk where
  | blk (b : Blk)
  | env (E : ConLecheX86.Prove.Env.EnvImg)

/-- The CS array read-only with its LPS lists placed by `lk` (and BLOCK's cells for `.blk`). -/
def CsLk (C : BitVec 64) (cs : List (CValH × Nat)) : NLk → SepProp
  | .blk b => CsRO C cs b.LpsL ∗ b.cells
  | .env E => CsRO C cs (LpsEnv E)

def NLk.acc : NLk → Prop
  | .blk b => b.acc ∧ b.top ≤ b.bw.length ∧ b.bb.toNat + 8 * b.bw.length < 2 ^ 64
  | .env _ => True

/-- The tie of `.env E` to the knot image's environment at the call. -/
def NLk.tie (EL : Leaf.EnvLink T.V) (lk : NLk) (x : KImg T.V) : Prop :=
  match lk with
  | .blk _ => True
  | .env E => EL.img x.env = E

structure NCsA where
  mode : ConLeche.CheckMode
  F : BitVec 64
  fr : NFrame
  C : BitVec 64
  ctx : NestCtx
  nh : List Handle
  P : BitVec 64
  prog : List NestHole
  CS : BitVec 64
  cs : List (CValH × Nat)
  O : BitVec 64
  ns : NestState
  lk : NLk

def ncsSig (nd : Nat) : ISig NCsA (List (List NestFieldKind × Handle) × NestState) where
  regs σ x t := t.regs.rdi.toBitVec = x.F ∧ t.regs.rsi.toBitVec = x.CS ∧ t.regs.rdx.toBitVec.toNat = x.cs.length ∧
    t.regs.rcx.toBitVec = x.O ∧ 24 * x.cs.length + 8 < 2 ^ 64 ∧
    x.fr.names.length < 2 ^ 59 ∧
    x.fr.us < 2 ^ 32 ∧ x.fr.ds.length < 2 ^ 32 ∧ (∀ d ∈ x.fr.ds, LiveE σ.store d) ∧
    FvMapOK σ.store (.holeImg x.ctx x.prog x.prog.length) ∧
    (σ.store.viewLs? x.fr.us).isSome ∧ (∀ c ∈ x.cs, LiveE σ.store c.1.type) ∧
    FvMapOK σ.store (.keyMap x.fr.ds x.fr.holes) ∧
    x.ctx.nP + x.ctx.names.length + x.prog.length < 2 ^ 64 ∧
    Leaf.LiveL σ.store x.ctx.sort ∧
    x.fr.hi < 2 ^ 63
  res v σ' _ := ∀ o ∈ v.1, LiveE σ'.store o.2
  xcells x := FrameCells x.F x.C x.P x.fr ∗ NctxFix x.C x.ctx x.nh ∗ ProgRO x.P x.prog ∗ CsLk x.CS x.cs x.lk
  xacc x := NsAcc x.C ∧ WrOK x.O (16 * x.cs.length) ∧ x.lk.acc
  out x v _ rt rt' := OutsCells x.O v.1 ∗ nsOutR x.C v.2 rt rt' ∗ ⌜NsRoomOK v.2 rt'⌝
  need := nd

/-! ## `ib_nest_fields(rdi FRAME, rsi fuel, rdx nF, rcx cur, r8 kinds, r9 nds) -> rax cur'` -/

structure NFdA where
  mode : ConLeche.CheckMode
  F : BitVec 64
  fr : NFrame
  C : BitVec 64
  ctx : NestCtx
  nh : List Handle
  P : BitVec 64
  prog : List NestHole
  fuel : Nat
  nF : Nat
  cur : Handle
  Kp : BitVec 64
  Np : BitVec 64
  ns : NestState

def nfdSig (nd : Nat) : ISig NFdA (List NestFieldKind × List Handle × Handle × NestState) where
  regs σ x t := t.regs.rdi.toBitVec = x.F ∧ t.regs.rsi.toBitVec.toNat = x.fuel ∧
    t.regs.rdx.toBitVec.toNat = x.nF ∧ t.regs.rcx.toBitVec.toNat = x.cur ∧ t.regs.r8.toBitVec = x.Kp ∧
    t.regs.r9.toBitVec = x.Np ∧ x.nF < 2 ^ 32 ∧ LiveE σ.store x.cur ∧
    x.ctx.nP + x.ctx.names.length + x.prog.length < 2 ^ 64 ∧
    FvMapOK σ.store (.holeImg x.ctx x.prog x.prog.length) ∧ Leaf.LiveL σ.store x.ctx.sort ∧
    x.fr.hi + x.nF < 2 ^ 64
  res v σ' s := s.regs.rax.toBitVec.toNat = v.2.2.1 ∧ LiveE σ'.store v.2.2.1 ∧ ∀ h ∈ v.2.1, LiveE σ'.store h
  xcells x := FrameCells x.F x.C x.P x.fr ∗ NctxFix x.C x.ctx x.nh ∗ ProgRO x.P x.prog
  xacc x := NsAcc x.C ∧ WrOK x.Kp (4 * x.nF) ∧ WrOK x.Np (4 * x.nF)
  out x v _ rt rt' := X86WP.Heap.pointsToWords32 x.Kp (v.1.map (fun k => BitVec.ofNat 32 (nkCode k))) ∗
    X86WP.Heap.pointsToWords32 x.Np (v.2.1.map (BitVec.ofNat 32)) ∗ nsOutR x.C v.2.2.2 rt rt' ∗
      ⌜NsRoomOK v.2.2.2 rt'⌝
  need := nd

structure CCA where
  p : BitVec 64
  names : List Handle
  us : Handle
  n : Nat
  cty : Handle

def ccSig0 (nd : Nat) : ISig CCA (Option Handle) where
  regs σ x t := t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec.toNat = x.names.length ∧
    t.regs.rdx.toBitVec.toNat = x.us ∧ x.us < 2 ^ 32 ∧ (σ.store.viewLs? x.us).isSome ∧
    t.regs.rcx.toBitVec.toNat = x.n ∧ t.regs.r8.toBitVec.toNat = x.cty ∧ LiveE σ.store x.cty
  res v σ' s := resOH v σ' s
  xcells x := HsRO x.p x.names
  need := nd

def ccSig (nd : Nat) : ISig CCA (Option Handle) :=
  { ccSig0 nd with regs := fun σ x t => (ccSig0 nd).regs σ x t ∧ x.names.length < 2 ^ 59 }

structure CrA where
  p : BitVec 64
  names : List Handle
  us : Handle
  fm : BitVec 64
  ds : List Handle
  holes : List Handle
  cty : Handle

def crSig0 (nd : Nat) : ISig CrA (Option Handle) where
  regs σ x t := t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec.toNat = x.names.length ∧
    t.regs.rdx.toBitVec.toNat = x.us ∧ x.us < 2 ^ 32 ∧ (σ.store.viewLs? x.us).isSome ∧
    t.regs.rcx.toBitVec = x.fm ∧ t.regs.r8.toBitVec.toNat = x.cty ∧ LiveE σ.store x.cty ∧
    FvMapOK σ.store (.keyMap x.ds x.holes)
  res v σ' s := resOH v σ' s
  xcells x := HsRO x.p x.names ∗ Rfv.FvOwn x.fm (.keyMap x.ds x.holes)
  need := nd

/-- `crSig0` with `|names| < 2^59` (as `ccSig`): no instruction asks `|names| < 2^32`; `|grp|` is a quad; `ib_replace_apps`' `n + |names| ≤ 2^64` holds from `n = |ds| < 2^32` (the text tests it, ib_nest_crest.s:70-72) and `|names| < 2^59`. -/
def crSig (nd : Nat) : ISig CrA (Option Handle) :=
  { crSig0 nd with regs := fun σ x t => (crSig0 nd).regs σ x t ∧ x.names.length < 2 ^ 59 }

/-- `c` with its arguments restricted by `P` on the ghost; `pre`, `post`, `res`, `ends`, `acc` unchanged. -/
def restrictC {α : Type} (c : Contract α) (P : α → Prop) : Contract α :=
  { c with args := fun x t => c.args x t ∧ P x }

/-- A contract is met if its restrictions by a family of predicates that covers every ghost are met. -/
@[simp] theorem restrict_outcome {α : Type} (c : Contract α) (P : α → Prop) : (restrictC c P).Outcome = c.Outcome := rfl

theorem meets_of_restrict {α ι : Type} {c : Contract α} {d : Nat} {e : Int64} (P : ι → α → Prop)
    (hP : ∀ x, ∃ i, P i x) (h : ∀ i, (restrictC c (P i)).Meets d e) : c.Meets d e := by
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨i, hi⟩ := hP x
  exact h i x R ra t hcall ⟨hargs, hi⟩ hacc hstk

/-- A restriction of a met contract is met. -/
theorem Meets.restrict {α : Type} {c : Contract α} {d : Nat} {e : Int64} (P : α → Prop) (h : c.Meets d e) :
    (restrictC c P).Meets d e := by
  intro x R ra t hcall hargs hacc hstk
  exact h x R ra t hcall hargs.1 hacc hstk

/-- Where the seven are entered and at which reservation. -/
structure CycleAt where
  dP : Nat
  dC : Nat
  dK : Nat
  dN : Nat
  dF : Nat
  dS : Nat
  dD : Nat
  eP : Int64
  eC : Int64
  eK : Int64
  eN : Int64
  eF : Int64
  eS : Int64
  eD : Int64

end ConLecheX86.Prove.F11.Nest
