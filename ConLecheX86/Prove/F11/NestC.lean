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

/-- **`ib_nest_cont_key`**: M4b's `nestContKey mode fe ctx fuel prog kb n us ds nPc cty ns` at the KEY's
`(n, us, ds)`. -/
def nckC (nd : Nat) : Contract (IArgs T NKA) :=
  ibKWC T (nkSig nd) (fun x => NsCells x.C x.ns)
    (fun x fe => @nestContKey RState T.I x.mode fe x.ctx x.fuel x.prog x.kb x.key.cname x.key.lvls x.key.ds x.nPc
      x.cty x.ns) (nestW T (·.ns))

/-- **`ib_nest_cont_new`**: M4b's `nestContNew mode fe ctx fuel prog kb n us ds nPc cty ns`. -/
def ncnC (nd : Nat) : Contract (IArgs T NKA) :=
  ibKWC T (nkSig nd) (fun x => NsCells x.C x.ns)
    (fun x fe => @nestContNew RState T.I x.mode fe x.ctx x.fuel x.prog x.kb x.key.cname x.key.lvls x.key.ds x.nPc
      x.cty x.ns) (nestW T (·.ns))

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

/-- **`ib_nest_frame`**: M4b's `nestFrame mode fe ctx fuel prog hi us ds nPc grp ns` at the KEY's `(us, ds)`. -/
def nfC (nd : Nat) : Contract (IArgs T NFA) :=
  ibKWC T (nfSig nd) (fun x => NsCells x.C x.ns)
    (fun x fe => @nestFrame RState T.I x.mode fe x.ctx x.fuel x.prog x.hi x.key.lvls x.key.ds x.nPc x.grp x.ns)
    (nestW T (·.ns))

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

/-- **`ib_nest_ctors`**: M4b's `nestCtors mode fe ctx root fuel prog hi us ds names holes cs ns []` with the FRAME's
`(hi, us, ds, names, holes, fuel, root)`; OUTS (16 bytes per constructor, the caller's) written. -/
def ncsC (EL : Leaf.EnvLink T.V) (nd : Nat) : Contract (IArgs T NCsA) :=
  ibKWC T (ncsSig nd) (fun x => NsCells x.C x.ns ∗ memRegion x.O (16 * x.cs.length))
    (fun x fe => @nestCtors RState T.I x.mode fe x.ctx x.fr.root x.fr.fuel x.prog x.fr.hi x.fr.us x.fr.ds
      x.fr.names x.fr.holes x.cs x.ns []) (fun a => nestW T (·.ns) a ∧ NLk.tie T EL a.a.lk a.x)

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

/-- **`ib_nest_fields`**: M4b's `nestFields mode fe ctx fuel prog hi nF 0 cur ns [] []` (`hi` the FRAME's); the
kinds and nds lists (`nF` u32 cells each, the caller's) written. -/
def nfdC (nd : Nat) : Contract (IArgs T NFdA) :=
  ibKWC T (nfdSig nd) (fun x => NsCells x.C x.ns ∗ memRegion x.Kp (4 * x.nF) ∗ memRegion x.Np (4 * x.nF))
    (fun x fe => @nestFields RState T.I x.mode fe x.ctx x.fuel x.prog x.fr.hi x.nF 0 x.cur x.ns [] [])
    (nestW T (·.ns))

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

/-- **`ib_nest_canon_crest`**: M4b's `nestCanonCrest names us n cty`. -/
def nccC (nd : Nat) : Contract (IArgs T CCA) :=
  ibC T (ccSig nd) (fun x _ => @nestCanonCrest RState T.I x.names x.us x.n x.cty)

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

/-- `crSig0` with `|names| < 2^59` (as `ccSig`): no instruction asks `|names| < 2^32`; `|grp|` is a quad (ib_nest_pos.s:746, :821); `ib_replace_apps`' `n + |names| ≤ 2^64` holds from `n = |ds| < 2^32` (the text tests it, ib_nest_crest.s:70-72) and `|names| < 2^59`. -/
def crSig (nd : Nat) : ISig CrA (Option Handle) :=
  { crSig0 nd with regs := fun σ x t => (crSig0 nd).regs σ x t ∧ x.names.length < 2 ^ 59 }

/-- **`ib_nest_crest`**: M4b's `nestCrest names us ds holes cty` (the map record `fm` = `keyMap ds holes`, owned:
the FRAME's inline FVMAP). -/
def ncrC (nd : Nat) : Contract (IArgs T CrA) :=
  ibC T (crSig nd) (fun x _ => @nestCrest RState T.I x.names x.us x.ds x.holes x.cty)

def nccKC (nd : Nat) : Contract (IArgs T CCA) :=
  ibEC T (ccSig nd) (fun x _ => @nestCanonCrest RState T.I x.names x.us x.n x.cty) (fun _ => True)
    (fun a _ _ x' => x'.env = a.x.env)

def ncrKC (nd : Nat) : Contract (IArgs T CrA) :=
  ibEC T (crSig nd) (fun x _ => @nestCrest RState T.I x.names x.us x.ds x.holes x.cty) (fun _ => True)
    (fun a _ _ x' => x'.env = a.x.env)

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

def npCf (nd f : Nat) : Contract (IArgs T NPA) := restrictC (npC T nd) (fun a => a.a.fuel ≤ f)
def ncCf (nd f : Nat) : Contract (IArgs T NCA) := restrictC (ncC T nd) (fun a => a.a.fuel ≤ f)
def nckCf (nd f : Nat) : Contract (IArgs T NKA) := restrictC (nckC T nd) (fun a => a.a.fuel ≤ f)
def ncnCf (nd f : Nat) : Contract (IArgs T NKA) := restrictC (ncnC T nd) (fun a => a.a.fuel ≤ f)
def nfCf (nd f : Nat) : Contract (IArgs T NFA) := restrictC (nfC T nd) (fun a => a.a.fuel ≤ f)
def nfdCf (nd f : Nat) : Contract (IArgs T NFdA) := restrictC (nfdC T nd) (fun a => a.a.fuel ≤ f)
/-- `ib_nest_ctors` inside a frame (`FR_ROOT = 0`) at fuel at most `f`. -/
def ncsCf (EL : Leaf.EnvLink T.V) (nd f : Nat) : Contract (IArgs T NCsA) :=
  restrictC (ncsC T EL nd) (fun a => a.a.fr.root = false ∧ a.a.fr.fuel ≤ f)
/-- `ib_nest_ctors` at the root frame (`FR_ROOT = 1`): it runs `ib_nest_fields` at any fuel. -/
def ncsCroot (EL : Leaf.EnvLink T.V) (nd : Nat) : Contract (IArgs T NCsA) := restrictC (ncsC T EL nd) (fun a => a.a.fr.root = true)

theorem npC_of_fuel {nd d : Nat} {e : Int64} (h : ∀ f, (npCf T nd f).Meets d e) : (npC T nd).Meets d e :=
  meets_of_restrict _ (fun a => ⟨a.a.fuel, Nat.le_refl _⟩) h
theorem ncC_of_fuel {nd d : Nat} {e : Int64} (h : ∀ f, (ncCf T nd f).Meets d e) : (ncC T nd).Meets d e :=
  meets_of_restrict _ (fun a => ⟨a.a.fuel, Nat.le_refl _⟩) h
theorem nckC_of_fuel {nd d : Nat} {e : Int64} (h : ∀ f, (nckCf T nd f).Meets d e) : (nckC T nd).Meets d e :=
  meets_of_restrict _ (fun a => ⟨a.a.fuel, Nat.le_refl _⟩) h
theorem ncnC_of_fuel {nd d : Nat} {e : Int64} (h : ∀ f, (ncnCf T nd f).Meets d e) : (ncnC T nd).Meets d e :=
  meets_of_restrict _ (fun a => ⟨a.a.fuel, Nat.le_refl _⟩) h
theorem nfC_of_fuel {nd d : Nat} {e : Int64} (h : ∀ f, (nfCf T nd f).Meets d e) : (nfC T nd).Meets d e :=
  meets_of_restrict _ (fun a => ⟨a.a.fuel, Nat.le_refl _⟩) h
theorem nfdC_of_fuel {nd d : Nat} {e : Int64} (h : ∀ f, (nfdCf T nd f).Meets d e) : (nfdC T nd).Meets d e :=
  meets_of_restrict _ (fun a => ⟨a.a.fuel, Nat.le_refl _⟩) h
theorem ncsC_of_fuel {EL : Leaf.EnvLink T.V} {nd d : Nat} {e : Int64} (hr : (ncsCroot T EL nd).Meets d e)
    (h : ∀ f, (ncsCf T EL nd f).Meets d e) : (ncsC T EL nd).Meets d e := by
  intro x R ra t hcall hargs hacc hstk
  cases hroot : x.a.fr.root
  · exact h x.a.fr.fuel x R ra t hcall ⟨hargs, hroot, Nat.le_refl _⟩ hacc hstk
  · exact hr x R ra t hcall ⟨hargs, hroot⟩ hacc hstk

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

/-- **The seven at fuel at most `f`** (ctors inside a frame). -/
def Cycle (EL : Leaf.EnvLink T.V) (nd : Nat) (L : CycleAt) (f : Nat) : Prop :=
  (npCf T nd f).Meets L.dP L.eP ∧ (nfdCf T nd f).Meets L.dD L.eD ∧ (ncsCf T EL nd f).Meets L.dS L.eS ∧
    (nfCf T nd f).Meets L.dF L.eF ∧ (ncnCf T nd f).Meets L.dN L.eN ∧ (nckCf T nd f).Meets L.dK L.eK ∧
    (ncCf T nd f).Meets L.dC L.eC

/-- **The cycle closes** (strong induction on the fuel bound; inside one bound, the stages in the model's order):
each function at `f` from everything at every `g < f` and every lower stage at `f`. -/
theorem cycle_induct {EL : Leaf.EnvLink T.V} {nd : Nat} {L : CycleAt}
    (hP : ∀ f, (∀ g < f, Cycle T EL nd L g) → (npCf T nd f).Meets L.dP L.eP)
    (hD : ∀ f, (∀ g < f, Cycle T EL nd L g) → (npCf T nd f).Meets L.dP L.eP → (nfdCf T nd f).Meets L.dD L.eD)
    (hS : ∀ f, (∀ g < f, Cycle T EL nd L g) → (npCf T nd f).Meets L.dP L.eP → (nfdCf T nd f).Meets L.dD L.eD →
      (ncsCf T EL nd f).Meets L.dS L.eS)
    (hF : ∀ f, (∀ g < f, Cycle T EL nd L g) → (npCf T nd f).Meets L.dP L.eP → (nfdCf T nd f).Meets L.dD L.eD →
      (ncsCf T EL nd f).Meets L.dS L.eS → (nfCf T nd f).Meets L.dF L.eF)
    (hN : ∀ f, (∀ g < f, Cycle T EL nd L g) → (npCf T nd f).Meets L.dP L.eP → (nfdCf T nd f).Meets L.dD L.eD →
      (ncsCf T EL nd f).Meets L.dS L.eS → (nfCf T nd f).Meets L.dF L.eF → (ncnCf T nd f).Meets L.dN L.eN)
    (hK : ∀ f, (∀ g < f, Cycle T EL nd L g) → (npCf T nd f).Meets L.dP L.eP → (nfdCf T nd f).Meets L.dD L.eD →
      (ncsCf T EL nd f).Meets L.dS L.eS → (nfCf T nd f).Meets L.dF L.eF → (ncnCf T nd f).Meets L.dN L.eN →
      (nckCf T nd f).Meets L.dK L.eK)
    (hC : ∀ f, (∀ g < f, Cycle T EL nd L g) → (npCf T nd f).Meets L.dP L.eP → (nfdCf T nd f).Meets L.dD L.eD →
      (ncsCf T EL nd f).Meets L.dS L.eS → (nfCf T nd f).Meets L.dF L.eF → (ncnCf T nd f).Meets L.dN L.eN →
      (nckCf T nd f).Meets L.dK L.eK → (ncCf T nd f).Meets L.dC L.eC) :
    ∀ f, Cycle T EL nd L f := by
  intro f
  induction f using Nat.strongRecOn with
  | _ f ih =>
    have p := hP f ih
    have d := hD f ih p
    have s := hS f ih p d
    have fr := hF f ih p d s
    have n := hN f ih p d s fr
    have k := hK f ih p d s fr n
    exact ⟨p, d, s, fr, n, k, hC f ih p d s fr n k⟩

/-- **The seven unindexed contracts**, from the cycle at every fuel and the root ctors from fields at every fuel. -/
theorem cycle_meets {EL : Leaf.EnvLink T.V} {nd : Nat} {L : CycleAt} (hcyc : ∀ f, Cycle T EL nd L f)
    (hR : (∀ f, (nfdCf T nd f).Meets L.dD L.eD) → (ncsCroot T EL nd).Meets L.dS L.eS) :
    (npC T nd).Meets L.dP L.eP ∧ (nfdC T nd).Meets L.dD L.eD ∧ (ncsC T EL nd).Meets L.dS L.eS ∧
      (nfC T nd).Meets L.dF L.eF ∧ (ncnC T nd).Meets L.dN L.eN ∧ (nckC T nd).Meets L.dK L.eK ∧
      (ncC T nd).Meets L.dC L.eC :=
  ⟨npC_of_fuel T (fun f => (hcyc f).1), nfdC_of_fuel T (fun f => (hcyc f).2.1),
    ncsC_of_fuel T (hR (fun f => (hcyc f).2.1)) (fun f => (hcyc f).2.2.1),
    nfC_of_fuel T (fun f => (hcyc f).2.2.2.1), ncnC_of_fuel T (fun f => (hcyc f).2.2.2.2.1),
    nckC_of_fuel T (fun f => (hcyc f).2.2.2.2.2.1), ncC_of_fuel T (fun f => (hcyc f).2.2.2.2.2.2)⟩

end ConLecheX86.Prove.F11.Nest
