import ConLecheX86.Prove.F11.Nest.Contracts
import ConLecheX86.Prove.F11.NestState

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Nest

open ConLecheX86.Prove.F11

section Contracts

variable [XHost] (T : TierI)

/-! ## `ib_nest_group_ctors` -/

structure GC where
  nPc : Nat
  G : BitVec 64
  grp : List (Handle × Handle)
  E : ConLecheX86.Prove.Env.EnvImg

/-- The signature of `ib_nest_group_ctors`: every container name a NAME node, fewer than `2^32` entries; the answer
the CTS record made at `rax`, its entries' LPS lists in the environment's image (`LpsEnv x.E`) and their types
live.

Both come from the callee: this function copies the containers' CTS records and reads nothing of an entry but its
three words. `NC.res` carries the types out of `ib_nest_container`, whose proof has the fact per entry from the
`TierTypes T` that row takes; the scan loop carries them
along `Store.Ext` and the copy loops do not touch the model. -/
def gcSig (nd : Nat) : ISig GC (List (CValH × Nat)) where
  regs σ x t := t.regs.rdi.toBitVec.toNat = x.nPc ∧ t.regs.rsi.toBitVec = x.G ∧ x.grp.length < 2 ^ 61 ∧
    ∀ p ∈ x.grp, IsNameN σ.store p.1
  res v σ' _ := 24 * v.length + 8 < 2 ^ 64 ∧ ∀ c ∈ v, LiveE σ'.store c.1.type
  xcells x := GrpRO x.G x.grp
  out x v s rt rt' := CtsOut (LpsEnv x.E) rt rt' s.regs.rax.toBitVec v
  need := nd

def groupCtorsC (L : Leaf.EnvLink T.V) (nd : Nat) : Contract (IArgs T GC) :=
  ibEC T (gcSig nd) (fun x fe => @nestGroupCtors RState T.I fe x.nPc (x.grp.map (·.1)) [])
    (fun a => L.img a.x.env = a.a.E) (fun a _ _ x' => x'.env = a.x.env)

/-! ## `ib_nest_inst_type` -/

/-- **A KEY at `A`** (R0 `KEY_*`, 24 bytes) standing for `k`, with its `KEY_NPC` (u32 at 20, the high half of word 2)
= `nPc`, its three words read-only (`ro`, `KeyPRO`) or owned (a KEY a caller builds on its stack and changes between
calls: `ib_nest_grow_group`'s), its ds list read-only. The pure part is `KeyPRO`'s, word for word. -/
def KeyIn (ro : Bool) (A : BitVec 64) (k : NestKey) (nPc : Nat) : SepProp :=
  ∃∗ kw : List (BitVec 64), ⌜(kw.length = 3 ∧ (lo32 kw 0).toNat = k.cname ∧ (hi32 kw 0).toNat = k.lvls ∧
      (lo32 kw 2).toNat = k.ds.length ∧ RdOK A 24) ∧ (hi32 kw 2).toNat = nPc⌝ ∗
    (if ro then A ↦₆₄ᵣ* kw else A ↦₆₄* kw) ∗ HsRO (kw.getD 1 0#64) k.ds

/-- The read-only KEY is `KeyPRO` (the KEY with its `KEY_NPC`). -/
theorem keyIn_true (A : BitVec 64) (k : NestKey) (nPc : Nat) : KeyIn true A k nPc = KeyPRO A k nPc := rfl

theorem keyIn_true_ro (A : BitVec 64) (k : NestKey) (nPc : Nat) : KeyIn true A k nPc ⊢ KeyRO A k :=
  KeyPRO.weaken A k nPc

/-- `ib_nest_inst_type(rdi NCTX, rsi hi, rdx KEY)`: the NCTX (`ctx`, `holes`), the depth, the KEY (read-only or
owned, `ro`). -/
structure IT where
  C : BitVec 64
  ctx : NestCtx
  holes : List Handle
  hi : Nat
  K : BitVec 64
  key : NestKey
  ro : Bool
  /-- the KEY's `KEY_NPC` (what `ib_nest_cont_key`'s `KeyPRO` asks after the call) -/
  nPc : Nat

/-- The answer registers: `rax` = the index count (below `2^62`: its `4·n` bytes of binders fit the room), `rdx`'s
low half the container's type at the key, live. -/
def IT.res (v : Nat × Handle) (σ' : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v.1 ∧ v.1 < 2 ^ 62 ∧ (s.regs.rdx.toBitVec.setWidth 32).toNat = v.2 ∧
    LiveE σ'.store v.2

/-- The signature of `ib_nest_inst_type`. -/
def itSig (nd : Nat) : ISig IT (Nat × Handle) where
  regs σ x t := t.regs.rdi.toBitVec = x.C ∧ t.regs.rsi.toBitVec.toNat = x.hi ∧ x.hi < 2 ^ 64 ∧
    t.regs.rdx.toBitVec = x.K ∧ IsNameN σ.store x.key.cname ∧ (σ.store.lsLen? x.key.lvls).isSome ∧
    (∀ d ∈ x.key.ds, LiveE σ.store d) ∧ Leaf.LiveL σ.store x.ctx.sort
  res := IT.res
  xcells x := NctxFix x.C x.ctx x.holes ∗ KeyIn x.ro x.K x.key x.nPc
  need := nd

/-- **`ib_nest_inst_type`**: M4b's `nestInstType mode fe ctx hi key` at `T.I`, in the `ibC` form. -/
def instTypeC (mode : ConLeche.CheckMode) (nd : Nat) : Contract (IArgs T IT) :=
  ibC T (itSig nd) (fun x fe => @nestInstType RState T.I mode fe x.ctx x.hi x.key)

/-! ## `ib_nest_grow_group` -/

/-- `ib_nest_grow_group(rdi NCTX, rsi hi, rdx KEY, rcx matesL, r8 nm, r9 cty0)`: the NCTX, the depth, the KEY (its
name the group's first member), the mates' u32 list, the first member's type. -/
structure GG where
  C : BitVec 64
  ctx : NestCtx
  holes : List Handle
  hi : Nat
  K : BitVec 64
  key : NestKey
  M : BitVec 64
  mates : List Handle
  cty0 : Handle

/-- **A GRP record made in the room `[rt, rt')`**: at `G` the count, then one word
per entry, name in the low half, type in the high half; the bytes before and after any. -/
def GrpOut (rt rt' G : BitVec 64) (grp : List (Handle × Handle)) : SepProp :=
  ∃∗ ws : List (BitVec 64), ⌜ws.length = grp.length ∧
      (∀ i (hi : i < grp.length), (lo32 ws i).toNat = (grp[i]).1 ∧ (hi32 ws i).toNat = (grp[i]).2) ∧
      rt.toNat ≤ G.toNat ∧ G.toNat + 8 * (grp.length + 1) ≤ rt'.toNat⌝ ∗
    (memRegion rt (G.toNat - rt.toNat) ∗ (G ↦₆₄* (BitVec.ofNat 64 grp.length :: ws)) ∗
      memRegion (G + BitVec.ofNat 64 (8 * (grp.length + 1))) (rt'.toNat - (G.toNat + 8 * (grp.length + 1))))

/-- The signature of `ib_nest_grow_group`. -/
def ggSig (nd : Nat) : ISig GG (List (Handle × Handle)) where
  regs σ x t := t.regs.rdi.toBitVec = x.C ∧ t.regs.rsi.toBitVec.toNat = x.hi ∧ x.hi < 2 ^ 64 ∧
    t.regs.rdx.toBitVec = x.K ∧ t.regs.rcx.toBitVec = x.M ∧ t.regs.r8.toBitVec.toNat = x.mates.length ∧
    x.mates.length < 2 ^ 32 ∧ t.regs.r9.toBitVec.toNat = x.cty0 ∧ x.cty0 < 2 ^ 32 ∧
    x.key.cname < 2 ^ 32 ∧ (∀ c ∈ x.mates, IsNameN σ.store c) ∧ (σ.store.lsLen? x.key.lvls).isSome ∧
    (∀ d ∈ x.key.ds, LiveE σ.store d) ∧ Leaf.LiveL σ.store x.ctx.sort ∧
    LiveE σ.store x.cty0
  res v σ' _ := ∀ g ∈ v, LiveE σ'.store g.2
  xcells x := NctxFix x.C x.ctx x.holes ∗ KeyRO x.K x.key ∗ HsRO x.M x.mates
  out _ v s rt rt' := GrpOut rt rt' s.regs.rax.toBitVec v
  need := nd

/-- **`ib_nest_grow_group`**: M4b's `nestGrowGroup mode fe ctx hi us ds mates [(n, cty0)]` at `T.I`. -/
def growGroupC (mode : ConLeche.CheckMode) (nd : Nat) : Contract (IArgs T GG) :=
  ibC T (ggSig nd) (fun x fe =>
    @nestGrowGroup RState T.I mode fe x.ctx x.hi x.key.lvls x.key.ds x.mates [(x.key.cname, x.cty0)])

/-! ## `ib_nest_holes` -/

/-- **The NCTX before the cycle** (words 0-8 and 10 and their lists read-only, as `NctxFix` without the holes): what
`ib_nest_holes` reads; word 9 (`NC_HOLES`) is separate (written). -/
def NctxPre (C : BitVec 64) (ctx : NestCtx) : SepProp :=
  ∃∗ cw : List (BitVec 64), ⌜cw.length = 9 ∧ (lo32 cw 0).toNat = ctx.names.length ∧ (hi32 cw 0).toNat = ctx.nP ∧
      ctx.params.length = ctx.nP ∧ ctx.nIdxs.length = ctx.names.length ∧
      ctx.formers.length = ctx.names.length ∧ (cw.getD 3 0#64).toNat = ctx.lps.length ∧
      (lo32 cw 7).toNat = ctx.sort ∧ (hi32 cw 7).toNat = ctx.lvls ∧
      cw.getD 8 0#64 = (if ctx.bound then 1#64 else 0#64) ∧ RdOK C 88⌝ ∗
    (C ↦₆₄ᵣ* cw) ∗ ((C + 80#64) ↦₆₄ᵣ 0#64) ∗ HsRO (cw.getD 1 0#64) ctx.names ∗ LpsRO (cw.getD 2 0#64) ctx.lps ∗
    HsRO (cw.getD 4 0#64) ctx.params ∗ NsRO (cw.getD 5 0#64) ctx.nIdxs ∗
    HsRO (cw.getD 6 0#64) (ctx.formers.map (·.type))

/-- `ib_nest_holes(rdi NCTX)`: the NCTX, its context, the `NC_HOLES` word before the call. -/
structure NH where
  C : BitVec 64
  ctx : NestCtx
  hw : BitVec 64

/-- The answer: `eax` = 1 for some, 0 for none. -/
def NH.res (v : Option (List Handle)) (_ : RState) (s : MachineData) : Prop :=
  (s.regs.rax.toBitVec.setWidth 32).toNat = if v.isSome then 1 else 0

/-- The written word and the room at the return: on some, `NC_HOLES` = the list `H` of the holes made in the room;
on none, the word as it was and any bytes. -/
def NH.out (x : NH) (v : Option (List Handle)) (_ : MachineData) (rt rt' : BitVec 64) : SepProp :=
  match v with
  | none => ((x.C + 72#64) ↦₆₄ x.hw) ∗ memRegion rt (rt'.toNat - rt.toNat)
  | some hs => ∃∗ H : BitVec 64, ((x.C + 72#64) ↦₆₄ H) ∗ ListOut rt rt' H hs

/-- The signature of `ib_nest_holes`: the parameters and the formers' types live, `nP + k < 2^32`. -/
def nhSig (nd : Nat) : ISig NH (Option (List Handle)) where
  regs σ x t := t.regs.rdi.toBitVec = x.C ∧ x.ctx.nP + x.ctx.names.length < 2 ^ 32 ∧
    (∀ p ∈ x.ctx.params, LiveE σ.store p) ∧ ∀ cv ∈ x.ctx.formers, LiveE σ.store cv.type
  res := NH.res
  xcells x := NctxPre x.C x.ctx
  xacc x := WrOK (x.C + 72#64) 8
  out := NH.out
  need := nd

/-- **`ib_nest_holes`**: M4b's `nestHoles ctx` at `T.I`, in the `ibWC` form (`NC_HOLES` written). -/
def holesC (nd : Nat) : Contract (IArgs T NH) :=
  ibWC T (nhSig nd) (fun x => (x.C + 72#64) ↦₆₄ x.hw) (fun x _ => @nestHoles RState T.I x.ctx)

/-! ## `ib_nest_frame_sorts` -/

/-- `ib_nest_frame_sorts(rdi NCTX, rsi hi, rdx CTS, rcx OUTS)`: the NCTX, the depth, the CTS, the OUTS entries. -/
structure FS where
  C : BitVec 64
  ctx : NestCtx
  holes : List Handle
  hi : Nat
  X : BitVec 64
  cs : List (CValH × Nat)
  O : BitVec 64
  outs : List (List NestFieldKind × Handle)

def fsSig (nd : Nat) : ISig FS Unit where
  regs σ x t := t.regs.rdi.toBitVec = x.C ∧ t.regs.rsi.toBitVec.toNat = x.hi ∧ x.hi < 2 ^ 59 ∧
    t.regs.rdx.toBitVec = x.X ∧ t.regs.rcx.toBitVec = x.O ∧ x.outs.length = x.cs.length ∧
    24 * x.cs.length + 8 < 2 ^ 64 ∧ Leaf.LiveL σ.store x.ctx.sort ∧ ∀ o ∈ x.outs, LiveE σ.store o.2
  res _ _ _ := True
  xcells x := NctxFix x.C x.ctx x.holes ∗ CtsRO x.X x.cs ∗ OutsCells x.O x.outs
  xacc x := RdOK x.O (16 * x.outs.length)
  need := nd

/-- **`ib_nest_frame_sorts`**: M4b's `nestFrameSorts mode fe ctx.sort hi cs outs` at `T.I`, in the `ibC` form. -/
def frameSortsC (mode : ConLeche.CheckMode) (nd : Nat) : Contract (IArgs T FS) :=
  ibC T (fsSig nd) (fun x fe => @nestFrameSorts RState T.I mode fe x.ctx.sort x.hi x.cs x.outs)

def frameSortsKC (mode : ConLeche.CheckMode) (nd : Nat) : Contract (IArgs T FS) :=
  ibEC T (fsSig nd) (fun x fe => @nestFrameSorts RState T.I mode fe x.ctx.sort x.hi x.cs x.outs) (fun _ => True)
    (fun a _ _ x' => x'.env = a.x.env)

end Contracts

end ConLecheX86.Prove.F11.Nest
