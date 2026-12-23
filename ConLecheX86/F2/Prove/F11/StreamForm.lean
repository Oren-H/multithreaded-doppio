import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.Prove.F11.StreamRec
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.M4b.Arm
import ConLecheX86.M3k.Core
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.StreamForm

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (KnotWords HH HH.regs resB fuelTop LiveE resOH)

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

/-! ## M4b's context on the knot's state -/

theorem indCtxK_model (L : Lim2) (mkB : EnvV → Bodies) (Kc : ColdI (knotCoreF2 L mkB)) :
    indCtxK (theKnot L mkB) (Arms.checkConstantValAt (knotCoreF2 L mkB) Kc) false =
      Arms.indCtx (knotCoreF2 L mkB) Kc :=
  rfl

/-! ## `rmC` with cells consumed and handed back -/

variable (V : KView)

section Forms

variable [XHost]

/-- **`rmC` with cells consumed and handed back** (the same fields otherwise). -/
def rmCO {α β : Type} (sig : ConLecheX86.Prove.F11.KSigO α β) (m : α → EnvV → Bool → RM β) (n : Nat) : Contract (KArgs V α) where
  pre a t := (rmC V sig.toKSig m n).pre a t ∗ sig.inc a.a
  args a t := (rmC V sig.toKSig m n).args a t
  post a t s := ∃∗ v : β, ∃∗ σ' : RState, ∃∗ x' : KImg V, ∃∗ φ' : Nat,
    ⌜m a.a a.fe a.e a.σ = .ok (v, σ') ∧ sig.res v σ' s ∧ KRep V a.fe x' σ' ∧ KGeom V a.x x' ∧
      a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img⌝ ∗
    ((KCells V a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗ sig.xcells a.a ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ sig.outc a.a v s)
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc a t := (rmC V sig.toKSig m n).acc a t ∧ sig.incAcc a.a

end Forms

/-! ## The records the stream checks read, in the chunks -/

/-! ## The callees -/

section Callees

variable [XHost] (T : TierI)

/-- **`ib_stream_closed(rdi s, rsi g)`**: M4b's `streamClosed`. -/
def closedK (nd : Nat) : Contract (KArgs T.V HH) :=
  rmC T.V { regs := HH.regs, res := resB, need := nd } (fun x _ _ => @streamClosed RState T.I x.a x.b) fuelTop

/-! ### F11 functions, in `ibC` -/

/-- **`ib_mentions_const(rdi n, rsi e)`**: M4b's `mentionsConstGoSh n ∅ coreWalkFuel e`'s
answer. Called only on a path that then gives up (the sorryAx class of `unresolvedConstsError`). `n < 2^32`: the
code compares only the low 32 bits of `n` (`movl %edi, (%rsp)`), the model the whole `Nat`. -/
def mentionsConstIC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.NE) :=
  ibC T { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec.toNat = x.e ∧
            LiveE σ.store x.e ∧ x.n < 2 ^ 32,
          res := resB, need := nd }
    (fun x _ => do
      let p ← @mentionsConstGoSh RState T.I x.n ∅ coreWalkFuel x.e
      pure p.1)

def stripPisBodyIC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.NE) :=
  ibC T { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec.toNat = x.e ∧
            LiveE σ.store x.e,
          res := resOH, need := nd }
    (fun x _ => do
      let r ← @stripPis RState T.I x.n x.e
      pure (r.map (·.2)))

/-- **`ib_strip_lams_body(rdi k, rsi e)`**: the body of M4b's `stripLams k e`, `0` for
none. -/
def stripLamsBodyIC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.NE) :=
  ibC T { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec.toNat = x.e ∧
            LiveE σ.store x.e,
          res := resOH, need := nd }
    (fun x _ => do
      let r ← @stripLams RState T.I x.n x.e
      pure (r.map (·.2)))

/-- **`ib_rule_binds(rdi rP, rsi nfields, rdx rhs)`**: M4b's `ruleBinds rP r`.
`rP, nfields < 2^32`: the code adds them mod 2^64 (`addq %rsi, %rdi`), the model in `Nat`. -/
def ruleBindsIC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.RB) :=
  ibC T { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.rP ∧ t.regs.rsi.toBitVec.toNat = x.r.nfields ∧
            t.regs.rdx.toBitVec.toNat = x.r.rhs ∧ LiveE σ.store x.r.rhs ∧ x.rP < 2 ^ 32 ∧ x.r.nfields < 2 ^ 32,
          res := ConLecheX86.Prove.F11.resU, need := nd }
    (fun x _ => @ruleBinds RState T.I x.rP x.r)

def openPisIC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.OpA) :=
  ibC T { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec.toNat = x.e ∧
            t.regs.rdx.toBitVec.toNat = x.i ∧ LiveE σ.store x.e,
          res := ConLecheX86.Prove.F11.resOpen, need := nd,
          out := fun x v s rt rt' => match v with
            | none => memRegion rt (rt'.toNat - rt.toNat)
            | some (fvs, _) => ⌜fvs.length = x.n⌝ ∗ ConLecheX86.Prove.F11.RoomWith rt rt' s.regs.rdx.toBitVec (4 * fvs.length)
                (IbList s.regs.rdx.toBitVec (fvs.map (BitVec.ofNat 32))) }
    (fun x _ => @openPisAtFvarsFF2 RState T.I x.n x.e x.i)

/-- **`ib_aux_rule_fire(rdi M, rsi rP)`**: M4b's `auxRuleFire M rP`; `rax` the FIRE
record, made in the room. `FR st R m M rP`: what it reads of its class. -/
def auxFireIC (FR : Store → ConLecheX86.Prove.F11.RO → BitVec 64 → TargetMajor → Nat → Prop) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.FireArgs) :=
  ibC T { regs := fun σ x t => t.regs.rdi.toBitVec = x.m ∧ t.regs.rsi.toBitVec.toNat = x.rP ∧
            FR σ.store x.R x.m x.M x.rP,
          res := fun _ _ _ => True, need := nd,
          xcells := fun x => ConLecheX86.Prove.F11.ROCells x.R, xacc := fun x => ConLecheX86.Prove.F11.ROAcc x.R,
          out := fun _ v s rt rt' => ConLecheX86.Prove.F11.RoomWith rt rt' s.regs.rax.toBitVec (ConLecheX86.Prove.F11.fireBytes v)
            (∃∗ fw : List (BitVec 64), ⌜ConLecheX86.Prove.F11.FireAt v fw⌝ ∗ (s.regs.rax.toBitVec ↦₆₄* fw)) }
    (fun x _ => @auxRuleFireF2 RState T.I x.M x.rP)

end Callees

/-! ## The model of `ib_stream_pre` -/

section PreModel

variable {σ : Type} [IndCtx σ]

/-- **The test `recTyCheck` and `ruleAgree` both open with**: closed, at the level
parameters `lps`, resolving. `w` is the place the unresolved-constant message names (the messages differ, the
exits do not: `fail` keeps only the class). -/
noncomputable def streamPre (w : String) (fe : EnvV) (lps : List Handle) (s g : Handle) : AM σ Unit := do
  unless ← streamClosed s g do
    fail (.invalid "")
  unless ← allLevelParamsDefined lps s do
    fail (.invalid "")
  unless ← constsResolveFFastF2 fe s do
    fail (← unresolvedConstsErrorF2 w s)

end PreModel

/-! ## The stream checks, in `ibC` -/

section Own

variable [XHost] (T : TierI)

/-- **`ib_stream_pre(rdi L, rsi s, rdx g)`**: `streamPre`. -/
noncomputable def streamPreIC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.PreArgs) :=
  ibC T { regs := ConLecheX86.Prove.F11.PreArgs.regs, res := ConLecheX86.Prove.F11.resU, xcells := fun x => ConLecheX86.Prove.F11.ROCells x.R, xacc := fun x => ConLecheX86.Prove.F11.ROAcc x.R,
          need := nd }
    (fun x fe => @streamPre RState T.I x.w fe x.lps x.s x.g)

/-- **`ib_rule_agree(rdi L, rsi s, rdx g)`**: M4b's `ruleAgree`. -/
def ruleAgreeIC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.PreArgs) :=
  ibC T { regs := ConLecheX86.Prove.F11.PreArgs.regs, res := ConLecheX86.Prove.F11.resU, xcells := fun x => ConLecheX86.Prove.F11.ROCells x.R, xacc := fun x => ConLecheX86.Prove.F11.ROAcc x.R,
          need := nd }
    (fun x fe => @ruleAgreeF2 RState T.I x.mode fe x.lps x.s x.g)

/-- **`ib_rec_ty_check(rdi L, rsi n, rdx s, rcx g)`**: M4b's `recTyCheck`. -/
def recTyIC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.RecTyArgs) :=
  ibC T { regs := ConLecheX86.Prove.F11.RecTyArgs.regs, res := ConLecheX86.Prove.F11.resU, xcells := fun x => ConLecheX86.Prove.F11.ROCells x.R, xacc := fun x => ConLecheX86.Prove.F11.ROAcc x.R,
          need := nd }
    (fun x fe => @recTyCheckF2 RState T.I x.mode fe x.lps x.n x.s x.g)

def rulesCheckIC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.RulesArgs) :=
  ibC T { regs := ConLecheX86.Prove.F11.RulesArgs.regs, res := ConLecheX86.Prove.F11.resU, xcells := fun x => ConLecheX86.Prove.F11.ROCells x.R, xacc := fun x => ConLecheX86.Prove.F11.ROAcc x.R,
          need := nd }
    (fun x fe => @streamRulesCheckF2 RState T.I x.mode fe x.g.1.levelParams x.rc.rP x.rc.rules x.g.2.2)

variable (FR : Store → RO → BitVec 64 → TargetMajor → Nat → Prop)

/-- **`ib_stream_nested_ok(rdi RS, rsi TMAJ)`**: M4b's `generatedFire` then `streamNestedOk`. -/
def nestedOkIC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.NestedArgs) :=
  ibC T { regs := ConLecheX86.Prove.F11.NestedArgs.regs FR, res := resB, xcells := fun x => ConLecheX86.Prove.F11.ROCells x.R, xacc := fun x => ConLecheX86.Prove.F11.ROAcc x.R,
          need := nd }
    (fun x _ => (do
      let f ← @generatedFireF2 RState T.I x.M x.rc.rP
      @streamNestedOkF2 RState T.I x.rc.cvR.type x.rc.mI x.rc.rP f : RM Bool))

/-- **`ib_stream_recs_check(rdi SHAPE, rsi OUT)`**: M4b's `streamRecsCheck`. -/
def recsCheckIC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.RecsArgs) :=
  ibC T { regs := ConLecheX86.Prove.F11.RecsArgs.regs FR, res := ConLecheX86.Prove.F11.resU, xcells := fun x => ConLecheX86.Prove.F11.ROCells x.R, xacc := fun x => ConLecheX86.Prove.F11.ROAcc x.R,
          need := nd }
    (fun x fe => @streamRecsCheckF2 RState T.I x.mode fe x.rcs x.gs)

end Own

end ConLecheX86.F2.Prove.F11
