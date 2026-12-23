import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F11.StreamRec
import ConLecheX86.Prove.F11.View
import ConLecheX86.M4b.Arm
import ConLecheX86.M3k.Core
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.KCallees

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11

/-! ## M4b's context on the knot's state -/

theorem indCtxK_model (mkB : EnvV → Bodies) (Kc : ColdI (knotCore mkB)) :
    indCtxK (theKnot mkB) (Arms.checkConstantValAt (knotCore mkB) Kc) false = Arms.indCtx (knotCore mkB) Kc :=
  rfl

/-! ## `rmC` with cells consumed and handed back -/

/-- The signature of an `rmCO` function: `rmC`'s, the cells it consumes (`inc`, with their access facts) and the
cells it hands back at its answer and return state (`outc`). -/
structure KSigO (α β : Type) extends KSig α β where
  inc : α → SepProp := fun _ => emp
  incAcc : α → Prop := fun _ => True
  outc : α → β → MachineData → SepProp := fun _ _ _ => emp

variable (V : KView)

section Forms

variable [XHost]

/-- **`rmC` with cells consumed and handed back** (the same fields otherwise). -/
def rmCO {α β : Type} (sig : KSigO α β) (m : α → EnvV → Bool → RM β) (n : Nat) : Contract (KArgs V α) where
  pre a t := (rmC V sig.toKSig m n).pre a t ∗ sig.inc a.a
  args a t := (rmC V sig.toKSig m n).args a t
  post a t s := ∃∗ v : β, ∃∗ σ' : RState, ∃∗ x' : KImg V, ∃∗ φ' : Nat,
    ⌜m a.a a.fe a.e a.σ = .ok (v, σ') ∧ sig.res v σ' s ∧ KRep V a.fe x' σ' ∧ KGeom V a.x x' ∧
      a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ⌝ ∗
    ((KCells V a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗ sig.xcells a.a ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ sig.outc a.a v s)
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc a t := (rmC V sig.toKSig m n).acc a t ∧ sig.incAcc a.a

end Forms

/-! ## The records the stream checks read, in the chunks -/

/-- A u32 list of handles in the words `w` (no count; a word list rounded up). -/
def U32sAt (hs : List Handle) (w : List (BitVec 64)) : Prop :=
  w.length = (hs.length + 1) / 2 ∧ ∀ j (hj : j < hs.length), (u32At w j).toNat = hs[j]

/-- **An RS record of `rc` at `a`**, its rules array, in the chunks (R0 `RS_*`, `CREC_*`). -/
def RsIn (R : RO) (a : BitVec 64) (rc : RecShape) : Prop :=
  ∃ e rw, InRO R a e ∧ e.length = rsWords ∧ RsType rc e ∧ RsMI rc e ∧ RsRP rc e ∧ RsNRules rc e ∧ RsIsK rc e ∧
    InRO R (rsRules e) rw ∧ RulesAt rc.rules rw

/-- **A TMAJ record of `M` at `m`**, its CS array, in the chunks (R0 `TMAJ_*`, `CS_*`). -/
def TmIn (R : RO) (m : BitVec 64) (M : TargetMajor) : Prop :=
  ∃ tw cw, InRO R m tw ∧ tw.length = tmWordsS ∧ TmMemberS M tw ∧ TmNCtorsS M tw ∧
    InRO R (tmCtorsS tw) cw ∧ CsAt M.ctors cw

/-- **An OE entry of the generated recursor `g` at `a`** (R0 `OE_*`: name, type, the level-parameter list, the
TMAJ record, the generated rules' right-hand sides as u32, one per constructor), in the chunks. -/
def OeIn (R : RO) (a : BitVec 64) (g : CValH × TargetMajor × List Handle) : Prop :=
  ∃ e rw, InRO R a e ∧ e.length = oeWordsS ∧ OeType g e ∧ LpsIn R (oeLps e) g.1.levelParams ∧
    TmIn R (oeTmaj e) g.2.1 ∧ InRO R (oeRhss e) rw ∧ U32sAt g.2.2 rw ∧ g.2.2.length = g.2.1.ctors.length

def RecsIn (R : RO) (sh o : BitVec 64) (rcs : List RecShape) (gs : List (CValH × TargetMajor × List Handle)) :
    Prop :=
  ∃ shw ow, InRO R sh shw ∧ shw.length = 9 ∧ (lo32 shw 1).toNat = rcs.length ∧
    (∀ j (hj : j < rcs.length), RsIn R (shw.getD 8 0#64 + BitVec.ofNat 64 (48 * j)) rcs[j]) ∧
    InRO R o ow ∧ ow.length = 1 + 4 * gs.length ∧ (ow.getD 0 0#64).toNat = gs.length ∧
    ∀ j (hj : j < gs.length), OeIn R (o + BitVec.ofNat 64 (8 + 32 * j)) gs[j]

def RcLive (st : Store) (rc : RecShape) : Prop :=
  LiveE st rc.cvR.type ∧ ∀ r ∈ rc.rules, LiveE st r.rhs

/-- The generated recursor's type and right-hand sides are live nodes. -/
def GLive (st : Store) (g : CValH × TargetMajor × List Handle) : Prop :=
  LiveE st g.1.type ∧ ∀ h ∈ g.2.2, LiveE st h

theorem decNs_isSome_ext {st st' : Store} (hx : st.Ext st') :
    ∀ {hs : List Handle}, (st.decNs hs).isSome → (st'.decNs hs).isSome
  | [], _ => by simp [Store.decNs]
  | a :: as, h => by
    simp only [Store.decNs, List.mapM_cons] at h ⊢
    cases ha : st.decodeN a with
    | none => simp [ha] at h
    | some A =>
      cases has : as.mapM st.decodeN with
      | none => simp [ha, has] at h
      | some As =>
        have h2 : (st'.decNs as).isSome := decNs_isSome_ext hx (hs := as) (by simp [Store.decNs, has])
        simp only [Store.decNs] at h2
        obtain ⟨As', hAs'⟩ := Option.isSome_iff_exists.1 h2
        simp [ConLecheX86.Link.decodeN_ext hx ha, hAs']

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
def mentionsConstIC (nd : Nat) : Contract (IArgs T NE) :=
  ibC T { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec.toNat = x.e ∧
            LiveE σ.store x.e ∧ x.n < 2 ^ 32,
          res := resB, need := nd }
    (fun x _ => do
      let p ← @mentionsConstGoSh RState T.I x.n ∅ coreWalkFuel x.e
      pure p.1)

def stripPisBodyIC (nd : Nat) : Contract (IArgs T NE) :=
  ibC T { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec.toNat = x.e ∧
            LiveE σ.store x.e,
          res := resOH, need := nd }
    (fun x _ => do
      let r ← @stripPis RState T.I x.n x.e
      pure (r.map (·.2)))

/-- **`ib_strip_lams_body(rdi k, rsi e)`**: the body of M4b's `stripLams k e`, `0` for
none. -/
def stripLamsBodyIC (nd : Nat) : Contract (IArgs T NE) :=
  ibC T { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec.toNat = x.e ∧
            LiveE σ.store x.e,
          res := resOH, need := nd }
    (fun x _ => do
      let r ← @stripLams RState T.I x.n x.e
      pure (r.map (·.2)))

/-- The arguments of `ib_rule_binds(rdi rP, rsi nfields, rdx rhs)`: the rule prefix and the stored rule. -/
structure RB where
  rP : Nat
  r : RecRuleH

/-- **`ib_rule_binds(rdi rP, rsi nfields, rdx rhs)`**: M4b's `ruleBinds rP r`.
`rP, nfields < 2^32`: the code adds them mod 2^64 (`addq %rsi, %rdi`), the model in `Nat`. -/
def ruleBindsIC (nd : Nat) : Contract (IArgs T RB) :=
  ibC T { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.rP ∧ t.regs.rsi.toBitVec.toNat = x.r.nfields ∧
            t.regs.rdx.toBitVec.toNat = x.r.rhs ∧ LiveE σ.store x.r.rhs ∧ x.rP < 2 ^ 32 ∧ x.r.nfields < 2 ^ 32,
          res := resU, need := nd }
    (fun x _ => @ruleBinds RState T.I x.rP x.r)

def resOpen (v : Option (List Handle × Handle)) (σ' : RState) (s : MachineData) : Prop :=
  match v with
  | none => s.regs.rax.toBitVec.toNat = 0
  | some (fvs, r) => s.regs.rax.toBitVec.toNat = r ∧ LiveE σ'.store r ∧
      ∀ f ∈ fvs, ∃ i ty, σ'.store.viewE? f = some (.fvar i ty) ∧ LiveE σ'.store ty

/-- The room bytes `[rt, rt')` with a record of `n` bytes at `r` inside them, the rest any. -/
def RoomWith (rt rt' r : BitVec 64) (n : Nat) (rec : SepProp) : SepProp :=
  ⌜rt.toNat ≤ r.toNat ∧ r.toNat + n ≤ rt'.toNat⌝ ∗
    (memRegion rt (r.toNat - rt.toNat) ∗ rec ∗ memRegion (r + BitVec.ofNat 64 n) (rt'.toNat - (r.toNat + n)))

/-- `ib_open_pis(rdi n, rsi e, rdx i)`'s arguments. -/
structure OpA where
  n : Nat
  e : Handle
  i : Nat

def openPisIC (nd : Nat) : Contract (IArgs T OpA) :=
  ibC T { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec.toNat = x.e ∧
            t.regs.rdx.toBitVec.toNat = x.i ∧ LiveE σ.store x.e,
          res := resOpen, need := nd,
          out := fun x v s rt rt' => match v with
            | none => memRegion rt (rt'.toNat - rt.toNat)
            | some (fvs, _) => ⌜fvs.length = x.n⌝ ∗ RoomWith rt rt' s.regs.rdx.toBitVec (4 * fvs.length)
                (IbList s.regs.rdx.toBitVec (fvs.map (BitVec.ofNat 32))) }
    (fun x _ => @openPisAtFvarsF RState T.I x.n x.e x.i)

/-- **The FIRE record** of `.nested lvls pins` in the words `fw`: word 0 =
`CREC_FIRE_NESTED | nlev << 32`, the `nlev` level handles as u32 from byte 8, then at byte `8 + 4 round2(nlev)` the
u32 count `nPc` and the `nPc` pins. -/
def FireAt (f : RecRuleFireH) (fw : List (BitVec 64)) : Prop :=
  match f with
  | .nested lvls pins =>
    let q := 2 + 2 * ((lvls.length + 1) / 2)
    lo32 fw 0 = 1#32 ∧ (hi32 fw 0).toNat = lvls.length ∧
      (∀ j (hj : j < lvls.length), (u32At fw (2 + j)).toNat = lvls[j]) ∧
      (u32At fw q).toNat = pins.length ∧ (∀ j (hj : j < pins.length), (u32At fw (q + 1 + j)).toNat = pins[j]) ∧
      fw.length = (q + 1 + pins.length + 1) / 2
  | _ => False

/-- The ghost of `ib_aux_rule_fire(rdi M, rsi rP)`: the chunks its class's records lie in, the class (its TMAJ
record at `m`) and `rP`. -/
structure FireArgs where
  R : RO
  M : TargetMajor
  m : BitVec 64
  rP : Nat

def fireBytes : RecRuleFireH → Nat
  | .nested lvls pins => 8 * ((2 + 2 * ((lvls.length + 1) / 2) + 1 + pins.length + 1) / 2)
  | _ => 0

/-- **`ib_aux_rule_fire(rdi M, rsi rP)`**: M4b's `auxRuleFire M rP`; `rax` the FIRE
record, made in the room. `FR st R m M rP`: what it reads of its class. -/
def auxFireIC (FR : Store → RO → BitVec 64 → TargetMajor → Nat → Prop) (nd : Nat) : Contract (IArgs T FireArgs) :=
  ibC T { regs := fun σ x t => t.regs.rdi.toBitVec = x.m ∧ t.regs.rsi.toBitVec.toNat = x.rP ∧
            FR σ.store x.R x.m x.M x.rP,
          res := fun _ _ _ => True, need := nd,
          xcells := fun x => ROCells x.R, xacc := fun x => ROAcc x.R,
          out := fun _ v s rt rt' => RoomWith rt rt' s.regs.rax.toBitVec (fireBytes v)
            (∃∗ fw : List (BitVec 64), ⌜FireAt v fw⌝ ∗ (s.regs.rax.toBitVec ↦₆₄* fw)) }
    (fun x _ => @auxRuleFire RState T.I x.M x.rP)

end Callees

/-! ## The model of `ib_stream_pre` -/

section PreModel

variable {σ : Type} [IndCtx σ]

/-- **The test `recTyCheck` and `ruleAgree` both open with**: closed, at the level
parameters `lps`, resolving. `w` is the place the unresolved-constant message names (the messages differ, the
exits do not: `fail` keeps only the class). -/
def streamPre (w : String) (fe : EnvV) (lps : List Handle) (s g : Handle) : AM σ Unit := do
  unless ← streamClosed s g do
    fail (.invalid "")
  unless ← allLevelParamsDefined lps s do
    fail (.invalid "")
  unless ← constsResolveFFast fe s do
    fail (← unresolvedConstsError w s)

end PreModel

/-! ## The stream checks, in `ibC` -/

section Own

variable [XHost] (T : TierI)

/-- The ghost of `ib_stream_pre(rdi L, rsi s, rdx g)` and `ib_rule_agree` (same registers): the chunks, the check
mode, the place the unresolved-constant message names (`streamPre`), the level-parameter list and the two terms. -/
structure PreArgs where
  R : RO
  mode : ConLeche.CheckMode
  w : String
  L : BitVec 64
  lps : List Handle
  s : Handle
  g : Handle

/-- The last conjunct: the level-parameter list decodes to names; `streamPre` and `ruleAgree` run
`allLevelParamsDefined lps s`, which reads it with `readNameM` and fails on a non-name (the text only compares handles),
so both contracts were false of the code at a list with a non-name entry. -/
def PreArgs.regs (σ : RState) (x : PreArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.L ∧ t.regs.rsi.toBitVec.toNat = x.s ∧ t.regs.rdx.toBitVec.toNat = x.g ∧
    LiveE σ.store x.s ∧ LiveE σ.store x.g ∧ LpsIn x.R x.L x.lps ∧ (σ.store.decNs x.lps).isSome

/-- **`ib_stream_pre(rdi L, rsi s, rdx g)`**: `streamPre`. -/
def streamPreIC (nd : Nat) : Contract (IArgs T PreArgs) :=
  ibC T { regs := PreArgs.regs, res := resU, xcells := fun x => ROCells x.R, xacc := fun x => ROAcc x.R,
          need := nd }
    (fun x fe => @streamPre RState T.I x.w fe x.lps x.s x.g)

/-- **`ib_rule_agree(rdi L, rsi s, rdx g)`**: M4b's `ruleAgree`. -/
def ruleAgreeIC (nd : Nat) : Contract (IArgs T PreArgs) :=
  ibC T { regs := PreArgs.regs, res := resU, xcells := fun x => ROCells x.R, xacc := fun x => ROAcc x.R,
          need := nd }
    (fun x fe => @ruleAgree RState T.I x.mode fe x.lps x.s x.g)

/-- The ghost of `ib_rec_ty_check(rdi L, rsi n, rdx s, rcx g)`. -/
structure RecTyArgs where
  R : RO
  mode : ConLeche.CheckMode
  L : BitVec 64
  lps : List Handle
  n : Nat
  s : Handle
  g : Handle

/-- The last conjunct: the level-parameter list decodes to names (`recTyCheck` runs
`allLevelParamsDefined lps s`, as `PreArgs.regs` says). -/
def RecTyArgs.regs (σ : RState) (x : RecTyArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.L ∧ t.regs.rsi.toBitVec.toNat = x.n ∧ t.regs.rdx.toBitVec.toNat = x.s ∧
    t.regs.rcx.toBitVec.toNat = x.g ∧ LiveE σ.store x.s ∧ LiveE σ.store x.g ∧ LpsIn x.R x.L x.lps ∧
    (σ.store.decNs x.lps).isSome

/-- **`ib_rec_ty_check(rdi L, rsi n, rdx s, rcx g)`**: M4b's `recTyCheck`. -/
def recTyIC (nd : Nat) : Contract (IArgs T RecTyArgs) :=
  ibC T { regs := RecTyArgs.regs, res := resU, xcells := fun x => ROCells x.R, xacc := fun x => ROAcc x.R,
          need := nd }
    (fun x fe => @recTyCheck RState T.I x.mode fe x.lps x.n x.s x.g)

/-- The ghost of `ib_stream_rules_check(rdi OE, rsi RS)`. -/
structure RulesArgs where
  R : RO
  mode : ConLeche.CheckMode
  oe : BitVec 64
  rs : BitVec 64
  rc : RecShape
  g : CValH × TargetMajor × List Handle

/-- The last conjunct: the generated recursor's level-parameter list decodes to names
(`streamRulesCheck` calls `ruleAgree` at it, see `PreArgs.regs`). -/
def RulesArgs.regs (σ : RState) (x : RulesArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.oe ∧ t.regs.rsi.toBitVec = x.rs ∧ OeIn x.R x.oe x.g ∧ RsIn x.R x.rs x.rc ∧
    RcLive σ.store x.rc ∧ GLive σ.store x.g ∧ (σ.store.decNs x.g.1.levelParams).isSome

def rulesCheckIC (nd : Nat) : Contract (IArgs T RulesArgs) :=
  ibC T { regs := RulesArgs.regs, res := resU, xcells := fun x => ROCells x.R, xacc := fun x => ROAcc x.R,
          need := nd }
    (fun x fe => @streamRulesCheck RState T.I x.mode fe x.g.1.levelParams x.rc.rP x.rc.rules x.g.2.2)

/-- The ghost of `ib_stream_nested_ok(rdi RS, rsi TMAJ)`. -/
structure NestedArgs where
  R : RO
  rs : BitVec 64
  m : BitVec 64
  rc : RecShape
  M : TargetMajor

variable (FR : Store → RO → BitVec 64 → TargetMajor → Nat → Prop)

def NestedArgs.regs (σ : RState) (x : NestedArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.rs ∧ t.regs.rsi.toBitVec = x.m ∧ RsIn x.R x.rs x.rc ∧ TmIn x.R x.m x.M ∧
    FR σ.store x.R x.m x.M x.rc.rP ∧ RcLive σ.store x.rc

/-- **`ib_stream_nested_ok(rdi RS, rsi TMAJ)`**: M4b's `generatedFire` then `streamNestedOk`. -/
def nestedOkIC (nd : Nat) : Contract (IArgs T NestedArgs) :=
  ibC T { regs := NestedArgs.regs FR, res := resB, xcells := fun x => ROCells x.R, xacc := fun x => ROAcc x.R,
          need := nd }
    (fun x _ => (do
      let f ← @generatedFire RState T.I x.M x.rc.rP
      @streamNestedOk RState T.I x.rc.cvR.type x.rc.mI x.rc.rP f : RM Bool))

/-- The ghost of `ib_stream_recs_check(rdi SHAPE, rsi OUT)`. -/
structure RecsArgs where
  R : RO
  mode : ConLeche.CheckMode
  sh : BitVec 64
  o : BitVec 64
  rcs : List RecShape
  gs : List (CValH × TargetMajor × List Handle)

def RecsArgs.regs (σ : RState) (x : RecsArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.sh ∧ t.regs.rsi.toBitVec = x.o ∧ RecsIn x.R x.sh x.o x.rcs x.gs ∧
    (∀ rc ∈ x.rcs, RcLive σ.store rc) ∧ (∀ g ∈ x.gs, GLive σ.store g) ∧
    (∀ g ∈ x.gs, (σ.store.decNs g.1.levelParams).isSome) ∧
    ∀ j (hj : j < x.rcs.length) (hg : j < x.gs.length) (e : List (BitVec 64)),
      InRO x.R (x.o + BitVec.ofNat 64 (8 + 32 * j)) e → e.length = oeWordsS →
      FR σ.store x.R (oeTmaj e) x.gs[j].2.1 x.rcs[j].rP

/-- **`ib_stream_recs_check(rdi SHAPE, rsi OUT)`**: M4b's `streamRecsCheck`. -/
def recsCheckIC (nd : Nat) : Contract (IArgs T RecsArgs) :=
  ibC T { regs := RecsArgs.regs FR, res := resU, xcells := fun x => ROCells x.R, xacc := fun x => ROAcc x.R,
          need := nd }
    (fun x fe => @streamRecsCheck RState T.I x.mode fe x.rcs x.gs)

end Own

end ConLecheX86.Prove.F11
