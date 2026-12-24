import ConLecheX86.Hand.Prove.F7.ProjLazyC
import ConLecheX86.Hand.Prove.F7.ProjLazySeenC
import ConLecheX86.Hand.Prove.F7.AsksC
import ConLecheX86.Hand.Prove.F7.ProjLazyCode
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Gen.OpenIf
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.Hand.Prove.F7.ProjLazy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

open ConLecheX86.Hand.Model.ProjLazy
open ConLecheX86.F2.Prove.F7.InstLr (lrH)

noncomputable section

/-! ## The parts of the model -/

section Parts

variable (L : Lim2) (fe : EnvV) (eager : Bool) (sn : Handle) (i : Nat) (pe : Handle)

/-- From the walk on, `args` the arguments of `pe`: at the answer 0 the field `f` instantiated; at the answer 1 the
body `b` instantiated (`e'`), put into the `whnf` memo at `pe`, then `reduceProjCoreH` on `e'`. -/
def plWalk (na : Nat) (b f a : Nat) (args : Array Handle) : RM (Option Handle) :=
  if a = 0 then do
    let r ← askRangeHF2 f args 0 na
    pure (some r)
  else do
    let e' ← askRangeHF2 b args 0 na
    putUMF2 L fe eager .whnf pe e'
    reduceProjCoreHF2 fe sn i e'

/-- Behind the walk, `r` its answer: at the answer 0 the field; at the answer 1 `r` is put into the `whnf` memo at `pe`, then `reduceProjCoreH` on it. -/
def plAfter (a r : Nat) : RM (Option Handle) :=
  if a = 0 then pure (some r)
  else do
    putUMF2 L fe eager .whnf pe r
    reduceProjCoreHF2 fe sn i r

/-- From the answer `a` (0 or 1) of `kr_x_seen` on: the arguments of `pe`, then the walk. -/
def plArgs (na : Nat) (b f a : Nat) : RM (Option Handle) := do
  let args ← Red.appArgsArr pe
  plWalk L fe eager sn i pe na b f a args

/-- From the levels on, at the answer `a` (0 or 1): the body `b` and the field `f` at the levels of the constant `h`, as `a` wants
them, then the arguments and the walk. -/
def plParts (h na : Nat) (b f a : Nat) : RM (Option Handle) := do
  match ← partsAtHF2 fe h na a b f with
  | none => pure none
  | some (b', f') => plArgs L fe eager sn i pe na b' f' a

/-- From the second peel on (the answer 1, no value kept): `n` more lambdas of `t`, then the arguments and the walk. -/
def plPeel2 (na n : Nat) (f : Nat) (t : Handle) : RM (Option Handle) := do
  match ← peelLamsH n t with
  | some b' => plArgs L fe eager sn i pe na b' f 1
  | none => pure none

/-- No argument: the field `f` at the levels of the constant `h`. -/
def plClosed (h f : Nat) : RM (Option Handle) := do
  let f' ← atLevelsHF2 fe h f
  pure (some f')

/-- The one walk on the arguments `args`: `inst_lr` gives the field `f` at the levels of the constant `h` with the arguments put in. -/
def plOneW (h f : Nat) (args : Array Handle) : RM (Option Handle) := do
  let r ← asks (lrH fe h f args)
  pure (some r)

/-- The arguments of `pe`, then the one walk. -/
def plOne (h f : Nat) : RM (Option Handle) := do
  let args ← Red.appArgsArr pe
  plOneW fe h f args

/-- The walk by the word that `proj_lazy` keeps: 0, the two walks' second one (`plWalk`); else the constant node `w`, the one walk. -/
def plWalkO (na : Nat) (b f a w : Nat) (args : Array Handle) : RM (Option Handle) :=
  if w = 0 then plWalk L fe eager sn i pe na b f a args else plOneW fe w f args

/-- The arguments of `pe`, then the walk by the kept word. -/
def plArgsO (na : Nat) (b f a w : Nat) : RM (Option Handle) := do
  let args ← Red.appArgsArr pe
  plWalkO L fe eager sn i pe na b f a w args

/-- The answer 0 and no value kept: the one walk where the constant's name has a link and the field's stored range is known; else the field at the levels, then the
arguments and the walk. -/
def plLvf (h na : Nat) (b f : Nat) : RM (Option Handle) := do
  if ← oneWalkH fe h f then plOne fe pe h f
  else asks (constInstHF2 fe h f) >>= fun f1 => plArgs L fe eager sn i pe na b f1 0

/-- From `kr_x_seen` on: an answer above 1 gives none. -/
def plSeen (h na : Nat) (b f : Nat) : RM (Option Handle) := do
  let a ← askSeenH pe
  if 1 < a then pure none
  else if a = 0 && (← oneWalkH fe h f) then plOne fe pe h f
  else plParts L fe eager sn i pe h na b f a

/-- From the head test of the body `b` on (`f` the field `reduce_proj` answered). -/
def plTail (h na : Nat) (b f : Handle) : RM (Option Handle) := do
  match ← Red.view (← Red.appFn b) with
  | .const kk _ =>
    if M3c.wkIs fe kk .natSuccName ∨ opNameH fe kk then pure none
    else if na = 0 then plClosed fe h f
    else plSeen L fe eager sn i pe h na b f
  | _ => pure none

/-- From the test of the body `b` for a literal over bytes on. -/
def plBody (h na : Nat) (b : Handle) : RM (Option Handle) := do
  match ← Red.view b with
  | .strLit _ => pure none
  | _ =>
    match ← reduceProjCoreHF2 fe sn i b with
    | none => pure none
    | some f => plTail L fe eager sn i pe h na b f

/-- From the peel of `n` more lambdas of `t` on. -/
def plPeel (h na n : Nat) (t : Handle) : RM (Option Handle) := do
  match ← peelLamsH n t with
  | some b => plBody L fe eager sn i pe h na b
  | none => pure none

/-- From `env_find` on: the head `h` is `const c us`, `pe` has `na` arguments. -/
def plDef (h c us na : Nat) : RM (Option Handle) := do
  match ← Red.findC fe c with
  | some (.defnInfo cv y _) =>
    if (← Red.lsLen us) = cv.lps.length then do
      let kv ← probeConstVal h
      plPeel L fe eager sn i pe h na na (kv.getD y)
    else pure none
  | _ => pure none

end Parts

/-! ## The frame and the memory at a cut -/

/-- The word at `b + 24`: no fixed value before the string-literal test, the body after it. -/
def Slot (b : BitVec 64) : Option (BitVec 64) → SepProp
  | none => memRegion (b + 24#64) 8
  | some w => (b + 24#64) ↦₆₄ w

/-- The frame of `proj_lazy` at the body's stack pointer `b` (`t` the entry). -/
def Fr (ra : Int64) (t : MachineData) (b : BitVec 64) (w : Option (BitVec 64)) : SepProp :=
  ((b + 72#64) ↦₆₄ ra.toBitVec) ∗ ((b + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (b + 32#64) 8 ∗ Slot b w ∗
    ((b + 16#64) ↦₆₄ t.regs.rdx.toBitVec) ∗ ((b + 8#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ (b ↦₆₄ t.regs.rcx.toBitVec)

/-- The frame once `kr_x_seen`'s answer is kept: the answer `v` in the low half of the word at `b + 32`, the one walk's constant `u` (or 0) in its high half. -/
def FrA (ra : Int64) (t : MachineData) (b : BitVec 64) (w : Option (BitVec 64)) (v u : BitVec 32) : SepProp :=
  ((b + 72#64) ↦₆₄ ra.toBitVec) ∗ ((b + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((b + 32#64) ↦₃₂ v) ∗ ((b + 36#64) ↦₃₂ u) ∗ Slot b w ∗
    ((b + 16#64) ↦₆₄ t.regs.rdx.toBitVec) ∗ ((b + 8#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ (b ↦₆₄ t.regs.rcx.toBitVec)

/-- The body's slot holding a word is weakened back to a region. -/
theorem fr_weaken (ra : Int64) (t : MachineData) (b w : BitVec 64) : Fr ra t b (some w) ⊢ Fr ra t b none := by
  unfold Fr Slot
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _)))))))

/-- The kept answer is weakened back to the region of its word. -/
theorem fr_ans_weaken (b : BitVec 64) (v : BitVec 32) :
    ((b + 32#64) ↦₃₂ v) ∗ memRegion (b + 36#64) 4 ⊢ memRegion (b + 32#64) 8 := by
  have h := pointsToBytes_memRegion (b + 32#64) (bytesW .W32 v)
  rw [← ptsW_eq] at h
  simp only [bytesW_length, Width.bytes] at h
  have e := memRegion_split (b + 32#64) 4 4 (by decide)
  rw [show b + 32#64 + BitVec.ofNat 64 4 = b + 36#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e
  rw [show (8 : Nat) = 4 + 4 from rfl, e]
  exact sepConj_mono_left h

/-- The two kept words are weakened back to the region of their word. -/
theorem fr_two_weaken (b : BitVec 64) (v u : BitVec 32) :
    ((b + 32#64) ↦₃₂ v) ∗ ((b + 36#64) ↦₃₂ u) ⊢ memRegion (b + 32#64) 8 := by
  have h := pointsToBytes_memRegion (b + 36#64) (bytesW .W32 u)
  rw [← ptsW_eq] at h
  simp only [bytesW_length, Width.bytes] at h
  exact SepProp.entails_trans (sepConj_mono_right h) (fr_ans_weaken b v)

/-- The kept answer and the body's slot are weakened back to regions. -/
theorem frA_weaken (ra : Int64) (t : MachineData) (b : BitVec 64) (w : Option (BitVec 64)) (v u : BitVec 32) :
    FrA ra t b w v u ⊢ Fr ra t b none := by
  have hs : Slot b w ⊢ Slot b none := by
    cases w with
    | none => exact entails_refl _
    | some w => exact pointsTo64_memRegion _ _
  unfold FrA Fr
  refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right ?_))))
  rw [← sepConj_assoc]
  exact sepConj_mono (fr_two_weaken b v u) (sepConj_mono_left hs)

section Region

variable (W : ConLecheX86.F2.Prove.F7.KView) [XHost] (K : EnvV → Nat → Bool → KnotH) (L : Lim2)

/-- The memory at a cut of the body (`b` its stack pointer): the frame, the knot's cells at the image `x1`, the fuel
`φ`, the stack area below the frame, the caller's frame. -/
def Mem (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ : Nat) (w : Option (BitVec 64)) (b : BitVec 64) : SepProp :=
  Fr ra t b w ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x1 ∗ KnotWords x.S x.lim φ x.e ∗
    memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)

/-- `Mem` with the answer `v` of `kr_x_seen` kept at `b + 32` and the one walk's constant `u` at `b + 36`. -/
def MemA (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ : Nat) (w : Option (BitVec 64)) (v u : BitVec 32)
    (b : BitVec 64) : SepProp :=
  FrA ra t b w v u ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x1 ∗ KnotWords x.S x.lim φ x.e ∗
    memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)

/-- The memory at the walk: the spine buffer at `p` (its first `4·na` bytes the arguments `cs`, the rest of no fixed
value), `MemA`'s frame at `p + B`, and the stack area below the buffer. -/
def MemW (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ : Nat) (w : Option (BitVec 64)) (v u : BitVec 32)
    (B : Nat) (cs : List (BitVec 32)) (p : BitVec 64) : SepProp :=
  FrA ra t (p + BitVec.ofNat 64 B) w v u ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x1 ∗
    KnotWords x.S x.lim φ x.e ∗ (ConLecheX86.Prove.Store.pointsToWords32 p cs ∗
      memRegion (p + BitVec.ofNat 64 (4 * cs.length)) (B - 4 * cs.length) ∗
      memRegion x.lo (p.toNat - x.lo.toNat))) ∗ R)

/-- The body's slot holding a word is weakened back to a region in the memory of a cut. -/
theorem Mem.weaken {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL} {R : SepProp} {ra : Int64}
    {t : MachineData} {x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {φ : Nat} {w b : BitVec 64} :
    Mem W x R ra t x1 φ (some w) b ⊢ Mem W x R ra t x1 φ none b :=
  sepConj_mono_left (fr_weaken ra t b w)

/-- The kept answer and the body's slot are weakened back to regions in the memory of a cut. -/
theorem MemA.weaken {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL} {R : SepProp} {ra : Int64}
    {t : MachineData} {x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {φ : Nat} {w : Option (BitVec 64)}
    {v u : BitVec 32} {b : BitVec 64} :
    MemA W x R ra t x1 φ w v u b ⊢ Mem W x R ra t x1 φ none b :=
  sepConj_mono_left (frA_weaken ra t b w v u)

/-- The model of the call. It names neither the knot nor the rank: `proj_lazy` calls nothing of the knot. -/
def Mdl [XHost] (W : ConLecheX86.F2.Prove.F7.KView) (_K : EnvV → Nat → Bool → KnotH) (L : Lim2) (_f : Nat)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) : RM (Option Handle) :=
  projLazyOHF2 L (lrH x.fe) x.fe x.e x.a.sn x.a.i x.a.pe

/-- **The rest `rest`, run from `σ`, gives the call's answer.** -/
def Tie (f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (rest : RM (Option Handle)) (σ : RState) : Prop :=
  ∀ r σ', rest σ = Except.ok (r, σ') → Mdl W K L f x x.σ = .ok (r, σ')

/-- A rest equal to the one tied at the same state is tied. -/
theorem Tie.of_eq {f : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL} {r1 r2 : RM (Option Handle)}
    {σ : RState} (h : Tie W K L f x r1 σ) (he : r1 σ = r2 σ) : Tie W K L f x r2 σ :=
  fun r σ' h2 => h r σ' (he ▸ h2)

/-- A step of the rest run: what is left after it is tied at the state it leaves. -/
theorem Tie.bind {α : Type} {f : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL} {m : RM α}
    {k : α → RM (Option Handle)} {σ σ' : RState} {v : α} (h : Tie W K L f x (m >>= k) σ)
    (hm : m σ = Except.ok (v, σ')) : Tie W K L f x (k v) σ' :=
  fun r σ'' h2 => h r σ'' (ConLecheX86.Link.RM.bind_ok.mpr ⟨v, σ', hm, h2⟩)

/-- A tied answer is the call's answer. -/
theorem Tie.pure {f : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL} {v : Option Handle}
    {σ : RState} (h : Tie W K L f x (Pure.pure v) σ) : Mdl W K L f x x.σ = Except.ok (v, σ) :=
  h v σ rfl

structure G where
  x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)
  σ1 : RState
  φ1 : Nat

/-- The ghost at the entry: nothing changed yet. -/
def G.ent {W : ConLecheX86.F2.Prove.F7.KView} [XHost] (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) : G W := ⟨x.x, x.σ, x.φ⟩

/-- What holds at every cut of the body but the memory and the cut's own registers, with the frame at `b` (`b` 72
bytes below the entry's `rsp`): DF clear, `Kept`, `r14` `r15`, `rbx` = `pe`; the entry's facts (`plC`'s arguments
and access facts at `t`, the guard passed); the image `g.x1` stands for `g.σ1`, reached from the entry's by
calls. -/
def BaseAt (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (t : MachineData) (g : G W)
    (b : BitVec 64) (s : MachineData) : Prop :=
  b + 72#64 = t.regs.rsp.toBitVec ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.rbx.toBitVec.toNat = x.a.pe ∧
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
  (plC W K L npl f).args x t.noMem ∧ (plC W K L npl f).acc x t.noMem ∧
  KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe g.x1 g.σ1 ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x g.x1 ∧ x.σ.store.Ext g.σ1.store ∧
  g.φ1 ≤ x.φ ∧ KPadsKept x.σ.store g.σ1.store x.x.img g.x1.img

/-- `BaseAt` with the frame at the stack pointer. -/
def Base (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (t : MachineData) (g : G W) (s : MachineData) : Prop :=
  BaseAt W K L npl f x t g s.regs.rsp.toBitVec s

/-- The head of `pe`: `h` (`rbp`) is `const c us` at `σ`, `pe` has `na` arguments (`r12`), `h` is `pe` itself when
`na = 0` and `pe`'s spine head otherwise. -/
def Head (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (σ : RState) (h c us na : Nat) (s : MachineData) : Prop :=
  s.regs.rbp.toBitVec.toNat = h ∧ s.regs.r12.toBitVec.toNat = na ∧ σ.store.viewE? h = some (.const c us) ∧
  Red.appFnS σ.store x.a.pe = some h ∧ Red.numArgsS σ.store x.a.pe 0 = some na

/-- The head constant `h`, kept in `rbp` until the levels are put in, at the store of `σ`: a definition of the environment, with as many levels as its names. -/
def HdK (fe : EnvV) (σ : RState) (h : Nat) (s : MachineData) : Prop :=
  s.regs.rbp.toBitVec.toNat = h ∧ ∃ c us, σ.store.viewE? h = some (.const c us) ∧
    ∃ cv y r, fe.findV σ.store c = some (.defnInfo cv y r) ∧ σ.store.lsLen? us = some cv.lps.length

/-- What `inst_lr` asks of the constant `h`: a constant of the table with as many levels as names. -/
def OneOK (fe : EnvV) (σ : RState) (h : Nat) : Prop :=
  ∃ n us usL c, σ.store.viewE? h = some (.const n us) ∧ σ.store.viewLs? us = some usL ∧ fe.base.findH σ.store n = some c ∧ usL.length = c.cv.lps.length

/-- The word that chooses the walk: 0, or the constant node of the one walk, which is taken at the answer 0 alone. -/
def Kw (fe : EnvV) (σ : RState) (a w : Nat) : Prop := w < 2 ^ 32 ∧ (w ≠ 0 → a = 0 ∧ OneOK fe σ w)

theorem Kw.zero {fe : EnvV} {σ : RState} {a : Nat} : Kw fe σ a 0 := ⟨by decide, fun h => absurd rfl h⟩

/-- The cuts. After the probe (`app`, `k1`, `dfn`, `dfk`) the model state is the entry's (the probe reads only)
and the image and fuel are the probe's (`x1`, `φ1`). -/
inductive Cut
  | entry
  | probe
  | app (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ1 : Nat)
  | k1 (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ1 : Nat) (h c us : Nat)
  | dfn (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ1 : Nat) (h c us na : Nat)
  | dfk (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (h c us na φc : Nat) (ci : CInfoH)
  | peel (g : G W) (h na j tt : Nat)
  | peel_l (g : G W) (h na j tt : Nat)
  | body (g : G W) (h na b : Nat)
  | khead (g : G W) (h na b f kh : Nat)
  | kok (g : G W) (h na b f : Nat)
  | lvf (g : G W) (h na b f : Nat)
  | lvtwo (g : G W) (h na b f : Nat)
  | whole (g : G W) (h na b f : Nat)
  | peel2 (g : G W) (na b f j tt : Nat)
  | lvk (g : G W) (na b f a w : Nat)
  | buf (g : G W) (na b f a w : Nat)
  | walk (g : G W) (na b f a w : Nat) (args : List Handle)
  | walked (g : G W) (na b a r : Nat) (u : BitVec 32) (args : List Handle)
  | closed (g : G W) (h f : Nat)
  | clk (g : G W) (f : Nat)
  | none_ (g : G W)
  | ret (g : G W) (v : Option Handle)

/-- The cut table of `proj_lazy`. Measures: the entry, `probe`, `app`, `k1` above every other; `dfn` above `dfk` above
every `peel`; `peel` and `peel_l` by the lambdas left, `peel` above `peel_l` at the same count; then `body` > `khead` >
`kok`, above every later cut (the argument count is below `2 ^ 32`); then `whole` > `peel2` (by the lambdas left) > `lvf` > `lvtwo` > `lvk` >
`buf` > `walk` > `walked` > `closed` > `clk` > `none_` > `ret`. The peel loop counts down: `rsi` holds the number of lambdas
left, `na - j` after `j` lambdas peeled; `proj_lazy__peel` tests it once for zero, the loop's head
`proj_lazy__peel_l` is entered with at least one lambda left. -/
def cuts (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut W) where
  lab
    | .entry => "proj_lazy"
    | .probe => "proj_lazy__probe"
    | .app .. => "proj_lazy__app"
    | .k1 .. => "proj_lazy__k1"
    | .dfn .. => "proj_lazy__def"
    | .dfk .. => "proj_lazy__ef_b_k"
    | .peel .. => "proj_lazy__peel"
    | .peel_l .. => "proj_lazy__peel_l"
    | .body .. => "proj_lazy__body"
    | .khead .. => "proj_lazy__khead"
    | .kok .. => "proj_lazy__kok"
    | .lvf .. => "proj_lazy__lv_f"
    | .lvtwo .. => "proj_lazy__lv_two"
    | .whole .. => "proj_lazy__whole"
    | .peel2 .. => "proj_lazy__peel2"
    | .lvk .. => "proj_lazy__lv_k"
    | .buf .. => "proj_lazy__buf"
    | .walk .. => "proj_lazy__walk"
    | .walked .. => "proj_lazy__walked"
    | .closed .. => "proj_lazy__closed"
    | .clk .. => "proj_lazy__closed_k"
    | .none_ .. => "proj_lazy__none"
    | .ret .. => "proj_lazy__ret"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (plC W K L npl f).args x s ∧ (plC W K L npl f).acc x s
    | .probe => fun s => Base W K L npl f x t (G.ent x) s ∧
        ((∃ f1 a1, x.σ.store.viewE? x.a.pe = some (.app f1 a1)) ∨
          (∃ c us, x.σ.store.viewE? x.a.pe = some (.const c us)))
    | .app x1 φ1 => fun s => Base W K L npl f x t ⟨x1, x.σ, φ1⟩ s ∧
        (∃ f1 a1, x.σ.store.viewE? x.a.pe = some (.app f1 a1)) ∧
        Tie W K L f x (do
          let na ← Red.numArgs x.a.pe
          let h ← Red.appFn x.a.pe
          projLazyAtOHF2 L (lrH x.fe) x.fe x.e x.a.sn x.a.i x.a.pe h na) x.σ
    | .k1 x1 φ1 h c us => fun s => Base W K L npl f x t ⟨x1, x.σ, φ1⟩ s ∧ Head W x x.σ h c us 1 s ∧
        Tie W K L f x (do
          if (← M3c.levelsNilQH us) ∧ (M3c.wkIs x.fe c .natSuccName ∨ M3c.wkIs x.fe c .byteArraySizeName) then pure none
          else plDef L x.fe x.e x.a.sn x.a.i x.a.pe h c us 1) x.σ
    | .dfn x1 φ1 h c us na => fun s => Base W K L npl f x t ⟨x1, x.σ, φ1⟩ s ∧ Head W x x.σ h c us na s ∧
        Tie W K L f x (plDef L x.fe x.e x.a.sn x.a.i x.a.pe h c us na) x.σ
    | .dfk x1 h c us na φc ci => fun s => Base W K L npl f x t ⟨x1, x.σ, φc⟩ s ∧ Head W x x.σ h c us na s ∧
        Tie W K L f x (plDef L x.fe x.e x.a.sn x.a.i x.a.pe h c us na) x.σ ∧
        x.fe.findV x.σ.store c = some ci ∧
        ConLecheX86.Prove.Env.CRecAt x1.env ci s.regs.rax.toBitVec s.regs.rdx.toBitVec
    | .peel g h na j tt => fun s => Base W K L npl f x t g s ∧ HdK x.fe g.σ1 h s ∧ s.regs.r12.toBitVec.toNat = na ∧
        Red.numArgsS g.σ1.store x.a.pe 0 = some na ∧ s.regs.rsi.toBitVec.toNat = na - j ∧ s.regs.rdi.toBitVec.toNat = tt ∧ j ≤ na ∧ LiveE g.σ1.store tt ∧
        Tie W K L f x (plPeel L x.fe x.e x.a.sn x.a.i x.a.pe h na (na - j) tt) g.σ1
    | .peel_l g h na j tt => fun s => Base W K L npl f x t g s ∧ HdK x.fe g.σ1 h s ∧ s.regs.r12.toBitVec.toNat = na ∧
        Red.numArgsS g.σ1.store x.a.pe 0 = some na ∧ s.regs.rsi.toBitVec.toNat = na - j ∧ s.regs.rdi.toBitVec.toNat = tt ∧ j < na ∧ LiveE g.σ1.store tt ∧
        Tie W K L f x (plPeel L x.fe x.e x.a.sn x.a.i x.a.pe h na (na - j) tt) g.σ1
    | .body g h na b => fun s => Base W K L npl f x t g s ∧ HdK x.fe g.σ1 h s ∧ s.regs.r12.toBitVec.toNat = na ∧
        Red.numArgsS g.σ1.store x.a.pe 0 = some na ∧ s.regs.rdi.toBitVec.toNat = b ∧ LiveE g.σ1.store b ∧
        Tie W K L f x (plBody L x.fe x.e x.a.sn x.a.i x.a.pe h na b) g.σ1
    | .khead g h na b f' kh => fun s => Base W K L npl f x t g s ∧ HdK x.fe g.σ1 h s ∧
        s.regs.r12.toBitVec.toNat = na ∧ s.regs.r13.toBitVec.toNat = f' ∧ s.regs.rdi.toBitVec.toNat = kh ∧
        Red.appFnS g.σ1.store b = some kh ∧ (∃ kk us', g.σ1.store.viewE? kh = some (.const kk us')) ∧
        LiveE g.σ1.store f' ∧ LiveE g.σ1.store b ∧ Red.numArgsS g.σ1.store x.a.pe 0 = some na ∧
        Tie W K L f x (plTail L x.fe x.e x.a.sn x.a.i x.a.pe h na b f') g.σ1
    | .kok g h na b f' => fun s => Base W K L npl f x t g s ∧ HdK x.fe g.σ1 h s ∧
        s.regs.r12.toBitVec.toNat = na ∧ s.regs.r13.toBitVec.toNat = f' ∧ LiveE g.σ1.store f' ∧
        LiveE g.σ1.store b ∧ Red.numArgsS g.σ1.store x.a.pe 0 = some na ∧
        Tie W K L f x (if na = 0 then plClosed x.fe h f' else
          plSeen L x.fe x.e x.a.sn x.a.i x.a.pe h na b f') g.σ1
    | .lvf g h na b f' => fun s => Base W K L npl f x t g s ∧ HdK x.fe g.σ1 h s ∧
        s.regs.r12.toBitVec.toNat = na ∧ s.regs.r13.toBitVec.toNat = f' ∧ LiveE g.σ1.store f' ∧
        LiveE g.σ1.store b ∧ 1 ≤ na ∧ Red.numArgsS g.σ1.store x.a.pe 0 = some na ∧
        g.σ1.constVal.get? h = none ∧ Tie W K L f x (plLvf L x.fe x.e x.a.sn x.a.i x.a.pe h na b f') g.σ1
    | .lvtwo g h na b f' => fun s => Base W K L npl f x t g s ∧ HdK x.fe g.σ1 h s ∧
        s.regs.r12.toBitVec.toNat = na ∧ s.regs.r13.toBitVec.toNat = f' ∧ LiveE g.σ1.store f' ∧
        LiveE g.σ1.store b ∧ 1 ≤ na ∧ Red.numArgsS g.σ1.store x.a.pe 0 = some na ∧
        Tie W K L f x (asks (constInstHF2 x.fe h f') >>= fun f1 => plArgs L x.fe x.e x.a.sn x.a.i x.a.pe na b f1 0) g.σ1
    | .whole g h na b f' => fun s => Base W K L npl f x t g s ∧ HdK x.fe g.σ1 h s ∧
        s.regs.r12.toBitVec.toNat = na ∧ s.regs.r13.toBitVec.toNat = f' ∧ LiveE g.σ1.store f' ∧
        1 ≤ na ∧ Red.numArgsS g.σ1.store x.a.pe 0 = some na ∧
        Tie W K L f x (asks (M3c.constValHF2 x.fe h) >>= fun v => plPeel2 L x.fe x.e x.a.sn x.a.i x.a.pe na na f' v) g.σ1
    | .peel2 g na b f' j tt => fun s => Base W K L npl f x t g s ∧
        s.regs.r12.toBitVec.toNat = na ∧ s.regs.r13.toBitVec.toNat = f' ∧ LiveE g.σ1.store f' ∧
        Red.numArgsS g.σ1.store x.a.pe 0 = some na ∧ s.regs.rsi.toBitVec.toNat = na - j ∧
        s.regs.rdi.toBitVec.toNat = tt ∧ j < na ∧ LiveE g.σ1.store tt ∧
        Tie W K L f x (plPeel2 L x.fe x.e x.a.sn x.a.i x.a.pe na (na - j) f' tt) g.σ1
    | .lvk g na b f' a w => fun s => Base W K L npl f x t g s ∧
        s.regs.r12.toBitVec.toNat = na ∧ s.regs.r13.toBitVec.toNat = f' ∧ LiveE g.σ1.store f' ∧
        LiveE g.σ1.store b ∧ 1 ≤ na ∧ a ≤ 1 ∧ Red.numArgsS g.σ1.store x.a.pe 0 = some na ∧
        Kw x.fe g.σ1 a w ∧ Tie W K L f x (plArgsO L x.fe x.e x.a.sn x.a.i x.a.pe na b f' a w) g.σ1
    | .buf g na b f' a w => fun s => Base W K L npl f x t g s ∧
        s.regs.r12.toBitVec.toNat = na ∧ s.regs.r13.toBitVec.toNat = f' ∧ LiveE g.σ1.store f' ∧
        LiveE g.σ1.store b ∧ 1 ≤ na ∧ a ≤ 1 ∧
        Red.numArgsS g.σ1.store x.a.pe 0 = some na ∧
        s.regs.rcx.toBitVec.toNat = ConLecheX86.Prove.F7.WhnfCore.bufSz na ∧
        x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧
        ConLecheX86.Prove.F7.WhnfCore.bufSz na ≤ s.regs.rsp.toBitVec.toNat - x.lim.toNat ∧
        Kw x.fe g.σ1 a w ∧ Tie W K L f x (plArgsO L x.fe x.e x.a.sn x.a.i x.a.pe na b f' a w) g.σ1
    | .walk g na b f' a w args => fun s =>
        BaseAt W K L npl f x t g (s.regs.rsp.toBitVec + BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na)) s ∧
        s.regs.rbp.toBitVec.toNat = ConLecheX86.Prove.F7.WhnfCore.bufSz na ∧
        s.regs.r12.toBitVec.toNat = na ∧ s.regs.r13.toBitVec.toNat = f' ∧
        s.regs.rdi.toBitVec.toNat = (if a = 0 then f' else b) ∧
        LiveE g.σ1.store f' ∧ LiveE g.σ1.store b ∧ 1 ≤ na ∧ a ≤ 1 ∧
        Red.numArgsS g.σ1.store x.a.pe 0 = some na ∧
        Red.appArgsAccS g.σ1.store x.a.pe [] = some args ∧ args.length = na ∧ (∀ v ∈ args, LiveE g.σ1.store v) ∧
        x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧
        s.regs.rsp.toBitVec.toNat + ConLecheX86.Prove.F7.WhnfCore.bufSz na < 2 ^ 64 ∧
        Kw x.fe g.σ1 a w ∧ Tie W K L f x (plWalkO L x.fe x.e x.a.sn x.a.i x.a.pe na b f' a w args.toArray) g.σ1
    | .walked g na _ a r _ args => fun s =>
        BaseAt W K L npl f x t g (s.regs.rsp.toBitVec + BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na)) s ∧
        s.regs.rbp.toBitVec.toNat = ConLecheX86.Prove.F7.WhnfCore.bufSz na ∧
        s.regs.rax.toBitVec.toNat = r ∧ LiveE g.σ1.store r ∧ a ≤ 1 ∧ args.length = na ∧
        x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧
        s.regs.rsp.toBitVec.toNat + ConLecheX86.Prove.F7.WhnfCore.bufSz na < 2 ^ 64 ∧
        Tie W K L f x (plAfter L x.fe x.e x.a.sn x.a.i x.a.pe a r) g.σ1
    | .closed g h f' => fun s => Base W K L npl f x t g s ∧ HdK x.fe g.σ1 h s ∧ s.regs.r13.toBitVec.toNat = f' ∧
        LiveE g.σ1.store f' ∧ Tie W K L f x (plClosed x.fe h f') g.σ1
    | .clk g f' => fun s => Base W K L npl f x t g s ∧ s.regs.r13.toBitVec.toNat = f' ∧
        LiveE g.σ1.store f' ∧ Mdl W K L f x x.σ = .ok (some f', g.σ1)
    | .none_ g => fun s => Base W K L npl f x t g s ∧ Mdl W K L f x x.σ = .ok (none, g.σ1)
    | .ret g v => fun s => Base W K L npl f x t g s ∧ Mdl W K L f x x.σ = .ok (v, g.σ1) ∧
        ConLecheX86.Prove.F7.resOH v g.σ1 s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗
          KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .probe => fun s => SepProp.Satisfies (Mem W x R ra t x.x x.φ none s.regs.rsp.toBitVec)
    | .app x1 φ1 => fun s => SepProp.Satisfies (Mem W x R ra t x1 φ1 none s.regs.rsp.toBitVec)
    | .k1 x1 φ1 .. => fun s => SepProp.Satisfies (Mem W x R ra t x1 φ1 none s.regs.rsp.toBitVec)
    | .dfn x1 φ1 .. => fun s => SepProp.Satisfies (Mem W x R ra t x1 φ1 none s.regs.rsp.toBitVec)
    | .dfk x1 _ _ _ _ φc _ => fun s => SepProp.Satisfies (Mem W x R ra t x1 φc none s.regs.rsp.toBitVec)
    | .peel g .. => fun s => SepProp.Satisfies (Mem W x R ra t g.x1 g.φ1 none s.regs.rsp.toBitVec)
    | .peel_l g .. => fun s => SepProp.Satisfies (Mem W x R ra t g.x1 g.φ1 none s.regs.rsp.toBitVec)
    | .body g .. => fun s => SepProp.Satisfies (Mem W x R ra t g.x1 g.φ1 none s.regs.rsp.toBitVec)
    | .khead g _ _ b .. => fun s =>
        SepProp.Satisfies (Mem W x R ra t g.x1 g.φ1 (some (BitVec.ofNat 64 b)) s.regs.rsp.toBitVec)
    | .kok g _ _ b _ => fun s =>
        SepProp.Satisfies (Mem W x R ra t g.x1 g.φ1 (some (BitVec.ofNat 64 b)) s.regs.rsp.toBitVec)
    | .lvf g _ _ b _ | .lvtwo g _ _ b _ => fun s =>
        SepProp.Satisfies (MemA W x R ra t g.x1 g.φ1 (some (BitVec.ofNat 64 b)) 0#32 0#32 s.regs.rsp.toBitVec)
    | .whole g _ _ b _ | .peel2 g _ b .. => fun s =>
        SepProp.Satisfies (MemA W x R ra t g.x1 g.φ1 (some (BitVec.ofNat 64 b)) 1#32 0#32 s.regs.rsp.toBitVec)
    | .lvk g _ b _ a w => fun s =>
        SepProp.Satisfies (MemA W x R ra t g.x1 g.φ1 (some (BitVec.ofNat 64 b)) (BitVec.ofNat 32 a) (BitVec.ofNat 32 w)
          s.regs.rsp.toBitVec)
    | .buf g _ b _ a w => fun s =>
        SepProp.Satisfies (MemA W x R ra t g.x1 g.φ1 (some (BitVec.ofNat 64 b)) (BitVec.ofNat 32 a) (BitVec.ofNat 32 w)
          s.regs.rsp.toBitVec)
    | .walk g na b _ a w args => fun s =>
        SepProp.Satisfies (MemW W x R ra t g.x1 g.φ1 (some (BitVec.ofNat 64 b)) (BitVec.ofNat 32 a) (BitVec.ofNat 32 w)
          (ConLecheX86.Prove.F7.WhnfCore.bufSz na) (args.map (BitVec.ofNat 32)) s.regs.rsp.toBitVec)
    | .walked g na b a _ u args => fun s =>
        SepProp.Satisfies (MemW W x R ra t g.x1 g.φ1 (some (BitVec.ofNat 64 b)) (BitVec.ofNat 32 a) u
          (ConLecheX86.Prove.F7.WhnfCore.bufSz na) (args.map (BitVec.ofNat 32)) s.regs.rsp.toBitVec)
    | .closed g .. => fun s => SepProp.Satisfies (Mem W x R ra t g.x1 g.φ1 none s.regs.rsp.toBitVec)
    | .clk g .. => fun s => SepProp.Satisfies (Mem W x R ra t g.x1 g.φ1 none s.regs.rsp.toBitVec)
    | .none_ g => fun s => SepProp.Satisfies (Mem W x R ra t g.x1 g.φ1 none s.regs.rsp.toBitVec)
    | .ret g .. => fun s => SepProp.Satisfies (Mem W x R ra t g.x1 g.φ1 none s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 ^ 70 + 4
    | .probe => fun _ => 2 ^ 70 + 3
    | .app .. => fun _ => 2 ^ 70 + 2
    | .k1 .. => fun _ => 2 ^ 70 + 1
    | .dfn _ _ _ _ _ na => fun _ => 2 ^ 66 + 2 * na + 64
    | .dfk _ _ _ _ na _ _ => fun _ => 2 ^ 66 + 2 * na + 48
    | .peel _ _ na j _ => fun _ => 2 ^ 66 + 2 * (na - j) + 33
    | .peel_l _ _ na j _ => fun _ => 2 ^ 66 + 2 * (na - j) + 32
    | .body .. => fun _ => 2 ^ 66 + 16
    | .khead .. => fun _ => 2 ^ 66 + 12
    | .kok .. => fun _ => 2 ^ 66 + 10
    | .whole _ _ na _ _ => fun _ => 2 ^ 65 + 2 * na + 40
    | .peel2 _ na _ _ j _ => fun _ => 2 ^ 65 + 2 * (na - j) + 30
    | .lvf .. => fun _ => 2 ^ 65 + 14
    | .lvtwo .. => fun _ => 2 ^ 65 + 13
    | .lvk .. => fun _ => 2 ^ 65 + 12
    | .buf .. => fun _ => 2 ^ 65 + 9
    | .walk .. => fun _ => 2 ^ 65 + 8
    | .walked .. => fun _ => 2 ^ 65 + 7
    | .closed .. => fun _ => 2 ^ 65 + 6
    | .clk .. => fun _ => 2 ^ 65 + 5
    | .none_ .. => fun _ => 2 ^ 65 + 4
    | .ret .. => fun _ => 2 ^ 65 + 2

end Region

end

end ConLecheX86.Hand.Prove.F7.ProjLazy
