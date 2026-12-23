import ConLecheX86.F2.Prove.F11.G4.P0bCLFacts
import ConLecheX86.F2.Prove.F11.G4.P0bGFacts
import ConLecheX86.F2.Prove.F11.G4.P0bRofLend
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bCuts
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P0bRCalls
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4

open ConLecheX86.Prove.F11.G4.P0b hiding closeLamsC genRuleC
open ConLecheX86.Prove.F11.G4.P0b hiding closeLamsC genRuleC
open ConLecheX86.F2.Prove.F11.G4.P0b ConLecheX86.F2.Prove.F11.G4.P0bCuts
open ConLecheX86.Prove.F11.G4.P0bCuts hiding CCut CDone CFrame CG CallsRegs Cp1Regs Cp2Regs DomRegs GCut GDone GFrame GG GHit GState HitRegs LamsRegs PvRegs RofRegs callsMeas callsRm ccuts clCode clCode_of clM clMem clR closeLamsGo_eq cpRm domRest domRest_done domRest_step domRest_step' domRest_zero domsGo domsGo_length gMem gSlots gcuts grFromCalls grFromPV grM grTail lamsFold lamsFold_snoc lamsFold_take_succ nF pvF pvRm rP rofRm
open ConLecheX86.Prove.F11.G4.P0bCuts hiding CCut CDone CFrame CG CallsRegs Cp1Regs Cp2Regs DomRegs GCut GDone GFrame GG GHit GState HitRegs LamsRegs PvRegs RofRegs callsMeas callsRm ccuts clCode clCode_of clM clMem clR closeLamsGo_eq cpRm domRest domRest_done domRest_step domRest_step' domRest_zero domsGo domsGo_length gMem gSlots gcuts grFromCalls grFromPV grM grTail lamsFold lamsFold_snoc lamsFold_take_succ nF pvF pvRm rP rofRm
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4
open ConLecheX86.F2.Prove.F11.G4.P0bCode (code code_eq_text)

set_option linter.unusedSectionVars false

/-! ## The model -/

section Model

variable (T : TierI)

theorem exprGetD_in {xs : List Handle} {i : Nat} (h : i < xs.length) (σ : RState) :
    @exprGetDF2 RState T.I xs i σ = .ok (xs[i], σ) := by
  unfold exprGetDF2; rw [List.getElem?_eq_getElem h]; rfl

theorem mkAppN_append (f : Handle) (as bs : List Handle) :
    @mkAppNF2 RState T.I f (as ++ bs) = (do let g ← @mkAppNF2 RState T.I f as; @mkAppNF2 RState T.I g bs) := by
  induction as generalizing f with
  | nil => simp only [List.nil_append, mkAppNF2, pure_bind]
  | cons a as ih => simp only [List.cons_append, mkAppNF2, ih, bind_assoc]

theorem GDone.of_eq {a : IArgs T GrA} {r r' : RM (Option Handle)} {σ σ' : RState} (hd : GDone T a r σ)
    (he : r σ = r' σ') : GDone T a r' σ' := by
  intro v σ'' h; exact hd v σ'' (he.trans h)

/-- The ordinary field: `callsGo` goes on at the next field, nothing made. -/
theorem grFromCalls_ord (a : IArgs T GrA) (s : Nat) (fvs ws pv ihs : List Handle) (i : Nat)
    (hi : i < a.a.x.nF) (hk : a.a.x.kinds.getD i .ordinary = .ordinary) :
    grFromCalls T a s fvs ws pv i ihs = grFromCalls T a s fvs ws pv (i + 1) ihs := by
  unfold grFromCalls
  obtain ⟨n, hn⟩ : ∃ n, a.a.x.nF - i = n + 1 := ⟨a.a.x.nF - i - 1, by omega⟩
  rw [hn, show a.a.x.nF - (i + 1) = n by omega, @classGenRule.callsGoF2.eq_2 RState T.I, hk]

/-- After the last field: the tail. -/
theorem grFromCalls_end (a : IArgs T GrA) (s : Nat) (fvs ws pv ihs : List Handle) :
    grFromCalls T a s fvs ws pv a.a.x.nF ihs = grTail T a s fvs ihs := by
  unfold grFromCalls
  rw [Nat.sub_self, @classGenRule.callsGoF2.eq_1 RState T.I]
  simp only [pure_bind, List.append_nil]

/-- A recursive field whose `ihParts` answers none: the whole answers none. -/
theorem grFromCalls_ih_none (a : IArgs T GrA) (s : Nat) (fvs ws pv ihs : List Handle) (i : Nat)
    (hi : i < a.a.x.nF) {t tele : Nat} (hk : a.a.x.kinds.getD i .ordinary = .recursive t tele)
    (hw : i < ws.length) {σ σ' : RState}
    (hih : @ClassGen.ihPartsF2 RState T.I a.a.g t tele ws[i] (a.a.g.pre.length + a.a.x.nF) σ = .ok (none, σ')) :
    grFromCalls T a s fvs ws pv i ihs σ = .ok (none, σ') := by
  unfold grFromCalls
  obtain ⟨n, hn⟩ : ∃ n, a.a.x.nF - i = n + 1 := ⟨a.a.x.nF - i - 1, by omega⟩
  rw [hn, @classGenRule.callsGoF2.eq_2 RState T.I, hk]
  simp only [bind_assoc]
  rw [RM.bind_ok (exprGetD_in T hw σ), RM.bind_ok hih]
  rfl

/-- The rest of the model at the cut `rof` (RofRegs's): after `ihParts` answered `(xs, idx)`. -/
noncomputable def rofRest (a : IArgs T GrA) (s : Nat) (fvs ws pv : List Handle) (i : Nat) (ihs : List Handle) (t : Nat)
    (xs idx : List Handle) : RM (Option Handle) := do
  match classRecOf a.a.q.rd.recCls a.a.cvGs t with
  | none => pure none
  | some rn => do
    let f ← @exprGetDF2 RState T.I fvs i
    let fx ← @mkAppNF2 RState T.I f xs
    let rc ← @internEF2 RState T.I (.const rn a.a.rlvls)
    let app ← @mkAppNF2 RState T.I rc (pv ++ idx ++ [fx])
    let bs ← xs.mapM (@ClassGen.binder RState T.I a.a.g)
    let call ← @closeLamsF2 RState T.I bs (rP T a + nF T a) app
    grFromCalls T a s fvs ws pv (i + 1) (ihs ++ [call])

/-- A recursive field whose `ihParts` answers `(xs, idx)`: the rest is `rofRest`. -/
theorem grFromCalls_ih_some (a : IArgs T GrA) (s : Nat) (fvs ws pv ihs : List Handle) (i : Nat)
    (hi : i < a.a.x.nF) {t tele : Nat} (hk : a.a.x.kinds.getD i .ordinary = .recursive t tele)
    (hw : i < ws.length) {σ σ' : RState} {xs idx : List Handle}
    (hih : @ClassGen.ihPartsF2 RState T.I a.a.g t tele ws[i] (a.a.g.pre.length + a.a.x.nF) σ =
      .ok (some (xs, idx), σ')) :
    grFromCalls T a s fvs ws pv i ihs σ = rofRest T a s fvs ws pv i ihs t xs idx σ' := by
  unfold grFromCalls
  obtain ⟨n, hn⟩ : ∃ n, a.a.x.nF - i = n + 1 := ⟨a.a.x.nF - i - 1, by omega⟩
  rw [hn, @classGenRule.callsGoF2.eq_2 RState T.I, hk]
  simp only [bind_assoc]
  rw [RM.bind_ok (exprGetD_in T hw σ), RM.bind_ok hih]
  unfold rofRest grFromCalls
  rw [show a.a.x.nF - (i + 1) = n by omega]
  dsimp only
  cases classRecOf a.a.q.rd.recCls a.a.cvGs t with
  | none => rfl
  | some rn =>
    refine congrArg (fun m : RM (Option Handle) => m σ') ?_
    dsimp only
    simp only [bind_assoc]
    refine congrArg (_ >>= ·) (funext fun f => ?_)
    refine congrArg (_ >>= ·) (funext fun fx => ?_)
    refine congrArg (_ >>= ·) (funext fun rc => ?_)
    refine congrArg (_ >>= ·) (funext fun app => ?_)
    refine congrArg (_ >>= ·) (funext fun bs => ?_)
    refine congrArg (_ >>= ·) (funext fun call => ?_)
    refine congrArg (_ >>= ·) (funext fun d => ?_)
    cases d with
    | none => rfl
    | some rest => simp only [pure_bind, List.append_assoc, List.singleton_append]

/-- The tail run through its first three steps (`slotVar`, then `mkAppN` over `fvs`, then over `ihs`: E1). -/
theorem grTail_run (a : IArgs T GrA) (s : Nat) (fvs ihs : List Handle) {σ σ1 σ2 σ3 : RState} {sv b1 body : Handle}
    (hsv : @ClassGen.slotVarF2 RState T.I a.a.g s σ = .ok (sv, σ1))
    (h1 : @mkAppNF2 RState T.I sv fvs σ1 = .ok (b1, σ2)) (h2 : @mkAppNF2 RState T.I b1 ihs σ2 = .ok (body, σ3)) :
    grTail T a s fvs ihs σ = (do
      let fbs ← fvs.mapM (@ClassGen.binder RState T.I a.a.g)
      let r ← @closeLamsF2 RState T.I (a.a.g.pre ++ fbs) 0 body
      pure (some r) : RM (Option Handle)) σ3 := by
  unfold grTail
  rw [RM.bind_ok hsv]
  rw [mkAppN_append, bind_assoc, RM.bind_ok h1, RM.bind_ok h2]

end Model

/-! ## The heap -/

section Heap

variable [XHost]

/-- The two u32 list predicates (`Store.WordsAt`'s and the heap layer's) are one. -/
theorem w32_eq (a : BitVec 64) (vs : List (BitVec 32)) :
    ConLecheX86.Prove.Store.pointsToWords32 a vs = X86WP.Heap.pointsToWords32 a vs := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons, X86WP.Heap.pointsToWords32_cons, ih]

theorem add_ofNat_sub {a b : BitVec 64} (h : a.toNat ≤ b.toNat) : a + BitVec.ofNat 64 (b.toNat - a.toNat) = b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := b.isLt
  rw [Nat.mod_eq_of_lt (by omega : b.toNat - a.toNat < 2 ^ 64)]
  rw [show a.toNat + (b.toNat - a.toNat) = b.toNat by omega, Nat.mod_eq_of_lt this]

/-- Two adjacent regions `[a, b)`, `[b, c)` are `[a, c)`. -/
theorem region_join {a b c : BitVec 64} (hab : a.toNat ≤ b.toNat) (hbc : b.toNat ≤ c.toNat) :
    memRegion a (b.toNat - a.toNat) ∗ memRegion b (c.toNat - b.toNat) = memRegion a (c.toNat - a.toNat) := by
  have := c.isLt
  rw [show c.toNat - a.toNat = (b.toNat - a.toNat) + (c.toNat - b.toNat) by omega,
    memRegion_split _ _ _ (by omega), add_ofNat_sub hab]

/-! ### Reads of a word list after stores (the frame's locals) -/

theorem getD_set_ne' {α : Type} {l : List α} {i j : Nat} {v d : α} (h : i ≠ j) :
    (l.set i v).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne h, ← List.getD_eq_getElem?_getD]

theorem getD_set_eq' {α : Type} {l : List α} {i : Nat} {v d : α} (h : i < l.length) :
    (l.set i v).getD i d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

/-- The room's access facts at a higher top (as `G4Callees.IbRoomAcc.mono`). -/
theorem roomAcc_up {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have := rt.isLt; have := rt'.isLt
  rw [BitVec.toNat_sub]; omega

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))` (StreamPre's `xdrop`). -/
syntax "xdropC " term : tactic
macro_rules
  | `(tactic| xdropC $h) => `(tactic|
      (have h0 := ConLecheX86.Prove.F7.any_frame $h
       repeat (first
         | exact h0
         | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

/-- An element of a u32 list read as a handle. -/
theorem w32_getD_toNat {vs : List (BitVec 32)} {hs : List Handle} (h : vs.map BitVec.toNat = hs) {i : Nat}
    (hi : i < hs.length) : (vs.getD i 0#32).toNat = hs[i] := by
  have hv : i < vs.length := by rw [← h, List.length_map] at hi; exact hi
  subst h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some, List.getElem_map]

/-! ### A pure fact taken out of a separating conjunction, at any place (`xpd`) -/

theorem pd_here {φ : Prop} {Q : SepProp} : (⌜φ⌝ ∗ Q) ⊢ ⌜φ⌝ ∗ Q := entails_refl _

theorem pd_self {φ : Prop} : ⌜φ⌝ ⊢ ⌜φ⌝ ∗ emp := by rw [sepConj_emp]; exact entails_refl _

theorem pd_l {φ : Prop} {P P' Q : SepProp} (h : P ⊢ ⌜φ⌝ ∗ P') : (P ∗ Q) ⊢ ⌜φ⌝ ∗ (P' ∗ Q) := by
  rw [← sepConj_assoc]; exact sepConj_mono_left h

theorem pd_r {φ : Prop} {P Q Q' : SepProp} (h : Q ⊢ ⌜φ⌝ ∗ Q') : (P ∗ Q) ⊢ ⌜φ⌝ ∗ (P ∗ Q') := by
  rw [← sepConj_pure_left_comm]; exact sepConj_mono_right h

/-- `P ⊢ ⌜φ⌝ ∗ ?P'`: the first pure fact of `P` (left to right), `?P'` the rest. -/
syntax "xpd" : tactic
macro_rules
  | `(tactic| xpd) => `(tactic| first | exact pd_here | exact pd_self | (apply pd_l; xpd) |
      (apply pd_r; xpd))

/-- A pure fact of the memory assertion, taken out. -/
theorem wpS_pd {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ ⌜φ⌝ ∗ P')
    (h : φ → wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_sat_pure he h

end Heap

end ConLecheX86.F2.Prove.F11.G4.P0bRCalls
