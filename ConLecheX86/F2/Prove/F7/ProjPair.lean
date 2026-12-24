-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.F2.Prove.F7.QuickDefeq
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.LoopC
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.ProjPair
open_if_ns ConLecheX86.Prove

open_if_ns ConLecheX86.Prove.F7.Arm
open ConLecheX86.F2.Prove.F7.QuickDefeq
open_if_ns ConLecheX86.F2.Prove.F7.Arm

/-! ## Model facts -/

section Model

/-! The facts of the store's definitions that the proofs use, as `rfl` lemmas. -/

theorem words_proj (s i e : Nat) : (Node.e (.proj s i e)).words = 4 := rfl
theorem fits_proj (s i e : Nat) : (Node.e (.proj s i e)).fits = decide (i < 2 ^ 64) := rfl

/-- A projection node: its two children lie below it, its scrutinee is live, its index fits a word, and its four
words lie inside the arena. -/
theorem proj_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h sn i e : Nat}
    (hv : st.viewE? h = some (.proj sn i e)) :
    sn < h ∧ e < h ∧ LiveE st e ∧ i < 2 ^ 64 ∧ h + 4 ≤ img.us.length ∧ (st.decodeN sn).isSome := by
  have hwf := hok.wf
  obtain ⟨ent, he, hn⟩ := node_of_viewE hv
  have hfit := hwf.fits h ent he
  rw [hn, fits_proj, decide_eq_true_eq] at hfit
  have hsp := hwf.span h ent he
  rw [hn, words_proj] at hsp
  have hsp' : h + 4 ≤ st.top := hsp.2
  have h1 := hwf.top_le; have h2 := hok.arena.len
  have hx : st.decodeE h = opt2 (fun n x => Expr.proj n i x) (st.decodeN sn) (st.decodeE e) :=
    ConLecheX86.Link.decodeE_of_view hwf hv
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨ex, hex⟩ := Option.isSome_iff_exists.mp hd
  rw [hx] at hex
  cases hsn : st.decodeN sn with
  | none => rw [hsn] at hex; cases hex
  | some nn =>
    cases hee : st.decodeE e with
    | none => rw [hsn, hee] at hex; cases hex
    | some ee =>
      have hd2 : st.decodeE h = some (.proj nn i ee) := by rw [hx, hsn, hee]; rfl
      obtain ⟨nh, eh, hv', hnh, heh, hdn, -⟩ := ConLecheX86.Link.decodeE_proj_inv hd2
      rw [hv] at hv'
      injection hv' with hv''
      injection hv'' with e1 e2 e3
      subst e1 e3
      obtain ⟨v, hnv⟩ := live_of_decodeE (st := st) (h := e) (by rw [hee]; rfl)
      have hle : LiveE st e := by
        show (st.viewE? e).isSome = true
        rw [ConLecheX86.Link.viewE_of_node hnv]; rfl
      exact ⟨hnh, heh, hle, hfit, by lia, rfl⟩

theorem dpp_na {k : KnotH} {fe : EnvV} {LDS : Nat → H → H → RM DeltaStepH} {d a b : Nat} {va vb : NodeE} {σ : RState}
    (ha : σ.store.viewE? a = some va) (hb : σ.store.viewE? b = some vb) (hn : tagOf (.e va) ≠ 11) :
    defeqProjPairGHF2 k fe LDS d a b σ = .ok (false, σ) := by
  delta defeqProjPairGHF2 viewE
  cases va
  case proj => exact absurd rfl hn
  all_goals rm_simp [ha, hb]

theorem dpp_nb {k : KnotH} {fe : EnvV} {LDS : Nat → H → H → RM DeltaStepH} {d a b : Nat} {va vb : NodeE} {σ : RState}
    (ha : σ.store.viewE? a = some va) (hb : σ.store.viewE? b = some vb) (hn : tagOf (.e vb) ≠ 11) :
    defeqProjPairGHF2 k fe LDS d a b σ = .ok (false, σ) := by
  delta defeqProjPairGHF2 viewE
  cases vb
  case proj => exact absurd rfl hn
  all_goals (cases va <;> rm_simp [ha, hb])

theorem dpp_ne {k : KnotH} {fe : EnvV} {LDS : Nat → H → H → RM DeltaStepH} {d a b s₁ i₁ e₁ s₂ i₂ e₂ : Nat} {σ : RState}
    (ha : σ.store.viewE? a = some (.proj s₁ i₁ e₁)) (hb : σ.store.viewE? b = some (.proj s₂ i₂ e₂))
    (hne : ¬ (s₁ = s₂ ∧ i₁ = i₂)) :
    defeqProjPairGHF2 k fe LDS d a b σ = .ok (false, σ) := by
  delta defeqProjPairGHF2 viewE
  have : (s₁ == s₂ && i₁ == i₂) = false := by
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; lia
  rm_simp [ha, hb, this]

theorem dpp_eq {k : KnotH} {fe : EnvV} {LDS : Nat → H → H → RM DeltaStepH} {d a b s₁ i₁ e₁ e₂ : Nat} {σ : RState}
    (ha : σ.store.viewE? a = some (.proj s₁ i₁ e₁)) (hb : σ.store.viewE? b = some (.proj s₁ i₁ e₂)) :
    defeqProjPairGHF2 k fe LDS d a b σ = lazyDeltaProjReductionGHF2 k fe LDS d s₁ i₁ defeqLoopFuel e₁ e₂ σ := by
  delta defeqProjPairGHF2 viewE
  rm_simp [ha, hb]

theorem ofNat32_eq_iff {u v : Nat} (hu : u < 2 ^ 32) (hv : v < 2 ^ 32) :
    BitVec.ofNat 32 u = BitVec.ofNat 32 v ↔ u = v := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; lia
  · intro h; rw [h]

theorem ofNat64_eq_iff {u v : Nat} (hu : u < 2 ^ 64) (hv : v < 2 ^ 64) :
    BitVec.ofNat 64 u = BitVec.ofNat 64 v ↔ u = v := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; lia
  · intro h; rw [h]

theorem toNat_ofNat64 {u : Nat} (hu : u < 2 ^ 64) : (BitVec.ofNat 64 u).toNat = u := by
  simp only [BitVec.toNat_ofNat]; lia

section CallEntry
variable (s : MachineData) (ra : Int64)
end CallEntry

theorem proj_of_tag {v : NodeE} (h : tagOf (.e v) = 11) : ∃ s i e, v = .proj s i e := by
  cases v
  case proj => exact ⟨_, _, _, rfl⟩
  all_goals exact absurd h (Nat.ne_of_beq_eq_false rfl)

end Model

/-! ## `defeq_proj_pair`: the region proof -/

section PairProof

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (UW : Loop.UnfoldM)

namespace Pair

inductive Cut | entry

def cuts (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "defeq_proj_pair"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        (Loop.pairUC V K UW n).args x s ∧ (Loop.pairUC V K UW n).acc x s ∧ Kraken.X64.Stack.EntryAligned s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
          (((StoreCells2 x.B x.S x.x.img ∗ V.T.cells x.S x.x.tv ∗ V.envCells x.S x.B x.x.env ∗
              ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.x.hs ∗ V.keptCells x.S x.B x.x.kept) ∗
            KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

end Pair

end PairProof

/-! ## `lazy_delta_proj`: the model's run, step by step -/

section ProjModel

variable (k : KnotH) (fe : EnvV) (LDS : Nat → H → H → RM DeltaStepH) (d sn i : Nat)

/-- The model's arm of `lazyDeltaProjReductionH` after a `.diff` or `.unknown` step. -/
noncomputable def ldpTail (a b : Handle) : RM Bool := do
  match ← reduceProjCoreHF2 fe sn i a with
  | some x =>
    match ← reduceProjCoreHF2 fe sn i b with
    | some y => k.defeq d x y
    | none => k.defeq d a b
  | none => k.defeq d a b

/-- One iteration of the loop (an `rfl` fact of the model's definition). -/
theorem ldp_succ (m : Nat) (a b : Handle) : lazyDeltaProjReductionGHF2 k fe LDS d sn i (m + 1) a b =
    (do match ← LDS d a b with
      | .cont a' b' => lazyDeltaProjReductionGHF2 k fe LDS d sn i m a' b'
      | .eq => pure true
      | .diff | .unknown => ldpTail k fe d sn i a b) := rfl

variable {k fe LDS d sn i}

theorem ldp_cont {m a b a' b' : Handle} {σ σ' : RState}
    (h : LDS d a b σ = .ok (.cont a' b', σ')) :
    lazyDeltaProjReductionGHF2 k fe LDS d sn i (m + 1) a b σ = lazyDeltaProjReductionGHF2 k fe LDS d sn i m a' b' σ' := by
  rw [ldp_succ, ConLecheX86.Prove.F7.RM.bind_ok h]

theorem ldp_eq {m a b : Handle} {σ σ' : RState} (h : LDS d a b σ = .ok (.eq, σ')) :
    lazyDeltaProjReductionGHF2 k fe LDS d sn i (m + 1) a b σ = .ok (true, σ') := by
  rw [ldp_succ, ConLecheX86.Prove.F7.RM.bind_ok h]; rfl

theorem ldp_stop {m a b : Handle} {v : DeltaStepH} {σ σ' : RState}
    (h : LDS d a b σ = .ok (v, σ')) (hv : v = .diff ∨ v = .unknown) :
    lazyDeltaProjReductionGHF2 k fe LDS d sn i (m + 1) a b σ = ldpTail k fe d sn i a b σ' := by
  rcases hv with rfl | rfl <;> rw [ldp_succ, ConLecheX86.Prove.F7.RM.bind_ok h]

theorem tail_none {a b : Handle} {σ σ₁ : RState} (h₁ : reduceProjCoreHF2 fe sn i a σ = .ok (none, σ₁)) :
    ldpTail k fe d sn i a b σ = k.defeq d a b σ₁ := by
  unfold ldpTail; rw [ConLecheX86.Prove.F7.RM.bind_ok h₁]

theorem tail_some_none {a b x : Handle} {σ σ₁ σ₂ : RState}
    (h₁ : reduceProjCoreHF2 fe sn i a σ = .ok (some x, σ₁))
    (h₂ : reduceProjCoreHF2 fe sn i b σ₁ = .ok (none, σ₂)) :
    ldpTail k fe d sn i a b σ = k.defeq d a b σ₂ := by
  unfold ldpTail; rw [ConLecheX86.Prove.F7.RM.bind_ok h₁]; exact ConLecheX86.Prove.F7.RM.bind_ok h₂

theorem tail_some_some {a b x y : Handle} {σ σ₁ σ₂ : RState}
    (h₁ : reduceProjCoreHF2 fe sn i a σ = .ok (some x, σ₁))
    (h₂ : reduceProjCoreHF2 fe sn i b σ₁ = .ok (some y, σ₂)) :
    ldpTail k fe d sn i a b σ = k.defeq d x y σ₂ := by
  unfold ldpTail; rw [ConLecheX86.Prove.F7.RM.bind_ok h₁]; exact ConLecheX86.Prove.F7.RM.bind_ok h₂

end ProjModel

/-- The machine's fuel at the checker's entry is the model's loop fuel (both 2^62). -/
theorem fuelTop_eq_loop : fuelTop = defeqLoopFuel := by delta fuelTop defeqLoopFuel; rfl

/-! ## `lazy_delta_proj`: the callee `reduce_proj` and the region proof -/

/-- `reduce_proj(rdi sn, rsi i, rdx c, rcx d)`: the structure name (a name handle of the store), the field
index, the scrutinee (a live expression), the depth. -/
structure RPArgs where
  sn : Handle
  i : Nat
  c : Handle
  d : Nat

def RPArgs.regs (σ : RState) (x : RPArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.sn ∧ t.regs.rsi.toBitVec.toNat = x.i ∧ t.regs.rdx.toBitVec.toNat = x.c ∧
    t.regs.rcx.toBitVec.toNat = x.d ∧ (σ.store.decodeN x.sn).isSome ∧ LiveE σ.store x.c

/-- `reduce_proj`'s answer: `rax` = the field's handle for `some`, 0 for `none`. -/
def resOH (v : Option Handle) (σ' : RState) (s : MachineData) : Prop :=
  match v with
  | none => s.regs.rax.toBitVec.toNat = 0
  | some h => s.regs.rax.toBitVec.toNat = h ∧ LiveE σ'.store h

section ProjProof

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (UW : Loop.UnfoldM)

/-- **`reduce_proj`**: M3a's `reduceProjCoreH fe sn i c` at rank `n`. It asks nothing of the knot: `_K` is there for the
form of its neighbours. -/
def rpC (_K : EnvV → Nat → Bool → KnotH) (n : Nat) : Contract (KArgs V RPArgs) :=
  rmC V { regs := RPArgs.regs, res := resOH } (fun x fe _ => reduceProjCoreHF2 fe x.sn x.i x.c) n

/-- The three callees of `lazy_delta_proj` at rank `n`. -/
structure ProjCallees (n : Nat) : Prop where
  step : (Loop.stepUC V K UW n).Meets 0 (Kraken.Labels.label! "lazy_delta_step")
  rp : (rpC V K n).Meets 0 (Kraken.Labels.label! "reduce_proj")
  defeq : (F2.Prove.F7.defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq")

namespace Proj

/-- The loop's ghost at its head: the model state, the image, `S_FUEL`, the model's fuel, the current pair. -/
structure LG where
  σ : RState
  x : KImg V
  φ : Nat
  m : Nat
  a : Handle
  b : Handle

inductive Cut | entry | iter (g : LG V)

/-- The model's run of the whole call. -/
noncomputable abbrev mdl (n : Nat) (x : KArgs V PArgs) (m : Nat) (a b : Handle) (σ : RState) :
    Except Stop (Bool × RState) :=
  lazyDeltaProjReductionGHF2 (K x.fe n x.e) x.fe (lazyDeltaStepUHF2 x.e (K x.fe n x.e) x.fe (UW x.e (K x.fe n x.e) x.fe)) x.a.d x.a.sn x.a.i m
    a b σ

/-- What holds at the loop head besides the registers of the pair. -/
def IterPre (n : Nat) (x : KArgs V PArgs) (t : MachineData) (g : LG V) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.df = false ∧ Kept t s ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ x.φ ≤ n ∧ x.φ ≤ fuelTop ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧
  x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  StackArea x.lo t.regs.rsp.toBitVec ∧ KAcc V x.S x.B x.x ∧ x.a.i < 2 ^ 64 ∧
  s.regs.r13.toBitVec.toNat = x.a.sn ∧ s.regs.r12.toBitVec.toNat = x.a.d ∧
  s.regs.rbx.toBitVec.toNat = g.a ∧ s.regs.rbp.toBitVec.toNat = g.b ∧
  KRep V x.fe g.x g.σ ∧ KGeom V x.x g.x ∧ x.σ.store.Ext g.σ.store ∧ LiveE g.σ.store g.a ∧ LiveE g.σ.store g.b ∧
  (g.σ.store.decodeN x.a.sn).isSome ∧ g.φ ≤ x.φ ∧
  ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store g.σ.store x.x.img g.x.img ∧ g.φ ≤ g.m ∧
  mdl V K UW n x defeqLoopFuel x.a.a x.a.b x.σ = mdl V K UW n x g.m g.a g.b g.σ

/-- The memory at the loop head: the return cell, the four saved words, two free slots, the index slot, the
reduction state at the image `g.x` and fuel `g.φ`, the stack area below `rsp`, the caller's frame. -/
def IterMem (x : KArgs V PArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : LG V) (s : MachineData) :
    SepProp :=
  ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 16 ∗
    (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 x.a.i) ∗
    ((KCells V x.S x.B g.x ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 g.φ) ∗
      ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)

def cuts (n : Nat) (x : KArgs V PArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab | .entry => "lazy_delta_proj" | .iter _ => "lazy_delta_proj__iter"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        (Loop.projUC V K UW n).args x s ∧ (Loop.projUC V K UW n).acc x s ∧ Kraken.X64.Stack.EntryAligned s
    | .iter g => fun s => IterPre V K UW n x t g s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
          (((StoreCells2 x.B x.S x.x.img ∗ V.T.cells x.S x.x.tv ∗ V.envCells x.S x.B x.x.env ∗
              ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.x.hs ∗ V.keptCells x.S x.B x.x.kept) ∗
            KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .iter g => fun s => SepProp.Satisfies (IterMem V x R ra t g s)
  meas
    | .entry => fun _ => 2 ^ 64
    | .iter g => fun _ => g.φ

omit [XHost] in
theorem step_cases (v : DeltaStepH) : (∃ a b, v = .cont a b) ∨ v = .eq ∨ (v = .diff ∨ v = .unknown) := by
  cases v <;> simp

omit [XHost] in
/-- **The stack area at the frame of `lazy_delta_proj`** (four pushed words and 24 bytes: `[q, q + 56)`, `q` the
loop's `rsp`), given back to the area below the return cell. -/
theorem frame7 {lo q : BitVec 64} (h : lo.toNat ≤ q.toNat) (h2 : q.toNat + 56 < 2 ^ 64) :
    memRegion lo ((q + 56#64).toNat - lo.toNat) = memRegion lo (q.toNat - lo.toNat) ∗ (memRegion q 8 ∗
      (memRegion (q + 8#64) 16 ∗ (memRegion (q + 24#64) 8 ∗ (memRegion (q + 32#64) 8 ∗
        (memRegion (q + 40#64) 8 ∗ memRegion (q + 48#64) 8))))) := by
  have e : (q + 56#64).toNat - lo.toNat = (q.toNat - lo.toNat) + (8 + (16 + (8 + (8 + (8 + 8))))) := by
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e0 : lo + BitVec.ofNat 64 (q.toNat - lo.toNat) = q := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : q + BitVec.ofNat 64 8 = q + 8#64 := rfl
  have e2 : q + 8#64 + BitVec.ofNat 64 16 = q + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : q + 24#64 + BitVec.ofNat 64 8 = q + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : q + 32#64 + BitVec.ofNat 64 8 = q + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : q + 40#64 + BitVec.ofNat 64 8 = q + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, memRegion_split lo _ _ (by lia), e0, memRegion_split q 8 _ (by lia), e1,
    memRegion_split (q + 8#64) 16 _ (by lia), e2, memRegion_split (q + 24#64) 8 _ (by lia), e3,
    memRegion_split (q + 32#64) 8 _ (by lia), e4, memRegion_split (q + 40#64) 8 _ (by lia), e5]

/-- **The return** of `lazy_delta_proj` (from the out block: the frame given back to the stack area). -/
theorem p_ret {n : Nat} {x : KArgs V PArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {q : BitVec 64}
    (v : Bool) (σ' : RState) (x' : KImg V) (φ' : Nat) {w0 w1 w2 w3 w4 : BitVec 64}
    (hq : q = t.regs.rsp.toBitVec - 56#64) (hlo : x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat)
    (ht8 : t.regs.rsp.toBitVec.toNat + 8 ≤ 2 ^ 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : mdl V K UW n x defeqLoopFuel x.a.a x.a.b x.σ = .ok (v, σ'))
    (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrep : KRep V x.fe x' σ') (hgeo : KGeom V x.x x') (hext : x.σ.store.Ext σ'.store) (hφ : φ' ≤ x.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : st.dmem ⊨ KCells V x.S x.B x' ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗ (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ' ∗
        (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗ memRegion x.lo (q.toNat - x.lo.toNat) ∗
        ((q + 56#64) ↦₆₄ ra.toBitVec) ∗ ((q + 48#64) ↦₆₄ w1) ∗ ((q + 40#64) ↦₆₄ w2) ∗ ((q + 32#64) ↦₆₄ w3) ∗
        ((q + 24#64) ↦₆₄ w4) ∗ memRegion (q + 8#64) 16 ∗ (q ↦₆₄ w0) ∗ R) :
    (Loop.projUC V K UW n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v σ' x' φ' hrsp hdf hsaved hkept ⟨hM, hrax, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  have htq : t.regs.rsp.toBitVec = q + 56#64 := by rw [hq]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hq1 : q.toNat = t.regs.rsp.toBitVec.toNat - 56 := by rw [hq]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [htq, frame7 (by lia) (by lia)]
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right
          (sepConj_mono_left (pointsTo64_memRegion _ _))))))))))) hm
  simp only [KnotWords, LimitCell, FuelCell, TowerCell, emp_sepConj]
  xsep hm'

omit [XHost] in
theorem slot_merge (q w : BitVec 64) (X : SepProp) :
    ((q + 8#64) ↦₆₄ w) ∗ (memRegion (q + 16#64) 8 ∗ X) ⊢ memRegion (q + 8#64) 16 ∗ X := by
  have h := memRegion_split (q + 8#64) 8 8 (by decide)
  rw [show (8 + 8 : Nat) = 16 from rfl, show q + 8#64 + BitVec.ofNat 64 8 = q + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  rw [h, sepConj_assoc]
  exact sepConj_mono_left (pointsTo64_memRegion _ _)

/-- **The return** with the slot at `q + 8` written. -/
theorem p_ret2 {n : Nat} {x : KArgs V PArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {q : BitVec 64}
    (v : Bool) (σ' : RState) (x' : KImg V) (φ' : Nat) {w0 w1 w2 w3 w4 w5 : BitVec 64}
    (hq : q = t.regs.rsp.toBitVec - 56#64) (hlo : x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat)
    (ht8 : t.regs.rsp.toBitVec.toNat + 8 ≤ 2 ^ 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : mdl V K UW n x defeqLoopFuel x.a.a x.a.b x.σ = .ok (v, σ'))
    (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrep : KRep V x.fe x' σ') (hgeo : KGeom V x.x x') (hext : x.σ.store.Ext σ'.store) (hφ : φ' ≤ x.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : st.dmem ⊨ KCells V x.S x.B x' ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗ (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ' ∗
        (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗ memRegion x.lo (q.toNat - x.lo.toNat) ∗
        ((q + 56#64) ↦₆₄ ra.toBitVec) ∗ ((q + 48#64) ↦₆₄ w1) ∗ ((q + 40#64) ↦₆₄ w2) ∗ ((q + 32#64) ↦₆₄ w3) ∗
        ((q + 24#64) ↦₆₄ w4) ∗ ((q + 8#64) ↦₆₄ w5) ∗ memRegion (q + 16#64) 8 ∗ (q ↦₆₄ w0) ∗ R) :
    (Loop.projUC V K UW n).Outcome 0 x R ra t ⟨st, ra⟩ :=
  p_ret V K UW v σ' x' φ' hq hlo ht8 hrsp hdf hsaved hkept hM hrax hrep hgeo hext hφ hext_pk
    (Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (slot_merge q w5 _))))))))) hm)

omit [XHost] in
theorem lo32_eq {r : BitVec 64} {c : Nat} (h : r.toNat = c) (_hc : c < 2 ^ 32) :
    BitVec.setWidth 32 r = BitVec.ofNat 32 c := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, h, BitVec.toNat_ofNat]

omit [XHost] in
theorem lo_half {r : BitVec 64} {a b : Nat} (h : r.toNat = a + b * 2 ^ 32) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = a := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (by lia)]

omit [XHost] in
theorem hi_half {r : BitVec 64} {a b : Nat} (h : r.toNat = a + b * 2 ^ 32) (ha : a < 2 ^ 32) :
    (r >>> 32).toNat = b := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h, Nat.add_mul_div_right _ _ (by decide),
    Nat.div_eq_of_lt ha, Nat.zero_add]

omit [XHost] in
theorem live_pos {st : Store} {h : Handle} (hwf : st.WF) (hl : LiveE st h) : 1 ≤ h := by
  obtain ⟨v, hv⟩ := hl.node
  exact (handle_bounds hwf hv).1

end Proj

end ProjProof

end ConLecheX86.F2.Prove.F7.ProjPair
