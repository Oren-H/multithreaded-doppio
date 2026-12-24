import ConLecheX86.Prove.F11.G4.FeRBase
import X86WP.Rules.AddrArith
import ConLecheX86.Compose.Bridge.Ovl
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EFormMono
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P3.FeR
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P3 ConLecheX86.Prove.F11.G4.P3.FeR

open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.F2.Prove.F11.G4.P3.ClassFeR

/-- `ib_crec_make`'s call rule (`wpS_callIX`), the goals named by its hypotheses. -/
syntax "xcallX " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallX $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F11.G2.wpS_callIX _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15
      ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-- `ovl_push`'s call rule (`wpS_callIW`), the goals named by its hypotheses. -/
syntax "xcallW " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallW $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F11.wpS_callIW _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15
      ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

variable [XHost] (T : TierI)

theorem end_anyR {m : Mem 64} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem wpS_sat_of {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P')
    (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  fun _ hm => h _ (SepProp.Satisfies.mono he hm)

/-! ## The ghost of the loop head -/

structure G where
  i : Nat
  x : KImg T.V
  φ : Nat

inductive Cut (T : TierI) | entry | loop (g : G T)

/-- The room's top after the list `L` and `i` descriptors. -/
def rtAt (a : IArgs T ClassFeR.Args) (i : Nat) : BitVec 64 :=
  a.rt + BitVec.ofNat 64 (round8 (4 * a.a.cvGs.length) + 64 * i)

/-- The model state after `n` generation bumps: only T15's generation moves, so its store IS `σ`'s. -/
abbrev feRBumped (n : Nat) (σ : RState) : RState := { σ with lgen := σ.lgen + n }

/-- One more bump at the tier (`TierI.bumpGen_eq`). -/
theorem bumpGen_feRBumped (n : Nat) (σ : RState) :
    T.I.bumpGen (feRBumped n σ) = feRBumped (n + 1) σ := by
  rw [T.bumpGen_eq]
  rfl

theorem repeat_bumpGen_feRBumped (n : Nat) (σ : RState) :
    Nat.repeat (@IndCtx.bumpGen RState T.I) n σ = feRBumped n σ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show T.I.bumpGen (Nat.repeat (@IndCtx.bumpGen RState T.I) n σ) = feRBumped (n + 1) σ
    rw [ih, T.bumpGen_eq]
    rfl

/-- The facts of the loop head (registers and ghost) after `g.i` recursors. -/
def LoopRegs (nd : Nat) (a : IArgs T ClassFeR.Args) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧
    s.regs.rbx.toBitVec = (a.a.hdr.getD 8 0#64) + BitVec.ofNat 64 (48 * g.i) ∧
    s.regs.r12.toBitVec = a.a.cvA + BitVec.ofNat 64 (16 * g.i) ∧
    s.regs.r13.toBitVec = a.rt + BitVec.ofNat 64 (4 * g.i) ∧
    s.regs.rbp.toBitVec.toNat = a.a.cvGs.length - g.i ∧ g.i ≤ a.a.cvGs.length ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (feRC T nd).args a s0 ∧ (feRC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    KRep T.V (feI a.a.p a.a.cvGs a.a.recCls a.fe g.i) g.x (feRBumped g.i a.σ) ∧
    IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧
    g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store (feRBumped g.i a.σ).store a.x.img g.x.img ∧
    (rtAt T a g.i).toNat = a.rt.toNat + round8 (4 * a.a.cvGs.length) + 64 * g.i ∧
    IbRoomOK a.rb (rtAt T a g.i) a.rl

/-- The memory of the loop head: the frame, the reduction state, the room with `L` and the descriptors made, the
records read (the RS array and the CVG array split at the entry `g.i`). -/
def loopMem (a : IArgs T ClassFeR.Args) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) : SepProp :=
  ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    (s.regs.rsp.toBitVec ↦₆₄ a.rt) ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb (rtAt T a g.i) a.rl ∗
    (a.a.pA ↦₆₄ᵣ* a.a.hdr) ∗
    (((a.a.hdr.getD 8 0#64) ↦₆₄ᵣ* a.a.rs.take (6 * g.i)) ∗ (s.regs.rbx.toBitVec ↦₆₄ᵣ* a.a.rs.drop (6 * g.i))) ∗
    ((a.a.cvA ↦₆₄ᵣ* a.a.cvw.take (2 * g.i)) ∗ (s.regs.r12.toBitVec ↦₆₄ᵣ* a.a.cvw.drop (2 * g.i))) ∗
    a.a.b.cells ∗ ROCells a.a.R ∗ WRCells a.a.W ∗
    IbList a.rt ((vsOf a.a).take g.i) ∗
    memRegion (a.rt + BitVec.ofNat 64 (4 * g.i)) (round8 (4 * a.a.cvGs.length) - 4 * g.i) ∗
    memRegion (a.rt + BitVec.ofNat 64 (round8 (4 * a.a.cvGs.length))) (64 * g.i) ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def cuts (nd : Nat) (a : IArgs T ClassFeR.Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab | .entry => "ib_class_fe_r" | .loop _ => "ib_class_fe_r__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (feRC T nd).args a s ∧ (feRC T nd).acc a s
    | .loop g => fun s => LoopRegs T nd a t s g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((feRC T nd).pre a t.noMem ∗ R))
    | .loop g => fun s => SepProp.Satisfies (loopMem T a R ra t s g)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop g => fun _ => a.a.cvGs.length - g.i

end ConLecheX86.F2.Prove.F11.G4.P3.FeR

namespace ConLecheX86.F2.Prove.F11.G4.P3.FeR
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P3 ConLecheX86.Prove.F11.G4.P3.FeR

open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.F2.Prove.F11.G4.P3.ClassFeR

variable [XHost] (T : TierI)

/-- **Eight words at `D` as eight cells.** -/
theorem words8 (D v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64) :
    (D ↦₆₄* [v0, v1, v2, v3, v4, v5, v6, v7]) =
      ((D ↦₆₄ v0) ∗ (((D + 8#64) ↦₆₄ v1) ∗ (((D + 16#64) ↦₆₄ v2) ∗ (((D + 24#64) ↦₆₄ v3) ∗
        (((D + 32#64) ↦₆₄ v4) ∗ (((D + 40#64) ↦₆₄ v5) ∗ (((D + 48#64) ↦₆₄ v6) ∗
          ((D + 56#64) ↦₆₄ v7)))))))) := by
  have e1 : D + 8#64 + 8#64 = D + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : D + 16#64 + 8#64 = D + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : D + 24#64 + 8#64 = D + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : D + 32#64 + 8#64 = D + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : D + 40#64 + 8#64 = D + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : D + 48#64 + 8#64 = D + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, e1, e2, e3, e4, e5, e6]

/-- **Two 32-bit cells four bytes apart are one word** (the second address given). -/
theorem pts32_pair_at (x y : BitVec 64) (lo hi : BitVec 32) (h : x + 4#64 = y) :
    ((x ↦₃₂ lo) ∗ (y ↦₃₂ hi)) = (x ↦₆₄ w32 lo hi) := by
  subst h; exact pts32_pair x lo hi

/-- **Two 32-bit cells four bytes apart are one word, the higher one written first** (the order the stepper leaves
the two `movl`s in). -/
theorem pts32_pair_rev (x y : BitVec 64) (lo hi : BitVec 32) (h : x + 4#64 = y) (F : SepProp) :
    ((y ↦₃₂ hi) ∗ ((x ↦₃₂ lo) ∗ F)) = ((x ↦₆₄ w32 lo hi) ∗ F) := by
  rw [← sepConj_assoc, sepConj_comm (y ↦₃₂ hi) (x ↦₃₂ lo), pts32_pair_at x y lo hi h]

/-- **A 64-byte region as its eight words' spans.** -/
theorem mr64 (D : BitVec 64) :
    memRegion D 64 = (memRegion D 8 ∗ (memRegion (D + 8#64) 8 ∗ (memRegion (D + 16#64) 8 ∗
      (memRegion (D + 24#64) 8 ∗ (memRegion (D + 32#64) 8 ∗ (memRegion (D + 40#64) 8 ∗
        (memRegion (D + 48#64) 8 ∗ memRegion (D + 56#64) 8))))))) := by
  have h : ∀ (a : BitVec 64) (k : Nat), 8 * (k + 1) ≤ 2 ^ 64 →
      memRegion a (8 * (k + 1)) = memRegion a 8 ∗ memRegion (a + 8#64) (8 * k) := by
    intro a k hk
    rw [mr8 a k hk]
  have e2 : D + 8#64 + 8#64 = D + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : D + 16#64 + 8#64 = D + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : D + 24#64 + 8#64 = D + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : D + 32#64 + 8#64 = D + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : D + 40#64 + 8#64 = D + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : D + 48#64 + 8#64 = D + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h7 : memRegion D 64 = memRegion D 8 ∗ memRegion (D + 8#64) 56 := h D 7 (by decide)
  have h6 : memRegion (D + 8#64) 56 = memRegion (D + 8#64) 8 ∗ memRegion (D + 8#64 + 8#64) 48 :=
    h (D + 8#64) 6 (by decide)
  have h5 : memRegion (D + 16#64) 48 = memRegion (D + 16#64) 8 ∗ memRegion (D + 16#64 + 8#64) 40 :=
    h (D + 16#64) 5 (by decide)
  have h4 : memRegion (D + 24#64) 40 = memRegion (D + 24#64) 8 ∗ memRegion (D + 24#64 + 8#64) 32 :=
    h (D + 24#64) 4 (by decide)
  have h3 : memRegion (D + 32#64) 32 = memRegion (D + 32#64) 8 ∗ memRegion (D + 32#64 + 8#64) 24 :=
    h (D + 32#64) 3 (by decide)
  have h2 : memRegion (D + 40#64) 24 = memRegion (D + 40#64) 8 ∗ memRegion (D + 40#64 + 8#64) 16 :=
    h (D + 40#64) 2 (by decide)
  have h1 : memRegion (D + 48#64) 16 = memRegion (D + 48#64) 8 ∗ memRegion (D + 48#64 + 8#64) 8 :=
    h (D + 48#64) 1 (by decide)
  rw [h7, h6, e2, h5, e3, h4, e4, h3, e5, h2, e6, h1, e7]

theorem wpS_sat_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ ⌜φ⌝ ∗ P')
    (h : φ → wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- **`rdi ||| r8 <<< 32` of two 32-bit halves is the packed word** (the form `shlq $32` / `orq` leaves). -/
theorem or_shl32 (x y : BitVec 32) :
    (BitVec.setWidth 64 x ||| BitVec.setWidth 64 y <<< 32) = w32 x y := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hy := y.isLt
  rw [BitVec.or_comm, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia : x.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by lia : y.toNat < 2 ^ 64), Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by lia : y.toNat * 2 ^ 32 < 2 ^ 64), Nat.mul_comm y.toNat (2 ^ 32),
    ← Nat.two_pow_add_eq_or_of_lt (by lia : x.toNat < 2 ^ 32), w32_toNat]
  lia

/-- The low half of a packed word (`lo32`'s form). -/
theorem w32_lo' (lo hi : BitVec 32) : BitVec.setWidth 32 (w32 lo hi) = lo := by
  apply BitVec.eq_of_toNat_eq
  have h1 := lo.isLt
  have h2 := hi.isLt
  simp only [BitVec.toNat_setWidth, w32_toNat]
  lia

/-- The high half of a packed word (`hi32`'s form). -/
theorem w32_hi' (lo hi : BitVec 32) : BitVec.setWidth 32 (w32 lo hi >>> 32) = hi := by
  apply BitVec.eq_of_toNat_eq
  have h1 := lo.isLt
  have h2 := hi.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, w32_toNat, Nat.shiftRight_eq_div_pow]
  lia

/-- A region split with the second address and the total given (so that `rw` finds the pattern). -/
theorem mrs (b c : BitVec 64) (n i j : Nat) (hn : n = i + j) (hij : i + j ≤ 2 ^ 64)
    (hc : b + BitVec.ofNat 64 i = c) : memRegion b n = memRegion b i ∗ memRegion c j := by
  subst hn; rw [memRegion_split b i j hij, hc]

/-- **The stack area at a frame of four pushed words and the slot of `L`** (40 bytes), the direction the return
needs: the five cells go back into the area below the return address. -/
theorem frame40 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
        (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 40) h]
  rw [show (40 : Nat) = 8 * (4 + 1) from rfl, mr8 _ 4 (by decide), mr8 _ 3 (by decide),
    mr8 _ 2 (by decide), mr8 _ 1 (by decide), show 8 * 1 = 8 from rfl]
  have e0 : r - BitVec.ofNat 64 (8 * (4 + 1)) = r - 40#64 := rfl
  have e1 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e9 : r.toNat - 8 * (4 + 1) - lo.toNat = (r - 40#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e0, e1, e2, e3, e4, e9]
  simp only [sepConj_assoc]

/-- **The answer of the function**, with the handles it wrote as the witness. -/
theorem out_of {x : ClassFeR.Args} {v : List (Handle × Option CInfoH)} {st : MachineData} {rt rt' : BitVec 64}
    (hrax : st.regs.rax.toBitVec = rt)
    (hvs : (vsOf x).map BitVec.toNat = x.cvGs.map (·.name))
    (hrt' : rt'.toNat = rt.toNat + round8 (4 * x.cvGs.length) + 64 * x.cvGs.length) :
    (ConLecheX86.Prove.F11.IbList rt (vsOf x) ∗
        memRegion (rt + BitVec.ofNat 64 (4 * x.cvGs.length)) (round8 (4 * x.cvGs.length) - 4 * x.cvGs.length) ∗
          memRegion (rt + BitVec.ofNat 64 (round8 (4 * x.cvGs.length))) (64 * x.cvGs.length)) ⊢
      ClassFeR.out x v st rt rt' := by
  simp only [ClassFeR.out]
  exact Entails.sepExists_right (vsOf x) (SepProp.pure_intro ⟨hrax, hvs, hrt'⟩)

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T ClassFeR.Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd a R ra t).Region ((feRC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, hregs, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  obtain ⟨hdi, hsi, hhl, hNR, hrcl, hrsl, hcwl, hrow, -⟩ := id hregs
  obtain ⟨hrdp, hrdrs, hrdcv, hbacc, hroacc, hwracc⟩ := id hxa
  have hneed' : a.lo.toNat + (nd + 48) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h48 : a.lo.toNat + 48 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 48) h48
  refine wpS_sat_of (by
    conv =>
      lhs
      simp only [feRC, ClassFeR.sig]
      delta ibC MachineData.noMem
      dsimp only
      simp only [ClassFeR.cells]
      rw [← hsp, frame5 h48, ← hdi]
    exact entails_refl _) ?_
  rw [← hdi] at hrdp
  have hnr32 : (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64)).toNat < 2 ^ 32 := BitVec.isLt _
  have hhl8 : 8 < a.a.hdr.length := by rw [hhl]; decide
  have E0 := fun (_ : Unit) => (⟨⟨hsp, hdf, hal, h14, h15, hφ, hlim, hneed, hdi⟩, ⟨hsi, hneed', h48, hnr32⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _))
  clear hsp hdf hal h14 h15 hφ hlim hneed hdi hsi hneed' h48 hnr32
  xrun hk
  all_goals refine match E0 () with
    | ⟨⟨hsp, hdf, hal, h14, h15, hφ, hlim, hneed, hdi⟩, ⟨hsi, hneed', h48, hnr32⟩⟩ => ?_
  have hw0 : a.a.hdr.getD 1 0#64 >>> 0 = a.a.hdr.getD 1 0#64 := by simp
  have hbp : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64 >>> 0))).toNat = a.a.cvGs.length := by
    rw [hw0, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hnr32; lia)]
    exact hNR
  have hrdi : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64 >>> 0)) * 4#64).toNat =
      4 * a.a.cvGs.length := by
    rw [BitVec.toNat_mul, hbp, BitVec.toNat_ofNat]
    have : a.a.cvGs.length < 2 ^ 32 := by rw [← hNR]; have := hnr32; lia
    rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
    lia
  have hr8l : round8 (4 * a.a.cvGs.length) ≤ a.rl.toNat - a.rt.toNat → True := fun _ => trivial
  have h40 : s.regs.rsp.toBitVec - 40#64 - 8#64 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hrsp40 : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hrsp48 : (s.regs.rsp.toBitVec - 48#64).toNat = s.regs.rsp.toBitVec.toNat - 48 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  refine wpS_callA (F := ?fr) (by xtgt) halloc ⟨a.rb, a.rt, a.rl⟩ a.S ?hmem ?h14a hroom ?hracc ?hala hdf
    ?hstka ?hreta ?henda
  case h14a => exact h14
  case hracc => exact hra
  case hala => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; lia
  case hstka =>
    show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8#64)
    rw [h40]
    exact (harea.below (n := 48) (by lia)).guard (slack := 0) (by rw [hrsp48]; lia)
  case hmem =>
    rw [h40]
    xent
  case henda =>
    intro ra' a' s' hg hm'
    obtain ⟨hbx, hbp', h12, h13, h14', h15'⟩ := hsaved
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14'
    · rw [F7.callEntry_r15]; exact h15'
    · exact end_anyR hm' (by xent)
  case hreta =>
    intro s' hrax hle
    have hrax' : s'.regs.rax.toBitVec = a.rt := hrax
    rw [hrdi] at hle ⊢
    have hd8 : (a.rl.toNat - a.rt.toNat) % 8 = 0 := by
      have h1 := hroom.al_top; have h2 := hroom.al_lim; have h3 := hroom.le2; lia
    obtain ⟨hroom0, htop0⟩ := roomOK_alloc hroom (round8_le hle hd8) (by unfold round8; lia)
    have E1 := fun (_ : Unit) => (⟨⟨hsp, hdf, hal, h14, h15, hφ, hlim, hneed, hdi⟩, ⟨hsi, hneed', h48, hnr32, hw0,
        h40, hrsp40, hrsp48, hrax⟩, ⟨hrax', hd8⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _))
    clear hsp hdf hal h14 h15 hφ hlim hneed hdi hsi hneed' h48 hnr32 hw0 h40 hrsp40 hrsp48 hrax hrax' hd8
    xrun hk
    all_goals refine match E1 () with
      | ⟨⟨hsp, hdf, hal, h14, h15, hφ, hlim, hneed, hdi⟩, ⟨hsi, hneed', h48, hnr32, hw0, h40, hrsp40, hrsp48, hrax⟩,
        ⟨hrax', hd8⟩⟩ => ?_
    obtain ⟨hbx, hbp', h12, h13, h14', h15'⟩ := hsaved
    have e40 : s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e32 : s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e24 : s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e16 : s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e8 : s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    xcut (.loop ⟨0, a.x, a.φ⟩)
    · unfold LoopRegs
      refine ⟨?_, by simp, ?_, ?_, ?_, Nat.zero_le _, h14', h15', rfl, hkept,
        by rw [← h14']; exact h14, by rw [← h15']; exact h15, ⟨s, hsp, hargs, hacc⟩,
        by rw [← hsp]; exact hal, ?_, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, Nat.le_refl _,
        fun _ _ _ => rfl, ?_, ?_⟩
      · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
      · show s.regs.rsi.toBitVec = a.a.cvA + BitVec.ofNat 64 (16 * 0)
        rw [hsi]; simp
      · show s'.regs.rax.toBitVec = a.rt + BitVec.ofNat 64 (4 * 0)
        rw [hrax']; simp
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64 >>> 0))).toNat = _
        rw [hbp, Nat.sub_zero]
      · rw [feI_zero]; exact hrep
      · show (rtAt T a 0).toNat = _
        unfold rtAt
        simp only [Nat.mul_zero, Nat.add_zero]
        rw [htop0]
      · show IbRoomOK a.rb (rtAt T a 0) a.rl
        unfold rtAt
        simpa using hroom0
    · have hlo8 : a.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat := by rw [hrsp40]; lia
      unfold loopMem rtAt
      dsimp only
      simp only [e40, e32, e24, e16, e8, List.take_zero, List.drop_zero, Nat.mul_zero, Nat.add_zero,
        Nat.sub_zero, pointsToWords64RO_nil, X86WP.Heap.pointsToWords32_nil, memRegion_zero,
        emp_sepConj, BitVec.add_zero]
      rw [hsi, memRegion_split_below (n := 8) hlo8, h40,
        show (s.regs.rsp.toBitVec - 40#64).toNat - 8 - a.lo.toNat
            = (s.regs.rsp.toBitVec - 48#64).toNat - a.lo.toNat from by rw [hrsp40, hrsp48]; lia]
      rw [hbx, hbp', h12, h13, hdi, hrax'] at hm
      xsep hm
    · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by lia)

set_option maxHeartbeats 20000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (CR : T.V.Env → BitVec 64 → CInfoH → Prop)
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hcm : (crecMakeIC T CR nd).Meets 0 (Kraken.Labels.label! "ib_crec_make"))
    (hop : (ovlPushICN T CR nd).Meets 0 (Kraken.Labels.label! "ovl_push"))
    (a : IArgs T ClassFeR.Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T nd a R ra t).Region ((feRC T nd).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨htsp, hrbxv, hr12v, hr13v, hrbpv, hile, h14e, h15e, hdfs, hkept, hS, hB,
    ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo, hka, hfl, hfl_pk, hrtN, hroomg⟩ := hpre
  obtain ⟨-, -, hregs0, -, hfut, hlim, hneed, hroom0⟩ := id hargs
  obtain ⟨hdi0, hsi0, hhl, hNR, hrcl, hrsl, hcwl, hrow, htop⟩ := id hregs0
  obtain ⟨-, hra, hxa, harea⟩ := id hacc
  obtain ⟨hrdp, hrdrs, hrdcv, hbacc, hroacc, hwracc⟩ := id hxa
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (nd + 48) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by lia)
  rw [hts] at hsr hsw
  have hvs : (vsOf a.a).map BitVec.toNat = a.a.cvGs.map (·.name) := by
    unfold vsOf
    rw [List.map_map]
    apply List.ext_getElem (by simp)
    intro n h1 h2
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    exact (hrow n (by simpa using h1)).2.2.1
  unfold loopMem
  have E2 := fun (_ : Unit) => (⟨⟨htsp, hrbxv, hr12v, hr13v, h14e, h15e, hdfs, hS, hB⟩, ⟨hs0, hal, hfl, hfut, hlim,
      hneed, hdi0, hsi0, hneed'⟩, ⟨hs40, hts, hvs⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _))
  clear htsp hrbxv hr12v hr13v h14e h15e hdfs hS hB hs0 hal hfl hfut hlim hneed hdi0 hsi0 hneed' hs40 hts hvs
  xrun hk
  all_goals refine match E2 () with
    | ⟨⟨htsp, hrbxv, hr12v, hr13v, h14e, h15e, hdfs, hS, hB⟩, ⟨hs0, hal, hfl, hfut, hlim, hneed, hdi0, hsi0, hneed'⟩,
      ⟨hs40, hts, hvs⟩⟩ => ?_
  case ht =>
    rename_i hz
    have hz' : s.regs.rbp.toBitVec = 0#64 := by assumption
    have hiN : g.i = a.a.cvGs.length := by
      have : s.regs.rbp.toBitVec.toNat = 0 := by rw [hz']; rfl
      lia
    xend
    rw [hiN] at hrbxv hr12v hrtN hroomg hrep hfl_pk hm
    rw [← htsp, hrbxv, rs_join _ _ _ (by lia), hr12v, cv_join _ _ _ (by lia),
      List.take_of_length_le (Nat.le_of_eq (vsOf_length a.a))] at hm
    refine ConLecheX86.F2.Prove.F11.ibC.out_ret T (classFeR a.a.p a.a.cvGs a.a.recCls a.fe).2
      (feRBumped a.a.cvGs.length a.σ) g.x g.φ
      (rtAt T a a.a.cvGs.length)
      ?_ hdfs ⟨rfl, rfl, rfl, rfl, h14e, h15e⟩ hkept
      ⟨?_, trivial, ?_, hgeo, hka, ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩, hfl, hfl_pk, by lia, hroomg⟩ ?_
    · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    ·
      have hrows : (classFeR a.a.p a.a.cvGs a.a.recCls a.fe).2.length = a.a.cvGs.length := by
        rw [classFeR_eq _ _ _ _ hrcl]
        simp
      rw [← hrows, ← repeat_bumpGen_feRBumped]
      rfl
    · simp only [ClassFeR.sig]
      rw [classFeR_eq _ _ _ _ hrcl]
      exact hrep
    · have hle40 : a.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat := by lia
      have e32 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 8#64 := by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 16#64 := by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 24#64 := by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 32#64 := by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      simp only [ClassFeR.sig]
      refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_left (out_of (x := a.a) rfl hvs (by rw [hrtN]))))))))) ?_
      simp only [ClassFeR.cells]
      rw [frame40 hle40, hts, e32, e24, e16, e8]
      have hm' := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
          (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
            (sepConj_mono_left (pointsTo64_memRegion _ _))))))) hm
      xsep hm'
  case h.hf =>
    rename_i hnz
    have hne : (s.regs.rbp.toBitVec == 0#64) = false := by assumption
    have hpos : 0 < s.regs.rbp.toBitVec.toNat := by
      have := beq_eq_false_iff_ne.1 hne
      rcases Nat.eq_zero_or_pos s.regs.rbp.toBitVec.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) this
      · exact h
    have hlt : g.i < a.a.cvGs.length := by lia
    have hround : 4 * (g.i + 1) ≤ round8 (4 * a.a.cvGs.length) := by unfold round8; lia
    have hle2g : (rtAt T a g.i).toNat ≤ a.rl.toNat := hroomg.le2
    have hrdrs' : RdOK s.regs.rbx.toBitVec 48 := by
      rw [hrbxv]; exact hrdrs.sub (48 * g.i) 48 (by lia)
    have hrdcv' : RdOK s.regs.r12.toBitVec 16 := by
      rw [hr12v]; exact hrdcv.sub (16 * g.i) 16 (by lia)
    have hwrL : WrOK s.regs.r13.toBitVec 4 := by
      rw [hr13v]; exact hra.2.2.2.sub (4 * g.i) 4 (by lia)
    have hr1 : a.a.rs.drop (6 * g.i) = a.a.rs[6 * g.i] :: a.a.rs.drop (6 * g.i + 1) :=
      List.drop_eq_getElem_cons (by lia)
    have hr2 : a.a.rs.drop (6 * g.i + 1) = a.a.rs[6 * g.i + 1] :: a.a.rs.drop (6 * g.i + 2) :=
      List.drop_eq_getElem_cons (by lia)
    have hc1 : a.a.cvw.drop (2 * g.i) = a.a.cvw[2 * g.i] :: a.a.cvw.drop (2 * g.i + 1) :=
      List.drop_eq_getElem_cons (by lia)
    have hc2 : a.a.cvw.drop (2 * g.i + 1) = a.a.cvw[2 * g.i + 1] :: a.a.cvw.drop (2 * g.i + 2) :=
      List.drop_eq_getElem_cons (by lia)
    have hL4 : round8 (4 * a.a.cvGs.length) - 4 * g.i
        = 4 + (round8 (4 * a.a.cvGs.length) - 4 * (g.i + 1)) := by unfold round8; lia
    rw [hr1, pointsToWords64RO_cons, hr2, pointsToWords64RO_cons,
      hc1, pointsToWords64RO_cons, hc2, pointsToWords64RO_cons,
      hL4, memRegion_split _ 4 _ (by unfold round8; lia)]
    have hrsp8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      have := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    rw [memRegion_split_below (lo := a.lo) (r := s.regs.rsp.toBitVec) (n := 8) (by lia)]
    have hrt_le : a.rt.toNat ≤ (rtAt T a g.i).toNat := by lia
    have hr64 : round8 64 = 64 := by unfold round8; rfl
    have hrtS : rtAt T a g.i + 64#64 = rtAt T a (g.i + 1) := by
      unfold rtAt
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      lia
    have E3 := fun (_ : Unit) => (⟨⟨htsp, hrbxv, hr12v, hr13v, h14e, h15e, hdfs, hS, hB⟩, ⟨hs0, hal, hfl, hfut, hlim,
        hneed, hdi0, hsi0, hneed'⟩, ⟨hs40, hts, hvs, hnz, hne, hpos, hle2g, hr1, hr2⟩, ⟨hc1, hc2, hrsp8, hrt_le, hr64,
        hrtS⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
    clear htsp hrbxv hr12v hr13v h14e h15e hdfs hS hB hs0 hal hfl hfut hlim hneed hdi0 hsi0 hneed' hs40 hts hvs hnz
      hne hpos hle2g hr1 hr2 hc1 hc2 hrsp8 hrt_le hr64 hrtS
    xstep 1
    all_goals refine match E3 () with
      | ⟨⟨htsp, hrbxv, hr12v, hr13v, h14e, h15e, hdfs, hS, hB⟩, ⟨hs0, hal, hfl, hfut, hlim, hneed, hdi0, hsi0,
        hneed'⟩, ⟨hs40, hts, hvs, hnz, hne, hpos, hle2g, hr1, hr2⟩, ⟨hc1, hc2, hrsp8, hrt_le, hr64, hrtS⟩⟩ => ?_
    refine wpS_callA (F := ?fr) (by xtgt) halloc ⟨a.rb, rtAt T a g.i, a.rl⟩ a.S ?hmem ?h14a hroomg
      ?hracc ?hala hdfs ?hstka ?hreta ?henda
    case h14a => show s.regs.r14.toBitVec = a.S; rw [h14e]; exact hS
    case hracc => exact hra.mono hrt_le hroomg.le2
    case hala => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hstka =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      have h48 := (harea.below (n := 48) (by lia)).guard (slack := 0)
        (by rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by
              rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hrsp8]; lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by
        rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h48
    case hmem => xent
    case henda =>
      intro ra' a' s' hg hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14e
      · rw [F7.callEntry_r15]; exact h15e
      · exact end_anyR hm' (by xent)
    case hreta =>
      intro s1 hrax1 hle1
      have h64 : (64#64 : BitVec 64).toNat = 64 := rfl
      dsimp only at hrax1 hle1 ⊢
      rw [h64] at hle1
      have hwrD : WrOK s1.regs.rax.toBitVec 64 := by
        rw [hrax1, show rtAt T a g.i = a.rt + BitVec.ofNat 64 (round8 (4 * a.a.cvGs.length) + 64 * g.i) from rfl]
        exact hra.2.2.2.sub (round8 (4 * a.a.cvGs.length) + 64 * g.i) 64 (by lia)
      rw [h64, hr64, hrtS, ← hrax1, ← hr13v]
      rw [mrs s1.regs.rax.toBitVec (s1.regs.rax.toBitVec + 8#64) 64 8 56 rfl (by decide) rfl,
        mrs (s1.regs.rax.toBitVec + 8#64) (s1.regs.rax.toBitVec + 12#64) 56 4 52 rfl (by decide) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)),
        mrs (s1.regs.rax.toBitVec + 12#64) (s1.regs.rax.toBitVec + 16#64) 52 4 48 rfl (by decide) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)),
        mrs (s1.regs.rax.toBitVec + 16#64) (s1.regs.rax.toBitVec + 24#64) 48 8 40 rfl (by decide) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)),
        mrs (s1.regs.rax.toBitVec + 24#64) (s1.regs.rax.toBitVec + 32#64) 40 8 32 rfl (by decide) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)),
        mrs (s1.regs.rax.toBitVec + 32#64) (s1.regs.rax.toBitVec + 40#64) 32 8 24 rfl (by decide) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)),
        mrs (s1.regs.rax.toBitVec + 40#64) (s1.regs.rax.toBitVec + 48#64) 24 8 16 rfl (by decide) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)),
        mrs (s1.regs.rax.toBitVec + 48#64) (s1.regs.rax.toBitVec + 56#64) 16 8 8 rfl (by decide) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))]
      simp only [afterCall]
      refine wpS_conseq (M' := SepProp.Satisfies (
          (memRegion s1.regs.rax.toBitVec 8 ∗ memRegion (s1.regs.rax.toBitVec + 8#64) 4 ∗ memRegion
          (s1.regs.rax.toBitVec + 12#64) 4 ∗ memRegion (s1.regs.rax.toBitVec + 16#64) 8 ∗ memRegion
          (s1.regs.rax.toBitVec + 24#64) 8 ∗ memRegion (s1.regs.rax.toBitVec + 32#64) 8 ∗ memRegion
          (s1.regs.rax.toBitVec + 40#64) 8 ∗ memRegion (s1.regs.rax.toBitVec + 48#64) 8 ∗ memRegion
          (s1.regs.rax.toBitVec + 56#64) 8 ∗ (s.regs.rbx.toBitVec ↦₆₄ᵣ a.a.rs[6 * g.i]) ∗ ((s.regs.rbx.toBitVec +
          8#64) ↦₆₄ᵣ a.a.rs[6 * g.i + 1]) ∗ (s.regs.r12.toBitVec ↦₆₄ᵣ a.a.cvw[2 * g.i]) ∗ ((s.regs.r12.toBitVec +
          8#64) ↦₆₄ᵣ a.a.cvw[2 * g.i + 1]) ∗ memRegion s.regs.r13.toBitVec 4) ∗ ?Rest))
        (fun m hm => SepProp.Satisfies.mono (by xent) hm) ?_
      generalize hF0 : ?Rest = F0
      have E4 := fun (_ : Unit) => (⟨⟨htsp, hrbxv, hr12v, hr13v, h14e, h15e, hdfs, hS, hB⟩, ⟨hs0, hal, hfl, hfut,
          hlim, hneed, hdi0, hsi0, hneed'⟩, ⟨hs40, hts, hvs, hnz, hne, hpos, hle2g, hr1, hr2⟩, ⟨hc1, hc2, hrsp8,
          hrt_le, hr64, hrtS, hrax1, hle1, h64⟩⟩ :
          (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
      clear htsp hrbxv hr12v hr13v h14e h15e hdfs hS hB hs0 hal hfl hfut hlim hneed hdi0 hsi0 hneed' hs40 hts hvs hnz
        hne hpos hle2g hr1 hr2 hc1 hc2 hrsp8 hrt_le hr64 hrtS hrax1 hle1 h64
      xstep 20
      subst hF0
      all_goals refine match E4 () with
        | ⟨⟨htsp, hrbxv, hr12v, hr13v, h14e, h15e, hdfs, hS, hB⟩, ⟨hs0, hal, hfl, hfut, hlim, hneed, hdi0, hsi0,
          hneed'⟩, ⟨hs40, hts, hvs, hnz, hne, hpos, hle2g, hr1, hr2⟩, ⟨hc1, hc2, hrsp8, hrt_le, hr64, hrtS, hrax1,
          hle1, h64⟩⟩ => ?_
      obtain ⟨hroomA, hrtA⟩ := roomOK_alloc hroomg hle1 (by decide)
      rw [hrtS] at hroomA hrtA
      obtain ⟨hmi, hrp, hnm, hty, hlps, hlive⟩ := hrow g.i hlt
      have hgd1 : a.a.cvw.getD (2 * g.i) 0#64 = a.a.cvw[2 * g.i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia)]; rfl
      have hgd2 : a.a.cvw.getD (2 * g.i + 1) 0#64 = a.a.cvw[2 * g.i + 1] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia)]; rfl
      have hgd3 : a.a.rs.getD (6 * g.i + 1) 0#64 = a.a.rs[6 * g.i + 1] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia)]; rfl
      have hlo1 : lo32 a.a.cvw (2 * g.i) = BitVec.setWidth 32 a.a.cvw[2 * g.i] := by
        show BitVec.setWidth 32 (a.a.cvw.getD (2 * g.i) 0#64) = _
        rw [hgd1]
      rw [pts32_pair_rev (s1.regs.rax.toBitVec + 8#64) (s1.regs.rax.toBitVec + 12#64)
          (BitVec.setWidth 32 a.a.cvw[2 * g.i]) (BitVec.setWidth 32 (a.a.cvw[2 * g.i] >>> 32))
          (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), or_shl32]
      have hdesc : DescAt a.a.b a.a.R a.a.W
          [6#64, w32 (BitVec.setWidth 32 a.a.cvw[2 * g.i]) (BitVec.setWidth 32 (a.a.cvw[2 * g.i] >>> 32)),
            a.a.cvw[2 * g.i + 1],
            w32 (BitVec.setWidth 32 a.a.rs[6 * g.i + 1]) (BitVec.setWidth 32 (a.a.rs[6 * g.i + 1] >>> 32)),
            0#64, 0#64, 0#64, 0#64]
          (.recInfo a.a.cvGs[g.i] (a.a.p.majorIdxAt g.i) (a.a.p.rulePrefixAt g.i) false []) := by
        refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
        · show (BitVec.setWidth 32 (w32 _ _)).toNat = _
          rw [w32_lo', ← hgd1]; exact hnm
        · show (BitVec.setWidth 32 (w32 _ _ >>> 32)).toNat = _
          rw [w32_hi', ← hgd1]; exact hty
        · show ListIn _ _ _ a.a.cvw[2 * g.i + 1] _
          rw [← hgd2]; exact hlps
        · show (w32 _ _).toNat = _
          rw [w32_toNat, ← hgd3]
          rw [show (BitVec.setWidth 32 (a.a.rs.getD (6 * g.i + 1) 0#64)).toNat = a.a.p.majorIdxAt g.i from hmi,
            show (BitVec.setWidth 32 (a.a.rs.getD (6 * g.i + 1) 0#64 >>> 32)).toNat
              = a.a.p.rulePrefixAt g.i from hrp]
        · rw [← hmi]; exact BitVec.isLt _
        · rw [← hrp]; exact BitVec.isLt _
      have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
        have h48 := harea.below (n := 48) (by lia)
        rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by
          rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h48
      have hrtle1 : a.rt.toNat ≤ (rtAt T a (g.i + 1)).toNat := by lia
      xcallX hcm with (⟨a.S, a.B, feI a.a.p a.a.cvGs a.a.recCls a.fe g.i, g.x, feRBumped g.i a.σ, g.φ, a.lo,
          a.lim,
          a.rb, rtAt T a (g.i + 1), a.rl,
          ⟨s1.regs.rax.toBitVec,
            [6#64, w32 (BitVec.setWidth 32 a.a.cvw[2 * g.i]) (BitVec.setWidth 32 (a.a.cvw[2 * g.i] >>> 32)),
              a.a.cvw[2 * g.i + 1],
              w32 (BitVec.setWidth 32 a.a.rs[6 * g.i + 1]) (BitVec.setWidth 32 (a.a.rs[6 * g.i + 1] >>> 32)),
              0#64, 0#64, 0#64, 0#64],
            .recInfo a.a.cvGs[g.i] (a.a.p.majorIdxAt g.i) (a.a.p.rulePrefixAt g.i) false [],
            a.a.b, a.a.R, a.a.W⟩⟩ : IArgs T CmA) (frame := F2)
      case hmem =>
        delta IAt
        dsimp only
        rw [memRegion_split_below (lo := a.lo) (r := s.regs.rsp.toBitVec) (n := 8) (by lia), words8]
        xent
      case h14 => show s.regs.r14.toBitVec = a.S; rw [h14e]; exact hS
      case h15 => show s.regs.r15.toBitVec = a.B; rw [h15e]; exact hB
      case hregs => exact ⟨by first | rfl | decide | simp, rfl, hdesc, hlive, htop⟩
      case hrep => exact hrep
      case htop => exact Nat.le_trans hfl hfut
      case hlo => exact hlim
      case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hroom => exact hroomA
      case hacc => exact hka
      case hracc => exact hra.mono hrtle1 hroomA.le2
      case hxacc => exact ⟨RdOK.of_wr hwrD, hbacc, hroacc, hwracc⟩
      case harea => exact harea'
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf => first | rfl | exact hdfs
      case hend =>
        intro ra' a' s' hg hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14e
        · rw [F7.callEntry_r15]; exact h15e
        · exact end_anyR hm' (by xent)
      case hret =>
        intro s2 v σ2 x2 φ2 rt2 hM2 _ hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 hCR
        cases v
        have hσ2 : σ2 = feRBumped g.i a.σ := by
          have h : (Except.ok ((), feRBumped g.i a.σ) : Except _ (Unit × RState))
              = Except.ok ((), σ2) := hM2
          injection h with h'
          exact (congrArg Prod.snd h').symm
        subst hσ2
        delta IAt
        dsimp only
        refine wpS_sat_pure (φ := rt2 = rtAt T a (g.i + 1)) (by xent) ?_
        intro hrt2e
        subst hrt2e
        have E5 := fun (_ : Unit) => (⟨⟨htsp, hrbxv, hr12v, hr13v, h14e, h15e, hdfs, hS, hB⟩, ⟨hs0, hal, hfl, hfut,
            hlim, hneed, hdi0, hsi0, hneed'⟩, ⟨hs40, hts, hvs, hnz, hne, hpos, hle2g, hr1, hr2⟩, ⟨hc1, hc2, hrsp8,
            hrt_le, hr64, hrtS, hrax1, hle1, h64⟩, ⟨hrtA, hmi, hrp, hnm, hty, hgd1, hgd2, hgd3, hlo1⟩, ⟨hrtle1, hφ2,
            hM2, hrt2⟩⟩ :
            (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _))
        clear htsp hrbxv hr12v hr13v h14e h15e hdfs hS hB hs0 hal hfl hfut hlim hneed hdi0 hsi0 hneed' hs40 hts hvs
          hnz hne hpos hle2g hr1 hr2 hc1 hc2 hrsp8 hrt_le hr64 hrtS hrax1 hle1 h64 hrtA hmi hrp hnm hty hgd1 hgd2 hgd3
          hlo1 hrtle1 hφ2 hM2 hrt2
        xstep 2
        all_goals refine match E5 () with
          | ⟨⟨htsp, hrbxv, hr12v, hr13v, h14e, h15e, hdfs, hS, hB⟩, ⟨hs0, hal, hfl, hfut, hlim, hneed, hdi0, hsi0,
            hneed'⟩, ⟨hs40, hts, hvs, hnz, hne, hpos, hle2g, hr1, hr2⟩, ⟨hc1, hc2, hrsp8, hrt_le, hr64, hrtS, hrax1,
            hle1, h64⟩, ⟨hrtA, hmi, hrp, hnm, hty, hgd1, hgd2, hgd3, hlo1⟩, ⟨hrtle1, hφ2, hM2, hrt2⟩⟩ => ?_
        xcallW hop with (⟨a.S, a.B, feI a.a.p a.a.cvGs a.a.recCls a.fe g.i, x2, feRBumped g.i a.σ, φ2, a.lo,
            a.lim,
            a.rb, rtAt T a (g.i + 1), a.rl,
            ⟨s2.regs.rax.toBitVec,
              .recInfo a.a.cvGs[g.i] (a.a.p.majorIdxAt g.i) (a.a.p.rulePrefixAt g.i) false []⟩⟩ :
            IArgs T OvA) (frame := F3)
        case hmem =>
          delta IAt
          dsimp only
          xent
        case h14 => show s.regs.r14.toBitVec = a.S; rw [h14e]; exact hS
        case h15 => show s.regs.r15.toBitVec = a.B; rw [h15e]; exact hB
        case hregs =>
          exact ⟨rfl, node_of_liveNm hlive.2.1,
            ConLecheX86.Compose.Bridge.ovl_pushOK_of_desc hrep.1.wf hdesc hlive⟩
        case hrep => exact hrep2
        case htop => exact Nat.le_trans hφ2 (Nat.le_trans hfl hfut)
        case hlo => exact hlim
        case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
        case hroom => exact hroomA
        case hw => exact hCR
        case hacc => exact hka2
        case hracc => exact hra.mono hrtle1 hroomA.le2
        case hxacc => trivial
        case harea => exact harea'
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
        case hdf => first | rfl | exact hdfs
        case hend =>
          intro ra' a' s' hg hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14]; exact h14e
          · rw [F7.callEntry_r15]; exact h15e
          · exact end_anyR hm' (by xent)
        case hret =>
          intro s3 v3 σ3 x3 φ3 rt3 hM3 _ hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3
          cases v3
          have hσ3 : σ3 = feRBumped (g.i + 1) a.σ := by
            have h : (Except.ok ((), T.I.bumpGen (feRBumped g.i a.σ)) : Except _ (Unit × RState))
                = Except.ok ((), σ3) := hM3
            injection h with h'
            exact (congrArg Prod.snd h').symm.trans (bumpGen_feRBumped T g.i a.σ)
          subst hσ3
          delta IAt
          dsimp only
          refine wpS_sat_pure (φ := rt3 = rtAt T a (g.i + 1)) (by xent) ?_
          intro hrt3e
          subst hrt3e
          have E6 := fun (_ : Unit) => (⟨⟨htsp, hrbxv, hr12v, hr13v, h14e, h15e, hdfs, hS, hB⟩, ⟨hs0, hal, hfl, hfut,
              hlim, hneed, hdi0, hsi0, hneed'⟩, ⟨hs40, hts, hvs, hnz, hne, hpos, hle2g, hr1, hr2⟩, ⟨hc1, hc2, hrsp8,
              hrt_le, hr64, hrtS, hrax1, hle1, h64⟩, ⟨hrtA, hmi, hrp, hnm, hty, hgd1, hgd2, hgd3, hlo1⟩, ⟨hrtle1, hφ2,
              hM2, hrt2, hφ3, hM3, hrt3⟩⟩ :
              (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
              _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _
              ∧ _ ∧ _))
          clear htsp hrbxv hr12v hr13v h14e h15e hdfs hS hB hs0 hal hfl hfut hlim hneed hdi0 hsi0 hneed' hs40 hts hvs
            hnz hne hpos hle2g hr1 hr2 hc1 hc2 hrsp8 hrt_le hr64 hrtS hrax1 hle1 h64 hrtA hmi hrp hnm hty hgd1 hgd2
            hgd3 hlo1 hrtle1 hφ2 hM2 hrt2 hφ3 hM3 hrt3
          xrun hk
          all_goals refine match E6 () with
            | ⟨⟨htsp, hrbxv, hr12v, hr13v, h14e, h15e, hdfs, hS, hB⟩, ⟨hs0, hal, hfl, hfut, hlim, hneed, hdi0, hsi0,
              hneed'⟩, ⟨hs40, hts, hvs, hnz, hne, hpos, hle2g, hr1, hr2⟩, ⟨hc1, hc2, hrsp8, hrt_le, hr64, hrtS, hrax1,
              hle1, h64⟩, ⟨hrtA, hmi, hrp, hnm, hty, hgd1, hgd2, hgd3, hlo1⟩, ⟨hrtle1, hφ2, hM2, hrt2, hφ3, hM3,
              hrt3⟩⟩ => ?_
          xcut (.loop ⟨g.i + 1, x3, φ3⟩)
          · unfold LoopRegs
            try dsimp only
            refine ⟨htsp, ?_, ?_, ?_, ?_, show g.i + 1 ≤ a.a.cvGs.length by lia, h14e, h15e, ?_,
              hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, ?_,
              ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo2 hgeo3), hka3,
              Nat.le_trans hφ3 (Nat.le_trans hφ2 hfl),
              fun u hu hp => (hext3_pk u hu hp).trans ((hext2_pk u hu hp).trans (hfl_pk u hu hp)),
              show (rtAt T a (g.i + 1)).toNat
                = a.rt.toNat + round8 (4 * a.a.cvGs.length) + 64 * (g.i + 1) by lia, hroomA⟩
            · show s.regs.rbx.toBitVec + 48#64
                  = a.a.hdr.getD 8 0#64 + BitVec.ofNat 64 (48 * (g.i + 1))
              rw [hrbxv, BitVec.add_assoc]
              congr 1
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              lia
            · show s.regs.r12.toBitVec + 16#64 = a.a.cvA + BitVec.ofNat 64 (16 * (g.i + 1))
              rw [hr12v, BitVec.add_assoc]
              congr 1
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              lia
            · show s.regs.r13.toBitVec + 4#64 = a.rt + BitVec.ofNat 64 (4 * (g.i + 1))
              rw [hr13v, BitVec.add_assoc]
              congr 1
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              lia
            · show (s.regs.rbp.toBitVec - 1#64).toNat = a.a.cvGs.length - (g.i + 1)
              rw [BitVec.toNat_sub]
              simp only [BitVec.toNat_ofNat]
              have := s.regs.rbp.toBitVec.isLt
              lia
            · first | rfl | exact hdfs
            · show KRep T.V (feI a.a.p a.a.cvGs a.a.recCls a.fe (g.i + 1)) x3 (feRBumped (g.i + 1) a.σ)
              rw [feI_succ _ _ _ _ hlt hrcl]
              exact hrep3
          · show _ ⊨ _
            rw [words8, hrbxv, hr12v, hr13v] at hm
            unfold loopMem
            try dsimp only
            rw [hrbxv, hr12v, ← rs_step _ _ _ (by lia), ← cv_step _ _ _ (by lia),
              hr1, pointsToWords64RO_cons, hr2, pointsToWords64RO_cons,
              hc1, pointsToWords64RO_cons, hc2, pointsToWords64RO_cons]
            rw [iblist_step _ _ _ (by rw [vsOf_length]; exact hlt), vsOf_get _ hlt, hlo1,
              show a.rt + BitVec.ofNat 64 (4 * (g.i + 1)) = a.rt + BitVec.ofNat 64 (4 * g.i) + 4#64 by
                rw [BitVec.add_assoc]
                congr 1
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                lia]
            rw [show 64 * (g.i + 1) = 64 * g.i + 64 by lia,
              memRegion_split (a.rt + BitVec.ofNat 64 (round8 (4 * a.a.cvGs.length))) (64 * g.i) 64
                (by lia),
              show a.rt + BitVec.ofNat 64 (round8 (4 * a.a.cvGs.length)) + BitVec.ofNat 64 (64 * g.i)
                  = s1.regs.rax.toBitVec by
                rw [hrax1]
                show _ = rtAt T a g.i
                unfold rtAt
                rw [BitVec.add_assoc]
                congr 1
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                lia,
              mr64]
            rw [show a.a.hdr.getD 8 0#64 + BitVec.ofNat 64 (48 * g.i) + 8#64 + 8#64
                  = a.a.hdr.getD 8 0#64 + BitVec.ofNat 64 (48 * g.i) + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
              show a.a.cvA + BitVec.ofNat 64 (16 * g.i) + 8#64 + 8#64
                  = a.a.cvA + BitVec.ofNat 64 (16 * g.i) + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
            xsep hm
          · show a.a.cvGs.length - (g.i + 1) < a.a.cvGs.length - g.i; lia

/-- **`ib_class_fe_r` meets `ClassFeR.feRC`** on every host that holds the file's code, at every placement `k`,
whenever the code at `ib_alloc`, `ib_crec_make` and `ovl_push` meets its contract. -/
theorem feR_meets_code {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (CR : T.V.Env → BitVec 64 → CInfoH → Prop)
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hcm : (crecMakeIC T CR nd).Meets 0 (Kraken.Labels.label! "ib_crec_make"))
    (hop : (ovlPushICN T CR nd).Meets 0 (Kraken.Labels.label! "ovl_push")) :
    (feRC T nd).Meets 0 (Kraken.Labels.label! "ib_class_fe_r") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label
    (fun | .entry => r_entry T hk nd halloc x R ra t
         | .loop g => r_loop T hk nd CR halloc hcm hop x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.G4.P3.FeR
