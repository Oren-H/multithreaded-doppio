import ConLecheX86.F2.Prove.F7.V13.DefeqLazyCuts
import ConLecheX86.F2.Prove.F7.V13.TwoPairsCode
import ConLecheX86.F2.Prove.F7.V13.TwoPairsModel

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC
open ConLecheX86.F2.Prove.F7.V13.DefeqLazy (IsApp InMemR FrameB)

namespace ConLecheX86.F2.Prove.F7.V13.TwoPairs
open_if_ns ConLecheX86.Prove

def pw (q : Handle × Handle) : BitVec 64 := BitVec.setWidth 64 (BitVec.ofNat 32 q.2) <<< 32 ||| BitVec.setWidth 64 (BitVec.ofNat 32 q.1)

def pws (ps : List (Handle × Handle)) : List (BitVec 64) := ps.map pw

theorem pw_lo (q : Handle × Handle) : BitVec.setWidth 32 (pw q) = BitVec.ofNat 32 q.1 := by
  unfold pw
  generalize BitVec.ofNat 32 q.1 = x, BitVec.ofNat 32 q.2 = y
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

theorem pw_hi (q : Handle × Handle) : BitVec.setWidth 32 (pw q >>> 32) = BitVec.ofNat 32 q.2 := by
  unfold pw
  generalize BitVec.ofNat 32 q.1 = x, BitVec.ofNat 32 q.2 = y
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : i < 64 := by lia
  have h2 : 32 + i < 64 := by lia
  simp [hi, h1, h2]

theorem pws_region (a : BitVec 64) (ps : List (Handle × Handle)) (hs : 8 * ps.length ≤ 2 ^ 64) : (a ↦₆₄* pws ps) ⊢ memRegion a (8 * ps.length) := by
  induction ps generalizing a with
    | nil => rw [show pws [] = [] from rfl, List.length_nil, Nat.mul_zero, pointsToWords64_nil, memRegion_zero]; exact entails_refl _
    | cons q ps ih =>
      rw [List.length_cons] at hs ⊢
      rw [show pws (q :: ps) = pw q :: pws ps from rfl, pointsToWords64_cons, show 8 * (ps.length + 1) = 8 + 8 * ps.length by lia, memRegion_split a 8 _ (by lia)]
      exact sepConj_mono (pointsTo64_memRegion _ _) (ih _ (by lia))

/-! ## The memory -/

variable [XHost] (V : KView)

def PMem (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (y : KImg V) (φ : Nat) (aw bw : BitVec 32) (dw b0 : BitVec 64) (C : SepProp) (p : BitVec 64) (pd : Nat)
    (ps : List (Handle × Handle)) : SepProp :=
  ((b0 + 40#64) ↦₆₄ ra.toBitVec) ∗ ((b0 + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ C ∗ memRegion (b0 + 20#64) 4 ∗ ((b0 + 16#64) ↦₃₂ aw) ∗ ((b0 + 8#64) ↦₆₄ dw) ∗
    memRegion (b0 + 4#64) 4 ∗ (b0 ↦₃₂ bw) ∗
    (KCells V x.S x.B y ∗ KnotWords x.S x.lim φ x.e ∗ memRegion x.lo (p.toNat - x.lo.toNat)) ∗ memRegion p pd ∗ ((b0 - BitVec.ofNat 64 (8 * ps.length)) ↦₆₄* pws ps) ∗ R

omit [XHost] in
theorem PMem.back {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t : MachineData} {y : KImg V} {φ : Nat} {aw bw : BitVec 32} {dw b0 : BitVec 64} {C : SepProp} {p : BitVec 64} {pd : Nat}
    {ps : List (Handle × Handle)} (hC : C ⊢ memRegion (b0 + 24#64) 8) (hlo : x.lo.toNat ≤ p.toNat) (hp : p.toNat + pd + 8 * ps.length = b0.toNat) :
    PMem V x R ra t y φ aw bw dw b0 C p pd ps ⊢ InMemR V x R ra t y φ aw bw dw b0 := by
  have hb := b0.isLt
  have e1 : memRegion x.lo (b0.toNat - x.lo.toNat) = memRegion x.lo (p.toNat - x.lo.toNat) ∗ memRegion p pd ∗ memRegion (b0 - BitVec.ofNat 64 (8 * ps.length)) (8 * ps.length) := by
    rw [show b0.toNat - x.lo.toNat = (p.toNat - x.lo.toNat) + (pd + 8 * ps.length) by lia, memRegion_split _ _ _ (by lia),
      show x.lo + BitVec.ofNat 64 (p.toNat - x.lo.toNat) = p by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), memRegion_split p pd (8 * ps.length) (by lia),
      show p + BitVec.ofNat 64 pd = b0 - BitVec.ofNat 64 (8 * ps.length) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  have e2 := pws_region (b0 - BitVec.ofNat 64 (8 * ps.length)) ps (by lia)
  unfold PMem InMemR
  rw [e1]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono hC (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left e2))))))))))) ?_
  exact Entails.of_eq (by ac_rfl)

/-! ## What holds at the cuts -/

structure Fix (x : KArgs V HHD) (t : MachineData) (dw b0 : BitVec 64) : Prop where
  top : b0.toNat + 40 = t.regs.rsp.toBitVec.toNat
  dep : dw.toNat = x.a.d
  al : b0.toNat % 16 = 0
  lo : x.lo.toNat + 8 ≤ b0.toNat
  area : StackArea x.lo (b0 - 8#64)
  rd : RdOK b0 48
  wr : WrOK b0 48
  lim : x.lo.toNat + cStackSlack ≤ x.lim.toNat
  cells : t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B
  acc : KAcc V x.S x.B x.x

structure Now (n : Nat) (x : KArgs V HHD) (t : MachineData) (b0 : BitVec 64) (σ : RState) (y : KImg V) (φ : Nat) (s : MachineData) : Prop where
  bx : s.regs.rbx.toBitVec = b0
  df : s.df = false
  kept : Kept t s
  bp : s.regs.rbp = t.regs.rbp
  r12 : s.regs.r12 = t.regs.r12
  r13 : s.regs.r13 = t.regs.r13
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  fn : φ ≤ n
  ft : φ ≤ fuelTop
  fx : φ ≤ x.φ
  rep : KRep V x.fe y σ
  geo : KGeom V x.x y
  ext : x.σ.store.Ext σ.store
  pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ.store x.x.img y.img
  la : LiveE σ.store x.a.a
  lb : LiveE σ.store x.a.b

variable (K : EnvV → Nat → Bool → KnotH)

noncomputable abbrev Dst (n : Nat) (x : KArgs V HHD) : RM Bool := M3c.defeqStuckHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b

def Goal (n : Nat) (x : KArgs V HHD) (σ0 : RState) (ps : List (Handle × Handle)) (σ : RState) : Prop :=
  ∀ v σ', PRun x.fe x.e (K x.fe n x.e) x.a.d ps σ = .ok (v, σ') →
    Dst V K n x σ0 = if v then .ok (true, σ') else M3c.stuckIrrelHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b σ'

structure Side (st : Store) (a : Handle) (c : Handle) (A : List Handle) : Prop where
  fn : Red.appFnS st a = Red.appFnS st c
  args : Red.appArgsAccS st a [] = Red.appArgsAccS st c A
  live : LiveE st c
  mem : ∀ z ∈ A, LiveE st z

/-- The cuts. -/
inductive Cut (V : KView) where
  | walk (c d : Handle) (A B : List Handle)
  | down (c d : Handle) (A B : List Handle)
  | fin (c d : Handle) (A B : List Handle)
  | loop (σ : RState) (y : KImg V) (φ : Nat) (all ps : List (Handle × Handle)) (p : BitVec 64) (pd : Nat)
  | no (σ : RState) (y : KImg V) (φ : Nat)
  | yes (σ : RState) (y : KImg V) (φ : Nat)

structure Stk (x : KArgs V HHD) (b0 : BitVec 64) (ps : List (Handle × Handle)) (s : MachineData) : Prop where
  sp : s.regs.rsp.toBitVec = b0 - BitVec.ofNat 64 (8 * ps.length)
  fit : 8 * ps.length ≤ b0.toNat
  lim : ps ≠ [] → x.lim.toNat ≤ b0.toNat - 8 * ps.length + 8

def cuts (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σ0 : RState) (y0 : KImg V) (φ0 : Nat) (aw bw : BitVec 32) (dw b0 : BitVec 64) : Cuts (Cut V) where
  lab
    | .walk .. => "defeq_two_types__walk"
    | .down .. => "defeq_two_types__down"
    | .fin .. => "defeq_two_types__end"
    | .loop .. => "defeq_two_types__loop"
    | .no .. => "defeq_two_types__no"
    | .yes .. => "defeq_two_types__yes"
  pre
    | .walk c d A B => fun s => Now V n x t b0 σ0 y0 φ0 s ∧ Stk V x b0 (Dif A B) s ∧ Side σ0.store x.a.a c A ∧ Side σ0.store x.a.b d B ∧ A.length = B.length ∧
        IsApp σ0 c ∧ IsApp σ0 d ∧ s.regs.rdi.toBitVec.toNat = c ∧ s.regs.rsi.toBitVec.toNat = d
    | .down c d A B => fun s => Now V n x t b0 σ0 y0 φ0 s ∧ (∃ f g u v A' B', A = u :: A' ∧ B = v :: B' ∧ σ0.store.viewE? c = some (.app f u) ∧ σ0.store.viewE? d = some (.app g v) ∧
          Side σ0.store x.a.a c A' ∧ Side σ0.store x.a.b d B') ∧ Stk V x b0 (Dif A B) s ∧ A.length = B.length ∧
        s.regs.rdi.toBitVec.toNat = c ∧ s.regs.rsi.toBitVec.toNat = d
    | .fin c d A B => fun s => Now V n x t b0 σ0 y0 φ0 s ∧ Stk V x b0 (Dif A B) s ∧ Side σ0.store x.a.a c A ∧ Side σ0.store x.a.b d B ∧ A.length = B.length ∧
        ¬ (IsApp σ0 c ∧ IsApp σ0 d) ∧ s.regs.rdi.toBitVec.toNat = c ∧ s.regs.rsi.toBitVec.toNat = d
    | .loop σ y φ all ps p pd => fun s => Now V n x t b0 σ y φ s ∧ s.regs.rsp.toBitVec = p ∧ p.toNat % 16 = 0 ∧ p.toNat + pd + 8 * all.length = b0.toNat ∧ pd ≤ 8 ∧
        (all ≠ [] → x.lim.toNat ≤ p.toNat + 16) ∧ x.lo.toNat ≤ p.toNat ∧ ps <:+ all ∧ Goal V K n x σ0 ps σ ∧ ∀ q ∈ ps, LiveE σ.store q.1 ∧ LiveE σ.store q.2
    | .no σ y φ => fun s => Now V n x t b0 σ y φ s ∧ Dst V K n x σ0 = M3c.stuckIrrelHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b σ
    | .yes σ y φ => fun s => Now V n x t b0 σ y φ s ∧ Dst V K n x σ0 = .ok (true, σ)
  mem
    | .walk _ _ A B | .down _ _ A B | .fin _ _ A B => fun s => SepProp.Satisfies (PMem V x R ra t y0 φ0 aw bw dw b0 (memRegion (b0 + 24#64) 8) s.regs.rsp.toBitVec 0 (Dif A B))
    | .loop _ y φ all ps p pd => fun _ => SepProp.Satisfies (PMem V x R ra t y φ aw bw dw b0 ((b0 + 24#64) ↦₆₄ (b0 - BitVec.ofNat 64 (8 * ps.length))) p pd all)
    | .no _ y φ | .yes _ y φ => fun _ => SepProp.Satisfies (InMemR V x R ra t y φ aw bw dw b0)
  meas
    | .walk c .. => fun _ => b0.toNat + 3 + (3 * c + 2)
    | .down c .. => fun _ => b0.toNat + 3 + (3 * c + 1)
    | .fin .. => fun _ => b0.toNat + 3
    | .loop _ _ _ _ ps _ _ => fun _ => 2 + ps.length
    | .no .. => fun _ => 1
    | .yes .. => fun _ => 1

end ConLecheX86.F2.Prove.F7.V13.TwoPairs
