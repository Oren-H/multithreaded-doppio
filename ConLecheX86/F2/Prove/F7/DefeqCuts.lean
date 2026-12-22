import ConLecheX86.F2.Prove.F7.DefeqC
import ConLecheX86.Hand.Prove.F7.DefeqPair
import ConLecheX86.Hand.Prove.F7.DefeqPairPut
import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.F2.Prove.Kept.PutLemmas
import ConLecheX86.F2.Prove.Kept.NresBit
import ConLecheX86.M3k.Fresh
import ConLecheX86.Prove.Kept.PmGet
import ConLecheX86.Prove.F7.ProofIrrel
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Hand.Prove.F7.DefeqPair (PairKView PairPutI)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.F2.Prove.F7.DefeqC
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Defeq
open_if_ns ConLecheX86.Prove

/-! ## The memo wrapper's three runs (M3k's `memoB`) -/

section Model

variable {fe : EnvV} {e : Bool} {body : Nat → Handle → Handle → RM Bool} {d : Nat} {a b : Handle}
  {σ σ1 σ2 σ3 : RState} {r : Bool}

theorem memo_refl (h : a = b) : memoB fe e body d a b σ = .ok (true, σ) := by
  subst h
  simp only [memoB, beq_self_eq_true, ↓reduceIte]
  rfl

theorem memo_hit (hab : a ≠ b) (hp : probeB fe e a b σ = .ok (some r, σ1)) :
    memoB fe e body d a b σ = .ok (r, σ1) := by
  have hne : (a == b) = false := by simpa using hab
  simp only [memoB, hne, Bool.false_eq_true, ↓reduceIte]
  rw [RM.bind_ok hp]
  rfl

theorem memo_miss (hab : a ≠ b) (hp : probeB fe e a b σ = .ok (none, σ1)) (hb : body d a b σ1 = .ok (r, σ2))
    (hu : putBM fe e a b r σ2 = .ok ((), σ3)) : memoB fe e body d a b σ = .ok (r, σ3) := by
  have hne : (a == b) = false := by simpa using hab
  simp only [memoB, hne, Bool.false_eq_true, ↓reduceIte]
  rw [RM.bind_ok hp]
  show (do let r ← body d a b; putBM fe e a b r; pure r : RM Bool) σ1 = _
  rw [RM.bind_ok hb, RM.bind_ok hu]
  rfl

end Model

/-! ## Small facts -/

theorem fuel_sub1 {φ : Nat} (h1 : 1 ≤ φ) (h2 : φ < 2 ^ 64) :
    BitVec.ofNat 64 φ - 1#64 = BitVec.ofNat 64 (φ - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem fuel_pos {φ : Nat} (h : (BitVec.ofNat 64 φ).ult 1#64 = false) (h2 : φ < 2 ^ 64) : 1 ≤ φ := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
  omega

/-- The 32-bit identity test on two handles below `2^32`: equal. -/
theorem eq32 {r1 r2 : BitVec 64} {a b : Nat} (h1 : r1.toNat = a) (h2 : r2.toNat = b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) (h : BitVec.setWidth 32 r1 = BitVec.setWidth 32 r2) : a = b := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h1, h2, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact this

/-- The 32-bit identity test on two handles: not equal. -/
theorem ne32 {r1 r2 : BitVec 64} {a b : Nat} (h1 : r1.toNat = a) (h2 : r2.toNat = b)
    (h : (BitVec.setWidth 32 r1 == BitVec.setWidth 32 r2) = false) : a ≠ b := by
  rintro rfl
  have e : BitVec.setWidth 32 r1 = BitVec.setWidth 32 r2 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h1, h2]
  simp [e] at h

/-- `pm_get`'s answer `0`: none. -/
theorem pg_none {v : BitVec 64} {o : Option Bool} (h : v.toNat = pgCode o) (h0 : BitVec.setWidth 32 v = 0#32) :
    o = none := by
  have := congrArg BitVec.toNat h0
  rw [BitVec.toNat_setWidth, h] at this
  cases o with
  | none => rfl
  | some r => cases r <;> simp [pgCode] at this

/-- `pm_get`'s answer not `0`: `some r` with `eax = r + 1`. -/
theorem pg_some {v : BitVec 64} {o : Option Bool} (h : v.toNat = pgCode o)
    (h0 : (BitVec.setWidth 32 v == 0#32) = false) : ∃ r, o = some r ∧ v.toNat = r.toNat + 1 := by
  cases o with
  | none =>
    exfalso
    have e : v = 0#64 := BitVec.eq_of_toNat_eq (by simpa [pgCode] using h)
    subst e; simp at h0
  | some r => exact ⟨r, rfl, h⟩

/-- A `Bool` in a 32-bit register, zero-extended. -/
theorem zxB {r : BitVec 64} {v : Bool} (h : r.toNat = v.toNat) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = v.toNat :=
  zx32 h (by cases v <;> decide)

/-- `subl $1, %eax` on `r + 1`: `r`. -/
theorem hit_sub {v : BitVec 64} {r : Bool} (h : v.toNat = r.toNat + 1) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 v - 1#32)).toNat = r.toNat := by
  have hv : v = BitVec.ofNat 64 (r.toNat + 1) := BitVec.eq_of_toNat_eq (by rw [h]; cases r <;> rfl)
  subst hv
  cases r <;> rfl
/-- The model's defeq probe reads the state and keeps it. -/
theorem probe_run (fe : EnvV) (e : Bool) (a b : Handle) (σ : RState) :
    probeB fe e a b σ = .ok (ConLecheX86.Link.probeBVal fe e a b σ, σ) :=
  ConLecheX86.Link.probeB_run fe e a b σ

/-- A lasting entry answers the model's probe. -/
theorem probeV_last {fe : EnvV} {e : Bool} {a b : Handle} {σ : RState} {r : Bool} (h : σ.getB e (a, b) = some r) :
    ConLecheX86.Link.probeBVal fe e a b σ = some r := by
  unfold ConLecheX86.Link.probeBVal
  show (match σ.getB e (a, b) with | some r => some r | none => _) = _
  rw [h]

/-- No lasting entry and both keys resolved: the model's probe answers none. -/
theorem probeV_res {fe : EnvV} {e : Bool} {a b : Handle} {σ : RState} (h : σ.getB e (a, b) = none)
    (ha : σ.store.resBit a = true) (hb : σ.store.resBit b = true) :
    ConLecheX86.Link.probeBVal fe e a b σ = none := by
  unfold ConLecheX86.Link.probeBVal
  show (match σ.getB e (a, b) with | some r => some r | none => _) = _
  rw [h, ha, hb]
  simp

/-- No lasting entry and a key not resolved: the model's probe is the phase probe. -/
theorem probeV_phase {fe : EnvV} {e : Bool} {a b : Handle} {σ : RState} (h : σ.getB e (a, b) = none)
    (hab : (σ.store.resBit a && σ.store.resBit b) = false) :
    ConLecheX86.Link.probeBVal fe e a b σ = if fe.ovl.isEmpty then none else σ.getP e (a, b) := by
  unfold ConLecheX86.Link.probeBVal
  show (match σ.getB e (a, b) with | some r => some r | none => _) = _
  rw [h, hab]
  cases fe.ovl.isEmpty <;> simp

/-- `pgCode` is `0` only at none. -/
theorem pg_zero {o : Option Bool} (h : pgCode o = 0) : o = none := by
  cases o with
  | none => rfl
  | some r => simp [pgCode] at h

/-- A value byte with no borrow on `subl $1`: the probe's answer is some `r`, and `eax - 1` is `r`. -/
theorem vbyte_hit {w : BitVec 64} {o : Option Bool} (hv : X86WP.Heap.fld w.toNat 0 8 = pgCode o)
    (hc : (BitVec.setWidth 32 (BitVec.setWidth 8 w)).ult 1#32 = false) :
    ∃ r, o = some r ∧ (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 w) - 1#32)).toNat = r.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hc
  simp only [X86WP.Heap.fld, Nat.pow_zero, Nat.div_one] at hv
  cases o with
  | none => simp only [pgCode] at hv; omega
  | some r =>
    refine ⟨r, rfl, ?_⟩
    simp only [pgCode] at hv
    have := Bool.toNat_le r
    simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

/-- A value byte with a borrow on `subl $1` (the byte is `0`): the probe's answer is none. -/
theorem vbyte_miss {w : BitVec 64} {o : Option Bool} (hv : X86WP.Heap.fld w.toNat 0 8 = pgCode o)
    (hc : (BitVec.setWidth 32 (BitVec.setWidth 8 w)).ult 1#32 = true) : o = none := by
  apply pg_zero
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hc
  simp only [X86WP.Heap.fld, Nat.pow_zero, Nat.div_one] at hv
  omega

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The knot's cells but the PAIR's. -/
def KRestP (P : PairKView V) (S B : BitVec 64) (x : KImg V) : SepProp :=
  StoreCells2 B S x.img ∗ V.T.cells S x.tv ∗ V.envCells S B x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ P.rest S B x.kept

/-- The knot's cells with the PAIR's in front. -/
theorem kcells_pair (P : PairKView V) (S B : BitVec 64) (x : KImg V) :
    KCells V S B x = (ConLecheX86.Prove.Kept.PairCells S (P.pi x.kept) ∗ KRestP V P S B x) := by
  unfold KCells KRestP
  rw [P.cells]
  ac_rfl

/-- The address of the PAIR's set of the key `(a, b)`. -/
def setAddr (p : ConLecheX86.Prove.Kept.PairImg) (a b : Nat) : BitVec 64 :=
  p.base + ((11400714819323198485#64 * ConLecheX86.Prove.Kept.PairImg.key a b) >>> (59 - p.lg) &&&
    18446744073709551584#64)

/-- What holds of the call throughout: the arguments and the access facts at the entry `t`, the fuel, the room, two
different handles. -/
def Stat (n : Nat) (x : KArgs V HHD) (t : MachineData) : Prop :=
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ LiveE x.σ.store x.a.a ∧
    LiveE x.σ.store x.a.b ∧ KRep V x.fe x.x x.σ ∧ x.φ ≤ n ∧ x.φ ≤ fuelTop ∧
    x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ KAcc V x.S x.B x.x ∧ StackArea x.lo t.regs.rsp.toBitVec ∧ 1 ≤ x.φ ∧
    x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ x.a.a ≠ x.a.b

omit [XHost] in
/-- The registers that every instruction and call inside the 40-byte frame keeps. -/
def InF (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s

/-- The arguments in `rdi`, `rsi`, `rdx`. -/
def Args3 (x : KArgs V HHD) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec.toNat = x.a.a ∧ s.regs.rsi.toBitVec.toNat = x.a.b ∧ s.regs.rdx.toBitVec.toNat = x.a.d

/-- The knot's cells at the image `x1` and the fuel `φ1`, the stack area below the frame, and the rest `F`. -/
def CMem (x : KArgs V HHD) (x1 : KImg V) (φ1 : Nat) (t : MachineData) (F : SepProp) : SepProp :=
  KCells V x.S x.B x1 ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ1) ∗
      ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗
    memRegion x.lo ((t.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat) ∗ F

/-- The frame: the key, the set's address, the middle slots `M`; the return cell; the caller's memory. -/
def FTop (x : KArgs V HHD) (P : PairKView V) (R : SepProp) (ra : Int64) (t : MachineData) (M : SepProp) : SepProp :=
  ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ setAddr (P.pi x.x.kept) x.a.a x.a.b) ∗ M ∗
    (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R

omit [XHost] in
/-- The middle slots, unwritten. -/
def FMid (t : MachineData) : SepProp :=
  memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 4 ∗
    memRegion (t.regs.rsp.toBitVec - 12#64) 4 ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8

inductive Cut | entry | miss | ask | body (x1 : KImg V) (φ1 : Nat)

def cuts (P : PairKView V) (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut V) where
  lab
    | .entry => "defeq"
    | .miss => "defeq__miss"
    | .ask => "defeq__ask"
    | .body _ _ => "defeq__body"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (defeqC V K n).args x s ∧ (defeqC V K n).acc x s
    | .miss => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (defeqC V K n).args x s ∧ (defeqC V K n).acc x s ∧
        1 ≤ x.φ ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ x.a.a ≠ x.a.b ∧ x.σ.getB x.e (x.a.a, x.a.b) = none ∧
        s.regs.r8.toBitVec = ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b ∧
        s.regs.rax.toBitVec = (P.pi x.x.kept).base + ((11400714819323198485#64 *
          ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b) >>> (59 - (P.pi x.x.kept).lg) &&& 18446744073709551584#64)
    | .ask => fun s => InF t s ∧ Args3 V x s ∧ Stat V n x t ∧ x.σ.getB x.e (x.a.a, x.a.b) = none ∧
        (x.σ.store.resBit x.a.a && x.σ.store.resBit x.a.b) = false
    | .body x1 φ1 => fun s => InF t s ∧ Args3 V x s ∧ Stat V n x t ∧
        ConLecheX86.Link.probeBVal x.fe x.e x.a.a x.a.b x.σ = none ∧ KRep V x.fe x1 x.σ ∧ KGeom V x.x x1 ∧
        ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store x.σ.store x.x.img x1.img ∧ φ1 ≤ x.φ - 1
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          R))
    | .miss => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 (x.φ - 1)) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          R))
    | .ask => fun s => SepProp.Satisfies (CMem V x x.x (x.φ - 1) t (FTop V x P R ra t (FMid t)))
    | .body x1 φ1 => fun s => SepProp.Satisfies (CMem V x x1 φ1 t (FTop V x P R ra t (FMid t)))
  meas
    | .entry => fun _ => 3
    | .miss => fun _ => 2
    | .ask => fun _ => 1
    | .body _ _ => fun _ => 0

omit [XHost] in
/-- Four bytes peeled off the top of a region below `r`. -/
theorem peel4 {lo r : BitVec 64} (h : lo.toNat + 4 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 4#64) 4 ∗ memRegion lo ((r - 4#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 4) h]
  have e1 : r - BitVec.ofNat 64 4 = r - 4#64 := rfl
  have e4 : r.toNat - 4 - lo.toNat = (r - 4#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e1, e4]

omit [XHost] in
theorem subD_lits (r : BitVec 64) : r - 8#64 - 4#64 = r - 12#64 ∧ r - 12#64 - 4#64 = r - 16#64 ∧
    r - 16#64 - 8#64 = r - 24#64 ∧ r - 24#64 - 4#64 = r - 28#64 ∧ r - 28#64 - 4#64 = r - 32#64 ∧
    r - 32#64 - 4#64 = r - 36#64 ∧ r - 36#64 - 4#64 = r - 40#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

omit [XHost] in
theorem sub48_lits (r : BitVec 64) : r - BitVec.ofNat 64 48 = r - 40#64 - 8#64 := by bv_omega

set_option maxHeartbeats 1000000 in
omit [XHost] in
/-- The 40-byte frame of `defeq__miss` cut from the stack area below `r`, in the stretches the text writes: the pad
(8 bytes at `r - 8`), 4 and 4 at `r - 16` (the result slot at `r - 16`), 8 at `r - 24`, the set's address (8 at
`r - 32`) and the key (8 at `r - 40`). -/
theorem frameM {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 12#64) 4 ∗
      (memRegion (r - 16#64) 4 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
        (memRegion (r - 40#64) 8 ∗ memRegion lo ((r - 40#64).toNat - lo.toNat)))))) := by
  obtain ⟨e2, e3, e4, -, -, -, -⟩ := subD_lits r
  have e5 : r - 24#64 - 8#64 = r - 32#64 := by bv_omega
  have e6 : r - 32#64 - 8#64 = r - 40#64 := by bv_omega
  have p1 := ProofIrrel.peel8 (lo := lo) (r := r) (by omega)
  have p2 := peel4 (lo := lo) (r := r - 8#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have p3 := peel4 (lo := lo) (r := r - 12#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have p4 := ProofIrrel.peel8 (lo := lo) (r := r - 16#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have p5 := ProofIrrel.peel8 (lo := lo) (r := r - 24#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have p6 := ProofIrrel.peel8 (lo := lo) (r := r - 32#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  rw [e2] at p2; rw [e3] at p3; rw [e4] at p4; rw [e5] at p5; rw [e6] at p6
  rw [p1, p2, p3, p4, p5, p6]

/-- **The return through the frame of `defeq__miss`** (the 40 bytes given back to the stack area). -/
theorem de_retM {n : Nat} {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t s st : MachineData}
    (v : Bool) (σ' : RState) (x' : KImg V) (φ' : Nat)
    (hsp : s.regs.rsp = t.regs.rsp) (h40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : (K x.fe n x.e).defeq x.a.d x.a.a x.a.b x.σ = .ok (v, σ'))
    (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrep : KRep V x.fe x' σ') (hgeo : KGeom V x.x x') (hext : x.σ.store.Ext σ'.store) (hφ : φ' ≤ x.φ)
    (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : st.dmem ⊨ KCells V x.S x.B x' ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗ (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ' ∗
        (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat) ∗
      memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
      memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 4 ∗
      memRegion (s.regs.rsp.toBitVec - 12#64) 4 ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) :
    (defeqC V K n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v σ' x' φ' (by rw [hrsp, hsp]) hdf hsaved hkept ⟨hM, hrax, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  rw [← hsp, frameM h40]
  simp only [KnotWords, LimitCell, FuelCell, TowerCell, emp_sepConj]
  xsep hm

omit [XHost] in
/-- The low half of a key, zero-extended: `a`. -/
theorem key_lo {a b : Nat} (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ConLecheX86.Prove.Kept.PairImg.key a b))).toNat = a := by
  simp only [ConLecheX86.Prove.Kept.PairImg.key, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]
  omega

omit [XHost] in
/-- The high half of a key, zero-extended: `b`. -/
theorem key_hi {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ConLecheX86.Prove.Kept.PairImg.key a b >>> 32))).toNat = b := by
  simp only [ConLecheX86.Prove.Kept.PairImg.key, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.reducePow]
  omega

omit [XHost] in
/-- The value word of the in-place write (`lea 1(%rax,%rcx)` of the result and the tower byte shifted by 8, cut to
32 bits) is the PAIR's value word. -/
theorem val_lea {r : BitVec 64} {v : Bool} (e : Bool) (hr : r.toNat = v.toNat) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (r + BitVec.setWidth 64
      (BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.ofNat 64 e.toNat)) <<< 8) + 1#64)) =
    ConLecheX86.Prove.Kept.PairImg.val e v := by
  apply BitVec.eq_of_toNat_eq
  have hv : v.toNat < 2 := by cases v <;> decide
  have he : e.toNat < 2 := by cases e <;> decide
  simp only [ConLecheX86.Prove.Kept.PairImg.val, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow, hr]
  omega

end ConLecheX86.F2.Prove.F7.Defeq
