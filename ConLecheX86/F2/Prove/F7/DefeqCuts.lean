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
import ConLecheX86.F2.Prove.F7.V13.Code
import ConLecheX86.F2.Prove.F7.V13.ArmNe
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.StkView
import ConLecheX86.F2.Prove.F7.Moved.MoveC

open Kraken.X64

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

theorem memo_miss (hab : a ≠ b) (hp : probeB fe e a b σ = .ok (none, σ1)) (hq : (σ1.store.resBit a && σ1.store.resBit b && σ1.hm.w.mqPlace == -1) = false)
    (hb : body d a b σ1 = .ok (r, σ2)) (hu : putBM fe e a b r σ2 = .ok ((), σ3)) : memoB fe e body d a b σ = .ok (r, σ3) := by
  have hne : (a == b) = false := by simpa using hab
  simp only [memoB, hne, Bool.false_eq_true, ↓reduceIte]
  rw [RM.bind_ok hp]
  show (do let r ← body d a b
           if (σ1.store.resBit a && σ1.store.resBit b && σ1.hm.w.mqPlace == -1) = true then modify (fun s => s.putBRaw e (a, b) r) else putBM fe e a b r
           pure r : RM Bool) σ1 = _
  rw [RM.bind_ok hb, hq]
  show (do putBM fe e a b r; pure r : RM Bool) σ2 = _
  rw [RM.bind_ok hu]
  rfl

/-- An answer behind which both keys are resolved: the put is the lasting write. -/
theorem memo_after (hab : a ≠ b) (hp : probeB fe e a b σ = .ok (none, σ)) (hq : (σ.store.resBit a && σ.store.resBit b && σ.hm.w.mqPlace == -1) = false)
    (hb : body d a b σ = .ok (r, σ2))
    (hra : σ2.store.resBit a = true) (hrb : σ2.store.resBit b = true) : memoB fe e body d a b σ = .ok (r, σ2.putBRaw e (a, b) r) := by
  refine memo_miss hab hp hq hb ?_
  rw [ConLecheX86.Link.putBM_run]
  unfold RState.freshFor
  rw [ite_eq_left hra]
  dsimp only
  rw [ite_eq_left hra, ite_eq_left hrb]
  dsimp only
  unfold RState.putB
  rw [hra, hrb]
  rfl

/-- **The memo's main road**: both keys resolved before the body, no place known: the lasting write behind the body, no bit asked again. -/
theorem memo_main (hab : a ≠ b) (hp : probeB fe e a b σ = .ok (none, σ)) (hra : σ.store.resBit a = true) (hrb : σ.store.resBit b = true) (hq : σ.hm.w.mqPlace = -1)
    (hb : body d a b σ = .ok (r, σ2)) : memoB fe e body d a b σ = .ok (r, σ2.putBRaw e (a, b) r) := by
  have hne : (a == b) = false := by simpa using hab
  simp only [memoB, hne, Bool.false_eq_true, ↓reduceIte]
  rw [RM.bind_ok hp]
  show (do let r ← body d a b
           if (σ.store.resBit a && σ.store.resBit b && σ.hm.w.mqPlace == -1) = true then modify (fun s => s.putBRaw e (a, b) r) else putBM fe e a b r
           pure r : RM Bool) σ = _
  rw [RM.bind_ok hb, hra, hrb, hq]
  rfl

/-- **The memo's other roads**: a key not resolved before the body: the put that asks the bits. -/
theorem memo_put (hab : a ≠ b) (hp : probeB fe e a b σ = .ok (none, σ)) (hr : (σ.store.resBit a && σ.store.resBit b) = false)
    (hb : body d a b σ = .ok (r, σ2)) (hu : putBM fe e a b r σ2 = .ok ((), σ3)) : memoB fe e body d a b σ = .ok (r, σ3) :=
  memo_miss hab hp (by rw [hr]; rfl) hb hu

end Model

/-! ## Small facts -/

theorem fuel_sub1 {φ : Nat} (h1 : 1 ≤ φ) (h2 : φ < 2 ^ 64) :
    BitVec.ofNat 64 φ - 1#64 = BitVec.ofNat 64 (φ - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

/-- Behind `subq $1` with `jbe`: a step of fuel is left. -/
theorem fuel_two {φ : Nat} (h : (1#64).ult (BitVec.ofNat 64 φ) = true) (h2 : φ < 2 ^ 64) : 2 ≤ φ := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h
  lia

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
theorem probeV_last {fe : EnvV} {e : Bool} {a b : Handle} {σ : RState} {r : Bool} (h : last σ e a b = some r) :
    ConLecheX86.Link.probeBVal fe e a b σ = some r := by
  unfold ConLecheX86.Link.probeBVal
  unfold last at h
  show (match (σ.getB e (a, b)).or (σ.getF e false (a, b)) with | some r => some r | none => _) = _
  rw [h]

/-- No lasting entry and both keys resolved: the model's probe answers none. -/
theorem probeV_res {fe : EnvV} {e : Bool} {a b : Handle} {σ : RState} (h : last σ e a b = none)
    (ha : σ.store.resBit a = true) (hb : σ.store.resBit b = true) :
    ConLecheX86.Link.probeBVal fe e a b σ = none := by
  unfold ConLecheX86.Link.probeBVal
  unfold last at h
  show (match (σ.getB e (a, b)).or (σ.getF e false (a, b)) with | some r => some r | none => _) = _
  rw [h, ha, hb]
  simp

/-- No lasting entry and a key not resolved: the model's probe is the phase probe. -/
theorem probeV_phase {fe : EnvV} {e : Bool} {a b : Handle} {σ : RState} (h : last σ e a b = none)
    (hab : (σ.store.resBit a && σ.store.resBit b) = false) :
    ConLecheX86.Link.probeBVal fe e a b σ = if fe.ovl.isEmpty then none else σ.getP e (a, b) := by
  unfold ConLecheX86.Link.probeBVal
  unfold last at h
  show (match (σ.getB e (a, b)).or (σ.getF e false (a, b)) with | some r => some r | none => _) = _
  rw [h, hab]
  cases fe.ovl.isEmpty <;> simp

/-- `pgCode` is `0` only at none. -/
theorem pg_zero {o : Option Bool} (h : pgCode o = 0) : o = none := by
  cases o with
  | none => rfl
  | some r => simp [pgCode] at h

/-- A way's value byte, read into `eax`: the probe's answer is some `r`, and the byte is `r`. -/
theorem vbyte_hit {w : BitVec 64} {o : Option Bool} (hv : X86WP.Heap.fld w.toNat 0 8 + 1 = pgCode o) :
    ∃ r, o = some r ∧ (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 w))).toNat = r.toNat := by
  rw [ConLecheX86.Prove.Kept.PmGet.byte0]
  cases o with
  | none => simp only [pgCode] at hv; lia
  | some r => exact ⟨r, rfl, by simp only [pgCode] at hv; lia⟩

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The knot's cells but the pairs' table's. -/
def KRestP (P : PairKView V) (S B : BitVec 64) (x : KImg V) : SepProp :=
  StoreCells2 B S x.img ∗ V.T.cells S x.tv ∗ V.envCells S B x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ P.rest S B x.kept

/-- The knot's cells with the pairs' table's in front. -/
theorem kcells_pair (P : PairKView V) (S B : BitVec 64) (x : KImg V) :
    KCells V S B x = ((ConLecheX86.Prove.Kept.PairCells S (P.pi x.kept) ∗ ConLecheX86.F2.Prove.Kept.PairHome.HCells S (P.hi x.kept)) ∗ KRestP V P S B x) := by
  unfold KCells KRestP
  rw [P.cells]
  ac_rfl

/-- The address of the PAIR's set of the key `(a, b)`. The multiplier stands first: as the second factor the kernel would unroll it. -/
def setAddr (p : ConLecheX86.Prove.Kept.PairImg) (a b : Nat) : BitVec 64 :=
  p.base + ((18446744072069020081#64 * ConLecheX86.Prove.Kept.PairImg.key a b) >>> 27 &&&
    BitVec.ofNat 64 ((2 ^ p.lg - 1) * 32))

/-- What holds of the call throughout: the arguments and the access facts at the entry `t`, the fuel, the room, two
different handles. -/
def Stat (n : Nat) (x : KArgs V HHD) (t : MachineData) : Prop :=
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ LiveE x.σ.store x.a.a ∧
    LiveE x.σ.store x.a.b ∧ KRep V x.fe x.x x.σ ∧ x.φ ≤ n ∧ x.φ ≤ fuelTop ∧
    x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ KAcc V x.S x.B x.x ∧ StackArea x.lo t.regs.rsp.toBitVec ∧ 2 ≤ x.φ ∧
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

/-- The question itself, one level down. -/
def bdM (bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool) (n : Nat) (x : KArgs V HHD) : RM Bool :=
  bodyF x.e (K x.fe (n - 1) x.e) x.fe x.a.d x.a.a x.a.b

noncomputable def mvM (bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool) (n : Nat) (x : KArgs V HHD) : RM Bool :=
  movedHF2 x.fe x.e x.a.d x.a.a x.a.b (bdM V K bodyF n x)

/-- What stands inside the frame behind the misses: the image `x1` stands for the state `σ1`, which came from the entry's. -/
def Fr (n : Nat) (x : KArgs V HHD) (t : MachineData) (σ1 : RState) (x1 : KImg V) (φ1 : Nat) (s : MachineData) : Prop :=
  InF t s ∧ Stat V n x t ∧ ConLecheX86.Link.probeBVal x.fe x.e x.a.a x.a.b x.σ = none ∧ KRep V x.fe x1 σ1 ∧ KGeom V x.x x1 ∧
    x.σ.store.Ext σ1.store ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ1.store x.x.img x1.img ∧ φ1 ≤ x.φ - 1

/-- What stands inside the frame before the return, behind a kept answer too: `Fr` without the miss. -/
def FrA (n : Nat) (x : KArgs V HHD) (t : MachineData) (σ1 : RState) (x1 : KImg V) (φ1 : Nat) (s : MachineData) : Prop :=
  InF t s ∧ Stat V n x t ∧ KRep V x.fe x1 σ1 ∧ KGeom V x.x x1 ∧
    x.σ.store.Ext σ1.store ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ1.store x.x.img x1.img ∧ φ1 ≤ x.φ - 1

def MidL (t : MachineData) (dw pw : BitVec 64) : SepProp :=
  ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ dw) ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 4 ∗
    memRegion (t.regs.rsp.toBitVec - 12#64) 4 ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ pw)

/-- The middle slots with the depth in its own. -/
def MidD (t : MachineData) (dw : BitVec 64) : SepProp :=
  ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ dw) ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 4 ∗
    memRegion (t.regs.rsp.toBitVec - 12#64) 4 ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8

inductive Cut
  | entry | far | miss | ask
  | after (v : Bool) (σ1 : RState) (x1 : KImg V) (φ1 : Nat)
  | put (v : Bool) (σ1 : RState) (x1 : KImg V) (φ1 : Nat)
  | ret (v : Bool) (σ1 : RState) (x1 : KImg V) (φ1 : Nat)
  | mq (x1 : KImg V) (φ1 : Nat)
  | mqafter (v : Bool) (σ1 : RState) (x1 : KImg V) (φ1 : Nat)
  | look (σ1 : RState) (x1 : KImg V) (φ1 : Nat) (p q : Handle) (dw : BitVec 64)
  | mask (σ1 : RState) (x1 : KImg V) (φ1 : Nat) (p q : Handle) (dw : BitVec 64)
  | old (σ1 : RState) (x1 : KImg V) (φ1 : Nat) (p q : Handle) (dw : BitVec 64)
  | hit (r : Bool) (σ1 : RState) (x1 : KImg V) (φ1 : Nat)

def ToLook (bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool) (n : Nat) (x : KArgs V HHD) (σ1 : RState) (p q : Handle) : Prop :=
  LiveE σ1.store p ∧ LiveE σ1.store q ∧ σ1.hm.w.mqPlace ≠ -1 ∧ x.σ.hm.w.mqPlace ≠ -1 ∧
    ∀ v σ2, memoB x.fe x.e (fun _ _ _ => mqRestH (bdM V K bodyF n x)) x.a.d p q σ1 = .ok (v, σ2) → mvM V K bodyF n x x.σ = .ok (v, σ2)

noncomputable def cuts (bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool) (P : PairKView V) (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut V) where
  lab
    | .entry => "defeq"
    | .miss => "defeq__miss"
    | .ask => "defeq__ask"
    | .far => "defeq__far"
    | .after .. => "defeq__after"
    | .put .. => "defeq__put"
    | .ret .. => "defeq__ret"
    | .mq .. => "defeq__mq"
    | .mqafter .. => "defeq__mqafter"
    | .look .. => "defeq__mqlook"
    | .mask .. => "defeq__mqask"
    | .old .. => "defeq__mqnone"
    | .hit .. => "defeq__mqhit"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (defeqC V K n).args x s ∧ (defeqC V K n).acc x s
    | .miss => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (defeqC V K n).args x s ∧ (defeqC V K n).acc x s ∧
        2 ≤ x.φ ∧ x.a.a ≠ x.a.b ∧ last x.σ x.e x.a.a x.a.b = none ∧
        s.regs.r8.toBitVec = ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b ∧
        s.regs.rax.toBitVec = setAddr (P.pi x.x.kept) x.a.a x.a.b
    | .ask => fun s => InF t s ∧ Args3 V x s ∧ Stat V n x t ∧ last x.σ x.e x.a.a x.a.b = none ∧
        (x.σ.store.resBit x.a.a && x.σ.store.resBit x.a.b) = false
    | .far => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (defeqC V K n).args x s ∧ (defeqC V K n).acc x s ∧
        2 ≤ x.φ ∧ x.a.a ≠ x.a.b ∧ (P.pi x.x.kept).get x.e x.a.a x.a.b = 0 ∧ (P.tab x.x.kept x.σ).Marked x.a.a x.a.b ∧
        s.regs.r8.toBitVec = ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b ∧
        s.regs.rax.toBitVec = setAddr (P.pi x.x.kept) x.a.a x.a.b
    | .after v σ1 x1 φ1 => fun s => s.regs.rax.toBitVec.toNat = v.toNat ∧ Fr V n x t σ1 x1 φ1 s ∧
        (K x.fe n x.e).defeq x.a.d x.a.a x.a.b x.σ = .ok (v, σ1.putBRaw x.e (x.a.a, x.a.b) v)
    | .put v σ1 x1 φ1 => fun s => s.regs.rax.toBitVec.toNat = v.toNat ∧ Fr V n x t σ1 x1 φ1 s ∧
        ∀ σ3, putBM x.fe x.e x.a.a x.a.b v σ1 = .ok ((), σ3) → (K x.fe n x.e).defeq x.a.d x.a.a x.a.b x.σ = .ok (v, σ3)
    | .mqafter v σ1 x1 φ1 => fun s => s.regs.rax.toBitVec.toNat = v.toNat ∧ Fr V n x t σ1 x1 φ1 s ∧ mvM V K bodyF n x x.σ = .ok (v, σ1) ∧ x.σ.hm.w.mqPlace ≠ -1
    | .ret v σ1 x1 φ1 => fun s => s.regs.rax.toBitVec.toNat = v.toNat ∧ FrA V n x t σ1 x1 φ1 s ∧
        (K x.fe n x.e).defeq x.a.d x.a.a x.a.b x.σ = .ok (v, σ1)
    | .mq x1 φ1 => fun s => Args3 V x s ∧ Fr V n x t x.σ x1 φ1 s ∧ x.σ.hm.w.mqPlace ≠ -1
    | .look σ1 x1 φ1 p q dw => fun s => s.regs.rax.toBitVec = pack p q ∧ dw.toNat = x.a.d ∧ Fr V n x t σ1 x1 φ1 s ∧ ToLook V K bodyF n x σ1 p q
    | .mask σ1 x1 φ1 p q dw => fun s => s.regs.rdi.toBitVec.toNat = p ∧ s.regs.rsi.toBitVec.toNat = q ∧ dw.toNat = x.a.d ∧ Fr V n x t σ1 x1 φ1 s ∧
        ToLook V K bodyF n x σ1 p q ∧ p ≠ q ∧ last σ1 x.e p q = none ∧ (σ1.store.resBit p && σ1.store.resBit q) = false
    | .old σ1 x1 φ1 p q dw => fun s => dw.toNat = x.a.d ∧ Fr V n x t σ1 x1 φ1 s ∧ ToLook V K bodyF n x σ1 p q ∧ p ≠ q ∧
        ConLecheX86.Link.probeBVal x.fe x.e p q σ1 = none
    | .hit r σ1 x1 φ1 => fun s => s.regs.rax.toBitVec.toNat = r.toNat + 1 ∧ Fr V n x t σ1 x1 φ1 s ∧ mvM V K bodyF n x x.σ = .ok (r, σ1) ∧ x.σ.hm.w.mqPlace ≠ -1
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          R))
    | .far | .miss => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 (x.φ - 1)) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          R))
    | .ask => fun _ => SepProp.Satisfies (CMem V x x.x (x.φ - 1) t (FTop V x P R ra t (FMid t)))
    | .mq x1 φ1 | .after _ _ x1 φ1 | .put _ _ x1 φ1 | .ret _ _ x1 φ1 | .mqafter _ _ x1 φ1 | .hit _ _ x1 φ1 => fun _ => SepProp.Satisfies (CMem V x x1 φ1 t (FTop V x P R ra t (FMid t)))
    | .look _ x1 φ1 _ _ dw => fun _ => SepProp.Satisfies (CMem V x x1 φ1 t (FTop V x P R ra t (MidD t dw)))
    | .mask _ x1 φ1 p q dw | .old _ x1 φ1 p q dw => fun _ => SepProp.Satisfies (CMem V x x1 φ1 t (FTop V x P R ra t (MidL t dw (pack p q))))
  meas
    | .entry => fun _ => 12
    | .far => fun _ => 11
    | .miss => fun _ => 10
    | .ask => fun _ => 9
    | .mq .. => fun _ => 8
    | .look .. => fun _ => 7
    | .mask .. => fun _ => 6
    | .old .. => fun _ => 5
    | .hit .. => fun _ => 4
    | .mqafter .. => fun _ => 3
    | .put .. | .after .. => fun _ => 2
    | .ret .. => fun _ => 1

omit [XHost] in
/-- Four bytes peeled off the top of a region below `r`. -/
theorem peel4 {lo r : BitVec 64} (h : lo.toNat + 4 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 4#64) 4 ∗ memRegion lo ((r - 4#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 4) h]
  have e1 : r - BitVec.ofNat 64 4 = r - 4#64 := rfl
  have e4 : r.toNat - 4 - lo.toNat = (r - 4#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e4]

omit [XHost] in
theorem subD_lits (r : BitVec 64) : r - 8#64 - 4#64 = r - 12#64 ∧ r - 12#64 - 4#64 = r - 16#64 ∧
    r - 16#64 - 8#64 = r - 24#64 ∧ r - 24#64 - 4#64 = r - 28#64 ∧ r - 28#64 - 4#64 = r - 32#64 ∧
    r - 32#64 - 4#64 = r - 36#64 ∧ r - 36#64 - 4#64 = r - 40#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem sub48_lits (r : BitVec 64) : r - BitVec.ofNat 64 48 = r - 40#64 - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

set_option maxHeartbeats 1000000 in
omit [XHost] in
/-- The 40-byte frame of `defeq__miss` cut from the stack area below `r`, in the stretches the text writes: the pad
(8 bytes at `r - 8`), 4 and 4 at `r - 16` (the result slot at `r - 16`), 8 at `r - 24`, the set's address (8 at
`r - 32`) and the key (8 at `r - 40`). -/
theorem frameM {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 12#64) 4 ∗
      (memRegion (r - 16#64) 4 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
        (memRegion (r - 40#64) 8 ∗ memRegion lo ((r - 40#64).toNat - lo.toNat)))))) := by
  have e5 : r - 24#64 - 8#64 = r - 32#64 := by clear h; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 32#64 - 8#64 = r - 40#64 := by clear h e5; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨e2, e3, e4, -, -, -, -⟩ := subD_lits r
  have hk : ∀ k, k ≤ 40 → (r - BitVec.ofNat 64 k).toNat = r.toNat - k := fun k hk => by
    have := r.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have k1 := hk 8 (by decide)
  have k2 := hk 12 (by decide)
  have k3 := hk 16 (by decide)
  have k4 := hk 24 (by decide)
  have k5 := hk 32 (by decide)
  have p1 := ProofIrrel.peel8 (lo := lo) (r := r) (by lia)
  have p2 := peel4 (lo := lo) (r := r - 8#64) (by rw [k1]; lia)
  have p3 := peel4 (lo := lo) (r := r - 12#64) (by rw [k2]; lia)
  have p4 := ProofIrrel.peel8 (lo := lo) (r := r - 16#64) (by rw [k3]; lia)
  have p5 := ProofIrrel.peel8 (lo := lo) (r := r - 24#64) (by rw [k4]; lia)
  have p6 := ProofIrrel.peel8 (lo := lo) (r := r - 32#64) (by rw [k5]; lia)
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
  lia

omit [XHost] in
/-- The high half of a key, zero-extended: `b`. -/
theorem key_hi {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ConLecheX86.Prove.Kept.PairImg.key a b >>> 32))).toNat = b := by
  simp only [ConLecheX86.Prove.Kept.PairImg.key, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.reducePow]
  lia

end ConLecheX86.F2.Prove.F7.Defeq
