import ConLecheX86.F2.Prove.F7.StructEtaFullCut
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.Prove.F1.ListBuf
import ConLecheX86.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.F5.Spine2
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aEtaCode
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.StructEtaFull
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.StructEtaFull

/-- The store layer's list of 32-bit cells (`ConLecheX86.Prove.Store.pointsToWords32`). -/
local notation:70 a:71 " ↦w* " vs:71 => ConLecheX86.Prove.Store.pointsToWords32 a vs

/-! ## The fixed frame relative to the slot base -/

/-- The fixed frame relative to the slot base `b` (`= rbp`, the entry's `rsp` is `b + 104`). -/
def FrameB (ra : Int64) (t : MachineData) (sl : Slots) (b : BitVec 64) : SepProp :=
  ((b + 104#64) ↦₆₄ ra.toBitVec) ∗ ((b + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 88#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 80#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 72#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((b + 64#64) ↦₆₄ sl.us') ∗ ((b + 56#64) ↦₆₄ sl.wtb) ∗
    ((b + 48#64) ↦₆₄ sl.nf) ∗ ((b + 40#64) ↦₆₄ sl.np) ∗ ((b + 32#64) ↦₆₄ sl.T) ∗ ((b + 24#64) ↦₆₄ sl.c) ∗
    ((b + 16#64) ↦₆₄ sl.na) ∗ ((b + 8#64) ↦₆₄ sl.d) ∗ (b ↦₆₄ sl.b)

theorem frameF_eq {ra : Int64} {t : MachineData} {sl : Slots} {b : BitVec 64}
    (hb : t.regs.rsp.toBitVec = b + 104#64) : FrameF ra t sl = FrameB ra t sl b := by
  have e1 : b + 104#64 - 8#64 = b + 96#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 104#64 - 16#64 = b + 88#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 104#64 - 24#64 = b + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 104#64 - 32#64 = b + 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 104#64 - 40#64 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : b + 104#64 - 48#64 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : b + 104#64 - 56#64 = b + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : b + 104#64 - 64#64 = b + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e9 : b + 104#64 - 72#64 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e10 : b + 104#64 - 80#64 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e11 : b + 104#64 - 88#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e12 : b + 104#64 - 96#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e13 : b + 104#64 - 104#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [FrameF, FrameB, hb, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]

/-! ## Regions as lists of 32-bit cells -/

theorem bytes_w32 : ∀ (k : Nat) (a : BitVec 64) (bs : List (BitVec 8)), bs.length = 4 * k →
    ∃ vs : List (BitVec 32), vs.length = k ∧ (a ↦ₛ bs) = (a ↦w* vs)
  | 0, a, bs, h => ⟨[], rfl, by rw [List.length_eq_zero_iff.mp (by lia : bs.length = 0)]; rfl⟩
  | k + 1, a, bs, h => by
    match bs, h with
    | b0 :: b1 :: b2 :: b3 :: rest, h =>
      obtain ⟨vs, hl, he⟩ := bytes_w32 k (a + 4#64) rest (by simp only [List.length_cons] at h; lia)
      refine ⟨(b3 ++ b2 ++ b1 ++ b0) :: vs, by simp [hl], ?_⟩
      have e : a + BitVec.ofNat 64 ([b0, b1, b2, b3] : List (BitVec 8)).length = a + 4#64 := rfl
      rw [show b0 :: b1 :: b2 :: b3 :: rest = [b0, b1, b2, b3] ++ rest from rfl, pointsToBytes_append, e,
        pointsToBytes4_eq_pointsTo32, he, ConLecheX86.Prove.Store.pointsToWords32_cons]
    | [], h => simp only [List.length_nil] at h; lia
    | [_], h => simp only [List.length_cons, List.length_nil] at h; lia
    | [_, _], h => simp only [List.length_cons, List.length_nil] at h; lia
    | [_, _, _], h => simp only [List.length_cons, List.length_nil] at h; lia

/-- `4 k` owned bytes are `k` 32-bit cells (any values). -/
theorem region32 (a : BitVec 64) (k : Nat) (h : 4 * k ≤ 2 ^ 64) :
    memRegion a (4 * k) = ∃∗ vs : {l : List (BitVec 32) // l.length = k}, (a ↦w* vs.1) := by
  ext hh
  constructor
  · intro hm
    rw [memRegion_eq_bytes h] at hm
    obtain ⟨bs, hbs⟩ := hm
    dsimp only at hbs
    rw [pure_sepConj] at hbs
    obtain ⟨hl, hp⟩ := hbs
    obtain ⟨vs, hvl, he⟩ := bytes_w32 k a bs hl
    refine ⟨⟨vs, hvl⟩, ?_⟩
    show (a ↦w* vs).holds hh
    rw [← he]; exact hp
  · rintro ⟨⟨vs, hvl⟩, hp⟩
    have := ConLecheX86.Prove.F1.ListBuf.words32_region a vs (by lia) hh hp
    rwa [hvl] at this

/-- Opening an existential of the memory assertion inside a `wpS`. -/
theorem wpS_sepExists [XHost] {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ v, wpS p Q E s (SepProp.Satisfies (P v))) :
    wpS p Q E s (SepProp.Satisfies (∃∗ v, P v)) :=
  fun m ⟨hh, ⟨v, hv⟩, hk⟩ => h v m ⟨hh, hv, hk⟩

theorem addr_add (b : BitVec 64) (x c : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 c = b + BitVec.ofNat 64 (x + c) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-! ## The buffer: the size, its four parts -/

/-- The buffer's size: `4 (n_a + nP + nF)` rounded up to 16 (the text's `leaq 15(,%rcx,4)`, `andq $-16`). -/
def needOf (c : Nat) : Nat := (4 * c + 15) / 16 * 16

theorem needOf_ge (c : Nat) : 4 * c ≤ needOf c := by unfold needOf; lia
theorem needOf_lt (c : Nat) : needOf c < 4 * c + 16 := by unfold needOf; lia
theorem needOf_mod (c : Nat) : needOf c % 16 = 0 := by unfold needOf; lia

/-- The buffer at `p`: the arguments of `a` (`na` cells), of `wtb` (`np` cells), the projection cells `C`
(`nf` cells), the padding. -/
def BufM (p : BitVec 64) (na np nf : Nat) (A T C : List (BitVec 32)) : SepProp :=
  (p ↦w* A) ∗ ((p + BitVec.ofNat 64 (4 * na)) ↦w* T) ∗ ((p + BitVec.ofNat 64 (4 * (na + np))) ↦w* C) ∗
    memRegion (p + BitVec.ofNat 64 (4 * (na + np + nf))) (needOf (na + np + nf) - 4 * (na + np + nf))

/-- The buffer's bytes as its four parts. -/
theorem buf_split (p : BitVec 64) (na np nf : Nat) (hb : needOf (na + np + nf) ≤ 2 ^ 64) :
    memRegion p (needOf (na + np + nf)) =
      memRegion p (4 * na) ∗ memRegion (p + BitVec.ofNat 64 (4 * na)) (4 * np) ∗
        memRegion (p + BitVec.ofNat 64 (4 * (na + np))) (4 * nf) ∗
          memRegion (p + BitVec.ofNat 64 (4 * (na + np + nf))) (needOf (na + np + nf) - 4 * (na + np + nf)) := by
  have h1 := needOf_ge (na + np + nf)
  have e : needOf (na + np + nf) =
      4 * na + (4 * np + (4 * nf + (needOf (na + np + nf) - 4 * (na + np + nf)))) := by lia
  conv => lhs; rw [e]
  rw [memRegion_split _ _ _ (by lia), memRegion_split _ (4 * np) _ (by lia),
    memRegion_split _ (4 * nf) _ (by lia)]
  simp only [addr_add]
  have e2 : 4 * na + 4 * np = 4 * (na + np) := by lia
  have e3 : 4 * na + 4 * np + 4 * nf = 4 * (na + np + nf) := by lia
  rw [e3, e2]

/-- The buffer given back as bytes. -/
theorem buf_close {p : BitVec 64} {na np nf : Nat} {A T C : List (BitVec 32)} (hA : A.length = na)
    (hT : T.length = np) (hC : C.length = nf) (hb : needOf (na + np + nf) ≤ 2 ^ 64) :
    BufM p na np nf A T C ⊢ memRegion p (needOf (na + np + nf)) := by
  have h1 := needOf_ge (na + np + nf)
  rw [buf_split p na np nf hb]
  unfold BufM
  refine sepConj_mono ?_ (sepConj_mono ?_ (sepConj_mono ?_ (entails_refl _)))
  · have := ConLecheX86.Prove.F1.ListBuf.words32_region p A (by lia); rwa [hA] at this
  · have := ConLecheX86.Prove.F1.ListBuf.words32_region (p + BitVec.ofNat 64 (4 * na)) T (by lia)
    rwa [hT] at this
  · have := ConLecheX86.Prove.F1.ListBuf.words32_region (p + BitVec.ofNat 64 (4 * (na + np))) C (by lia)
    rwa [hC] at this

/-! ## Numbers -/

theorem land_neg16 (y : Nat) (hy : y < 2 ^ 64) : y &&& 18446744073709551600 = y / 16 * 16 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hc : (18446744073709551600 : Nat) = (2 ^ 60 - 1) <<< 4 := by decide
  have hq : y / 16 * 16 = (y >>> 4) <<< 4 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [hc, hq, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases h4 : 4 ≤ i
  · have e : 4 + (i - 4) = i := by lia
    rw [e]
    by_cases h64 : i < 64
    · simp [h4, show i - 4 < 60 by lia]
    · have : y.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by lia) (by lia)))
      simp [this]
  · simp [h4]

/-- The text's size computation (`leaq 15(,%rcx,4)`, `andq $-16`) is `needOf` of the three counts. -/
theorem need_eq {nf np na : BitVec 64} {c : Nat} (hc : nf.toNat + np.toNat + na.toNat = c) (h34 : c < 2 ^ 34) :
    (nf + (np + na)) * 4#64 + 15#64 &&& 18446744073709551600#64 = BitVec.ofNat 64 (needOf c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have e : ((nf + (np + na)) * 4#64 + 15#64).toNat = 4 * c + 15 := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
  have := ((nf + (np + na)) * 4#64 + 15#64).isLt
  rw [show (18446744073709551600#64 : BitVec 64).toNat = 18446744073709551600 from rfl,
    land_neg16 _ this, e, BitVec.toNat_ofNat]
  unfold needOf; lia

/-! ## The cuts -/

variable (W : KView) (K : EnvV → Nat → Bool → KnotH) [XHost]

/-- The model's answer of the call (the contract's model function at the call's ghost). -/
noncomputable abbrev top (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) : RM Bool :=
  M3c.structEtaFullHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b

/-- After the level check: the two list comparisons and the projections. -/
noncomputable def bk3 (e : Bool) (k : KnotH) (fe : EnvV) (d b T : Nat) (tbl : ProjTableH) (aargs : List Handle) : RM Bool := do
  let projs ← M3c.projNodesHF2 T b (List.range tbl.numFields)
  defEqListH fe e k d (aargs.drop tbl.numParams) projs

noncomputable def bk2 (e : Bool) (k : KnotH) (fe : EnvV) (d b T : Nat) (tbl : ProjTableH) (aargs targs : List Handle) :
    RM Bool := do
  if ← defEqListH fe e k d (aargs.take tbl.numParams) targs then bk3 e k fe d b T tbl aargs
  else pure false

/-- What holds at every cut and never changes. -/
def SF (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (t : MachineData) (g : OkG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : Prop :=
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ n ∧ x.φ ≤ fuelTop ∧
  g.sl.b.toNat = x.a.b ∧ g.sl.d.toNat = x.a.d ∧ g.sl.na.toNat = g.aargs.length ∧ g.sl.T.toNat = g.T ∧
  g.sl.np.toNat = g.tbl.numParams ∧ g.sl.nf.toNat = g.tbl.numFields ∧
  g.aargs.length < 2 ^ 33 ∧ g.tbl.numParams < 2 ^ 32 ∧ g.tbl.numFields < 2 ^ 32 ∧
  g.targs.length = g.tbl.numParams ∧
  (∀ c ∈ g.aargs, LiveE g.σc.store c) ∧ (∀ c ∈ g.targs, LiveE g.σc.store c) ∧
  LiveE g.σc.store x.a.b ∧ (g.σc.store.decodeN g.T).isSome ∧
  KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x g.xc ∧ x.σ.store.Ext g.σc.store ∧ g.φc ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store g.σc.store x.x.img g.xc.img ∧
  KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x

/-- A model state `σ` with its image `xi` and fuel `φi`, after the cut's state. K2: the pads fact is
between the cut's state and `σ`, as its `Ext` is (`g.σc`, `g.xc` to `σ`, `xi`). -/
def Dyn (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : OkG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (σ : RState)
    (xi : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φi : Nat) : Prop :=
  KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe xi σ ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x xi ∧ g.σc.store.Ext σ.store ∧ φi ≤ g.φc ∧ ConLecheX86.F2.Prove.F7.KPadsKept g.σc.store σ.store g.xc.img xi.img

/-- The registers while the buffer is out. -/
def BRegs (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (t : MachineData) (g : OkG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (s : MachineData) :
    Prop :=
  s.regs.rbp.toBitVec = t.regs.rsp.toBitVec - 104#64 ∧
  s.regs.rsp.toBitVec = s.regs.rbp.toBitVec - BitVec.ofNat 64 (needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields)) ∧
  s.regs.r13.toBitVec = BitVec.ofNat 64 (needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields)) ∧
  x.lim.toNat + needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields) ≤ s.regs.rbp.toBitVec.toNat ∧
  s.df = false ∧ Kept t s ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15

/-- The memory while the buffer is out (`p` = `rsp`, `b` = `rbp`). -/
def BMem (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) (g : OkG (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (xi : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φi : Nat) (C : List (BitVec 32)) (b p : BitVec 64) : SepProp :=
  FrameB ra t g.sl b ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B xi ∗ KnotWords x.S x.lim φi x.e ∗
    memRegion x.lo (p.toNat - x.lo.toNat)) ∗
    (BufM p g.aargs.length g.tbl.numParams g.tbl.numFields (g.aargs.map (BitVec.ofNat 32))
      (g.targs.map (BitVec.ofNat 32)) C ∗ R))

/-- The cuts of the back half. -/
inductive BCut (V : KView) where
  /-- `struct_eta_full__lps_ok`: the interface's cut -/
  | ok (g : OkG V)
  /-- `struct_eta_full__m`: the buffer filled, `r12 = min nP n_a` -/
  | m (g : OkG V) (σ1 : RState) (x1 : KImg V) (φ1 : Nat) (C : List (BitVec 32))
  /-- `struct_eta_full__proj`: `j` projections made from `σ2` -/
  | proj (g : OkG V) (σ2 σj : RState) (xj : KImg V) (φj j : Nat) (ps : List Handle) (C : List (BitVec 32))
  /-- `struct_eta_full__n2`: the projections made -/
  | n2 (g : OkG V) (σ5 : RState) (x5 : KImg V) (φ5 : Nat) (projs : List Handle)
  /-- `struct_eta_full__out_buf`: the answer known, the buffer still out -/
  | outb (g : OkG V) (v : Bool) (σ' : RState) (x' : KImg V) (φ' : Nat) (C : List (BitVec 32))
  /-- `struct_eta_full__out`: the answer known, the buffer given back -/
  | out (g : OkG V) (v : Bool) (σ' : RState) (x' : KImg V) (φ' : Nat)

def bcuts (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (BCut (ConLecheX86.F2.Prove.F7.KView.withEnv W)) where
  lab
    | .ok _ => "struct_eta_full__lps_ok"
    | .m .. => "struct_eta_full__m"
    | .proj .. => "struct_eta_full__proj"
    | .n2 .. => "struct_eta_full__n2"
    | .outb .. => "struct_eta_full__out_buf"
    | .out .. => "struct_eta_full__out"
  pre
    | .ok g => OkPre W K n x t g
    | .m g σ1 x1 φ1 C => fun s => BRegs W x t g s ∧ SF W n x t g ∧ Dyn W x g σ1 x1 φ1 ∧
        C.length = g.tbl.numFields ∧ s.regs.r12.toBitVec.toNat = min g.tbl.numParams g.aargs.length ∧
        top W K n x x.σ = bk2 x.e (K x.fe n x.e) x.fe x.a.d x.a.b g.T g.tbl g.aargs g.targs σ1
    | .proj g σ2 σj xj φj j ps C => fun s => BRegs W x t g s ∧ SF W n x t g ∧ Dyn W x g σj xj φj ∧
        C.length = g.tbl.numFields ∧ s.regs.r12.toBitVec.toNat = g.tbl.numParams ∧
        g.tbl.numParams ≤ g.aargs.length ∧ s.regs.rbx.toBitVec.toNat = j ∧ j ≤ g.tbl.numFields ∧
        C.take j = ps.map (BitVec.ofNat 32) ∧ (∀ p ∈ ps, LiveE σj.store p) ∧
        M3c.projNodesHF2 g.T x.a.b (List.range j) σ2 = .ok (ps, σj) ∧
        top W K n x x.σ = bk3 x.e (K x.fe n x.e) x.fe x.a.d x.a.b g.T g.tbl g.aargs σ2
    | .n2 g σ5 x5 φ5 projs => fun s => BRegs W x t g s ∧ SF W n x t g ∧ Dyn W x g σ5 x5 φ5 ∧
        projs.length = g.tbl.numFields ∧ (∀ p ∈ projs, LiveE σ5.store p) ∧
        s.regs.r12.toBitVec.toNat = g.tbl.numParams ∧ g.tbl.numParams ≤ g.aargs.length ∧
        s.regs.rbx.toBitVec.toNat = g.aargs.length - g.tbl.numParams ∧
        s.regs.rdx.toBitVec.toNat = min (g.aargs.length - g.tbl.numParams) g.tbl.numFields ∧
        top W K n x x.σ = defEqListH x.fe x.e (K x.fe n x.e) x.a.d (g.aargs.drop g.tbl.numParams) projs σ5
    | .outb g v σ' x' φ' C => fun s => BRegs W x t g s ∧ SF W n x t g ∧ Dyn W x g σ' x' φ' ∧
        C.length = g.tbl.numFields ∧ s.regs.rax.toBitVec.toNat = v.toNat ∧ top W K n x x.σ = .ok (v, σ')
    | .out g v σ' x' φ' => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 104#64 ∧ s.df = false ∧
        Kept t s ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ SF W n x t g ∧ Dyn W x g σ' x' φ' ∧
        s.regs.rax.toBitVec.toNat = v.toNat ∧ top W K n x x.σ = .ok (v, σ')
  mem
    | .ok g => fun _ => SepProp.Satisfies (OkMem W x R ra t g)
    | .m g _ x1 φ1 C => fun s => SepProp.Satisfies
        (BMem W x R ra t g x1 φ1 C s.regs.rbp.toBitVec s.regs.rsp.toBitVec)
    | .proj g _ _ xj φj _ _ C => fun s => SepProp.Satisfies
        (BMem W x R ra t g xj φj C s.regs.rbp.toBitVec s.regs.rsp.toBitVec)
    | .n2 g _ x5 φ5 projs => fun s => SepProp.Satisfies
        (BMem W x R ra t g x5 φ5 (projs.map (BitVec.ofNat 32)) s.regs.rbp.toBitVec s.regs.rsp.toBitVec)
    | .outb g _ _ x' φ' C => fun s => SepProp.Satisfies
        (BMem W x R ra t g x' φ' C s.regs.rbp.toBitVec s.regs.rsp.toBitVec)
    | .out g _ _ x' φ' => fun s => SepProp.Satisfies (FrameB ra t g.sl s.regs.rsp.toBitVec ∗
        ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
  meas
    | .ok _ => fun _ => 2 ^ 41
    | .m .. => fun _ => 2 ^ 40
    | .proj g _ _ _ _ j _ _ => fun _ => g.tbl.numFields - j + 3
    | .n2 .. => fun _ => 2
    | .outb .. => fun _ => 1
    | .out .. => fun _ => 0

/-! ## Small facts -/

omit [XHost] in
theorem any_rest {P R X : SepProp} {m : Mem 64} (hm : m ⊨ P) (h : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R := by
  refine Satisfies.mono (entails_trans h ?_) hm
  rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _)

omit [XHost] in
theorem any_drop' {F R X : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ F) (h : F ⊢ R ∗ X) : m ⊨ anyHeap ∗ R := by
  have h1 := Satisfies.mono (sepConj_mono_right h) hm
  rw [sepConj_comm R X, ← sepConj_assoc] at h1
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) h1

omit [XHost] in
theorem ob_false {v : Option Bool} {r : BitVec 64} (h : r.toNat = ConLecheX86.Prove.Lvl.LvlC.ocode v)
    (h0 : BitVec.setWidth 32 r = 0#32) : v = some false := by
  have e := congrArg BitVec.toNat h0
  rw [BitVec.toNat_setWidth, h] at e
  rcases v with _ | _ | _ <;> simp_all [ConLecheX86.Prove.Lvl.LvlC.ocode]

omit [XHost] in
theorem ob_true {v : Option Bool} {r : BitVec 64} (h : r.toNat = ConLecheX86.Prove.Lvl.LvlC.ocode v)
    (h2 : (BitVec.setWidth 32 r == 2#32) = false) (h0 : (BitVec.setWidth 32 r == 0#32) = false) :
    v = some true := by
  rcases v with _ | _ | _
  · exfalso
    have e : BitVec.setWidth 32 r = 2#32 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, h]; rfl
    rw [e] at h2; exact absurd h2 (by decide)
  · exfalso
    have e : BitVec.setWidth 32 r = 0#32 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, h]; rfl
    rw [e] at h0; exact absurd h0 (by decide)
  · rfl

omit [XHost] in
/-- Every argument of a spine is a live node. -/
theorem args_live {st : Store} (hwf : st.WF) :
    ∀ {h : Handle} {acc r : List Handle}, Red.appArgsAccS st h acc = some r → (∀ c ∈ acc, LiveE st c) →
      ∀ c ∈ r, LiveE st c := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro acc r hr hacc
    rw [Red.appArgsAccS] at hr
    cases hv : st.viewE? h with
    | none => rw [hv] at hr; cases hr
    | some v =>
      rw [hv] at hr
      cases v with
      | app f a =>
        simp only at hr
        split at hr
        · rename_i hf
          obtain ⟨-, -, -, hla⟩ := F2.Prove.F5.Spine.app_kids hwf hv
          refine ih f hf hr ?_
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hla
          · exact hacc c hc
        · cases hr
      | _ => simp only [Option.some.injEq] at hr; subst hr; exact hacc

omit [XHost] in
theorem stack_split {lo r : BitVec 64} {N : Nat} (h : lo.toNat + N ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 N) N ∗ memRegion lo ((r - BitVec.ofNat 64 N).toNat - lo.toNat) := by
  rw [memRegion_split_below h]
  have hr := r.isLt
  have e : (r - BitVec.ofNat 64 N).toNat = r.toNat - N := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e]

/-! ## Buffers as lists of handles -/

omit [XHost] in
theorem words32_split (a : BitVec 64) (l : List (BitVec 32)) (m : Nat) (hm : m ≤ l.length) :
    (a ↦w* l) = (a ↦w* l.take m) ∗ ((a + BitVec.ofNat 64 (4 * m)) ↦w* l.drop m) := by
  conv => lhs; rw [← List.take_append_drop m l]
  rw [ConLecheX86.Prove.Store.pointsToWords32_append, List.length_take, Nat.min_eq_left hm]

omit [XHost] in
theorem map_toNat_ofNat32 : ∀ (l : List Nat), (∀ c ∈ l, c < 2 ^ 32) →
    (l.map (BitVec.ofNat 32)).map BitVec.toNat = l
  | [], _ => rfl
  | c :: l, h => by
    simp only [List.map_cons, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h c List.mem_cons_self),
      map_toNat_ofNat32 l (fun c hc => h c (List.mem_cons_of_mem _ hc))]

omit [XHost] in
theorem take_map_toNat {st : Store} (hwf : st.WF) {l : List Handle} (hl : ∀ c ∈ l, LiveE st c) (m : Nat) :
    ((l.map (BitVec.ofNat 32)).take m).map BitVec.toNat = l.take m := by
  rw [List.map_take, map_toNat_ofNat32 l (fun c hc => (hl c hc).lt32 hwf)]

omit [XHost] in
theorem live_map {st st' : Store} (hx : st.Ext st') (hwf : st'.WF) {l : List Handle}
    (hl : ∀ c ∈ l, LiveE st c) (m : Nat) : ∀ c ∈ (l.map (BitVec.ofNat 32)).take m, LiveE st' c.toNat := by
  intro c hc
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hc)
  have h1 := (hl a ha).ext hx
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h1.lt32 hwf)]
  exact h1

omit [XHost] in
theorem take_set_succ {α : Type} : ∀ (C : List α) (j : Nat) (v : α), j < C.length →
    (C.set j v).take (j + 1) = C.take j ++ [v]
  | [], _, _, h => absurd h (by simp)
  | c :: C, 0, v, _ => by simp
  | c :: C, j + 1, v, h => by
    simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append]
    rw [take_set_succ C j v (by simp only [List.length_cons] at h; lia)]

omit [XHost] in
theorem live_mem {st : Store} (hwf : st.WF) {l : List Handle} (hl : ∀ c ∈ l, LiveE st c) :
    ∀ c ∈ l.map (BitVec.ofNat 32), LiveE st c.toNat := by
  intro c hc
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((hl a ha).lt32 hwf)]
  exact hl a ha

omit [XHost] in
/-- The 104 bytes of the frame below `b + 104` as thirteen 8-byte regions, and the stack area below `b`. -/
theorem frame_regions {lo b : BitVec 64} (h : lo.toNat ≤ b.toNat) (hb : b.toNat + 104 < 2 ^ 64) :
    memRegion lo ((b + 104#64).toNat - lo.toNat) =
      memRegion lo (b.toNat - lo.toNat) ∗ (memRegion b 8 ∗ (memRegion (b + 8#64) 8 ∗ (memRegion (b + 16#64) 8 ∗
      (memRegion (b + 24#64) 8 ∗ (memRegion (b + 32#64) 8 ∗ (memRegion (b + 40#64) 8 ∗ (memRegion (b + 48#64) 8 ∗
      (memRegion (b + 56#64) 8 ∗ (memRegion (b + 64#64) 8 ∗ (memRegion (b + 72#64) 8 ∗ (memRegion (b + 80#64) 8 ∗
      (memRegion (b + 88#64) 8 ∗ memRegion (b + 96#64) 8)))))))))))) := by
  have e : (b + 104#64).toNat - lo.toNat = (b.toNat - lo.toNat) + 104 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hl : lo + BitVec.ofNat 64 (b.toNat - lo.toNat) = b := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [e, memRegion_split lo _ 104 (by lia), hl]
  congr 1
  rw [memRegion_split b 8 96 (by lia), memRegion_split (b + BitVec.ofNat 64 8) 8 88 (by lia),
    memRegion_split (b + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 80 (by lia),
    memRegion_split (b + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 72 (by lia),
    memRegion_split (b + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 64
      (by lia),
    memRegion_split (b + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 +
      BitVec.ofNat 64 8) 8 56 (by lia),
    memRegion_split (b + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 +
      BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 48 (by lia),
    memRegion_split (b + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 +
      BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 40 (by lia),
    memRegion_split (b + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 +
      BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 32 (by lia),
    memRegion_split (b + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 +
      BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 24
      (by lia),
    memRegion_split (b + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 +
      BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 +
      BitVec.ofNat 64 8) 8 16 (by lia),
    memRegion_split (b + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 +
      BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 +
      BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 8 (by lia)]
  simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd]

/-! ## The model's steps -/

section Model

variable {e : Bool} {kn : KnotH} {fe : EnvV}

omit [XHost] in
theorem b_true {d b T us us' : Nat} {tbl : ProjTableH} {aargs targs : List Handle} {σ σ3 : RState}
    (hq : isEquivLsHF2 us us' σ = .ok (some true, σ3)) :
    back e kn fe d b T us us' tbl aargs targs σ = bk2 e kn fe d b T tbl aargs targs σ3 := by
  unfold back bk2 bk3 liftFueledH; rm_simp [hq]

omit [XHost] in
theorem bk2_false {d b T : Nat} {tbl : ProjTableH} {aargs targs : List Handle} {σ σ' : RState}
    (hl : defEqListH fe e kn d (aargs.take tbl.numParams) targs σ = .ok (false, σ')) :
    bk2 e kn fe d b T tbl aargs targs σ = .ok (false, σ') := by
  unfold bk2; rm_simp [hl]

omit [XHost] in
theorem bk2_true {d b T : Nat} {tbl : ProjTableH} {aargs targs : List Handle} {σ σ' : RState}
    (hl : defEqListH fe e kn d (aargs.take tbl.numParams) targs σ = .ok (true, σ')) :
    bk2 e kn fe d b T tbl aargs targs σ = bk3 e kn fe d b T tbl aargs σ' := by
  unfold bk2; rm_simp [hl]

omit [XHost] in
theorem bk3_run {d b T : Nat} {tbl : ProjTableH} {aargs ps : List Handle} {σ σ' : RState}
    (hp : M3c.projNodesHF2 T b (List.range tbl.numFields) σ = .ok (ps, σ')) :
    bk3 e kn fe d b T tbl aargs σ = defEqListH fe e kn d (aargs.drop tbl.numParams) ps σ' := by
  unfold bk3; rm_simp [hp]

end Model

set_option maxHeartbeats 8000000 in
theorem r_bok {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (hEq : (ConLecheX86.F2.Prove.Lvl.Equiv.equivListK (ConLecheX86.F2.Prove.F7.KView.withEnv W) n).Meets 0
      (Kraken.Labels.label! "lvl_equiv_list"))
    (hSF : F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) (g : OkG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) :
    (bcuts W K n x R ra t).Region ((structEtaFullC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 x R ra t) (.ok g) := by
  xenter hk
  obtain ⟨hsp, hbp, hdf, hkept, h14, h15, hbx, h12, hS14, hB15, hal, hlim, harea, hlo, hφn, hφt,
    hslb, hsld, hslna, hslT, hslnp, hslnf, hslus', hna33, hnp32, hnf32, htlen, hmod,
    haa, hna, hta, hnt, hla, hlb, hlw, hus32, hus'32, hdus, hdus', hdT, hrep, hgeo, hext, hφ, hext_pk, hacc0⟩ := hpre
  have hb : t.regs.rsp.toBitVec = s.regs.rbp.toBitVec + 104#64 := by rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [OkMem]
  rw [frameF_eq hb, ← hsp]
  simp only [FrameB, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
  have hcs : cStackSlack = 331776 := rfl
  have h104 : x.lo.toNat + 104 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hfrR, hfrW⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard h104
  have e104 : t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rbp.toBitVec := by rw [hbp]
  rw [e104] at hfrR hfrW
  have hrr : s.regs.rsp.toBitVec = s.regs.rbp.toBitVec := by rw [hsp, hbp]
  have hbn : s.regs.rbp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hbp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; lia
  have hS : x.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : x.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have hSt : WrOK s.regs.r14.toBitVec 4096 := by rw [← hS]; exact hacc0.1.1
  have haccc : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B g.xc := hacc0.of_geom hgeo
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have halC : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hrr, hbn]; lia
  xrun hk
  xcallK hEq with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x g.xc g.σc g.φc (⟨g.us, g.us'⟩ : ConLecheX86.Prove.Lvl.Equiv.HH))
    (frame := G1)
  case hmem =>
    simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, ConLecheX86.Prove.Lvl.Equiv.sigEqL]
    rw [hrr, hS, hB]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs => exact ⟨zx32 h12 hus32, hslus', hus32, hus'32, hdus, hdus'⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφn
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlo
  case hneed => show x.lo.toNat + 96 + 8 ≤ _; rw [hrr, hbn]; lia
  case hacc => exact haccc
  case hxacc => trivial
  case harea => exact hareaC
  case hal => exact halC
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg h14 h15 hkept (any_drop' hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeom1 hext1 hφ1 hext1_pk
    simp only at hm1 hres1 hrep1 hgeom1 hext1 hφ1 hext1_pk
    simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, ConLecheX86.Prove.Lvl.Equiv.sigEqL]
    rw [hS, hB]
    have hr1 : s1.regs.rax.toBitVec.toNat = ConLecheX86.Prove.Lvl.LvlC.ocode v1 := hres1
    have hwf : g.σc.store.WF := hrep.1.wf
    have hSFt : SF W n x t g := ⟨hS14, hB15, hal, hlim, harea, hlo, hφn, hφt, hslb, hsld, hslna, hslT, hslnp,
      hslnf, hna33, hnp32, hnf32, htlen, args_live hwf haa (by simp), args_live hwf hta (by simp), hlb, hdT,
      hgeo, hext, hφ, hext_pk, hacc0⟩
    have hD1 : Dyn W x g σ1 x1 φ1 := ⟨hrep1, hgeo.trans hgeom1, hext1, hφ1, hext1_pk⟩
    xrun hk
    ·
      xend
      exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.decline h14 h15 (by first | rfl | exact hdf) hkept
        (any_rest hm (by xent))
    ·
      xend
      exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept
        (any_rest hm (by xent))
    ·
      xend
      exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept
        (any_rest hm (by xent))
    ·
      rename_i hne2 _ hne0 _ hult1 hult2
      have hv1 := ob_true hr1 hne2 hne0
      subst hv1
      have hc : g.sl.nf.toNat + g.sl.np.toNat + g.sl.na.toNat =
          g.aargs.length + g.tbl.numParams + g.tbl.numFields := by lia
      have h34 : g.aargs.length + g.tbl.numParams + g.tbl.numFields < 2 ^ 34 := by lia
      rw [need_eq hc h34] at hult2 ⊢
      have hN1 := needOf_ge (g.aargs.length + g.tbl.numParams + g.tbl.numFields)
      have hN2 := needOf_lt (g.aargs.length + g.tbl.numParams + g.tbl.numFields)
      have hN3 := needOf_mod (g.aargs.length + g.tbl.numParams + g.tbl.numFields)
      have hrs := s.regs.rsp.toBitVec.isLt
      have hrsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by rw [hrr, hbn]
      have hroom : x.lim.toNat + needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields) ≤
          s.regs.rsp.toBitVec.toNat := by
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub,
          BitVec.toNat_ofNat] at hult1 hult2
        lia
      have hpN : (s.regs.rsp.toBitVec - BitVec.ofNat 64
          (needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields))).toNat =
          s.regs.rsp.toBitVec.toNat - needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields) := by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      rw [stack_split (N := needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields)) (by lia),
        buf_split _ _ _ _ (by lia), region32 _ g.aargs.length (by lia),
        region32 _ g.tbl.numParams (by lia), region32 _ g.tbl.numFields (by lia)]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine wpS_sepExists fun C0 => wpS_sepExists fun T0 => wpS_sepExists fun A0 => ?_
      have hpb : s.regs.rsp.toBitVec - BitVec.ofNat 64 (needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields)) =
          t.regs.rsp.toBitVec - BitVec.ofNat 64 (104 + needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields)) := by
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have hwrB : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields)))
          (104 + needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields) + 8) := by
        rw [hpb]; exact (harea.guard (by lia)).2
      have hareaP : StackArea x.lo (s.regs.rsp.toBitVec - BitVec.ofNat 64
          (needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields)) - 8#64) := by
        have := harea.below (n := 112 + needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields)) (by lia)
        rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (112 + needOf (g.aargs.length + g.tbl.numParams +
          g.tbl.numFields)) = s.regs.rsp.toBitVec - BitVec.ofNat 64
          (needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields)) - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
      have hacc1 : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x1 := hacc0.of_geom (hgeo.trans hgeom1)
      have hlo8 : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - BitVec.ofNat 64
          (needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields))).toNat := by lia
      have halP : (s.regs.rsp.toBitVec - BitVec.ofNat 64
          (needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields))).toNat % 16 = 0 := by lia
      refine wpS_callSpineFill (ConLecheX86.F2.Prove.F7.KView.withEnv W) (F := ?F1) (by xtgt) hSF x x1 σ1 φ1 emp x.a.a
        (s.regs.rsp.toBitVec - BitVec.ofNat 64 (needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields)))
        g.aargs.length A0.1 ?hm1 hS.symm hB.symm (zx32 hbx (ConLecheX86.Prove.F7.LiveE.lt32 hwf hla)) rfl hslna
        (LiveE.ext hext1 hla) (numArgsS_ext hext1 hna) A0.2 (by lia)
        (hwrB.within (by rw [BitVec.sub_self]; simp; lia)) hrep1 hacc1 hareaP hlo8 halP
        (by first | rfl | exact hdf) ?hr1
      case hm1 =>
        simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [hS, hB]
        xent
      case hr1 =>
      intro s3 args hargs
      have ha1 : args = g.aargs := Option.some.inj (hargs.symm.trans (appArgsAccS_ext hext1 haa))
      subst ha1
      simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [hS, hB]
      xrun hk
      have hpa : (s.regs.rsp.toBitVec - BitVec.ofNat 64 (needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields)) +
          BitVec.ofNat 64 (4 * g.aargs.length)).toNat =
          (s.regs.rsp.toBitVec - BitVec.ofNat 64 (needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields))).toNat +
            4 * g.aargs.length := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      refine wpS_callSpineFill (ConLecheX86.F2.Prove.F7.KView.withEnv W) (F := ?F2) (by xtgt) hSF x x1 σ1 φ1 emp g.sl.wtb.toNat
        (s.regs.rsp.toBitVec - BitVec.ofNat 64 (needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields)) +
          BitVec.ofNat 64 (4 * g.aargs.length))
        g.tbl.numParams T0.1 ?hm2 hS.symm hB.symm rfl ?hrsi2 hslnp
        (LiveE.ext hext1 hlw) (by rw [← htlen]; exact numArgsS_ext hext1 hnt) T0.2 (by lia)
        (hwrB.sub _ _ (by lia)) hrep1 hacc1 hareaP hlo8 halP
        (by first | rfl | exact hdf) ?hr2
      case hm2 =>
        simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [hS, hB]
        xent
      case hrsi2 =>
        show _ + g.sl.na * 4#64 = _
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hslna]
        lia
      case hr2 =>
      intro s4 args hargs
      have ha2 : args = g.targs := Option.some.inj (hargs.symm.trans (appArgsAccS_ext hext1 hta))
      subst ha2
      simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [hS, hB]
      have hroomB : x.lim.toNat + needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields) ≤
          s.regs.rbp.toBitVec.toNat := by rw [← hrr]; exact hroom
      have hspB : s.regs.rsp.toBitVec - BitVec.ofNat 64 (needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields)) =
          s.regs.rbp.toBitVec - BitVec.ofNat 64 (needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields)) := by
        rw [hrr]
      have hbk := hmod.trans (b_true hm1)
      xrun hk
      · rename_i hlt
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hlt
        xcut (.m g σ1 x1 φ1 C0.1)
        · refine ⟨?_, hSFt, hD1, C0.2, ?_, hbk⟩
          · unfold BRegs
            exact ⟨hbp, hspB, rfl, hroomB, by first | rfl | exact hdf, hkept, h14, h15⟩
          · show g.sl.np.toNat = _
            lia
        · simp only [BMem, BufM, FrameB, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
          rw [hS, hB]
          xsep hm
      · rename_i hlt
        simp only [BitVec.ult, decide_eq_true_eq] at hlt
        xcut (.m g σ1 x1 φ1 C0.1)
        · refine ⟨?_, hSFt, hD1, C0.2, ?_, hbk⟩
          · unfold BRegs
            exact ⟨hbp, hspB, rfl, hroomB, by first | rfl | exact hdf, hkept, h14, h15⟩
          · show g.sl.na.toNat = _
            lia
        · simp only [BMem, BufM, FrameB, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
          rw [hS, hB]
          xsep hm
    ·
      rename_i hne2 _ hz0 _
      have hv1 := ob_false hr1 hz0
      subst hv1
      xcut (.out g false σ1 x1 φ1)
      · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hSFt, hD1, rfl,
          hmod.trans (b_lvl_false hm1)⟩
      · rw [hrr] at hm ⊢
        simp only [FrameB, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [hS, hB]
        xsep hm

set_option maxHeartbeats 8000000 in
theorem r_m {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (hL : (F2.Prove.F7.Arm.listC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "defeq_list"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) (g : OkG (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (σ1 : RState) (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ1 : Nat) (C : List (BitVec 32)) :
    (bcuts W K n x R ra t).Region ((structEtaFullC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 x R ra t)
      (.m g σ1 x1 φ1 C) := by
  xenter hk
  obtain ⟨hBR, hSFt, hD1, hCl, h12, hbk⟩ := hpre
  have hBR' := hBR
  obtain ⟨hbp, hspb, h13, hroom, hdf, hkept, h14, h15⟩ := hBR'
  have hSF' := hSFt
  obtain ⟨hS14, hB15, hal, hlim, harea, hlo, hφn, hφt, hslb, hsld, hslna, hslT, hslnp, hslnf, hna33, hnp32,
    hnf32, htlen, haaL, htaL, hlbL, hdT, hgeo, hext, hφ, hext_pk, hacc0⟩ := hSF'
  have hD1' := hD1
  obtain ⟨hrep1, hgeo1, hext1, hφ1, hext1_pk⟩ := hD1'
  have hcs : cStackSlack = 331776 := rfl
  have hS : x.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : x.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have hN1 := needOf_ge (g.aargs.length + g.tbl.numParams + g.tbl.numFields)
  have hN2 := needOf_lt (g.aargs.length + g.tbl.numParams + g.tbl.numFields)
  have hN3 := needOf_mod (g.aargs.length + g.tbl.numParams + g.tbl.numFields)
  have htn := t.regs.rsp.toBitVec.isLt
  have hbn : s.regs.rbp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hbp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hpn : s.regs.rsp.toBitVec.toNat =
      s.regs.rbp.toBitVec.toNat - needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields) := by
    rw [hspb]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h104 : x.lo.toNat + 104 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hfrR, hfrW⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard h104
  have e104 : t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rbp.toBitVec := by rw [hbp]
  rw [e104] at hfrR hfrW
  have hpb : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec -
      BitVec.ofNat 64 (104 + needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields)) := by
    rw [hspb, hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hwrB : WrOK s.regs.rsp.toBitVec (104 + needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields) + 8) := by
    rw [hpb]; exact (harea.guard (by lia)).2
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112 + needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields)) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (112 + needOf (g.aargs.length + g.tbl.numParams +
      g.tbl.numFields)) = s.regs.rsp.toBitVec - 8#64 by rw [hpb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have halC : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hwf1 : σ1.store.WF := hrep1.1.wf
  have hacc1 : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x1 := hacc0.of_geom hgeo1
  have hmn : min g.tbl.numParams g.aargs.length ≤ (g.aargs.map (BitVec.ofNat 32)).length := by
    simp only [List.length_map]; lia
  have hmt : min g.tbl.numParams g.aargs.length ≤ (g.targs.map (BitVec.ofNat 32)).length := by
    simp only [List.length_map]; lia
  have hpbE : s.regs.rsp.toBitVec + g.sl.na * 4#64 =
      s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * g.aargs.length) := by
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hslna]
    lia
  simp only [BMem, BufM, FrameB, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
  rw [hS, hB, words32_split s.regs.rsp.toBitVec _ _ hmn,
    words32_split (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * g.aargs.length)) _ _ hmt]
  xrun hk
  xcallK hL with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x1 σ1 φ1
      (⟨s.regs.rsp.toBitVec, s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * g.aargs.length),
        (g.aargs.map (BitVec.ofNat 32)).take (min g.tbl.numParams g.aargs.length),
        (g.targs.map (BitVec.ofNat 32)).take (min g.tbl.numParams g.aargs.length), x.a.d⟩ :
        ConLecheX86.Prove.F7.Arm.LArgs))
    (frame := G1)
  case hmem =>
    simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
    rw [hS, hB]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs =>
    refine ⟨rfl, hpbE, ?_, hsld, ?_, ?_, live_map hext1 hwf1 haaL _, live_map hext1 hwf1 htaL _⟩
    · show s.regs.r12.toBitVec.toNat = _
      rw [h12]; simp only [List.length_take, List.length_map]; lia
    · simp only [List.length_take, List.length_map]; lia
    · simp only [List.length_take, List.length_map]; lia
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφn)
  case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
  case hlo => exact hlo
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hacc1
  case hxacc =>
    refine ⟨RdOK.of_wr (hwrB.within ?_), RdOK.of_wr (hwrB.sub _ _ ?_)⟩
    · rw [BitVec.sub_self]; simp only [BitVec.toNat_ofNat, List.length_take, List.length_map]; lia
    · simp only [List.length_take, List.length_map]; lia
  case harea => exact hareaC
  case hal => exact halC
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg h14 h15 hkept (any_drop' hm' (by xent))))
  case hret =>
    intro s1 v σ' x' φ' hm1 hres1 hrep' hgeom' hext' hφ' hext'_pk
    simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
    rw [hS, hB]
    rw [take_map_toNat hwf1 (fun c hc => (haaL c hc).ext hext1),
      take_map_toNat hwf1 (fun c hc => (htaL c hc).ext hext1)] at hm1
    have hrun := defEqList_run (xs := g.aargs.take g.tbl.numParams) (ys := g.targs)
      (m := min g.tbl.numParams g.aargs.length) (by simp only [List.length_take]; lia)
      (by rw [List.take_take, Nat.min_eq_left (Nat.min_le_left _ _)]; exact hm1)
    have hD' : Dyn W x g σ' x' φ' := ⟨hrep', hgeo1.trans hgeom', hext1.trans hext', Nat.le_trans hφ' hφ1, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext' hext1_pk hext'_pk)⟩
    have hBR2 : ∀ s' : MachineData, s'.regs.rbp = s.regs.rbp → s'.regs.rsp = s.regs.rsp → s'.regs.r13 = s.regs.r13 →
        s'.df = false → Kept t s' → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → BRegs W x t g s' := by
      intro s' e1 e2 e3 e4 e5 e6 e7
      unfold BRegs
      rw [e1, e2, e3, e6, e7]
      exact ⟨hbp, hspb, h13, hroom, e4, e5, h14, h15⟩
    xrun hk
    ·
      rename_i hnz heq _
      have hv := resB_true (r := s1.regs.rax.toBitVec) hres1 hnz
      subst hv
      have hle : g.tbl.numParams ≤ g.aargs.length := by
        have := congrArg BitVec.toNat heq
        lia
      have hlen : ((g.aargs.take g.tbl.numParams).length == g.targs.length) = true := by
        rw [beq_iff_eq, List.length_take, htlen]; lia
      have hl : defEqListH x.fe x.e (K x.fe n x.e) x.a.d (g.aargs.take g.tbl.numParams) g.targs σ1 =
          .ok (true, σ') := by rw [hrun, hlen]; rfl
      xcut (.proj g σ' σ' x' φ' 0 [] C)
      · refine ⟨hBR2 _ rfl rfl rfl (by first | rfl | exact hdf) hkept rfl rfl, hSFt, hD', hCl, ?_, hle, ?_,
          ?_, ?_, ?_, projNodes_zero, hbk.trans (bk2_true hl)⟩
        · show s.regs.r12.toBitVec.toNat = _
          rw [heq]; exact hslnp
        all_goals first | rfl | trivial | simp
      · simp only [BMem, BufM, FrameB, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [hS, hB, words32_split s.regs.rsp.toBitVec _ _ hmn,
          words32_split (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * g.aargs.length)) _ _ hmt]
        xsep hm
      · lia
    ·
      rename_i hz _
      have hv := resB_false (r := s1.regs.rax.toBitVec) hres1 hz
      subst hv
      have hl : defEqListH x.fe x.e (K x.fe n x.e) x.a.d (g.aargs.take g.tbl.numParams) g.targs σ1 =
          .ok (false, σ') := by rw [hrun]; rfl
      xcut (.outb g false σ' x' φ' C)
      · exact ⟨hBR2 _ rfl rfl rfl (by first | rfl | exact hdf) hkept rfl rfl, hSFt, hD', hCl, rfl,
          hbk.trans (bk2_false hl)⟩
      · simp only [BMem, BufM, FrameB, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [hS, hB, words32_split s.regs.rsp.toBitVec _ _ hmn,
          words32_split (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * g.aargs.length)) _ _ hmt]
        xsep hm
    ·
      rename_i hnz hne _
      have hv := resB_true (r := s1.regs.rax.toBitVec) hres1 hnz
      subst hv
      have hne' : s.regs.r12.toBitVec ≠ g.sl.np := by
        intro h; rw [h] at hne; simp at hne
      have hlen : ((g.aargs.take g.tbl.numParams).length == g.targs.length) = false := by
        rw [beq_eq_false_iff_ne, List.length_take, htlen]
        intro hc; apply hne'; apply BitVec.eq_of_toNat_eq; rw [h12, hslnp]; lia
      have hl : defEqListH x.fe x.e (K x.fe n x.e) x.a.d (g.aargs.take g.tbl.numParams) g.targs σ1 =
          .ok (false, σ') := by rw [hrun, hlen]; rfl
      xcut (.outb g false σ' x' φ' C)
      · exact ⟨hBR2 _ rfl rfl rfl (by first | rfl | exact hdf) hkept rfl rfl, hSFt, hD', hCl, rfl,
          hbk.trans (bk2_false hl)⟩
      · simp only [BMem, BufM, FrameB, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [hS, hB, words32_split s.regs.rsp.toBitVec _ _ hmn,
          words32_split (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * g.aargs.length)) _ _ hmt]
        xsep hm

set_option maxHeartbeats 8000000 in
theorem r_proj {k : Nat} (hk : XInfixAt code k) (n : Nat) (nd : Nat) (hnd : nd ≤ 65536)
    (hP : (mkProjK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) (g : OkG (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (σ2 σj : RState) (xj : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φj j : Nat) (ps : List Handle) (C : List (BitVec 32)) :
    (bcuts W K n x R ra t).Region ((structEtaFullC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 x R ra t)
      (.proj g σ2 σj xj φj j ps C) := by
  xenter hk
  obtain ⟨hBR, hSFt, hDj, hCl, h12, hle, hbx, hjn, hCt, hpsL, hpn, hbk⟩ := hpre
  have hBR' := hBR
  obtain ⟨hbp, hspb, h13, hroom, hdf, hkept, h14, h15⟩ := hBR'
  have hSF' := hSFt
  obtain ⟨hS14, hB15, hal, hlim, harea, hlo, hφn, hφt, hslb, hsld, hslna, hslT, hslnp, hslnf, hna33, hnp32,
    hnf32, htlen, haaL, htaL, hlbL, hdT, hgeo, hext, hφ, hext_pk, hacc0⟩ := hSF'
  have hDj' := hDj
  obtain ⟨hrepj, hgeoj, hextj, hφj, hextj_pk⟩ := hDj'
  have hcs : cStackSlack = 331776 := rfl
  have hS : x.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : x.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have hN1 := needOf_ge (g.aargs.length + g.tbl.numParams + g.tbl.numFields)
  have hN2 := needOf_lt (g.aargs.length + g.tbl.numParams + g.tbl.numFields)
  have hN3 := needOf_mod (g.aargs.length + g.tbl.numParams + g.tbl.numFields)
  have htn := t.regs.rsp.toBitVec.isLt
  have hbn : s.regs.rbp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hbp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hpn' : s.regs.rsp.toBitVec.toNat =
      s.regs.rbp.toBitVec.toNat - needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields) := by
    rw [hspb]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h104 : x.lo.toNat + 104 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hfrR, hfrW⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard h104
  have e104 : t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rbp.toBitVec := by rw [hbp]
  rw [e104] at hfrR hfrW
  have hpb : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec -
      BitVec.ofNat 64 (104 + needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields)) := by
    rw [hspb, hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hwrB : WrOK s.regs.rsp.toBitVec (104 + needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields) + 8) := by
    rw [hpb]; exact (harea.guard (by lia)).2
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112 + needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields)) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (112 + needOf (g.aargs.length + g.tbl.numParams +
      g.tbl.numFields)) = s.regs.rsp.toBitVec - 8#64 by rw [hpb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have halC : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hwfj : σj.store.WF := hrepj.1.wf
  have haccj : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B xj := hacc0.of_geom hgeoj
  have hBR2 : ∀ s' : MachineData, s'.regs.rbp = s.regs.rbp → s'.regs.rsp = s.regs.rsp → s'.regs.r13 = s.regs.r13 →
      s'.df = false → Kept t s' → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → BRegs W x t g s' := by
    intro s' e1 e2 e3 e4 e5 e6 e7
    unfold BRegs
    rw [e1, e2, e3, e6, e7]
    exact ⟨hbp, hspb, h13, hroom, e4, e5, h14, h15⟩
  simp only [BMem, BufM, FrameB, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
  rw [hS, hB]
  have hrs := s.regs.rsp.toBitVec.isLt
  xrun hk
  ·
    rename_i hne
    have hjlt : j < g.tbl.numFields := by
      have h1 : s.regs.rbx.toBitVec ≠ g.sl.nf := by intro h; rw [h] at hne; simp at hne
      have h2 : s.regs.rbx.toBitVec.toNat ≠ g.sl.nf.toNat := fun h => h1 (BitVec.eq_of_toNat_eq h)
      lia
    xcallK hP with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x xj σj φj (⟨g.T, j, x.a.b⟩ : HNH)) (frame := G1)
    case hmem =>
      simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [hS, hB]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs => exact ⟨hslT, hbx, hslb, ConLecheX86.Link.isSome_decodeN_ext hextj hdT, hlbL.ext hextj⟩
    case hrep => exact hrepj
    case hn => exact Nat.le_trans hφj (Nat.le_trans hφ hφt)
    case htop => exact Nat.le_trans hφj (Nat.le_trans hφ hφt)
    case hlo => exact hlo
    case hneed => show x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact haccj
    case hxacc => trivial
    case harea => exact hareaC
    case hal => exact halC
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg h14 h15 hkept (any_drop' hm' (by xent))))
    case hret =>
      intro s1 pj σ' x' φ' hm1 hres1 hrep' hgeom' hext' hφ' hext'_pk
      simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [hS, hB]
      obtain ⟨hr1, hlive⟩ := hres1
      have hp32 : pj < 2 ^ 32 := hlive.lt32 hrep'.1.wf
      xrun hk
      have hidx : (((s.regs.rbx.toBitVec + (g.sl.np + g.sl.na)) * 4#64 -
          BitVec.ofNat 64 (4 * (g.aargs.length + g.tbl.numParams))).toNat / 4) = j := by
        simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, hbx, hslnp, hslna]
        lia
      have hv32 : BitVec.setWidth 32 s1.regs.rax.toBitVec = BitVec.ofNat 32 pj := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, show s1.regs.rax.toBitVec.toNat = pj from hr1]
      rw [hidx, hv32]
      xcut (.proj g σ2 σ' x' φ' (j + 1) (ps ++ [pj]) (C.set j (BitVec.ofNat 32 pj)))
      · refine ⟨hBR2 _ rfl rfl rfl (by first | rfl | exact hdf) hkept rfl rfl, hSFt,
          ⟨hrep', hgeoj.trans hgeom', hextj.trans hext', Nat.le_trans hφ' hφj, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hextj hext' hextj_pk hext'_pk)⟩, ?_, h12, hle, ?_, ?_, ?_, ?_,
          projNodes_snoc hpn hm1, hbk⟩
        · first | exact hCl | (rw [List.length_set]; exact hCl)
        · show (s.regs.rbx.toBitVec + 1#64).toNat = j + 1
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hbx]; lia
        · lia
        · rw [take_set_succ C j _ (by lia), hCt, List.map_append, List.map_cons, List.map_nil]
        · intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · exact (hpsL c hc).ext hext'
          · rw [List.mem_singleton.mp hc]; exact hlive
      · simp only [BMem, BufM, FrameB, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [hS, hB]
        xsep hm
      · lia
  ·
    rename_i hjn' hle2
    have hjF : j = g.tbl.numFields := by rw [← hbx, hjn', hslnf]
    subst hjF
    have hps : ps.length = g.tbl.numFields := by
      have := congrArg List.length hCt
      rw [List.length_take, List.length_map] at this; lia
    have hCps : C = ps.map (BitVec.ofNat 32) := by rw [← hCt, List.take_of_length_le (by lia)]
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hle2
    have hsubn : (g.sl.na - s.regs.r12.toBitVec).toNat = g.aargs.length - g.tbl.numParams := by
      simp only [BitVec.toNat_sub, hslna, h12]; lia
    xcut (.n2 g σj xj φj ps)
    · refine ⟨hBR2 _ rfl rfl rfl (by first | rfl | exact hdf) hkept rfl rfl, hSFt, hDj, hps, hpsL, h12, hle,
        hsubn, ?_, hbk.trans (bk3_run hpn)⟩
      show (g.sl.na - s.regs.r12.toBitVec).toNat = _
      lia
    · simp only [BMem, BufM, FrameB, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [hS, hB, ← hCps]
      xsep hm
    · lia
  ·
    rename_i hjn' hlt2
    have hjF : j = g.tbl.numFields := by rw [← hbx, hjn', hslnf]
    subst hjF
    have hps : ps.length = g.tbl.numFields := by
      have := congrArg List.length hCt
      rw [List.length_take, List.length_map] at this; lia
    have hCps : C = ps.map (BitVec.ofNat 32) := by rw [← hCt, List.take_of_length_le (by lia)]
    simp only [BitVec.ult, decide_eq_true_eq] at hlt2
    have hsubn : (g.sl.na - s.regs.r12.toBitVec).toNat = g.aargs.length - g.tbl.numParams := by
      simp only [BitVec.toNat_sub, hslna, h12]; lia
    xcut (.n2 g σj xj φj ps)
    · refine ⟨hBR2 _ rfl rfl rfl (by first | rfl | exact hdf) hkept rfl rfl, hSFt, hDj, hps, hpsL, h12, hle,
        hsubn, ?_, hbk.trans (bk3_run hpn)⟩
      show g.sl.nf.toNat = _
      lia
    · simp only [BMem, BufM, FrameB, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [hS, hB, ← hCps]
      xsep hm
    · lia

set_option maxHeartbeats 8000000 in
theorem r_n2 {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (hL : (F2.Prove.F7.Arm.listC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "defeq_list"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) (g : OkG (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (σ5 : RState) (x5 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ5 : Nat) (projs : List Handle) :
    (bcuts W K n x R ra t).Region ((structEtaFullC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 x R ra t)
      (.n2 g σ5 x5 φ5 projs) := by
  xenter hk
  obtain ⟨hBR, hSFt, hD5, hpl, hpsL, h12, hle, hbx, hdx, hbk⟩ := hpre
  have hBR' := hBR
  obtain ⟨hbp, hspb, h13, hroom, hdf, hkept, h14, h15⟩ := hBR'
  have hSF' := hSFt
  obtain ⟨hS14, hB15, hal, hlim, harea, hlo, hφn, hφt, hslb, hsld, hslna, hslT, hslnp, hslnf, hna33, hnp32,
    hnf32, htlen, haaL, htaL, hlbL, hdT, hgeo, hext, hφ, hext_pk, hacc0⟩ := hSF'
  have hD5' := hD5
  obtain ⟨hrep5, hgeo5, hext5, hφ5, hext5_pk⟩ := hD5'
  have hcs : cStackSlack = 331776 := rfl
  have hS : x.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : x.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have hN1 := needOf_ge (g.aargs.length + g.tbl.numParams + g.tbl.numFields)
  have hN2 := needOf_lt (g.aargs.length + g.tbl.numParams + g.tbl.numFields)
  have hN3 := needOf_mod (g.aargs.length + g.tbl.numParams + g.tbl.numFields)
  have htn := t.regs.rsp.toBitVec.isLt
  have hbn : s.regs.rbp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hbp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hpn : s.regs.rsp.toBitVec.toNat =
      s.regs.rbp.toBitVec.toNat - needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields) := by
    rw [hspb]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h104 : x.lo.toNat + 104 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hfrR, hfrW⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard h104
  have e104 : t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rbp.toBitVec := by rw [hbp]
  rw [e104] at hfrR hfrW
  have hpb : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec -
      BitVec.ofNat 64 (104 + needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields)) := by
    rw [hspb, hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hwrB : WrOK s.regs.rsp.toBitVec (104 + needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields) + 8) := by
    rw [hpb]; exact (harea.guard (by lia)).2
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112 + needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields)) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (112 + needOf (g.aargs.length + g.tbl.numParams +
      g.tbl.numFields)) = s.regs.rsp.toBitVec - 8#64 by rw [hpb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have halC : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hwf5 : σ5.store.WF := hrep5.1.wf
  have hacc5 : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x5 := hacc0.of_geom hgeo5
  have hBR2 : ∀ s' : MachineData, s'.regs.rbp = s.regs.rbp → s'.regs.rsp = s.regs.rsp → s'.regs.r13 = s.regs.r13 →
      s'.df = false → Kept t s' → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → BRegs W x t g s' := by
    intro s' e1 e2 e3 e4 e5 e6 e7
    unfold BRegs
    rw [e1, e2, e3, e6, e7]
    exact ⟨hbp, hspb, h13, hroom, e4, e5, h14, h15⟩
  have hrs := s.regs.rsp.toBitVec.isLt
  have hl5 : ∀ c ∈ g.aargs, LiveE σ5.store c := fun c hc => (haaL c hc).ext hext5
  have hA1 : g.tbl.numParams ≤ (g.aargs.map (BitVec.ofNat 32)).length := by simp only [List.length_map]; lia
  have hA2 : min (g.aargs.length - g.tbl.numParams) g.tbl.numFields ≤
      ((g.aargs.map (BitVec.ofNat 32)).drop g.tbl.numParams).length := by
    simp only [List.length_drop, List.length_map]; lia
  have hA3 : min (g.aargs.length - g.tbl.numParams) g.tbl.numFields ≤ (projs.map (BitVec.ofNat 32)).length := by
    simp only [List.length_map]; lia
  simp only [BMem, BufM, FrameB, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
  rw [hS, hB, words32_split s.regs.rsp.toBitVec _ _ hA1,
    words32_split (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * g.tbl.numParams)) _ _ hA2,
    words32_split (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * (g.aargs.length + g.tbl.numParams))) _ _ hA3]
  xrun hk
  xcallK hL with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x5 σ5 φ5
      (⟨s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * g.tbl.numParams),
        s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * (g.aargs.length + g.tbl.numParams)),
        ((g.aargs.map (BitVec.ofNat 32)).drop g.tbl.numParams).take
          (min (g.aargs.length - g.tbl.numParams) g.tbl.numFields),
        (projs.map (BitVec.ofNat 32)).take (min (g.aargs.length - g.tbl.numParams) g.tbl.numFields), x.a.d⟩ :
        ConLecheX86.Prove.F7.Arm.LArgs))
    (frame := G1)
  case hmem =>
    simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
    rw [hS, hB]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs =>
    refine ⟨?_, ?_, ?_, hsld, ?_, ?_, fun c hc => live_mem hwf5 hl5 c
      (List.mem_of_mem_drop (List.mem_of_mem_take hc)), fun c hc => live_mem hwf5 hpsL c (List.mem_of_mem_take hc)⟩
    · show s.regs.rsp.toBitVec + s.regs.r12.toBitVec * 4#64 = _
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, h12]
      lia
    · show s.regs.rsp.toBitVec + (g.sl.np + g.sl.na) * 4#64 = _
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, hslnp, hslna]
      lia
    · show s.regs.rdx.toBitVec.toNat = _
      rw [hdx]; simp only [List.length_take, List.length_drop, List.length_map]; lia
    · simp only [List.length_take, List.length_drop, List.length_map]; lia
    · simp only [List.length_take, List.length_drop, List.length_map]; lia
  case hrep => exact hrep5
  case hn => exact Nat.le_trans hφ5 (Nat.le_trans hφ hφn)
  case htop => exact Nat.le_trans hφ5 (Nat.le_trans hφ hφt)
  case hlo => exact hlo
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hacc5
  case hxacc =>
    refine ⟨RdOK.of_wr (hwrB.sub _ _ ?_), RdOK.of_wr (hwrB.sub _ _ ?_)⟩
    · simp only [List.length_take, List.length_drop, List.length_map]; lia
    · simp only [List.length_take, List.length_map]; lia
  case harea => exact hareaC
  case hal => exact halC
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg h14 h15 hkept (any_drop' hm' (by xent))))
  case hret =>
    intro s1 v σ' x' φ' hm1 hres1 hrep' hgeom' hext' hφ' hext'_pk
    simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
    rw [hS, hB]
    have e1 : (((g.aargs.map (BitVec.ofNat 32)).drop g.tbl.numParams).take
        (min (g.aargs.length - g.tbl.numParams) g.tbl.numFields)).map BitVec.toNat =
        (g.aargs.drop g.tbl.numParams).take (min (g.aargs.length - g.tbl.numParams) g.tbl.numFields) := by
      rw [List.map_take, List.map_drop, map_toNat_ofNat32 g.aargs (fun c hc => (hl5 c hc).lt32 hwf5)]
    rw [e1, take_map_toNat hwf5 hpsL] at hm1
    have hrun := defEqList_run (xs := g.aargs.drop g.tbl.numParams) (ys := projs)
      (m := min (g.aargs.length - g.tbl.numParams) g.tbl.numFields)
      (by simp only [List.length_drop, hpl]) hm1
    have hD' : Dyn W x g σ' x' φ' := ⟨hrep', hgeo5.trans hgeom', hext5.trans hext', Nat.le_trans hφ' hφ5, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext5 hext' hext5_pk hext'_pk)⟩
    xrun hk
    ·
      rename_i hnz heq
      have hv := resB_true (r := s1.regs.rax.toBitVec) hres1 hnz
      subst hv
      have hlen : ((g.aargs.drop g.tbl.numParams).length == projs.length) = true := by
        have := congrArg BitVec.toNat heq
        rw [beq_iff_eq, List.length_drop, hpl]; lia
      xcut (.outb g true σ' x' φ' (projs.map (BitVec.ofNat 32)))
      · refine ⟨hBR2 _ rfl rfl rfl (by first | rfl | exact hdf) hkept rfl rfl, hSFt, hD', ?_, ?_,
          hbk.trans (hrun.trans (by rw [hlen]; rfl))⟩
        all_goals first | rfl | trivial | simp [hpl]
      · simp only [BMem, BufM, FrameB, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [hS, hB, words32_split s.regs.rsp.toBitVec _ _ hA1,
          words32_split (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * g.tbl.numParams)) _ _ hA2,
          words32_split (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * (g.aargs.length + g.tbl.numParams))) _ _ hA3]
        xsep hm
    ·
      rename_i hz _
      have hv := resB_false (r := s1.regs.rax.toBitVec) hres1 hz
      subst hv
      xcut (.outb g false σ' x' φ' (projs.map (BitVec.ofNat 32)))
      · refine ⟨hBR2 _ rfl rfl rfl (by first | rfl | exact hdf) hkept rfl rfl, hSFt, hD', ?_, ?_,
          hbk.trans (hrun.trans rfl)⟩
        all_goals first | rfl | trivial | simp [hpl]
      · simp only [BMem, BufM, FrameB, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [hS, hB, words32_split s.regs.rsp.toBitVec _ _ hA1,
          words32_split (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * g.tbl.numParams)) _ _ hA2,
          words32_split (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * (g.aargs.length + g.tbl.numParams))) _ _ hA3]
        xsep hm
    ·
      rename_i hnz hne _
      have hv := resB_true (r := s1.regs.rax.toBitVec) hres1 hnz
      subst hv
      have hne' : s.regs.rbx.toBitVec ≠ g.sl.nf := by
        intro h; rw [h] at hne; simp at hne
      have hlen : ((g.aargs.drop g.tbl.numParams).length == projs.length) = false := by
        rw [beq_eq_false_iff_ne, List.length_drop, hpl]
        intro hc; apply hne'; apply BitVec.eq_of_toNat_eq; rw [hbx, hslnf]; lia
      xcut (.outb g false σ' x' φ' (projs.map (BitVec.ofNat 32)))
      · refine ⟨hBR2 _ rfl rfl rfl (by first | rfl | exact hdf) hkept rfl rfl, hSFt, hD', ?_, ?_,
          hbk.trans (hrun.trans (by rw [hlen]; rfl))⟩
        all_goals first | rfl | trivial | simp [hpl]
      · simp only [BMem, BufM, FrameB, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [hS, hB, words32_split s.regs.rsp.toBitVec _ _ hA1,
          words32_split (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * g.tbl.numParams)) _ _ hA2,
          words32_split (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * (g.aargs.length + g.tbl.numParams))) _ _ hA3]
        xsep hm

set_option maxHeartbeats 8000000 in
theorem r_outb {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) (g : OkG (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (v : Bool) (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat) (C : List (BitVec 32)) :
    (bcuts W K n x R ra t).Region ((structEtaFullC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 x R ra t)
      (.outb g v σ' x' φ' C) := by
  xenter hk
  obtain ⟨hBR, hSFt, hD', hCl, hrax, htop⟩ := hpre
  obtain ⟨hbp, hspb, h13, hroom, hdf, hkept, h14, h15⟩ := hBR
  have hSF' := hSFt
  obtain ⟨hS14, hB15, hal, hlim, harea, hlo, hφn, hφt, hslb, hsld, hslna, hslT, hslnp, hslnf, hna33, hnp32,
    hnf32, htlen, haaL, htaL, hlbL, hdT, hgeo, hext, hφ, hext_pk, hacc0⟩ := hSF'
  have hN1 := needOf_ge (g.aargs.length + g.tbl.numParams + g.tbl.numFields)
  have hN2 := needOf_lt (g.aargs.length + g.tbl.numParams + g.tbl.numFields)
  have htn := t.regs.rsp.toBitVec.isLt
  have hcs : cStackSlack = 331776 := rfl
  have hbn : s.regs.rbp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hbp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hrsp' : s.regs.r13.toBitVec + s.regs.rsp.toBitVec = s.regs.rbp.toBitVec := by
    rw [hspb, h13, BitVec.add_comm]; exact BitVec.sub_add_cancel _ _
  simp only [BMem]
  xrun hk
  xcut (.out g v σ' x' φ')
  · refine ⟨?_, by first | rfl | exact hdf, hkept, h14, h15, hSFt, hD', hrax, htop⟩
    show s.regs.r13.toBitVec + s.regs.rsp.toBitVec = _
    rw [hrsp', hbp]
  · simp only [hrsp']
    rw [stack_split (r := s.regs.rbp.toBitVec)
      (N := needOf (g.aargs.length + g.tbl.numParams + g.tbl.numFields)) (by lia), ← hspb]
    have hm2 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (buf_close (p := s.regs.rsp.toBitVec) (List.length_map _) (by rw [List.length_map, htlen]) hCl
        (by lia))))) hm
    xsep hm2

set_option maxHeartbeats 8000000 in
theorem r_out {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) (g : OkG (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (v : Bool) (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat) :
    (bcuts W K n x R ra t).Region ((structEtaFullC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 x R ra t)
      (.out g v σ' x' φ') := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hSFt, hD', hrax, htop⟩ := hpre
  obtain ⟨hS14, hB15, hal, hlim, harea, hlo, hφn, hφt, hslb, hsld, hslna, hslT, hslnp, hslnf, hna33, hnp32,
    hnf32, htlen, haaL, htaL, hlbL, hdT, hgeo, hext, hφ, hext_pk, hacc0⟩ := hSFt
  obtain ⟨hrep', hgeo', hext', hφ', hext'_pk⟩ := hD'
  have hcs : cStackSlack = 331776 := rfl
  have htn := t.regs.rsp.toBitVec.isLt
  have h104 : x.lo.toNat + 104 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hfrR, hfrW⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard h104
  have e104 : t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec := by rw [hsp]
  rw [e104] at hfrR hfrW
  have hb : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 104#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  simp only [FrameB]
  xrun hk
  xend
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret _ v σ' x' φ' ?_ (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨htop, hrax, hrep', hgeo', hext.trans hext', Nat.le_trans hφ' hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext' hext_pk hext'_pk)⟩ ?_
  · show s.regs.rsp.toBitVec + 112#64 = _
    rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · rw [hb, frame_regions (by lia) (by lia)]
    simp only
    xsep hm

/-- **The back half of `struct_eta_full`**: from the cut `struct_eta_full__lps_ok`, every run ends in the
contract's outcome, at every placement `k` of the code, whenever `lvl_equiv_list`, `spine_fill`, `defeq_list`
and `st_mk_proj` meet their contracts (the last with a stack need of at most 64 KiB). -/
theorem structEtaFull_back {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.StructEtaFull.code k) (n : Nat) (nd : Nat) (hnd : nd ≤ 65536)
    (hEq : (ConLecheX86.F2.Prove.Lvl.Equiv.equivListK (ConLecheX86.F2.Prove.F7.KView.withEnv W) n).Meets 0
      (Kraken.Labels.label! "lvl_equiv_list"))
    (hSF : F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hL : (F2.Prove.F7.Arm.listC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "defeq_list"))
    (hP : (mkProjK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "st_mk_proj")) :
    BackRuns W K n := by
  intro x R ra t g s hpre hmem
  exact (bcuts W K n x R ra t).runs_label
    (fun
      | .ok g => r_bok W K hk n hEq hSF x R ra t g
      | .m g σ1 x1 φ1 C => r_m W K hk n hL x R ra t g σ1 x1 φ1 C
      | .proj g σ2 σj xj φj j ps C => r_proj W K hk n nd hnd hP x R ra t g σ2 σj xj φj j ps C
      | .n2 g σ5 x5 φ5 projs => r_n2 W K hk n hL x R ra t g σ5 x5 φ5 projs
      | .outb g v σ' x' φ' C => r_outb W K hk n x R ra t g v σ' x' φ' C
      | .out g v σ' x' φ' => r_out W K hk n x R ra t g v σ' x' φ')
    (.ok g) rfl hpre hmem

end ConLecheX86.F2.Prove.F7.StructEtaFull

/-! ## Axiom guard -/
