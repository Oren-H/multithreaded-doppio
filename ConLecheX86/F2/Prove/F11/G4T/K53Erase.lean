import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.Prove.F9.Words32RO
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.G4T.K53Erase
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4T
open_if_ns ConLecheX86.Prove.F11.G4T.K53Erase

open ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53

/-! ## The code: the file's three functions -/

/-- `ib_target_k53`'s blocks. -/
def k53Code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7

/-- `ib_target_k53_erase`'s blocks. -/
def eraseCode : Program := b8 ++ b9 ++ b10

/-- `ib_target_ctor_at`'s blocks. -/
def ctorCode : Program := b11 ++ b12 ++ b13

theorem code_split : code = k53Code ++ (eraseCode ++ ctorCode) := by
  simp only [code, k53Code, eraseCode, ctorCode, List.append_assoc]

/-! ## The model: `mapM` one element further -/

theorem mapM_take_succ {α β σ ε : Type} (f : α → StateT σ (Except ε) β) (l : List α) (i : Nat)
    (hi : i < l.length) {s s1 s2 : σ} {vs : List β} {v : β}
    (h1 : (l.take i).mapM f s = .ok (vs, s1)) (h2 : f l[i] s1 = .ok (v, s2)) :
    (l.take (i + 1)).mapM f s = .ok (vs ++ [v], s2) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.mapM_append]
  simp only [List.mapM_cons, List.mapM_nil, bind, StateT.bind, Pure.pure, StateT.pure, Except.bind] at h1 ⊢
  rw [h1]
  simp only [h2]
  rfl

theorem mapM_take_zero {α β σ ε : Type} (f : α → StateT σ (Except ε) β) (l : List α) (s : σ) :
    (l.take 0).mapM f s = .ok ([], s) := by
  rw [List.take_zero, List.mapM_nil]; rfl

/-! ## Lists in the room -/

theorem ibList_snoc (a : BitVec 64) (vs : List (BitVec 32)) (v : BitVec 32) :
    IbList a (vs ++ [v]) = IbList a vs ∗ ((a + BitVec.ofNat 64 (4 * vs.length)) ↦₃₂ v) := by
  simp only [IbList, X86WP.Heap.WordList.words32_append, X86WP.Heap.pointsToWords32_cons,
    X86WP.Heap.pointsToWords32_nil, sepConj_emp]

theorem round8_le {a m : Nat} (h : a ≤ m) (hm : m % 8 = 0) : round8 a ≤ m := by
  unfold round8; lia

theorem le_round8 (a : Nat) : a ≤ round8 a := by unfold round8; lia

theorem round8_mod (a : Nat) : round8 a % 8 = 0 := by unfold round8; lia

/-! ## The frame: 72 bytes below the entry's `rsp` -/

/-- A word list owns its bytes. -/
theorem words64_region (a : BitVec 64) (ws : List (BitVec 64)) (h : 8 * ws.length ≤ 2 ^ 64) :
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  induction ws generalizing a with
  | nil => simp only [X86WP.Heap.pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero];
           exact entails_refl _
  | cons w ws ih =>
    rw [X86WP.Heap.pointsToWords64_cons, List.length_cons,
      show 8 * (ws.length + 1) = 8 + 8 * ws.length by lia, memRegion_split _ 8 _ (by simp at h; lia)]
    exact sepConj_mono (pointsTo64_memRegion _ _) (ih _ (by simp at h; lia))

/-- The stack area of the entry `[lo, r)` is the frame's five pieces
beside the area below the frame. -/
theorem frame72 {lo r : BitVec 64} (h : lo.toNat + 72 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 72#64) 40 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 72#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  have e72 : (r - 72#64).toNat = r.toNat - 72 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have s1 := memRegion_split (r - 72#64) 40 32 (by lia)
  have s2 := memRegion_split (r - 32#64) 8 24 (by lia)
  have s3 := memRegion_split (r - 24#64) 8 16 (by lia)
  have s4 := memRegion_split (r - 16#64) 8 8 (by lia)
  have a1 : r - 72#64 + BitVec.ofNat 64 40 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a2 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a3 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a4 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [Nat.reduceAdd] at s1 s2 s3 s4
  rw [a1] at s1; rw [a2] at s2; rw [a3] at s3; rw [a4] at s4
  rw [memRegion_split_below (n := 72) h, e72]
  show memRegion (r - 72#64) 72 ∗ _ = _
  rw [s1, s2, s3, s4]
  simp only [sepConj_assoc]

/-- The source list's cells, with their facts, are its read-only view. -/
theorem hsRO_intro [XHost] {a : BitVec 64} {ws : List (BitVec 32)} {hs : List Handle} (h1 : ws.map BitVec.toNat = hs)
    (h2 : RdOK a (4 * ws.length)) : (a ↦₃₂ᵣ* ws) ⊢ HsRO a hs :=
  Entails.sepExists_right ws (pure_intro ⟨h1, h2⟩)

theorem region40 (a : BitVec 64) :
    memRegion a 40 = memRegion a 8 ∗ (memRegion (a + 8#64) 8 ∗ (memRegion (a + 16#64) 8 ∗
      (memRegion (a + 24#64) 8 ∗ memRegion (a + 32#64) 8))) := by
  have s1 := memRegion_split a 8 32 (by lia)
  have s2 := memRegion_split (a + 8#64) 8 24 (by lia)
  have s3 := memRegion_split (a + 16#64) 8 16 (by lia)
  have s4 := memRegion_split (a + 24#64) 8 8 (by lia)
  have a1 : a + 8#64 + BitVec.ofNat 64 8 = a + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a2 : a + 16#64 + BitVec.ofNat 64 8 = a + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a3 : a + 24#64 + BitVec.ofNat 64 8 = a + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [Nat.reduceAdd] at s1 s2 s3 s4
  rw [a1] at s2; rw [a2] at s3; rw [a3] at s4
  rw [s1, s2, s3, s4]

/-! ## Opening the precondition's existential and pure facts -/

theorem wpS_sepExists [XHost] {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (P x).Satisfies) :
    wpS p Q E s (∃∗ x, P x).Satisfies :=
  fun m ⟨hh, ⟨x, hx⟩, hk⟩ => h x m ⟨hh, hx, hk⟩

theorem wpS_pureL [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (h : φ → wpS p Q E s P.Satisfies) : wpS p Q E s (⌜φ⌝ ∗ P).Satisfies := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-! ## The cut table -/

/-- The FVMAP record of an erase map, as the text writes it. -/
def emws : List (BitVec 64) := [2#64, 0#64, 0#64, 0#64, 0#64]

theorem emws_ok : FvEraseMap emws := ⟨rfl, rfl⟩

variable (T : TierI)

inductive Cut where
  | entry
  | loop (vs : List Handle) (σi : RState) (xi : KImg T.V) (φi : Nat) (src : List (BitVec 32))

variable [XHost]

/-- The model's facts at the loop head. -/
structure LoopOK (x : IArgs T Args) (vs : List Handle) (σi : RState) (xi : KImg T.V) (φi : Nat) : Prop where
  run : (x.a.hs.take vs.length).mapM (fun b => @eraseFVarTysF2 RState T.I b) x.σ = .ok (vs, σi)
  le : vs.length ≤ x.a.hs.length
  rep : KRep T.V x.fe xi σi
  geo : KGeom T.V x.x xi
  ext : x.σ.store.Ext σi.store
  φle : φi ≤ x.φ
  ext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σi.store x.x.img xi.img
  live : AllLiveH σi.store vs

/-- The registers at the loop head (`T0` the entry's `rsp`). -/
def LoopRegs (x : IArgs T Args) (t s : MachineData) (vs : List Handle) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72#64 ∧ s.regs.rbx.toBitVec = x.a.src ∧
    s.regs.rbp.toBitVec.toNat = x.a.hs.length ∧ s.regs.r12.toBitVec = x.rt ∧
    s.regs.r13.toBitVec.toNat = vs.length ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s

def LoopMem (x : IArgs T Args) (t : MachineData) (ra : Int64) (R : SepProp) (vs : List Handle) (xi : KImg T.V)
    (φi : Nat) (src : List (BitVec 32)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
    ((KCells T.V x.S x.B xi ∗ KnotWords x.S x.lim φi false ∗
      IbRoom x.S x.rb (x.rt + BitVec.ofNat 64 (round8 (4 * x.a.hs.length))) x.rl ∗
      (x.a.src ↦₃₂ᵣ* src) ∗ IbList x.rt (vs.map (BitVec.ofNat 32)) ∗
      memRegion (x.rt + BitVec.ofNat 64 (4 * vs.length)) (4 * x.a.hs.length - 4 * vs.length) ∗
      memRegion (x.rt + BitVec.ofNat 64 (4 * x.a.hs.length)) (round8 (4 * x.a.hs.length) - 4 * x.a.hs.length) ∗
      ((t.regs.rsp.toBitVec - 72#64) ↦₆₄* emws) ∗
      ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      memRegion x.lo ((t.regs.rsp.toBitVec - 72#64).toNat - x.lo.toNat)) ∗ R)

/-- What the loop keeps of the entry's facts. -/
structure LoopFix (nd : Nat) (x : IArgs T Args) (t : MachineData) (src : List (BitVec 32)) : Prop where
  S : t.regs.r14.toBitVec = x.S
  B : t.regs.r15.toBitVec = x.B
  live : AllLiveH x.σ.store x.a.hs
  srcEq : src.map BitVec.toNat = x.a.hs
  rdsrc : RdOK x.a.src (4 * src.length)
  n32 : x.a.hs.length < 2 ^ 32
  top : x.φ ≤ fuelTop
  slack : x.lo.toNat + cStackSlack ≤ x.lim.toNat
  need : x.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat
  room : IbRoomOK x.rb x.rt x.rl
  room' : x.rt.toNat + round8 (4 * x.a.hs.length) ≤ x.rl.toNat
  acc : KAcc T.V x.S x.B x.x
  racc : IbRoomAcc x.S x.rt x.rl
  area : StackArea x.lo t.regs.rsp.toBitVec
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  saved : Kraken.X64.SysV.SavedRegs t t

def cuts (nd : Nat) (x : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_target_k53_erase"
    | .loop .. => "ib_target_k53_erase__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (eraseC T nd).args x s ∧ (eraseC T nd).acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec
    | .loop vs σi xi φi src => fun s => LoopRegs T x t s vs ∧ LoopOK T x vs σi xi φi ∧ LoopFix T nd x t src
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((eraseC T nd).pre x t.noMem ∗ R))
    | .loop vs _ xi φi src => fun _ => SepProp.Satisfies (LoopMem T x t ra R vs xi φi src)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop vs .. => fun _ => x.a.hs.length - vs.length

/-! ## The loop -/

/-! ## The entry -/

omit [XHost] in
theorem callEntry_regs_r14 (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
theorem callEntry_regs_rdi (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
theorem pre_eq [XHost] (nd : Nat) (x : IArgs T Args) (t : MachineData) :
    (eraseC T nd).pre x t = (KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗
      IbRoom x.S x.rb x.rt x.rl ∗ HsRO x.a.src x.a.hs ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) :=
  rfl

/-! ## The result -/

end ConLecheX86.F2.Prove.F11.G4T.K53Erase
