import ConLecheX86.F2.Prove.F11.G4.DsAt32293
import ConLecheX86.Prove.F11.G4.StreamRO3214
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.FireBase151
import ConLecheX86.F2.Prove.F11.G4.FireEntry151
import ConLecheX86.F2.Prove.F11.G4.FireLem151
import ConLecheX86.F2.Prove.F11.G4.FireLev151
import ConLecheX86.F2.Prove.F11.G4.FirePin151
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.RecsIC32283
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G4.AuxFire32151
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4

open ConLecheX86.F2.Prove.F11.G4.AuxFire151
open_if_ns ConLecheX86.F2.Prove.F11.G4
open ConLecheX86.F2.Prove.F11.G4.DsAt32293 (DsAt32)
open ConLecheX86.Prove.F11.StreamRO32 (ro32_take ro32_give)

/-! ## The mapped ghost -/

section Defs

variable (T : TierI) [XHost]

def drop32 (y : IArgs T FireArgs32) : IArgs T FireArgs :=
  { y with a := y.a.toFireArgs }

@[simp] theorem drop32_a (y : IArgs T FireArgs32) : (drop32 T y).a = y.a.toFireArgs := rfl

@[simp] theorem drop32_M (y : IArgs T FireArgs32) : (drop32 T y).a.M = y.a.M := rfl

@[simp] theorem drop32_R (y : IArgs T FireArgs32) : (drop32 T y).a.R = y.a.R := rfl

@[simp] theorem drop32_m (y : IArgs T FireArgs32) : (drop32 T y).a.m = y.a.m := rfl

@[simp] theorem drop32_rP (y : IArgs T FireArgs32) : (drop32 T y).a.rP = y.a.rP := rfl

@[simp] theorem drop32_sigma (y : IArgs T FireArgs32) : (drop32 T y).σ = y.σ := rfl

@[simp] theorem drop32_rt (y : IArgs T FireArgs32) : (drop32 T y).rt = y.rt := rfl

@[simp] theorem drop32_rb (y : IArgs T FireArgs32) : (drop32 T y).rb = y.rb := rfl

@[simp] theorem drop32_rl (y : IArgs T FireArgs32) : (drop32 T y).rl = y.rl := rfl

@[simp] theorem drop32_S (y : IArgs T FireArgs32) : (drop32 T y).S = y.S := rfl

@[simp] theorem drop32_B (y : IArgs T FireArgs32) : (drop32 T y).B = y.B := rfl

@[simp] theorem drop32_lo (y : IArgs T FireArgs32) : (drop32 T y).lo = y.lo := rfl

@[simp] theorem drop32_lim (y : IArgs T FireArgs32) : (drop32 T y).lim = y.lim := rfl

@[simp] theorem drop32_phi (y : IArgs T FireArgs32) : (drop32 T y).φ = y.φ := rfl

@[simp] theorem drop32_fe (y : IArgs T FireArgs32) : (drop32 T y).fe = y.fe := rfl

@[simp] theorem drop32_x (y : IArgs T FireArgs32) : (drop32 T y).x = y.x := rfl

/-- The reduction state's cells, the room after the allocation and the class's chunks - both lists of them. -/
def Cells32 (y : IArgs T FireArgs32) (xc : KImg T.V) (φc : Nat) : SepProp :=
  KCells T.V y.S y.B xc ∗ KnotWords y.S y.lim φc false ∗
    IbRoom y.S y.rb (y.rt + BitVec.ofNat 64 (nbOf T (drop32 T y))) y.rl ∗
    ROCells y.a.R ∗ Dgen.ROCells32 y.a.R32

def Base32 (nd : Nat) (y : IArgs T FireArgs32) (t s : MachineData) : Prop :=
  s.df = false ∧ Kept t s ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    s.regs.r12.toBitVec = y.rt ∧ s.regs.rbp = t.regs.rsi ∧
    t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rdi.toBitVec = y.a.m ∧
    t.regs.rsi.toBitVec.toNat = y.a.rP ∧ fireFR32 y.σ.store y.a.R y.a.R32 y.a.m y.a.M y.a.rP ∧
    KRep T.V y.fe y.x y.σ ∧ y.φ ≤ fuelTop ∧ y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧
    y.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat ∧ IbRoomOK y.rb y.rt y.rl ∧
    KAcc T.V y.S y.B y.x ∧ IbRoomAcc y.S y.rt y.rl ∧ ROAcc y.a.R ∧
    StackArea y.lo t.regs.rsp.toBitVec ∧ nbOf T (drop32 T y) ≤ y.rl.toNat - y.rt.toNat ∧
    Dgen.ROAcc32 y.a.R32

/-- The table of cuts of `ib_aux_rule_fire` at the u32 chunks: `AuxFire151.cuts` with `Base32`, `Cells32`,
`DsAt32` and `auxFireIC32`, and every length read at `drop32 y`. -/
def cuts32 (nd : Nat) (y : IArgs T FireArgs32) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut T.V) where
  lab
    | .entry => "ib_aux_rule_fire"
    | .lev => "ib_aux_rule_fire__lev"
    | .levpad => "ib_aux_rule_fire__levpad"
    | .pin .. => "ib_aux_rule_fire__pin"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (auxFireIC32 T fireFR32 nd).args y s ∧
        (auxFireIC32 T fireFR32 nd).acc y s ∧ StackAt 0 s.regs.rsp.toBitVec ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi
    | .lev => fun s => Base32 T nd y t s ∧ s.regs.rcx.toBitVec.toNat ≤ nL T (drop32 T y) ∧
        s.regs.rdx.toBitVec = y.B + BitVec.ofNat 64 (4 * y.a.M.lvls + 16 +
          4 * (nL T (drop32 T y) - s.regs.rcx.toBitVec.toNat)) ∧
        s.regs.r8.toBitVec = y.rt + BitVec.ofNat 64 (8 +
          4 * (nL T (drop32 T y) - s.regs.rcx.toBitVec.toNat)) ∧
        DsAt32 T y s.regs.rbx.toBitVec 0
    | .levpad => fun s => Base32 T nd y t s ∧
        s.regs.r8.toBitVec = y.rt + BitVec.ofNat 64 (4 * qOf T (drop32 T y)) ∧
        DsAt32 T y s.regs.rbx.toBitVec 0
    | .pin xs σc xc φc => fun s => Base32 T nd y t s ∧ PinRun T (drop32 T y) xs σc xc φc ∧
        s.regs.r13.toBitVec = y.rt + BitVec.ofNat 64 (4 * (qOf T (drop32 T y) + 1 + xs.length)) ∧
        DsAt32 T y s.regs.rbx.toBitVec xs.length
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((auxFireIC32 T fireFR32 nd).pre y t.noMem ∗ R))
    | .lev => fun s => SepProp.Satisfies
        (FrameS ra t s.regs.rsp.toBitVec (BitVec.ofNat 64 (nP T (drop32 T y))) ∗
          ((Cells32 T y y.x y.φ ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗
            Rec T (drop32 T y) (csLev T (drop32 T y)
              (nL T (drop32 T y) - s.regs.rcx.toBitVec.toNat)) ∗ R))
    | .levpad => fun s => SepProp.Satisfies
        (FrameS ra t s.regs.rsp.toBitVec (BitVec.ofNat 64 (nP T (drop32 T y))) ∗
          ((Cells32 T y y.x y.φ ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗
            Rec T (drop32 T y) (csPad T (drop32 T y)) ∗ R))
    | .pin xs _ xc φc => fun s => SepProp.Satisfies
        (FrameS ra t s.regs.rsp.toBitVec (BitVec.ofNat 64 (nP T (drop32 T y) - xs.length)) ∗
          ((Cells32 T y xc φc ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗
            Rec T (drop32 T y) (csPin T (drop32 T y) xs) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 66
    | .lev => fun s => 2 ^ 65 + s.regs.rcx.toBitVec.toNat
    | .levpad => fun _ => 2 ^ 64
    | .pin xs .. => fun _ => nP T (drop32 T y) - xs.length

end Defs

/-! ## The `ds` cells at the u32 chunks -/

section Ds

variable (T : TierI) [XHost]

theorem dup_keep' {D P X : SepProp} (hD : X86WP.Heap.ROPlain D) (h1 : P ⊢ D ∗ X) (h2 : D ∗ X ⊢ P) :
    P ⊢ D ∗ P := by
  refine entails_trans h1 (entails_trans (sepConj_mono_left (X86WP.Heap.Lend.dup hD)) ?_)
  rw [sepConj_assoc]; exact sepConj_mono_right h2

theorem run_cell_dup (a : BitVec 64) (ws : List (BitVec 32)) (i : Nat) (hi : i < ws.length) :
    (a ↦₃₂ᵣ* ws) ⊢ ((a + BitVec.ofNat 64 i * 4#64) ↦₃₂ᵣ ws.getD i 0#32) ∗ (a ↦₃₂ᵣ* ws) := by
  have hs := ConLecheX86.Prove.F9.words32RO_split a ws i hi
  refine dup_keep' (X := (a ↦₃₂ᵣ* ws.take i) ∗
      ((a + BitVec.ofNat 64 i * 4#64 + 4#64) ↦₃₂ᵣ* ws.drop (i + 1)))
    (X86WP.Heap.ROPlain.pointsTo32RO _ _) ?_ ?_
  · rw [hs]; xent
  · rw [hs]; xent

/-- The `i`-th u32 of the class's `ds` list as a cell of its own, the chunks staying whole. -/
theorem ds_take32 (y : IArgs T FireArgs32) (b : BitVec 64) (i : Nat) (h : DsAt32 T y b i)
    (hi : i < y.a.M.ds.length) :
    Dgen.ROCells32 y.a.R32 ⊢ ((b ↦₃₂ᵣ BitVec.ofNat 32 (y.a.M.ds.getD i 0)) ∗ Dgen.ROCells32 y.a.R32) := by
  obtain ⟨tm, -, -, ⟨ws, hin32, hmap⟩, hb⟩ := h
  have hlen : ws.length = y.a.M.ds.length := by rw [← hmap, List.length_map]
  have hiw : i < ws.length := by omega
  have hval : BitVec.ofNat 32 (y.a.M.ds.getD i 0) = ws.getD i 0#32 := by
    rw [← hmap, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hiw), Option.getD_some,
      List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw, Option.getD_some,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have haddr : b = tmDs tm + BitVec.ofNat 64 i * 4#64 := by
    rw [hb, ConLecheX86.Prove.F9.ofNat_mul4]
  rw [hval, haddr, ← ConLecheX86.Prove.F11.StreamRO32.ro_eq32 hin32]
  refine SepProp.entails_trans (SepProp.sepConj_mono_right (run_cell_dup (tmDs tm) ws i hiw)) ?_
  xent

/-- The number of pins fits a u32 (`TMAJ_NPC` is one), from the u32-chunk predicate. -/
theorem nP32_lt32 {y : IArgs T FireArgs32}
    (hFR : fireFR32 y.σ.store y.a.R y.a.R32 y.a.m y.a.M y.a.rP) : nP T (drop32 T y) < 2 ^ 32 := by
  obtain ⟨tm, -, htm, -⟩ := hFR
  show y.a.M.ds.length < 2 ^ 32
  rw [htm.nds, ← htm.npc]
  exact (lo32 tm 1).isLt

end Ds

end ConLecheX86.F2.Prove.F11.G4.AuxFire32151
