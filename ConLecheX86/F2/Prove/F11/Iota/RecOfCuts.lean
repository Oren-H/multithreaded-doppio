import ConLecheX86.F2.Prove.F11.Iota.RecOfModel
import ConLecheX86.F2.Prove.F11.Iota.RecOfSteps
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F5.SpineC2
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.Iota.RecOfBase
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F11.G2.AbsSorts
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F11 (IArgs ibC ibWC IGeom IAt TierI)
open ConLecheX86.Prove.F11 (ISig IbRoom IbRoomOK IbRoomAcc ibAllocC round8)
open ConLecheX86.F2.Prove.F5.Spine (spineLenC2 spineFillC2)

namespace ConLecheX86.F2.Prove.F11.Iota.RecOfC
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open ConLecheX86.F2.Prove.F11.Iota.RecOf ConLecheX86.F2.Prove.F11.Iota.RecOfM
open_if_ns ConLecheX86.F2.Prove.F11.Iota

variable (T : TierI)

/-! ## Frame helpers -/

/-- Eight bytes off the top of a stack area. -/
theorem split8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e : (r - 8#64).toNat = r.toNat - 8 := by
    have := r.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e]

/-- The function's nine frame words (four saved registers and the 40 bytes of locals) at the top of the stack
area. -/
theorem frame9 {lo r : BitVec 64} (h : lo.toNat + 72 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗
      memRegion (r - 24#64) 8 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 40#64) 8 ∗ memRegion (r - 48#64) 8 ∗
      memRegion (r - 56#64) 8 ∗ memRegion (r - 64#64) 8 ∗ memRegion (r - 72#64) 8 ∗
      memRegion lo ((r - 72#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e : ∀ c : Nat, c ≤ 72 → (r - BitVec.ofNat 64 c).toNat = r.toNat - c := by
    intro c hc; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have s1 := split8 (lo := lo) (r := r) (by lia)
  have s2 := split8 (lo := lo) (r := r - 8#64) (by rw [e 8 (by lia)]; lia)
  have s3 := split8 (lo := lo) (r := r - 16#64) (by rw [e 16 (by lia)]; lia)
  have s4 := split8 (lo := lo) (r := r - 24#64) (by rw [e 24 (by lia)]; lia)
  have s5 := split8 (lo := lo) (r := r - 32#64) (by rw [e 32 (by lia)]; lia)
  have s6 := split8 (lo := lo) (r := r - 40#64) (by rw [e 40 (by lia)]; lia)
  have s7 := split8 (lo := lo) (r := r - 48#64) (by rw [e 48 (by lia)]; lia)
  have s8 := split8 (lo := lo) (r := r - 56#64) (by rw [e 56 (by lia)]; lia)
  have s9 := split8 (lo := lo) (r := r - 64#64) (by rw [e 64 (by lia)]; lia)
  rw [show r - 8#64 - 8#64 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at s2
  rw [show r - 16#64 - 8#64 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at s3
  rw [show r - 24#64 - 8#64 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at s4
  rw [show r - 32#64 - 8#64 = r - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at s5
  rw [show r - 40#64 - 8#64 = r - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at s6
  rw [show r - 48#64 - 8#64 = r - 56#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at s7
  rw [show r - 56#64 - 8#64 = r - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at s8
  rw [show r - 64#64 - 8#64 = r - 72#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at s9
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9]

/-- Two adjacent spans of bytes are one. -/
theorem junk_join {a b c : BitVec 64} (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat ≤ c.toNat) :
    (memRegion a (b.toNat - a.toNat) ∗ memRegion b (c.toNat - b.toNat)) = memRegion a (c.toNat - a.toNat) := by
  have := c.isLt
  have e : c.toNat - a.toNat = (b.toNat - a.toNat) + (c.toNat - b.toNat) := by lia
  rw [e, memRegion_split _ _ _ (by lia)]
  congr 2
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := b.isLt; lia

theorem igeom_trans {x y z : KImg T.V} (h1 : IGeom T x y) (h2 : IGeom T y z) : IGeom T x z :=
  ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1, T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

theorem room_acc_mono [XHost] {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have := rt.isLt; have := rt'.isLt
  rw [BitVec.toNat_sub]; lia

structure G where
  j : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  rt' : BitVec 64
  R : Nat
  ws : List (BitVec 64)
  pre : List Handle
  minors : List Nat
  us : Handle
  args : List Handle
  ps : List Handle
  nIdx : Nat
  rP : Nat
  PAR : Nat

inductive Cut | entry | loop (g : G T)

def LoopRec (rt : BitVec 64) (ws : List (BitVec 64)) (R : Nat) (pre : List Handle) (minors : List Nat)
    (us : Handle) (args ps : List Handle) (nIdx j : Nat) : Prop :=
  SegRec rt ws R 7 ∧
  segW rt ws (R + 8) = pre.length ∧ SegList rt ws (segW rt ws R) pre ∧
  segW rt ws (R + 24) = minors.length ∧ SegList rt ws (segW rt ws (R + 16)) minors ∧
  segW rt ws (R + 32) = us ∧ segW rt ws (R + 48) = args.length - nIdx ∧
  rt.toNat ≤ segW rt ws (R + 40) ∧ segW rt ws (R + 40) % 4 = 0 ∧
  segW rt ws (R + 40) + 4 * args.length ≤ rt.toNat + 8 * ws.length ∧
  (∀ i (hi : i < ps.length), segU32 ws ((segW rt ws (R + 40) - rt.toNat) / 4 + i) = ps[i]) ∧
  (∀ i (hi : i < args.length), j ≤ i → segU32 ws ((segW rt ws (R + 40) - rt.toNat) / 4 + i) = args[i])

def Disj (rt : BitVec 64) (ws : List (BitVec 64)) (R : Nat) (pre : List Handle) (minors : List Nat) : Prop :=
  R + 56 ≤ segW rt ws (R + 40) ∧ segW rt ws R + 4 * pre.length ≤ segW rt ws (R + 40) ∧
    segW rt ws (R + 16) + 4 * minors.length ≤ segW rt ws (R + 40)

theorem LoopRec.toIotaRecIn {rt : BitVec 64} {ws : List (BitVec 64)} {R : Nat} {pre : List Handle}
    {minors : List Nat} {us : Handle} {args ps : List Handle} {nIdx j : Nat}
    (h : LoopRec rt ws R pre minors us args ps nIdx j) (hj : ps.length = args.length - nIdx) :
    IotaRecIn rt ws R ⟨pre, minors, us, ps⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_, ?_⟩
  · rw [h7, hj]
  · exact fun _ => ⟨h8, h9, by rw [hj]; lia⟩
  · intro i hi; exact h11 i hi

/-- **The model's answer from the loop's head**: whatever the remaining `exprDropVars` of the `mapM` answer is
the whole call's answer. -/
def Done (a : IArgs T IR) (g : G T) : Prop :=
  ∀ qs σf,
    ((g.args.take (g.args.length - g.nIdx)).mapM (@exprDropVarsF2 RState T.I g.nIdx) :
      AM RState (List Handle)) a.σ = .ok (qs, σf) →
    (@iotaRecOfF2 RState T.I a.a.ci.cv (IR.mI a.a.ci) (IR.rP a.a.ci) : AM RState (Option IotaRec)) a.σ =
      .ok (some ⟨g.pre, g.minors, g.us, qs⟩, σf)

section Cuts

variable [XHost]

def dropVarsKWC [XHost] (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.NE) :=
  F2.Prove.F11.ibKW T
    { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec.toNat = x.e ∧
        LiveE σ.store x.e,
      res := resH, need := nd }
    (fun x _ => @exprDropVarsF2 RState T.I x.n x.e) (fun _ => True)

def LoopMem (a : IArgs T IR) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) : SepProp :=
  ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    memRegion (s.regs.rsp.toBitVec + 32#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 24#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗
    (s.regs.rsp.toBitVec ↦₆₄ a.rt) ∗
    (ConLecheX86.F2.Prove.F7.KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt' a.rl ∗
      (a.rt ↦₆₄* g.ws) ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)

/-- What the loop's head holds of the frame and of the model state. -/
def Base (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (a : IArgs T IR) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
  (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (iotaRecOfC T L nd).args a s0 ∧
    (iotaRecOfC T L nd).acc a s0) ∧
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ g.x.env = a.x.env ∧ KAcc T.V a.S a.B g.x ∧
  a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
  IbRoomOK a.rb g.rt' a.rl ∧ g.rt'.toNat = a.rt.toNat + 8 * g.ws.length

def cuts2 (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (a : IArgs T IR) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut T) where
  lab | .entry => "ib_iota_rec_of" | .loop _ => "ib_iota_rec_of__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (iotaRecOfC T L nd).args a s ∧
        (iotaRecOfC T L nd).acc a s
    | .loop g => fun s => Base T L nd a t s g ∧
        s.regs.rbx.toBitVec = a.rt ∧ g.R = a.rt.toNat ∧
        s.regs.rbp.toBitVec.toNat = g.j ∧ s.regs.r13.toBitVec.toNat = g.nIdx ∧
        g.j ≤ g.args.length - g.nIdx ∧ g.ps.length = g.j ∧
        g.args.length < 2 ^ 32 ∧ g.nIdx < 2 ^ 32 ∧
        LoopRec a.rt g.ws g.R g.pre g.minors g.us g.args g.ps g.nIdx g.j ∧
        (∀ h ∈ g.args, LiveE a.σ.store h) ∧ Done T a g ∧
        (((g.args.take (g.args.length - g.nIdx)).take g.j).mapM (@exprDropVarsF2 RState T.I g.nIdx) :
          AM RState (List Handle)) a.σ = .ok (g.ps, g.σ) ∧
        Disj a.rt g.ws g.R g.pre g.minors
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((iotaRecOfC T L nd).pre a t.noMem ∗ R))
    | .loop g => fun s => SepProp.Satisfies (LoopMem T a R ra t s g)
  meas
    | .entry => fun _ => 2 ^ 130
    | .loop g => fun s => g.args.length - g.nIdx - s.regs.rbp.toBitVec.toNat

end Cuts

end ConLecheX86.F2.Prove.F11.Iota.RecOfC
