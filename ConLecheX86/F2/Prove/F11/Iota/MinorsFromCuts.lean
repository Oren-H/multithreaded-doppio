import ConLecheX86.F2.Prove.F11.Iota.MinorsFromModel
import ConLecheX86.Prove.F11.Iota.MinorsFromMem
import ConLecheX86.F2.Prove.F11.Iota.RecOfBase
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Lemmas
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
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
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Iota.MinorsFromCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.MinorsFrom
open_if_ns ConLecheX86.Prove.F11.Iota.MinorsFrom
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Iota
open ConLecheX86.Prove.F11.G4.P2 (wpS_sat_ex wpS_sat_pure wpS_sat_ent callEntry_r14' callEntry_rdi
  callEntry_rdi' end_any' roomOK_alloc memRegion_words32 frame7)

section Forms

variable [XHost]

variable (T : TierI)

def minorsFromXC (nd : Nat) : Contract (IArgs T MF) :=
  ibKW T (ConLecheX86.Prove.F11.Iota.MinorsFrom.sigMFX nd) (fun x _ => @minorsFromF2 RState T.I x.pre x.mot 0) (fun _ => True)

end Forms

/-! ## The cut table -/

variable [XHost] (T : TierI)

/-- The loop head after `q` positions: the positions found `L`, the buffer's u32 cells `cs`, the image, the fuel
word, the word at `16(%rsp)`. -/
inductive Cut (T : TierI)
  | entry
  | loop (q : Nat) (L : List Nat) (cs : List (BitVec 32)) (xc : KImg T.V) (φc : Nat) (w : BitVec 64)

/-- The buffer's words: `(n + 1) / 2`. -/
abbrev nW (a : IArgs T MF) : Nat := (a.a.pre.length + 1) / 2

/-- The room's top after the function's own allocation. -/
abbrev top1 (a : IArgs T MF) : BitVec 64 := a.rt + BitVec.ofNat 64 (8 * nW T a)

/-- The facts of the loop head. -/
def LoopRegs (nd : Nat) (a : IArgs T MF) (t s : MachineData) (q : Nat) (L : List Nat) (cs : List (BitVec 32))
    (xc : KImg T.V) (φc : Nat) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧
    s.regs.rbx.toBitVec.toNat = q ∧ s.regs.rbp.toBitVec.toNat = a.a.mot ∧
    s.regs.r12.toBitVec.toNat = a.a.P ∧ s.regs.r13.toBitVec.toNat = a.a.pre.length ∧
    q ≤ a.a.pre.length ∧ L.length ≤ q ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (minorsFromXC T nd).args a s0 ∧ (minorsFromXC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    @Done T.I a.a.pre a.a.mot a.σ q L ∧
    KRep T.V a.fe xc a.σ ∧ IGeom T a.x xc ∧ KAcc T.V a.S a.B xc ∧ xc.env = a.x.env ∧ φc ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store a.σ.store a.x.img xc.img ∧
    cs.length = 2 * nW T a ∧ (∀ j (hj : j < L.length), (cs.getD j 0#32).toNat = L[j]) ∧
    a.rt.toNat + 8 * nW T a ≤ a.rl.toNat ∧ IbRoomOK a.rb (top1 T a) a.rl

/-- The memory of the loop head: the seven frame words, the reduction state, the room above the buffer, the
segment, the buffer as u32 cells, the stack area, the frame. -/
def loopMem (a : IArgs T MF) (R : SepProp) (ra : Int64) (t s : MachineData) (L : List Nat)
    (cs : List (BitVec 32)) (xc : KImg T.V) (φc : Nat) (w : BitVec 64) : SepProp :=
  ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ w) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 L.length) ∗ (s.regs.rsp.toBitVec ↦₆₄ a.rt) ∗
    KCells T.V a.S a.B xc ∗ KnotWords a.S a.lim φc false ∗ IbRoom a.S a.rb (top1 T a) a.rl ∗
    (a.a.base ↦₆₄* a.a.ws) ∗ X86WP.Heap.pointsToWords32 a.rt cs ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def cuts (nd : Nat) (a : IArgs T MF) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab | .entry => "ib_minors_from" | .loop .. => "ib_minors_from__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (minorsFromXC T nd).args a s ∧ (minorsFromXC T nd).acc a s
    | .loop q L cs xc φc _ => fun s => LoopRegs T nd a t s q L cs xc φc
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((minorsFromXC T nd).pre a t.noMem ∗ R))
    | .loop _ L cs xc φc w => fun s => SepProp.Satisfies (loopMem T a R ra t s L cs xc φc w)
  meas
    | .entry => fun _ => a.a.pre.length + 1
    | .loop q .. => fun _ => a.a.pre.length - q

/-! ## The entry: the prologue, the allocation, the loop's start -/

theorem r_entry {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T MF) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd a R ra t).Region ((minorsFromXC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨⟨hdi, hsi, hdx, hseg, hlive⟩, hal4, hn32⟩, hrep, hφ, hlim, hneed, hroom⟩, -⟩ := id hargs
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (64 + nd) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h56 : a.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) h56
  rw [show (minorsFromXC T nd).pre a t.noMem = KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
    IbRoom a.S a.rb a.rt a.rl ∗ ((a.a.base ↦₆₄* a.a.ws) ∗ emp) ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) from rfl]
  rw [← hsp, frame7 h56, memRegion_eight (s.regs.rsp.toBitVec - 40#64)]
  refine wpS_sat_ex (by
    conv => lhs; simp only [sepExists_sepConj, sepConj_sepExists]
    exact entails_refl _) (fun w => ?_)
  xrun hk
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hn4 : (s.regs.rsi.toBitVec * 4#64).toNat = 4 * a.a.pre.length := by
    rw [BitVec.toNat_mul, hsi, BitVec.toNat_ofNat]; lia
  have hr56 : (s.regs.rsp.toBitVec - 56#64).toNat = s.regs.rsp.toBitVec.toNat - 56 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hlo' : s.regs.rsp.toBitVec - 56#64 - BitVec.ofNat 64 ((s.regs.rsp.toBitVec - 56#64).toNat - a.lo.toNat) =
      a.lo := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hr56]; lia
  xcallRe hal0 with (⟨a.rb, a.rt, a.rl⟩ : AllocArgs)
  case room => exact (s.regs.rsp.toBitVec - 56#64).toNat - a.lo.toNat
  case hroom => rw [hr56]; lia
  case hD => lia
  case hmem =>
    simp only [Reg64s.get64, ibAllocC, callEntry_r14']
    rw [hlo', h14]
    xent
  case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; rw [hr56]; lia
  case hdf => exact hdf
  case hargs => exact hroom
  case hacc => show IbRoomAcc _ _ _; rw [callEntry_r14']; rw [h14]; exact hra
  case hstk =>
    have := (harea.below (n := 64) (by lia)).guard (slack := 0) (by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    simp only [Reg64s.get64]
    rwa [show s.regs.rsp.toBitVec - 56#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
    · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
    · exact end_any' hm' (by xent)
  case hret =>
    intro s' hres
    obtain ⟨hrax, -⟩ := hres
    have hrax' : s'.regs.rax.toBitVec = a.rt := hrax
    refine wpS_sat_pure (by
      conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hal1 => ?_)
    simp only [Reg64s.get64, callEntry_r14', callEntry_rdi', hn4, ConLecheX86.Prove.F11.Iota.MinorsFrom.round8_4n] at hal1 ⊢
    rw [hlo', h14]
    have hnw : 8 * ((a.a.pre.length + 1) / 2) ≤ a.rl.toNat - a.rt.toNat := by
      have := hroom.al_top; have := hroom.al_lim; have := hroom.le2; have := hal1.1; lia
    have hrl := a.rl.isLt
    refine wpS_sat_ent (ConLecheX86.Prove.F11.Iota.MinorsFrom.ent_conv (by xent) (ConLecheX86.Prove.F11.Iota.MinorsFrom.buf_cells a.rt a.a.pre.length (by lia))) ?_
    refine wpS_sat_ex (by
      conv => lhs; simp only [sepExists_sepConj, sepConj_sepExists]
      exact entails_refl _) (fun cs => ?_)
    refine wpS_sat_pure (by
      conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hcs => ?_)
    xrun hk
    obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    obtain ⟨hroom8, ht8⟩ := roomOK_alloc hroom hnw (by lia)
    xcut (.loop 0 [] cs a.x a.φ w)
    · unfold LoopRegs
      refine ⟨?_, rfl, hdx, hdi, hsi, Nat.zero_le _, Nat.le_refl _, h14', h15', rfl, hkept,
        by rw [← h14']; exact h14, by rw [← h15']; exact h15, ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal,
        @Done.zero T.I _ _ _, hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, rfl, Nat.le_refl _, fun _ _ _ => rfl, hcs,
        fun j hj => absurd hj (Nat.not_lt_zero _), by have := hroom.le2; simp only [nW]; lia, hroom8⟩
      rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
    · rw [hrax', hbx, hbp, h12, h13] at hm
      simp only [loopMem, List.length_nil, top1, nW]
      xnormt
      xsep hm
    · show a.a.pre.length - 0 < a.a.pre.length + 1
      lia

end ConLecheX86.F2.Prove.F11.Iota.MinorsFrom
