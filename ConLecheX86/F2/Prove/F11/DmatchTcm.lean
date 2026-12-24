import ConLecheX86.F2.Prove.F11.DmatchModel
import ConLecheX86.Prove.F11.Code.IbTargetClassMatch
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F7.KArm
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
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

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.Dmatch.Tcm
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dmatch

open ConLecheX86.Prove.F11.Code.IbTargetClassMatch
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.TargetClassMatch
open ConLecheX86.Prove.F11.TargetClassMatch (Args sig)

/-! ## Heap helpers: 4-byte cells from a region and back -/

theorem bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

theorem memRegion_four (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ := bytesW_W32_surj bs hb.1
    refine ⟨v, ?_⟩
    show (a ↦₃₂ v).holds h
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e, hv]; exact hb.2
  · rintro ⟨v, hv⟩
    refine ⟨bytesW .W32 v, ?_⟩
    dsimp only at hv ⊢
    rw [pure_sepConj]
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e] at hv
    exact ⟨bytesW_length .W32 v, hv⟩

/-- `4 k` bytes are `k` u32 cells of some contents. -/
theorem memRegion_words32 : ∀ (k : Nat) (a : BitVec 64), 4 * k ≤ 2 ^ 64 →
    memRegion a (4 * k) ⊢ ∃∗ ws : List (BitVec 32), ⌜ws.length = k⌝ ∗ IbList a ws
  | 0, a, _ => by
    rw [Nat.mul_zero, memRegion_zero]
    exact Entails.sepExists_right [] (pure_intro rfl)
  | k + 1, a, hk => by
    rw [show 4 * (k + 1) = 4 + 4 * k by lia, memRegion_split a 4 (4 * k) (by lia), memRegion_four]
    refine entails_trans (sepConj_mono_right (memRegion_words32 k _ (by lia))) ?_
    rw [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun v => ?_
    rw [sepExists_sepConj_right]
    refine Entails.sepExists_elim fun ws => ?_
    refine Entails.sepExists_right (v :: ws) ?_
    rw [sepConj_pure_left_comm]
    refine pure_elim fun hl => ?_
    show _ ⊢ ⌜(v :: ws).length = k + 1⌝ ∗ X86WP.Heap.pointsToWords32 a (v :: ws)
    rw [Heap.pointsToWords32_cons]
    exact pure_intro (by simp [hl])

/-- `k` u32 cells are `4 k` bytes. -/
theorem words32_memRegion : ∀ (ws : List (BitVec 32)) (a : BitVec 64), 4 * ws.length ≤ 2 ^ 64 →
    IbList a ws ⊢ memRegion a (4 * ws.length)
  | [], a, _ => by
    show X86WP.Heap.pointsToWords32 a [] ⊢ _
    rw [Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | v :: ws, a, hk => by
    show X86WP.Heap.pointsToWords32 a (v :: ws) ⊢ _
    rw [Heap.pointsToWords32_cons, List.length_cons, show 4 * (ws.length + 1) = 4 + 4 * ws.length by lia,
      memRegion_split a 4 (4 * ws.length) (by simp at hk; lia), memRegion_four]
    refine sepConj_mono (Entails.sepExists_intro (P := fun v => a ↦₃₂ v) v) ?_
    exact words32_memRegion ws _ (by simp at hk; lia)

/-! ## The frame: four pushed words and 40 bytes of locals (`[b, b + 72)`, `b` the loop's `rsp`) -/

theorem mr8 (a : BitVec 64) (n : Nat) (h : 8 + n ≤ 2 ^ 64) :
    memRegion a (8 + n) = memRegion a 8 ∗ memRegion (a + 8#64) n :=
  memRegion_split a 8 n h

theorem frame9 {lo b : BitVec 64} (h : lo.toNat + 72 ≤ (b + 72#64).toNat) (hb : b.toNat + 72 < 2 ^ 64) :
    memRegion lo ((b + 72#64).toNat - lo.toNat) = memRegion b 8 ∗ (memRegion (b + 8#64) 8 ∗
      (memRegion (b + 16#64) 8 ∗ (memRegion (b + 24#64) 8 ∗ (memRegion (b + 32#64) 8 ∗
      (memRegion (b + 40#64) 8 ∗ (memRegion (b + 48#64) 8 ∗ (memRegion (b + 56#64) 8 ∗
      (memRegion (b + 64#64) 8 ∗ memRegion lo (b.toNat - lo.toNat))))))))) := by
  have hb72 : (b + 72#64).toNat = b.toNat + 72 := by rw [BitVec.toNat_add]; simp; lia
  rw [memRegion_split_below (n := 72) h]
  have e0 : b + 72#64 - BitVec.ofNat 64 72 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : (b + 72#64).toNat - 72 - lo.toNat = b.toNat - lo.toNat := by lia
  rw [e0, e1]
  rw [show (72 : Nat) = 8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 8))))))) from rfl]
  rw [mr8 b _ (by decide), mr8 (b + 8#64) _ (by decide), mr8 (b + 8#64 + 8#64) _ (by decide),
    mr8 (b + 8#64 + 8#64 + 8#64) _ (by decide), mr8 (b + 8#64 + 8#64 + 8#64 + 8#64) _ (by decide),
    mr8 (b + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) _ (by decide),
    mr8 (b + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) _ (by decide),
    mr8 (b + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) _ (by decide)]
  have a2 : b + 8#64 + 8#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a3 : b + 8#64 + 8#64 + 8#64 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a4 : b + 8#64 + 8#64 + 8#64 + 8#64 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a5 : b + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 = b + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a6 : b + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 = b + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a7 : b + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a8 : b + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [a8, a7, a6, a5, a4, a3, a2]
  simp only [sepConj_assoc]

theorem frame9r {lo r : BitVec 64} (h : lo.toNat + 72 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 72#64) 8 ∗ (memRegion (r - 64#64) 8 ∗
      (memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
      (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
      (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 72#64).toNat - lo.toNat))))))))) := by
  have hr := r.isLt
  have e : r - 72#64 + 72#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h1 : lo.toNat + 72 ≤ (r - 72#64 + 72#64).toNat := by rw [e]; exact h
  have h2 : (r - 72#64).toNat + 72 < 2 ^ 64 := by
    rw [BitVec.toNat_sub]; simp; lia
  have := frame9 h1 h2
  rw [e] at this
  rw [this]
  have a1 : r - 72#64 + 8#64 = r - 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a2 : r - 72#64 + 16#64 = r - 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a3 : r - 72#64 + 24#64 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a4 : r - 72#64 + 32#64 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a5 : r - 72#64 + 40#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a6 : r - 72#64 + 48#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a7 : r - 72#64 + 56#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a8 : r - 72#64 + 64#64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [a1, a2, a3, a4, a5, a6, a7, a8]

/-! ## Opening the memory assertion -/

variable [XHost]

theorem wpS_sepExists {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (SepProp.Satisfies (P x))) :
    wpS p Q E s (SepProp.Satisfies (∃∗ x, P x)) := by
  intro m ⟨hh, ⟨x, hx⟩, hk⟩
  exact h x m ⟨hh, hx, hk⟩

theorem wpS_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (h : φ → wpS p Q E s (SepProp.Satisfies P)) :
    wpS p Q E s (SepProp.Satisfies (⌜φ⌝ ∗ P)) := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-! ## The cuts -/

variable (T : TierI)

/-- The room's top after `ib_alloc`: the holes' `4 k` bytes, rounded up to 8. -/
abbrev rt1 (a : IArgs T Args) : BitVec 64 := a.rt + BitVec.ofNat 64 (round8 (4 * a.a.p.k))

/-- The TMAJ's lists besides its words (handed on unopened). -/
def TmRest (M : TargetMajor) (tm : List (BitVec 64)) : SepProp :=
  HsRO (tmDs tm) M.ds ∗ HsRO (tmPfvs tm) M.pfvs ∗ CsRO (tmCtors tm) M.ctors ∗ NfsTblRO (tmNfs tm) M.nfs

/-- What the entry opened and the loop keeps: the TMAJ's words, the formers' u32 words, the state after the levels'
comparison. -/
structure Fx where
  tm : List (BitVec 64)
  ftv : List (BitVec 32)
  σ1 : RState

/-- The ghost of the holes loop after `i` holes: the model state, the image, the fuel word, the list's u32 words. -/
structure G where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  ws : List (BitVec 32)

inductive Cut (T : TierI) | entry | holes (f : Fx) (g : G T)

/-- The loop head's facts after `g.i` holes. -/
def LoopRegs (nd : Nat) (a : IArgs T Args) (t s : MachineData) (f : Fx) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 ∧ s.regs.rbx.toBitVec = a.a.pA ∧
    s.regs.rbp.toBitVec = a.a.mA ∧ s.regs.r12.toBitVec.toNat = g.i ∧ g.i ≤ a.a.p.k ∧
    s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (tcmC T nd).args a s0 ∧ (tcmC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    TmOK a.a.M f.tm ∧ RdOK a.a.mA 64 ∧ f.ftv.map BitVec.toNat = a.a.fts ∧ RdOK a.a.ftA (4 * f.ftv.length) ∧
    @lvlsEq? RState T.I a.a.M.lvls a.a.lvls a.σ = .ok (some true, f.σ1) ∧ a.σ.store.Ext f.σ1.store ∧
    @targetHolesF2 RState T.I (a.a.fts.take g.i) a.a.M.pfvs.length f.σ1 = .ok ((g.ws.take g.i).map BitVec.toNat, g.σ) ∧
    g.ws.length = a.a.p.k ∧ f.σ1.store.Ext g.σ.store ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    4 * a.a.p.k ≤ a.rl.toNat - a.rt.toNat ∧ IbRoomOK a.rb (rt1 T a) a.rl ∧ IbRoomAcc a.S (rt1 T a) a.rl ∧
    AllLive g.σ.store (g.ws.take g.i) ∧ @paramLevelsF2 RState T.I a.a.p.lps f.σ1 = .ok (a.a.lv, f.σ1)

/-- The loop head's memory (`b` its `rsp`): the frame (return cell, four saved words, five locals), the knot's cells,
the room at `rt1`, the records read-only, the holes' list and its pad, the stack area below, the caller's frame. -/
def LoopMem (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (f : Fx) (g : G T) (b : BitVec 64) :
    SepProp :=
  ((b + 72#64) ↦₆₄ ra.toBitVec) ∗ ((b + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((b + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((b + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((b + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((b + 32#64) ↦₆₄ a.rt) ∗
    ((b + 24#64) ↦₆₄ a.rt) ∗ ((b + 16#64) ↦₆₄ BitVec.ofNat 64 a.a.eds.length) ∗ ((b + 8#64) ↦₆₄ a.a.edsA) ∗
    (b ↦₆₄ a.a.ftA) ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb (rt1 T a) a.rl ∗
    (a.a.pA ↦₆₄ᵣ* a.a.hdr) ∗ (shMembers a.a.hdr ↦₆₄ᵣ* a.a.msw) ∗ (a.a.ftA ↦₃₂ᵣ* f.ftv) ∗ (a.a.mA ↦₆₄ᵣ* f.tm) ∗
    TmRest a.a.M f.tm ∗ HsRO a.a.edsA a.a.eds ∗
    IbList a.rt g.ws ∗ memRegion (a.rt + BitVec.ofNat 64 (4 * a.a.p.k)) (round8 (4 * a.a.p.k) - 4 * a.a.p.k) ∗
    memRegion a.lo (b.toNat - a.lo.toNat) ∗ R

/-! ## The entry's memory, opened -/

/-- The entry's memory with the TMAJ and the formers' list opened (`r` the entry's `rsp`). -/
def EntryMem (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (tm : List (BitVec 64))
    (ftv : List (BitVec 32)) (r : BitVec 64) : SepProp :=
  (r ↦₆₄ ra.toBitVec) ∗ KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
    (a.a.pA ↦₆₄ᵣ* a.a.hdr) ∗ (shMembers a.a.hdr ↦₆₄ᵣ* a.a.msw) ∗ (a.a.ftA ↦₃₂ᵣ* ftv) ∗ (a.a.mA ↦₆₄ᵣ* tm) ∗
    TmRest a.a.M tm ∗ HsRO a.a.edsA a.a.eds ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

theorem entry_open (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (r : BitVec 64) :
    ((r ↦₆₄ ra.toBitVec) ∗ (KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
      TargetClassMatch.cells a.a ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R) ⊢
    ∃∗ tm : List (BitVec 64), ∃∗ ftv : List (BitVec 32),
      ⌜TmOK a.a.M tm ∧ RdOK a.a.mA 64⌝ ∗ (⌜ftv.map BitVec.toNat = a.a.fts ∧ RdOK a.a.ftA (4 * ftv.length)⌝ ∗
        EntryMem T a R ra t tm ftv r) := by
  have e1 : HsRO a.a.ftA a.a.fts = ∃∗ vs : List (BitVec 32),
      ⌜vs.map BitVec.toNat = a.a.fts ∧ RdOK a.a.ftA (4 * vs.length)⌝ ∗ (a.a.ftA ↦₃₂ᵣ* vs) := rfl
  simp only [TargetClassMatch.cells, e1, TmajRO, TmajROw, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Entails.sepExists_elim fun tm => Entails.sepExists_elim fun ftv => ?_
  refine Entails.sepExists_right tm (Entails.sepExists_right ftv ?_)
  unfold EntryMem TmRest
  exact Entails.of_eq

omit [XHost] in
theorem sat_pure {φ : Prop} {P : SepProp} {m : Mem 64} (h : m ⊨ ⌜φ⌝ ∗ P) : φ ∧ m ⊨ P := by
  obtain ⟨hh, hp, hk⟩ := h
  rw [pure_sepConj] at hp
  exact ⟨hp.1, hh, hp.2, hk⟩

omit [XHost] in
theorem addrs72 (r : BitVec 64) :
    r - 72#64 + 72#64 = r ∧ r - 72#64 + 64#64 = r - 8#64 ∧ r - 72#64 + 56#64 = r - 16#64 ∧
      r - 72#64 + 48#64 = r - 24#64 ∧ r - 72#64 + 40#64 = r - 32#64 ∧ r - 72#64 + 32#64 = r - 40#64 ∧
      r - 72#64 + 24#64 = r - 48#64 ∧ r - 72#64 + 16#64 = r - 56#64 ∧ r - 72#64 + 8#64 = r - 64#64 ∧
      r - 72#64 - BitVec.ofNat 64 8 = r - 80#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
/-- The room after `ib_alloc` of `n ≤ lim - top` bytes: still a room, its top `top + round8 n` without wrap. -/
theorem room_after {rb rt rl : BitVec 64} {n : Nat} (h : IbRoomOK rb rt rl) (hn : n ≤ rl.toNat - rt.toNat) :
    (rt + BitVec.ofNat 64 (round8 n)).toNat = rt.toNat + round8 n ∧
      IbRoomOK rb (rt + BitVec.ofNat 64 (round8 n)) rl := by
  have h1 := h.le1; have h2 := h.le2; have h3 := h.al_top; have h4 := h.al_lim
  have hl := rl.isLt
  have hr : round8 n ≤ rl.toNat - rt.toNat := by unfold round8; lia
  have he : (rt + BitVec.ofNat 64 (round8 n)).toNat = rt.toNat + round8 n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia : round8 n < 2 ^ 64),
      Nat.mod_eq_of_lt (by lia)]
  refine ⟨he, ⟨?_, ?_, ?_, h4⟩⟩
  · rw [he]; lia
  · rw [he]; lia
  · rw [he]; unfold round8; lia

omit [XHost] in
/-- After `ib_alloc`: the `round8 n` bytes split into `k` u32 cells and the pad, the post's fact and the cells'
count floated out. -/
theorem alloc_open (A rt : BitVec 64) (n k : Nat) (hn : n = 4 * k) (hk : k < 2 ^ 32) (φ : Prop) (C F : SepProp) :
    memRegion A 8 ∗ ((⌜φ⌝ ∗ (C ∗ memRegion rt (round8 n))) ∗ F) ⊢
    ∃∗ ws : List (BitVec 32), ⌜φ ∧ ws.length = k⌝ ∗ (memRegion A 8 ∗ ((C ∗ (IbList rt ws ∗
      memRegion (rt + BitVec.ofNat 64 (4 * k)) (round8 (4 * k) - 4 * k))) ∗ F)) := by
  subst hn
  have hr : round8 (4 * k) = 4 * k + (round8 (4 * k) - 4 * k) := by unfold round8; lia
  rw [hr, memRegion_split rt (4 * k) _ (by unfold round8; lia)]
  rw [← hr]
  refine entails_trans (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (memRegion_words32 k rt (by lia))))))) ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Entails.sepExists_elim fun ws => Entails.sepExists_right ws ?_
  refine entails_trans (Entails.of_eq (Q := ⌜φ⌝ ∗ (⌜ws.length = k⌝ ∗ (memRegion A 8 ∗ ((C ∗ (IbList rt ws ∗
      memRegion (rt + BitVec.ofNat 64 (4 * k)) (round8 (4 * k) - 4 * k))) ∗ F))))) ?_
  exact pure_elim fun h1 => pure_elim fun h2 => pure_intro ⟨h1, h2⟩

omit [XHost] in
theorem end_any' {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-! ## Closing the return: the argument cells packed, the frame given back to the stack area -/

omit [XHost] in
theorem cells_close [XHost] (a : Args) (tm : List (BitVec 64)) (ftv : List (BitVec 32)) (htm : TmOK a.M tm)
    (hrtm : RdOK a.mA 64) (hftv : ftv.map BitVec.toNat = a.fts) (hrft : RdOK a.ftA (4 * ftv.length)) :
    (a.pA ↦₆₄ᵣ* a.hdr) ∗ (shMembers a.hdr ↦₆₄ᵣ* a.msw) ∗ (a.ftA ↦₃₂ᵣ* ftv) ∗ ((a.mA ↦₆₄ᵣ* tm) ∗ TmRest a.M tm) ∗
      HsRO a.edsA a.eds ⊢ TargetClassMatch.cells a := by
  unfold TargetClassMatch.cells
  refine sepConj_mono_right (sepConj_mono_right (sepConj_mono ?_ (sepConj_mono_left ?_)))
  · exact Entails.sepExists_right ftv (pure_intro ⟨hftv, hrft⟩)
  · refine Entails.sepExists_right tm ?_
    unfold TmajROw TmRest
    exact pure_intro ⟨htm, hrtm⟩

theorem close_ret (a : IArgs T Args) (R : SepProp) (ra : Int64) (r : BitVec 64) (h72 : a.lo.toNat + 72 ≤ r.toNat)
    (x : KImg T.V) (φ : Nat) (tm : List (BitVec 64)) (ftv : List (BitVec 32)) (htm : TmOK a.a.M tm)
    (hrtm : RdOK a.a.mA 64) (hftv : ftv.map BitVec.toNat = a.a.fts) (hrft : RdOK a.a.ftA (4 * ftv.length))
    (w0 w1 w2 w5 w6 w7 w8 : BitVec 64) (M48 M40 : SepProp) (h48 : M48 ⊢ memRegion (r - 48#64) 8)
    (h40 : M40 ⊢ memRegion (r - 40#64) 8) :
    ((r - 72#64) ↦₆₄ w0) ∗ ((r - 64#64) ↦₆₄ w1) ∗ ((r - 56#64) ↦₆₄ w2) ∗ M48 ∗ M40 ∗ ((r - 32#64) ↦₆₄ w5) ∗
      ((r - 24#64) ↦₆₄ w6) ∗ ((r - 16#64) ↦₆₄ w7) ∗ ((r - 8#64) ↦₆₄ w8) ∗
      memRegion a.lo ((r - 72#64).toNat - a.lo.toNat) ∗ (r ↦₆₄ ra.toBitVec) ∗ KCells T.V a.S a.B x ∗
      KnotWords a.S a.lim φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗ (a.a.pA ↦₆₄ᵣ* a.a.hdr) ∗
      (shMembers a.a.hdr ↦₆₄ᵣ* a.a.msw) ∗ (a.a.ftA ↦₃₂ᵣ* ftv) ∗ (a.a.mA ↦₆₄ᵣ* tm) ∗ TmRest a.a.M tm ∗
      HsRO a.a.edsA a.a.eds ∗ R ⊢
    memRegion r 8 ∗ ((KCells T.V a.S a.B x ∗ KnotWords a.S a.lim φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
      TargetClassMatch.cells a.a ∗ ⌜a.rt = a.rt⌝ ∗ memRegion a.lo (r.toNat - a.lo.toNat)) ∗ R) := by
  have hpre : ((r - 72#64) ↦₆₄ w0) ∗ ((r - 64#64) ↦₆₄ w1) ∗ ((r - 56#64) ↦₆₄ w2) ∗ M48 ∗ M40 ∗
      ((r - 32#64) ↦₆₄ w5) ∗ ((r - 24#64) ↦₆₄ w6) ∗ ((r - 16#64) ↦₆₄ w7) ∗ ((r - 8#64) ↦₆₄ w8) ∗
      memRegion a.lo ((r - 72#64).toNat - a.lo.toNat) ∗ (r ↦₆₄ ra.toBitVec) ∗ KCells T.V a.S a.B x ∗
      KnotWords a.S a.lim φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗ (a.a.pA ↦₆₄ᵣ* a.a.hdr) ∗
      (shMembers a.a.hdr ↦₆₄ᵣ* a.a.msw) ∗ (a.a.ftA ↦₃₂ᵣ* ftv) ∗ (a.a.mA ↦₆₄ᵣ* tm) ∗ TmRest a.a.M tm ∗
      HsRO a.a.edsA a.a.eds ∗ R ⊢
    (r ↦₆₄ ra.toBitVec) ∗ ((KCells T.V a.S a.B x ∗ KnotWords a.S a.lim φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
      ((a.a.pA ↦₆₄ᵣ* a.a.hdr) ∗ (shMembers a.a.hdr ↦₆₄ᵣ* a.a.msw) ∗ (a.a.ftA ↦₃₂ᵣ* ftv) ∗
        ((a.a.mA ↦₆₄ᵣ* tm) ∗ TmRest a.a.M tm) ∗ HsRO a.a.edsA a.a.eds) ∗
      (((r - 72#64) ↦₆₄ w0) ∗ ((r - 64#64) ↦₆₄ w1) ∗ ((r - 56#64) ↦₆₄ w2) ∗ M48 ∗ M40 ∗ ((r - 32#64) ↦₆₄ w5) ∗
        ((r - 24#64) ↦₆₄ w6) ∗ ((r - 16#64) ↦₆₄ w7) ∗ ((r - 8#64) ↦₆₄ w8) ∗
        memRegion a.lo ((r - 72#64).toNat - a.lo.toNat))) ∗ R) := Entails.of_eq
  refine entails_trans hpre (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono (cells_close a.a tm ftv htm hrtm hftv hrft) ?_))))))
  rw [frame9r h72]
  refine entails_trans ?_ (pure_intro rfl)
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono h48 (sepConj_mono h40 (sepConj_mono
      (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (entails_refl _)))))))))

/-! ## The loop's lemmas: indexed cells, the TMAJ packed, the room and the frame given back -/

omit [XHost] in
theorem iat_pure {β : Type} (y : IArgs T β) (x : KImg T.V) (φ : Nat) (rt : BitVec 64) (C : SepProp) (p : Prop)
    (r : BitVec 64) (F : SepProp) : IAt T y x φ rt (C ∗ ⌜p⌝) r F ⊢ ⌜p⌝ ∗ IAt T y x φ rt C r F := by
  unfold IAt
  exact Entails.of_eq

omit [XHost] in
theorem add80 (r : BitVec 64) : r + 80#64 = r + 72#64 + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem sub80 (r : BitVec 64) : r - BitVec.ofNat 64 80 = r - 72#64 - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem add_sub_left (a j : BitVec 64) : a + j - a = j := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem ofNat4 (j : BitVec 64) : BitVec.ofNat 64 (4 * j.toNat) = j * 4#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm]

omit [XHost] in
theorem ib_cellB (a j : BitVec 64) (vs : List (BitVec 32)) (hj : j.toNat < vs.length) :
    IbList a vs = ((a + j * 4#64) ↦₃₂ vs.getD j.toNat 0#32) ∗
      (IbList a (vs.take j.toNat) ∗ IbList (a + j * 4#64 + 4#64) (vs.drop (j.toNat + 1))) := by
  have := WordList.words32_cell a vs j.toNat hj
  rw [ofNat4] at this
  exact this

omit [XHost] in
theorem ib_cell_setB (a j : BitVec 64) (vs : List (BitVec 32)) (hj : j.toNat < vs.length) (v : BitVec 32) :
    ((a + j * 4#64) ↦₃₂ v) ∗ (IbList a (vs.take j.toNat) ∗ IbList (a + j * 4#64 + 4#64) (vs.drop (j.toNat + 1))) =
      IbList a (vs.set j.toNat v) := by
  have := WordList.words32_cell_set a vs j.toNat hj v
  rw [ofNat4] at this
  exact this

omit [XHost] in
theorem tmaj_pack [XHost] {mA : BitVec 64} {M : TargetMajor} {tm : List (BitVec 64)} (htm : TmOK M tm)
    (hrtm : RdOK mA 64) (X : SepProp) : (mA ↦₆₄ᵣ* tm) ∗ (TmRest M tm ∗ X) ⊢ TmajRO mA M ∗ X := by
  refine entails_trans (Entails.of_eq (Q := ((mA ↦₆₄ᵣ* tm) ∗ TmRest M tm) ∗ X)) (sepConj_mono_left ?_)
  refine Entails.sepExists_right tm ?_
  unfold TmajROw TmRest
  exact pure_intro ⟨htm, hrtm⟩

/-- The loop's memory with the TMAJ packed (for the call of `ib_target_params_defeq`). -/
def PdMem (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (f : Fx) (g : G T) (b : BitVec 64) :
    SepProp :=
  ((b + 72#64) ↦₆₄ ra.toBitVec) ∗ ((b + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((b + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((b + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((b + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((b + 32#64) ↦₆₄ a.rt) ∗
    ((b + 24#64) ↦₆₄ a.rt) ∗ ((b + 16#64) ↦₆₄ BitVec.ofNat 64 a.a.eds.length) ∗ ((b + 8#64) ↦₆₄ a.a.edsA) ∗
    (b ↦₆₄ a.a.ftA) ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb (rt1 T a) a.rl ∗
    (a.a.pA ↦₆₄ᵣ* a.a.hdr) ∗ (shMembers a.a.hdr ↦₆₄ᵣ* a.a.msw) ∗ (a.a.ftA ↦₃₂ᵣ* f.ftv) ∗ TmajRO a.a.mA a.a.M ∗
    HsRO a.a.edsA a.a.eds ∗
    IbList a.rt g.ws ∗ memRegion (a.rt + BitVec.ofNat 64 (4 * a.a.p.k)) (round8 (4 * a.a.p.k) - 4 * a.a.p.k) ∗
    memRegion a.lo (b.toNat - a.lo.toNat) ∗ R

theorem loop_pack (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (f : Fx) (g : G T)
    (b : BitVec 64) (htm : TmOK a.a.M f.tm) (hrtm : RdOK a.a.mA 64) :
    LoopMem T a R ra t f g b ⊢ PdMem T a R ra t f g b := by
  unfold LoopMem PdMem
  iterate 16 refine sepConj_mono_right ?_
  exact tmaj_pack htm hrtm _

omit [XHost] in
theorem frame_close {lo r : BitVec 64} (h72 : lo.toNat + 72 ≤ r.toNat) (w0 w1 w2 w5 w6 w7 w8 : BitVec 64)
    (M48 M40 : SepProp) (h48 : M48 ⊢ memRegion (r - 48#64) 8) (h40 : M40 ⊢ memRegion (r - 40#64) 8) :
    ((r - 72#64) ↦₆₄ w0) ∗ ((r - 64#64) ↦₆₄ w1) ∗ ((r - 56#64) ↦₆₄ w2) ∗ M48 ∗ M40 ∗ ((r - 32#64) ↦₆₄ w5) ∗
      ((r - 24#64) ↦₆₄ w6) ∗ ((r - 16#64) ↦₆₄ w7) ∗ ((r - 8#64) ↦₆₄ w8) ∗
      memRegion lo ((r - 72#64).toNat - lo.toNat) ⊢ memRegion lo (r.toNat - lo.toNat) := by
  rw [frame9r h72]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono h48 (sepConj_mono h40 (sepConj_mono
      (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (entails_refl _)))))))))

omit [XHost] in
/-- The room given back: the top word restored, the holes' bytes and the pad and the rest of the room one region. -/
theorem room_close (S rb rt rl : BitVec 64) (k : Nat) (ws : List (BitVec 32)) (hws : ws.length = k)
    (hk : k < 2 ^ 32) (hroom : IbRoomOK rb rt rl) (hle : 4 * k ≤ rl.toNat - rt.toNat) :
    ((S + 936#64) ↦₆₄ rb) ∗ ((S + 944#64) ↦₆₄ rt) ∗ ((S + 952#64) ↦₆₄ rl) ∗
      memRegion (rt + BitVec.ofNat 64 (round8 (4 * k))) (rl.toNat - (rt + BitVec.ofNat 64 (round8 (4 * k))).toNat) ∗
      IbList rt ws ∗ memRegion (rt + BitVec.ofNat 64 (4 * k)) (round8 (4 * k) - 4 * k) ⊢ IbRoom S rb rt rl := by
  obtain ⟨hrt1, -⟩ := room_after (n := 4 * k) hroom hle
  have h2 := hroom.le2; have h3 := hroom.al_top; have h4 := hroom.al_lim; have hl := rl.isLt
  have hr : round8 (4 * k) ≤ rl.toNat - rt.toNat := by unfold round8; lia
  unfold IbRoom
  iterate 3 refine sepConj_mono_right ?_
  rw [hrt1]
  have e : rl.toNat - rt.toNat = 4 * k + ((round8 (4 * k) - 4 * k) + (rl.toNat - (rt.toNat + round8 (4 * k)))) := by
    unfold round8 at hr ⊢; lia
  have ea : rt + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 (round8 (4 * k) - 4 * k) =
      rt + BitVec.ofNat 64 (round8 (4 * k)) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    congr 2
    unfold round8; lia
  rw [e, memRegion_split rt (4 * k) _ (by unfold round8 at hr ⊢; lia),
    memRegion_split (rt + BitVec.ofNat 64 (4 * k)) _ _ (by unfold round8 at hr ⊢; lia), ea]
  refine entails_trans (Entails.of_eq (Q := IbList rt ws ∗ (memRegion (rt + BitVec.ofNat 64 (4 * k))
    (round8 (4 * k) - 4 * k) ∗ memRegion (rt + BitVec.ofNat 64 (round8 (4 * k)))
      (rl.toNat - (rt.toNat + round8 (4 * k)))))) (sepConj_mono_left ?_)
  have := words32_memRegion ws rt (by lia)
  rwa [hws] at this

omit [XHost] in
theorem cells_close2 [XHost] (a : Args) (ftv : List (BitVec 32)) (hftv : ftv.map BitVec.toNat = a.fts)
    (hrft : RdOK a.ftA (4 * ftv.length)) :
    (a.pA ↦₆₄ᵣ* a.hdr) ∗ (shMembers a.hdr ↦₆₄ᵣ* a.msw) ∗ (a.ftA ↦₃₂ᵣ* ftv) ∗ TmajRO a.mA a.M ∗
      HsRO a.edsA a.eds ⊢ TargetClassMatch.cells a := by
  unfold TargetClassMatch.cells
  refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_left ?_))
  exact Entails.sepExists_right ftv (pure_intro ⟨hftv, hrft⟩)

/-- **The return after `ib_target_params_defeq`**: the room's top restored, the room, the cells and the frame
given back. -/
theorem close_pd (a : IArgs T Args) (R : SepProp) (ra : Int64) (r : BitVec 64) (h72 : a.lo.toNat + 72 ≤ r.toNat)
    (x : KImg T.V) (φ : Nat) (ws : List (BitVec 32)) (hws : ws.length = a.a.p.k) (hk32 : a.a.p.k < 2 ^ 32)
    (hroom : IbRoomOK a.rb a.rt a.rl) (hle : 4 * a.a.p.k ≤ a.rl.toNat - a.rt.toNat) (ftv : List (BitVec 32))
    (hftv : ftv.map BitVec.toNat = a.a.fts) (hrft : RdOK a.a.ftA (4 * ftv.length)) (w5 w6 w7 w8 : BitVec 64) :
    (((r - 72#64) ↦₆₄ a.a.ftA) ∗ ((r - 64#64) ↦₆₄ a.a.edsA) ∗ ((r - 56#64) ↦₆₄ BitVec.ofNat 64 a.a.eds.length) ∗
      ((r - 48#64) ↦₆₄ a.rt) ∗ ((r - 40#64) ↦₆₄ a.rt) ∗ ((r - 32#64) ↦₆₄ w5) ∗ ((r - 24#64) ↦₆₄ w6) ∗
      ((r - 16#64) ↦₆₄ w7) ∗ ((r - 8#64) ↦₆₄ w8) ∗ memRegion a.lo ((r - 72#64).toNat - a.lo.toNat)) ∗
    (r ↦₆₄ ra.toBitVec) ∗
    ((KCells T.V a.S a.B x ∗ KnotWords a.S a.lim φ false ∗
      (((a.S + 936#64) ↦₆₄ a.rb) ∗ ((a.S + 944#64) ↦₆₄ a.rt) ∗ ((a.S + 952#64) ↦₆₄ a.rl) ∗
        memRegion (rt1 T a) (a.rl.toNat - (rt1 T a).toNat) ∗ IbList a.rt ws ∗
        memRegion (a.rt + BitVec.ofNat 64 (4 * a.a.p.k)) (round8 (4 * a.a.p.k) - 4 * a.a.p.k)) ∗
      ((a.a.pA ↦₆₄ᵣ* a.a.hdr) ∗ (shMembers a.a.hdr ↦₆₄ᵣ* a.a.msw) ∗ (a.a.ftA ↦₃₂ᵣ* ftv) ∗ TmajRO a.a.mA a.a.M ∗
        HsRO a.a.edsA a.a.eds)) ∗ R) ⊢
    memRegion r 8 ∗ ((KCells T.V a.S a.B x ∗ KnotWords a.S a.lim φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
      TargetClassMatch.cells a.a ∗ ⌜a.rt = a.rt⌝ ∗ memRegion a.lo (r.toNat - a.lo.toNat)) ∗ R) := by
  refine entails_trans (Entails.of_eq (Q := (r ↦₆₄ ra.toBitVec) ∗ ((KCells T.V a.S a.B x ∗
    KnotWords a.S a.lim φ false ∗
      (((a.S + 936#64) ↦₆₄ a.rb) ∗ ((a.S + 944#64) ↦₆₄ a.rt) ∗ ((a.S + 952#64) ↦₆₄ a.rl) ∗
        memRegion (rt1 T a) (a.rl.toNat - (rt1 T a).toNat) ∗ IbList a.rt ws ∗
        memRegion (a.rt + BitVec.ofNat 64 (4 * a.a.p.k)) (round8 (4 * a.a.p.k) - 4 * a.a.p.k)) ∗
      ((a.a.pA ↦₆₄ᵣ* a.a.hdr) ∗ (shMembers a.a.hdr ↦₆₄ᵣ* a.a.msw) ∗ (a.a.ftA ↦₃₂ᵣ* ftv) ∗ TmajRO a.a.mA a.a.M ∗
        HsRO a.a.edsA a.a.eds) ∗
      (((r - 72#64) ↦₆₄ a.a.ftA) ∗ ((r - 64#64) ↦₆₄ a.a.edsA) ∗ ((r - 56#64) ↦₆₄ BitVec.ofNat 64 a.a.eds.length) ∗
        ((r - 48#64) ↦₆₄ a.rt) ∗ ((r - 40#64) ↦₆₄ a.rt) ∗ ((r - 32#64) ↦₆₄ w5) ∗ ((r - 24#64) ↦₆₄ w6) ∗
        ((r - 16#64) ↦₆₄ w7) ∗ ((r - 8#64) ↦₆₄ w8) ∗ memRegion a.lo ((r - 72#64).toNat - a.lo.toNat))) ∗ R))) ?_
  refine sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono (room_close a.S a.rb a.rt a.rl a.a.p.k ws hws hk32 hroom hle)
      (sepConj_mono (cells_close2 a.a ftv hftv hrft) ?_)))))
  refine entails_trans ?_ (pure_intro rfl)
  exact frame_close h72 _ _ _ _ _ _ _ _ _ (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)

end ConLecheX86.F2.Prove.F11.Dmatch.Tcm

namespace ConLecheX86.F2.Prove.F11.Dmatch.Tcm
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dmatch

open X86WP (XHost XInfixAt)
open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

end ConLecheX86.F2.Prove.F11.Dmatch.Tcm
