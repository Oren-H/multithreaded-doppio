import ConLecheX86.Prove.F11.G4T.ClassesCtorsLemmas
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import ConLecheX86.Pilot.WordArrays
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T.ClassesCtors

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4T.Code.IbClassesCtors (code)
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO)

section
variable [XHost]

theorem ctor_wpS_sat_ex {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {X : α → SepProp} (he : P ⊢ ∃∗ x, X x)
    (h : ∀ x, wpS p Q E s (SepProp.Satisfies (X x))) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, ⟨x, hx⟩, hk⟩ := SepProp.Satisfies.mono he hm
  exact h x m ⟨hh, hx, hk⟩

theorem ctor_wpS_sat_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ ⌜φ⌝ ∗ P')
    (h : φ → wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

end

theorem ctor_sat_pure_intro {m : Mem 64} {φ : Prop} {P : SepProp} (hφ : φ) (h : m ⊨ P) : m ⊨ ⌜φ⌝ ∗ P := by
  refine SepProp.Satisfies.mono ?_ h
  exact SepProp.pure_intro hφ

/-- The slots `48(b) ... 112(b)` as `48`, `56` and the rest. -/
theorem ctor_slots_split (b : BitVec 64) :
    memRegion (b + 48#64) 72 = memRegion (b + 48#64) 8 ∗ (memRegion (b + 56#64) 8 ∗ memRegion (b + 64#64) 56) := by
  have h1 : memRegion (b + 48#64) 72 = memRegion (b + 48#64) 8 ∗ memRegion (b + 48#64 + BitVec.ofNat 64 8) 64 :=
    memRegion_split (b + 48#64) 8 64 (by decide)
  have h2 : memRegion (b + 56#64) 64 = memRegion (b + 56#64) 8 ∗ memRegion (b + 56#64 + BitVec.ofNat 64 8) 56 :=
    memRegion_split (b + 56#64) 8 56 (by decide)
  have e1 : b + 48#64 + BitVec.ofNat 64 8 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 56#64 + BitVec.ofNat 64 8 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1] at h1
  rw [e2] at h2
  rw [h1, h2]

theorem ctor_callEntry_r14 (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]

theorem ctor_callEntry_r14' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem ctor_callEntry_rdi' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem ctor_callEntry_r15 (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.r15 = s.regs.r15 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]

theorem ctor_callEntry_rdi (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]

/-- The room's access facts at a higher top. -/
theorem ctor_roomAcc_mono [XHost] {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have := rt.isLt; have := rt'.isLt
  rw [BitVec.toNat_sub]; lia

/-- A give-up's memory: the frame `R` beside anything. -/
theorem ctor_end_any {m : Mem 64} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- The room after an allocation of `n` bytes. -/
theorem ctor_roomOK_alloc {b t l : BitVec 64} {n : Nat} (h : IbRoomOK b t l) (hn : n ≤ l.toNat - t.toNat)
    (h8 : n % 8 = 0) : IbRoomOK b (t + BitVec.ofNat 64 n) l ∧ (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
  have hl := l.isLt
  have ht : (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := h.le2
    rw [Nat.mod_eq_of_lt (a := n) (by lia), Nat.mod_eq_of_lt (by lia)]
  refine ⟨⟨?_, ?_, ?_, h.al_lim⟩, ht⟩ <;> rw [ht]
  · have := h.le1; lia
  · have := h.le2; lia
  · have := h.al_top; lia

/-- A CS array around entry `j` (a machine word): its first word at `C + j * 24`. -/
theorem ctor_cs_split (C j : BitVec 64) (ws : List (BitVec 64)) (hj : 3 * j.toNat < ws.length) :
    (C ↦₆₄ᵣ* ws) =
      (C ↦₆₄ᵣ* ws.take (3 * j.toNat)) ∗ ((C + j * 24#64) ↦₆₄ᵣ ws.getD (3 * j.toNat) 0#64) ∗
        ((C + j * 24#64 + 8#64) ↦₆₄ᵣ* ws.drop (3 * j.toNat + 1)) := by
  have e : BitVec.ofNat 64 (3 * j.toNat) * 8#64 = j * 24#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    have h8 : (8 : Nat) % 2 ^ 64 = 8 := by decide
    have h24 : (24 : Nat) % 2 ^ 64 = 24 := by decide
    rw [h8, h24]
    lia
  have := ConLecheX86.WordArrays.wordsRO_split C ws (3 * j.toNat) hj
  rw [e] at this
  exact this

/-- The CS array closed again around entry `j`. -/
theorem ctor_cs_close [XHost] {C j : BitVec 64} {cs : List (CValH × Nat)} {cw : List (BitVec 64)}
    {Loc : BitVec 64 → List Handle → Prop}
    (hj : 3 * j.toNat < cw.length) (h : CsRep cs cw ∧ CsLps Loc cs cw ∧ RdOK C (8 * cw.length))
    (P : SepProp) :
    ((C ↦₆₄ᵣ* cw.take (3 * j.toNat)) ∗ ((C + j * 24#64) ↦₆₄ᵣ cw.getD (3 * j.toNat) 0#64) ∗
        ((C + j * 24#64 + 8#64) ↦₆₄ᵣ* cw.drop (3 * j.toNat + 1))) ∗ P ⊢ CsRO C cs Loc ∗ P := by
  rw [← ctor_cs_split C j cw hj]
  apply sepConj_mono_left
  unfold CsRO
  refine entails_trans ?_ (sepExists_intro cw)
  exact pure_intro h

theorem ctor_round8 (n : Nat) : round8 (8 + 8 * n) = 8 + 8 * n := by unfold round8; lia

/-! ## Class `c` done: the cells closed, the CCTL among the records -/

/-- `Cc.cells` closed again from the opened cells, with their three pure facts given, beside any `P`. -/
theorem ctor_cells_close [XHost] {x : Cc} {c : Nat} {M : TargetMajor} {tm as : List (BitVec 64)}
    (hM : x.ms[c]? = some M) (h1 : RdOK x.rda 16 ∧ RdOK x.SA (24 * x.rd.slots.length))
    (h2 : TmOK M tm ∧ RdOK (x.msa + BitVec.ofNat 64 (64 * c)) 64)
    (h3 : as.length = M.nfs.length ∧ RdOK (tmNfs tm) (8 * as.length)) (P : SepProp) :
    (ShapeRO x.pa x.hdr x.mws ∗ HsRO x.ft x.formerTys ∗ RdRO x.rda x.rd x.ncls x.SA x.RC x.Ps ∗
      minorPayloadsRO x.rd.slots x.Ps ∗ msROc x.E x.msa (x.ms.take c) ∗
      ((x.msa + BitVec.ofNat 64 (64 * c)) ↦₆₄ᵣ* tm) ∗
      HsRO (tmDs tm) M.ds ∗ HsRO (tmPfvs tm) M.pfvs ∗ CsRO (tmCtors tm) M.ctors (LocOf x.E M) ∗
      (tmNfs tm ↦₆₄ᵣ* as) ∗
      nfsCellsRO as M.nfs ∗ msROc x.E (x.msa + BitVec.ofNat 64 (64 * (c + 1))) (x.ms.drop (c + 1))) ∗
      P ⊢
      x.cells ∗ P := by
  apply sepConj_mono_left
  refine entails_trans ?_ (cells_close (tm := tm) (as := as) hM)
  unfold CcCellsOpen
  rw [pure_sepConj_of_true h1, pure_sepConj_of_true h2, pure_sepConj_of_true h3]
  simp only [sepConj_assoc]
  exact entails_refl _

/-- **The CCTL joins the records**: the records before it, its words (all `1 + 3 nc` written), the records after it,
are one `RoomRecs`. -/
theorem ctor_room_join [XHost] {A L rt : BitVec 64} {rs rs2 : Recs} {lw : List (BitVec 64)} {nc : Nat}
    (hl : lw.length = 1 + 3 * nc) (h1 : A.toNat ≤ L.toNat) (h2 : L.toNat + 8 + 24 * nc ≤ rt.toNat) :
    RoomRecs A L rs ∗ (L ↦₆₄* lw) ∗ memRegion (L + BitVec.ofNat 64 (8 * lw.length)) (8 + 24 * nc - 8 * lw.length) ∗
      RoomRecs (L + BitVec.ofNat 64 (8 + 24 * nc)) rt rs2 ⊢ RoomRecs A rt (rs ++ (L, lw) :: rs2) := by
  have e0 : 8 + 24 * nc - 8 * lw.length = 0 := by lia
  have e1 : 8 * lw.length = 8 + 24 * nc := by lia
  rw [e0, memRegion_zero, emp_sepConj]
  refine entails_trans ?_ (roomRecs_append rs ((L, lw) :: rs2) h1 (by lia))
  apply sepConj_mono_right
  simp only [RoomRecs]
  rw [e1, Nat.sub_self, memRegion_zero, emp_sepConj]
  exact pure_intro ⟨Nat.le_refl _, by lia⟩

theorem ctor_holds_right {P Q : SepProp} {h : Heap} (hh : (P ∗ Q).holds h) : ∃ h', Q.holds h' :=
  let ⟨_, h2, _, _, _, hq⟩ := hh; ⟨h2, hq⟩

theorem ctor_holds_left {P Q : SepProp} {h : Heap} (hh : (P ∗ Q).holds h) : ∃ h', P.holds h' :=
  let ⟨h1, _, _, _, hp, _⟩ := hh; ⟨h1, hp⟩

/-! ## The region -/

variable [XHost] (T : TierI)

end ConLecheX86.Prove.F11.G4T.ClassesCtors
