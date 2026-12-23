import ConLecheX86.Prove.F11.G4.P1TmajAt
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.PiecesCode
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P1
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P1

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4.PiecesCode (code code_eq_text)
open ConLecheX86.Prove.F11.G4T.MinorSlot (slotArrRO slotCellsRO SlotCellsRO slotCellsRO_eq RdRO RdCellsRO
  slotKind RdFits)

/-! ## The model's motive positions -/

/-- The motive test of `ClassRead.motiveSlot` (its `filter` function, unchanged). -/
def isMot (slots : List ClassSlot) (s : Nat) : Bool :=
  match slots[s]? with
  | some (.motive _) => true
  | _ => false

/-- The motive positions among the first `j` slots. -/
def mots (slots : List ClassSlot) (j : Nat) : List Nat := (List.range j).filter (isMot slots)

theorem motiveSlot_mots (slots : List ClassSlot) (c : Nat) :
    ClassRead.motiveSlot slots c = (mots slots slots.length)[c]? := rfl

theorem mots_succ_t {slots : List ClassSlot} {j : Nat} (h : isMot slots j = true) :
    mots slots (j + 1) = mots slots j ++ [j] := by
  simp [mots, List.range_succ, List.filter_append, h]

theorem mots_succ_f {slots : List ClassSlot} {j : Nat} (h : isMot slots j = false) :
    mots slots (j + 1) = mots slots j := by
  simp [mots, List.range_succ, List.filter_append, h]

theorem mots_prefix (slots : List ClassSlot) (j : Nat) : ∀ d, ∃ l, mots slots (j + d) = mots slots j ++ l
  | 0 => ⟨[], by simp⟩
  | d + 1 => by
    obtain ⟨l, hl⟩ := mots_prefix slots j d
    rw [← Nat.add_assoc]
    cases h : isMot slots (j + d)
    · exact ⟨l, by rw [mots_succ_f h, hl]⟩
    · exact ⟨l ++ [j + d], by rw [mots_succ_t h, hl, List.append_assoc]⟩

theorem mots_hit {slots : List ClassSlot} {j n c : Nat} (hjn : j < n) (hc : (mots slots j).length = c)
    (h : isMot slots j = true) : (mots slots n)[c]? = some j := by
  obtain ⟨l, hl⟩ := mots_prefix slots (j + 1) (n - (j + 1))
  rw [show j + 1 + (n - (j + 1)) = n by omega] at hl
  rw [hl, mots_succ_t h, List.append_assoc, List.getElem?_append_right (by omega), hc, Nat.sub_self]
  rfl

theorem isMot_kind {slots : List ClassSlot} {j : Nat} (hj : j < slots.length) :
    isMot slots j = (slotKind slots[j] == 0#32) := by
  unfold isMot
  rw [List.getElem?_eq_getElem hj]
  generalize slots[j] = sl
  cases sl <;> rfl

/-! ## The SLOT array around slot `j` -/

theorem addr24_succ' (A : BitVec 64) (j : Nat) :
    A + 24#64 + BitVec.ofNat 64 (24 * j) = A + BitVec.ofNat 64 (24 * (j + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 24 + BitVec.ofNat 64 (24 * j) = BitVec.ofNat 64 (24 * (j + 1))
  rw [BitVec.ofNat_add_ofNat]
  congr 1
  omega

theorem slotArr_split' (A : BitVec 64) (sls : List ClassSlot) (Ps : List (BitVec 64)) (j : Nat)
    (hj : j < sls.length) (hP : Ps.length = sls.length) :
    slotArrRO A sls Ps =
      slotArrRO A (sls.take j) (Ps.take j) ∗ (slotCellsRO (A + BitVec.ofNat 64 (24 * j)) sls[j] (Ps.getD j 0#64) ∗
        slotArrRO (A + BitVec.ofNat 64 (24 * j) + 24#64) (sls.drop (j + 1)) (Ps.drop (j + 1))) := by
  induction j generalizing A sls Ps with
  | zero =>
    match sls, Ps, hP with
    | sl :: sls, P :: Ps, _ =>
      simp [ConLecheX86.Prove.F11.G4T.MinorSlot.slotArrRO]
  | succ j ih =>
    match sls, Ps, hP with
    | sl :: sls, P :: Ps, hP =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hP hj
      have := ih (A + 24#64) sls Ps (by omega) hP
      simp only [ConLecheX86.Prove.F11.G4T.MinorSlot.slotArrRO, List.take_succ_cons, List.drop_succ_cons,
        List.getElem_cons_succ, List.getD_cons_succ]
      rw [this, addr24_succ', sepConj_assoc]

theorem addr24_next' (A : BitVec 64) (j : Nat) :
    A + BitVec.ofNat 64 (24 * j) + 24#64 = A + BitVec.ofNat 64 (24 * (j + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 24 = BitVec.ofNat 64 (24 * (j + 1))
  rw [BitVec.ofNat_add_ofNat, show 24 * j + 24 = 24 * (j + 1) by omega]

theorem setWidth64_ofNat32' {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-! ## The cut table -/

variable [XHost] (T : TierI)

inductive CutM | entry | loop | go

/-- What holds at every cut: the frame, the arguments and access facts at entry, `rdi` kept. -/
def MBase (ns : Nat) (a : IArgs T GA) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (motVarC T ns).args a t ∧ (motVarC T ns).acc a t ∧
    s.regs.rdi = t.regs.rdi

/-- The counters at the loop head: `rcx` slots walked, `rsi` the motives still to pass, no hit yet. -/
def MCnt (a : IArgs T GA) (s : MachineData) : Prop :=
  s.regs.rcx.toBitVec.toNat ≤ a.a.q.rd.slots.length ∧
  s.regs.r8.toBitVec = BitVec.ofNat 64 a.a.q.rd.slots.length ∧
  s.regs.r9.toBitVec = a.a.q.SA + BitVec.ofNat 64 (24 * s.regs.rcx.toBitVec.toNat) ∧
  s.regs.rdx.toBitVec = 0#64 ∧
  s.regs.rsi.toBitVec.toNat + (mots a.a.q.rd.slots s.regs.rcx.toBitVec.toNat).length = a.a.n

def cutsM (ns : Nat) (a : IArgs T GA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts CutM where
  lab | .entry => "ib_gen_mot_var" | .loop => "ib_gen_mot_var__loop" | .go => "ib_gen_mot_var__go"
  pre
    | .entry => fun s => MBase T ns a t s ∧ s.regs.rsi = t.regs.rsi
    | .loop => fun s => MBase T ns a t s ∧ MCnt T a s
    | .go => fun s => MBase T ns a t s ∧
        s.regs.rdx.toBitVec.toNat = (ClassRead.motiveSlot a.a.q.rd.slots a.a.n).getD 0 ∧
        s.regs.rdx.toBitVec.toNat < 2 ^ 32
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((motVarC T ns).pre a t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((motVarC T ns).pre a t.noMem ∗ R))
    | .go => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((motVarC T ns).pre a t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop => fun s => a.a.q.rd.slots.length - s.regs.rcx.toBitVec.toNat + 1
    | .go => fun _ => 0

/-- The pure facts of the G at a cut. -/
abbrev GFacts (a : IArgs T GA) : Prop :=
  GOK a.a.g a.a.q.gw ∧ RdOK a.a.G 64 ∧ a.a.q.rd.slots = a.a.g.slots ∧ RdFits a.a.q.rd a.a.q.Ps ∧
    RdOK (gRD a.a.q.gw) 24 ∧ RdOK a.a.q.SA (24 * a.a.q.rd.slots.length)

theorem gfacts_of {ns : Nat} {a : IArgs T GA} {t : MachineData} {X R : SepProp} {m : Mem 64}
    (hmem : m ⊨ X ∗ ((motVarC T ns).pre a t.noMem ∗ R)) : GFacts T a := by
  simp only [motVarC, motVarSig, GRO, GROw] at hmem
  delta ibC MachineData.noMem at hmem
  dsimp only at hmem
  simp only [sepConj_assoc, sepConj_pure_left_comm] at hmem
  exact (sat_pure_sepConj.1 hmem).1

theorem mv_entry {k : Nat} (hk : XInfixAt code k) (ns : Nat) (a : IArgs T GA) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cutsM T ns a R ra t).Region ((motVarC T ns).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hdi'⟩, hsi'⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  have hf : GFacts T a := gfacts_of T hmem
  have hgl : a.a.q.gw.length = 8 := hf.1.len
  have hrg : RdOK s.regs.rdi.toBitVec (8 * a.a.q.gw.length) := by rw [hdi', hdi, hgl]; exact hf.2.1
  have hrd : RdOK (gRD a.a.q.gw) 24 := hf.2.2.2.2.1
  generalize hO : (motVarC T ns).Outcome 0 a R ra t = O
  simp only [motVarC, motVarSig, GRO, GROw]
  delta ibC MachineData.noMem
  dsimp only
  rw [pure_sepConj_of_true hf, ← hdi, ← hdi']
  simp only [RdRO, RdCellsRO]
  xrun hk
  xcut .loop
  · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hdi'⟩, ?_, ?_, ?_, rfl, ?_⟩
    · show (0#64).toNat ≤ _
      simp
    · exact setWidth64_ofNat32' hf.2.2.2.1.2.1
    · show a.a.q.SA = a.a.q.SA + BitVec.ofNat 64 (24 * (0#64).toNat)
      simp
    · show s.regs.rsi.toBitVec.toNat + (mots a.a.q.rd.slots (0#64).toNat).length = a.a.n
      rw [hsi', hsi]
      simp [mots]
  · simp only [motVarC, motVarSig, GRO, GROw]
    delta ibC MachineData.noMem
    dsimp only
    rw [pure_sepConj_of_true hf, ← hdi, ← hdi']
    simp only [RdRO, RdCellsRO]
    first | exact hm | xsep hm
  · have := hf.2.2.2.1.2.1
    show a.a.q.rd.slots.length - (0#64).toNat + 1 < 2 ^ 64
    simp only [BitVec.toNat_ofNat]
    omega

theorem mv_loop {k : Nat} (hk : XInfixAt code k) (ns : Nat) (a : IArgs T GA) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cutsM T ns a R ra t).Region ((motVarC T ns).Outcome 0 a R ra t) .loop := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hdi'⟩, hle, h8, h9, hdx, hcnt⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  have hf : GFacts T a := gfacts_of T hmem
  have hn32 : a.a.q.rd.slots.length < 2 ^ 32 := hf.2.2.2.1.2.1
  have hP : a.a.q.Ps.length = a.a.q.rd.slots.length := hf.2.2.2.1.1
  have hrS : RdOK a.a.q.SA (24 * a.a.q.rd.slots.length) := hf.2.2.2.2.2
  obtain ⟨j, hj⟩ : ∃ j, j = s.regs.rcx.toBitVec.toNat := ⟨_, rfl⟩
  rw [← hj] at hle h9 hcnt
  generalize hO : (motVarC T ns).Outcome 0 a R ra t = O
  xrun hk
  case ht =>
    rename_i heq
    have hjn : j = a.a.q.rd.slots.length := by
      rw [h8] at heq; rw [hj, heq]; simp only [BitVec.toNat_ofNat]; omega
    have hlen : (mots a.a.q.rd.slots a.a.q.rd.slots.length).length ≤ a.a.n := by rw [← hjn]; omega
    xcut .go
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hdi'⟩, ?_, ?_⟩
      · show s.regs.rdx.toBitVec.toNat = _
        rw [hdx, motiveSlot_mots, List.getElem?_eq_none hlen]
        rfl
      · show s.regs.rdx.toBitVec.toNat < 2 ^ 32
        rw [hdx]; decide
    · first | exact hm | xsep hm
    · first | omega | simp
  case h.hf =>
    rename_i hne
    have hjl : j < a.a.q.rd.slots.length := by
      have h1 := beq_eq_false_iff_ne.1 hne
      rw [h8] at h1
      rcases Nat.lt_or_ge j a.a.q.rd.slots.length with h | h
      · exact h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [← hj]; simp only [BitVec.toNat_ofNat]; omega)) h1
    have hr9 : RdOK s.regs.r9.toBitVec 24 := by rw [h9]; exact hrS.sub _ _ (by omega)
    simp only [motVarC, motVarSig, GRO, GROw]
    delta ibC MachineData.noMem
    dsimp only
    rw [pure_sepConj_of_true hf]
    simp only [RdRO]
    rw [slotArr_split' a.a.q.SA a.a.q.rd.slots a.a.q.Ps j hjl hP, slotCellsRO_eq, ← h9]
    simp only [SlotCellsRO]
    have hc1 : (s.regs.rcx.toBitVec + 1#64).toNat = j + 1 := by
      rw [BitVec.toNat_add, ← hj]; simp only [BitVec.toNat_ofNat]; omega
    have h9' : s.regs.r9.toBitVec + 24#64 = a.a.q.SA + BitVec.ofNat 64 (24 * (j + 1)) := by
      rw [h9, addr24_next']
    xrun hk
    case ht.h.h =>
      rename_i hk1
      have hfm : isMot a.a.q.rd.slots j = false := by rw [isMot_kind hjl]; exact hk1
      xcut .loop
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hdi'⟩, ?_, h8, ?_, hdx, ?_⟩
        · show (s.regs.rcx.toBitVec + 1#64).toNat ≤ _
          rw [hc1]; omega
        · show s.regs.r9.toBitVec + 24#64 = a.a.q.SA + BitVec.ofNat 64 (24 * (s.regs.rcx.toBitVec + 1#64).toNat)
          rw [hc1, h9']
        · show s.regs.rsi.toBitVec.toNat + (mots a.a.q.rd.slots (s.regs.rcx.toBitVec + 1#64).toNat).length = a.a.n
          rw [hc1, mots_succ_f hfm]; exact hcnt
      · simp only [motVarC, motVarSig, GRO, GROw]
        delta ibC MachineData.noMem
        dsimp only
        rw [pure_sepConj_of_true hf]
        simp only [RdRO]
        rw [slotArr_split' a.a.q.SA a.a.q.rd.slots a.a.q.Ps j hjl hP, slotCellsRO_eq, ← h9]
        simp only [SlotCellsRO]
        first | exact hm | xsep hm
      · show a.a.q.rd.slots.length - (s.regs.rcx.toBitVec + 1#64).toNat + 1 <
          a.a.q.rd.slots.length - s.regs.rcx.toBitVec.toNat + 1
        rw [hc1, ← hj]; omega
    case ht.h =>
      rename_i hk0 _ hs0
      have hmt : isMot a.a.q.rd.slots j = true := by rw [isMot_kind hjl, hk0]; rfl
      have hlen : (mots a.a.q.rd.slots j).length = a.a.n := by
        have : s.regs.rsi.toBitVec.toNat = 0 := by rw [hs0]; rfl
        omega
      xcut .go
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hdi'⟩, ?_, ?_⟩
        · show s.regs.rcx.toBitVec.toNat = _
          rw [motiveSlot_mots, mots_hit hjl hlen hmt, ← hj]
          rfl
        · show s.regs.rcx.toBitVec.toNat < 2 ^ 32
          omega
      · simp only [motVarC, motVarSig, GRO, GROw]
        delta ibC MachineData.noMem
        dsimp only
        rw [pure_sepConj_of_true hf]
        simp only [RdRO]
        rw [slotArr_split' a.a.q.SA a.a.q.rd.slots a.a.q.Ps j hjl hP, slotCellsRO_eq, ← h9]
        simp only [SlotCellsRO]
        first | exact hm | xsep hm
      · first | omega | simp
    case h.hf.h.hf.h.h.h =>
      rename_i hk0 _ hs0
      have hmt : isMot a.a.q.rd.slots j = true := by rw [isMot_kind hjl, hk0]; rfl
      have hsn : s.regs.rsi.toBitVec.toNat ≠ 0 := fun h =>
        (beq_eq_false_iff_ne.1 hs0) (BitVec.eq_of_toNat_eq (by simpa using h))
      have hs1 : (s.regs.rsi.toBitVec - 1#64).toNat = s.regs.rsi.toBitVec.toNat - 1 := by
        rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := s.regs.rsi.toBitVec.isLt; omega
      xcut .loop
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hdi'⟩, ?_, h8, ?_, hdx, ?_⟩
        · show (s.regs.rcx.toBitVec + 1#64).toNat ≤ _
          rw [hc1]; omega
        · show s.regs.r9.toBitVec + 24#64 = a.a.q.SA + BitVec.ofNat 64 (24 * (s.regs.rcx.toBitVec + 1#64).toNat)
          rw [hc1, h9']
        · show (s.regs.rsi.toBitVec - 1#64).toNat +
            (mots a.a.q.rd.slots (s.regs.rcx.toBitVec + 1#64).toNat).length = a.a.n
          rw [hc1, mots_succ_t hmt, hs1, List.length_append, List.length_singleton]; omega
      · simp only [motVarC, motVarSig, GRO, GROw]
        delta ibC MachineData.noMem
        dsimp only
        rw [pure_sepConj_of_true hf]
        simp only [RdRO]
        rw [slotArr_split' a.a.q.SA a.a.q.rd.slots a.a.q.Ps j hjl hP, slotCellsRO_eq, ← h9]
        simp only [SlotCellsRO]
        first | exact hm | xsep hm
      · show a.a.q.rd.slots.length - (s.regs.rcx.toBitVec + 1#64).toNat + 1 <
          a.a.q.rd.slots.length - s.regs.rcx.toBitVec.toNat + 1
        rw [hc1, ← hj]; omega

omit [XHost] in
theorem callEntry_rsi'' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rsi = s.regs.rsi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem mv_go {k : Nat} (hk : XInfixAt code k) (nm : Nat)
    (hsv : (slotVarC T nm).Meets 0 (Kraken.Labels.label! "ib_gen_slot_var"))
    (a : IArgs T GA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsM T (nm + 16) a R ra t).Region ((motVarC T (nm + 16)).Outcome 0 a R ra t) .go := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hdi'⟩, hdx, hdx32⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hf : GFacts T a := gfacts_of T hmem
  have hneed' : a.lo.toNat + (nm + 16 + 16) ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp]; exact hneed
  rw [← hsp] at harea
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 16) (by omega)
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := RdOK.within hsr (by
    rw [show s.regs.rsp.toBitVec - (s.regs.rsp.toBitVec - 16#64) = 16#64 by bv_omega]; decide)
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion a.lo ((s.regs.rsp.toBitVec - 8#64).toNat - a.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    have := harea.below (n := 16) (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8#64 by bv_omega] at this
  generalize hO : (motVarC T (nm + 16)).Outcome 0 a R ra t = O
  simp only [motVarC, motVarSig]
  delta ibC MachineData.noMem
  dsimp only
  rw [← hsp, hsplit]
  xrun hk
  xcallI hsv with ({ a with a := { a.a with n := (ClassRead.motiveSlot a.a.q.rd.slots a.a.n).getD 0 } } :
      IArgs T GA) (frame := F1)
  case hmem => delta IAt slotVarSig; dsimp only; xent
  case h14 => show s.regs.r14.toBitVec = a.S; rw [hsaved.2.2.2.2.1]; exact h14
  case h15 => show s.regs.r15.toBitVec = a.B; rw [hsaved.2.2.2.2.2]; exact h15
  case hregs =>
    refine ⟨?_, ?_, ?_⟩
    · rw [callEntry_rdi'']; show s.regs.rdi.toBitVec = a.a.G; rw [hdi', hdi]
    · rw [callEntry_rsi'']; exact hdx
    · rw [← hdx]; exact hdx32
  case hrep => exact hrep
  case htop => exact hφ
  case hlo => exact hlim
  case hneed => show a.lo.toNat + (nm + 16) + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; omega
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra
  case hxacc => trivial
  case harea => exact harea'
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl ?_)
    rw [← hO]
    refine ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_
    · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
    · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
    · repeat (first | exact hm' | apply any_absorb')
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    delta IAt slotVarSig
    dsimp only
    xrun hk
    xend
    rw [← hO]
    have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _))))))) hm
    refine ConLecheX86.F2.Prove.F11.ibC.out_ret T v σ1 x1 φ1 rt1 ?_ (by first | rfl | exact hdf) hsaved hkept
      ⟨?_, hres1, hrep1, hgeo1, hka1, hext1, hφ1, hext1_pk, hrt1, hroom1⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · show @ClassGen.motVarF2 RState T.I a.a.g a.a.n a.σ = Except.ok (v, σ1)
      simp only [ClassGen.motVarF2]
      rw [← hf.2.2.1]
      exact hM1
    · simp only [motVarSig]
      rw [← hsp, hsplit]
      xsep hm'

theorem motVar_meets_code {k : Nat} (hk : XInfixAt code k) (nm : Nat)
    (hsv : (slotVarC T nm).Meets 0 (Kraken.Labels.label! "ib_gen_slot_var")) :
    (motVarC T (nm + 16)).Meets 0 (Kraken.Labels.label! "ib_gen_mot_var") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsM T (nm + 16) x R ra t).runs_label
    (fun | .entry => mv_entry T hk (nm + 16) x R ra t | .loop => mv_loop T hk (nm + 16) x R ra t
         | .go => mv_go T hk nm hsv x R ra t)
    .entry rfl ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, rfl⟩, rfl⟩ hmem

theorem ib_gen_mot_var_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_pieces k)
    (nm : Nat)
    (hsv : (slotVarC T nm).Meets 0 (Kraken.Labels.label! "ib_gen_slot_var")) :
    (motVarC T (nm + 16)).Meets 0 (Kraken.Labels.label! "ib_gen_mot_var") :=
  motVar_meets_code T (code_eq_text ▸ hk) nm hsv

end ConLecheX86.F2.Prove.F11.G4.P1
