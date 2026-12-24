import ConLecheX86.Plain.F2.Prove.F1.PsLines2Entry
import ConLecheX86.Plain.F2.Prove.F1.PsLines3Cuts

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off)
open ConLecheX86.Prove.F1.Lines (enc)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines

variable {V : Tables2} {W : RestView} [XHost] {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop}

/-- The loop's words before the entry: 152 bytes of anything. -/
theorem lpRaw_split (S : BitVec 64) : memRegion (S + 2425088#64) 152 = (memRegion (S + 2425088#64) 4 ∗ memRegion (S + 2425092#64) 4 ∗ memRegion (S + 2425096#64) 8 ∗ memRegion (S + 2425104#64) 8 ∗ memRegion (S + 2425112#64) 8 ∗ memRegion (S + 2425120#64) 8 ∗ memRegion (S + 2425128#64) 8 ∗ memRegion (S + 2425136#64) 8 ∗ memRegion (S + 2425144#64) 8 ∗ memRegion (S + 2425152#64) 8 ∗ memRegion (S + 2425160#64) 8 ∗ memRegion (S + 2425168#64) 8 ∗ memRegion (S + 2425176#64) 8 ∗ memRegion (S + 2425184#64) 8 ∗ memRegion (S + 2425192#64) 8 ∗ memRegion (S + 2425200#64) 8 ∗ memRegion (S + 2425208#64) 8 ∗ memRegion (S + 2425216#64) 8 ∗ memRegion (S + 2425224#64) 8 ∗ memRegion (S + 2425232#64) 8) := by
  have h (a : BitVec 64) (i j n : Nat) (hn : n = i + j) (hj : n ≤ 1000) : memRegion a n = memRegion a i ∗ memRegion (a + BitVec.ofNat 64 i) j := by
    subst hn; exact memRegion_split a i j (by lia)
  rw [h _ 4 148 152 rfl (by decide), h _ 4 144 148 rfl (by decide), h _ 8 136 144 rfl (by decide), h _ 8 128 136 rfl (by decide), h _ 8 120 128 rfl (by decide), h _ 8 112 120 rfl (by decide), h _ 8 104 112 rfl (by decide), h _ 8 96 104 rfl (by decide), h _ 8 88 96 rfl (by decide), h _ 8 80 88 rfl (by decide), h _ 8 72 80 rfl (by decide), h _ 8 64 72 rfl (by decide), h _ 8 56 64 rfl (by decide), h _ 8 48 56 rfl (by decide), h _ 8 40 48 rfl (by decide), h _ 8 32 40 rfl (by decide), h _ 8 24 32 rfl (by decide), h _ 8 16 24 rfl (by decide), h _ 8 8 16 rfl (by decide)]
  simp only [BitVec.add_assoc]
  rfl

theorem wpS_open8 [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp}
    (a : BitVec 64) (F : SepProp) (hP : P ⊢ memRegion a 8 ∗ F)
    (h : ∀ v : BitVec 64, wpS p Q E s (Satisfies ((a ↦₆₄ v) ∗ F))) : wpS p Q E s (Satisfies P) := by
  intro m hm
  have h1 := Satisfies.mono hP hm
  rw [memRegion_eight, sepExists_sepConj] at h1
  obtain ⟨h1, ⟨v, hv⟩, h2⟩ := h1
  exact h v m ⟨h1, hv, h2⟩

inductive ENCut where
  | entry

/-- The entry's cut: what the contract gives, and beside the reader's memory the 152 bytes of the loop's words. -/
def encuts (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts ENCut where
  lab
    | .entry => "ps_plain"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).args x s ∧
        (ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).acc x s ∧
        StackAt (dc + 80) s.regs.rsp.toBitVec ∧ dc + 88 < 2 ^ 64
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dc + 80)) (dc + 80) ∗
          ((ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).pre x t.noMem ∗ (memRegion (t.regs.r14.toBitVec + 2425088#64) 152 ∗ R)))
  meas
    | .entry => fun _ => 1

/-- The loop's words as the entry leaves them. -/
theorem lp_entry (S : BitVec 64) (v : BitVec 64) : LpWords S 99#32 v = (((S + 2425088#64) ↦₃₂ 99#32) ∗ memRegion (S + 2425092#64) 4 ∗
    ((S + 2425120#64) ↦₆₄ v) ∗ ((S + 2425096#64) ↦₆₄ 72057594037927936#64) ∗ ((S + 2425104#64) ↦₆₄ 4179340454199820288#64) ∗ ((S + 2425112#64) ↦₆₄ 17726449608306982912#64) ∗ ((S + 2425128#64) ↦₆₄ 8536140394893047414#64) ∗ ((S + 2425136#64) ↦₆₄ 9259542123273814144#64) ∗ ((S + 2425144#64) ↦₆₄ 71777214294589695#64) ∗ ((S + 2425152#64) ↦₆₄ 281470681808895#64) ∗ ((S + 2425160#64) ↦₆₄ 42949672960001#64) ∗ ((S + 2425168#64) ↦₆₄ 2481606957173770877#64) ∗ ((S + 2425176#64) ↦₆₄ 4189024344361564986#64) ∗ ((S + 2425184#64) ↦₆₄ 3472339232258138668#64) ∗ ((S + 2425192#64) ↦₆₄ 3472328338946549282#64) ∗ ((S + 2425200#64) ↦₆₄ 3472328296394550886#64) ∗ ((S + 2425208#64) ↦₆₄ 3472328296228332142#64) ∗ ((S + 2425216#64) ↦₆₄ 3472328296227682850#64) ∗ ((S + 2425224#64) ↦₆₄ 3472328296227680314#64) ∗ ((S + 2425232#64) ↦₆₄ 3472328296227680304#64)) := by
  unfold LpWords
  rw [show [tailW 2, tailW 3, tailW 4, tailW 5, tailW 6, tailW 7, tailW 8] = [3472339232258138668#64, 3472328338946549282#64, 3472328296394550886#64, 3472328296228332142#64, 3472328296227682850#64, 3472328296227680314#64, 3472328296227680304#64] by decide]
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc]
  ac_rfl

/-- An access inside the loop's words, from the access to all of them. -/
theorem lp_wr {S : BitVec 64} (h : WrOK (S + 2425088#64) 152) (o n : Nat) (h1 : 2425088 ≤ o) (h2 : o + n ≤ 2425240) :
    WrOK (S + BitVec.ofNat 64 o) n := by
  refine h.within ?_
  rw [show S + BitVec.ofNat 64 o - (S + 2425088#64) = BitVec.ofNat 64 (o - 2425088) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat]
  lia

theorem lp_inv0 (S : BitVec 64) (v : BitVec 64) : LpWords S 99#32 v ⊢ LpInv S := by
  refine entails_trans ?_ (sepExists_intro (P := fun w => ∃∗ v : BitVec 64, ⌜w = 99#32 ∨ ∃ n : Nat, 6 ≤ n ∧ n ≤ 8 ∧
    w = BitVec.ofInt 32 ((n : Int) - 8) ∧ v = tailW n⌝ ∗ LpWords S w v) 99#32)
  refine entails_trans ?_ (sepExists_intro (P := fun v => ⌜(99#32 : BitVec 32) = 99#32 ∨ ∃ m : Nat, 6 ≤ m ∧ m ≤ 8 ∧
    (99#32 : BitVec 32) = BitVec.ofInt 32 ((m : Int) - 8) ∧ v = tailW m⌝ ∗ LpWords S 99#32 v) v)
  exact pure_intro (Or.inl rfl)

theorem lp_mem0 {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd}
    {r : BitVec 64} {m : DataMem} {v : BitVec 64}
    (hm : m ⊨ LoopMem dc x (LpWords t.regs.r14.toBitVec 99#32 v ∗ R) ra t q g r) : m ⊨ LoopMem dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t q g r := by
  simp only [LoopMem, ← sepConj_assoc] at hm ⊢
  exact Satisfies.mono (sepConj_mono_left (sepConj_mono_right (lp_inv0 _ v))) hm

/-- A run from `ps_plain__next` before line `j` reaches `T`. -/
def NextH (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (T : MachineState → Prop) : Prop :=
  ∀ (g : Rd) (s : MachineData), LoopRegs LG room dc x t j p q g s → LoopCnt x j q g →
    Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_plain__next") s T

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
