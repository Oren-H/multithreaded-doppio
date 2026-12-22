import ConLecheX86.F2.Prove.F1.PsLinesCuts

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView

namespace ConLecheX86.Hand.Prove.F1.PsLinesP2Open

open ConLecheX86.Hand.Prove.F1.PsLinesPred2 (Pred2 P2Cells)
open ConLecheX86.F2.Prove.F1.PsLines (LoopMem)

variable {V : Tables2} {W : RestView} [XHost]

/-- The loop's memory with the second prediction's cells at the values `img`, `val`, `fb`, `off`. -/
def LoopMemV (dc : Nat) (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (q : PImg V W)
    (r img : BitVec 64) (val : BitVec 32) (fb : BitVec 8) (off : BitVec 64) : SepProp :=
  ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
  ((r + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
  ((r + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
  ((r ↦₆₄ img) ∗ ((r + 8#64) ↦₃₂ val) ∗ ((r + 12#64) ↦₈ fb) ∗ memRegion (r + 13#64) 3 ∗ ((r + 16#64) ↦₆₄ off)) ∗
  memRegion (r - 8#64) 8 ∗
  memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc ∗
  (((x.base ↦ᵣ x.L) ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ W.ro ∗
    PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec q) ∗ R)

/-- The loop's memory is the memory with some values in the cells, and those values hold `Pred2`. -/
theorem sat_open {dc : Nat} {x : LsArgs V W} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V W}
    {r : BitVec 64} {m : Mem 64} (hm : m ⊨ LoopMem dc x R ra t q r) :
    ∃ img val fb off, Pred2 img val fb off ∧ m ⊨ LoopMemV dc x R ra t q r img val fb off := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [LoopMem, P2Cells, sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨img, val, fb, off, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, sepConj_pure_left_comm,
    sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨img, val, fb, off, hh.1, h, hh.2, hk⟩

/-- Opening the cells at the start of a region whose memory is the loop's. -/
theorem wpS_open_p2 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {dc : Nat} {x : LsArgs V W} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V W}
    {r : BitVec 64}
    (h : ∀ img val fb off, Pred2 img val fb off → wpS p Q E s (Satisfies (LoopMemV dc x R ra t q r img val fb off))) :
    wpS p Q E s (Satisfies (LoopMem dc x R ra t q r)) := fun m hm =>
  let ⟨img, val, fb, off, hP, hm'⟩ := sat_open hm
  h img val fb off hP m hm'

/-- Closing the cells: values that hold `Pred2` give the loop's memory. -/
theorem loopMem_of_V {dc : Nat} {x : LsArgs V W} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V W}
    {r img : BitVec 64} {val : BitVec 32} {fb : BitVec 8} {off : BitVec 64} (hP : Pred2 img val fb off) :
    LoopMemV dc x R ra t q r img val fb off ⊢ LoopMem dc x R ra t q r := by
  unfold LoopMemV LoopMem
  refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left ?_)))))
  unfold P2Cells
  exact Entails.sepExists_right img (Entails.sepExists_right val (Entails.sepExists_right fb
    (Entails.sepExists_right off (pure_intro hP))))

theorem sat_of_V {dc : Nat} {x : LsArgs V W} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V W}
    {r img : BitVec 64} {val : BitVec 32} {fb : BitVec 8} {off : BitVec 64} (hP : Pred2 img val fb off)
    {m : Mem 64} (hm : m ⊨ LoopMemV dc x R ra t q r img val fb off) : m ⊨ LoopMem dc x R ra t q r :=
  Satisfies.mono (loopMem_of_V hP) hm

omit [XHost] in
/-- The address `off` (`n - 8`) bytes from the field at offset `O`. -/
theorem addr_off {a : BitVec 64} {O n : Nat} (h8 : 8 ≤ O + n) (hlt : O + n < 2 ^ 64) :
    a + BitVec.ofNat 64 O + (BitVec.ofNat 64 n - 8#64) = a + BitVec.ofNat 64 (O + n - 8) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

end ConLecheX86.Hand.Prove.F1.PsLinesP2Open
