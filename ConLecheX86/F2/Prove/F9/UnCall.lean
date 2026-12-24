import ConLecheX86.F2.Prove.F9.UnC
import ConLecheX86.F2.Prove.F9.UcCall
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F9.Uc (UcSpec)
open ConLecheX86.F2.Prove.F9.Cr (MOK SameNum)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW wpS_callW)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumCells NumAcc)

namespace ConLecheX86.F2.Prove.F9.Un

variable [XHost]

def Whole (s : MachineData) (y : NArgs) (F : SepProp) (st : MachineState) : Prop :=
  st.pc = Kraken.Labels.label! "unres_walk__full" ∧ st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧ st.data.df = false ∧
    (st.data.dmem ⊨ WholeCells y (s.regs.rsp.toBitVec - 8#64) ∗ F)

theorem wpS_callUn {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {ans : Handle → Option Bool} {n : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : MeetsW (unGoBelow ans n) Full 0 f) (y : NArgs) (c : NumSt)
    (hmem : P ⊢ UnCells y c s.regs.rsp.toBitVec ∗ F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B) (hbp : s.regs.rbp.toBitVec.toNat < 2 ^ 32) (h13 : s.regs.r13.toBitVec.toNat = y.md)
    (hdi : s.regs.rdi.toBitVec.toNat = y.h) (hmd : y.md < 2 ^ 32) (hwf : y.st.WF2) (har : ArenaOK2 y.st y.us) (hv : ∃ e, y.st.node? y.h = some (.e e))
    (hspec : UcSpec y.st y.md ans) (hmo : MOK ans c) (hlo : y.lo.toNat + 32 ≤ y.lim.toNat) (hn : y.h < n)
    (hrB : RdOK y.B (4 * y.us.length)) (hwS : WrOK y.S 4096) (hwN : NumAcc y.S)
    (hneed : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal16 : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (b : Bool) (c' : NumSt), ans y.h = some b → (afterCall s s').regs.rax.toBitVec = (if b then 1#64 else 0#64) → MOK ans c' → SameNum c c' →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (UnCells y c' s.regs.rsp.toBitVec ∗ F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), (ConLecheX86.Prove.Exit.GiveUpAt s a' s'.noMem ∧ a' = Kraken.Labels.label! "cl_exhausted") →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s')
    (hway : ∀ st : MachineState, Whole s y F st → E st.pc st.data) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := ConLecheX86.F2.Prove.F9.Uc.callEntry_rsp' s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia), hsub]
  let y' : NArgs := { y with nst := c }
  refine wpS_callW htgt hc (x := y') (F := F) (D := 8) (by lia) (by decide) ?_ hal16 hdf ?_ ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗ (UnCells y' c (callEntry s 0).noMem.regs.rsp.toBitVec ∗ F)
    rw [hsp]
    simp only [UnCells, y']
    rw [hsplit]
    generalize NumCells y.S c = N
    xent
  ·
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, hmd, hwf, har, hv, hspec, hmo, hlo⟩, hn⟩
    · show (callEntry s 0).regs.r14.toBitVec = y.S
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h14
    · show (callEntry s 0).regs.r15.toBitVec = y.B
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h15
    · show (callEntry s 0).regs.rbp.toBitVec.toNat < 2 ^ 32
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using hbp
    · show (callEntry s 0).regs.r13.toBitVec.toNat = y.md
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h13
    · show (callEntry s 0).regs.rdi.toBitVec.toNat = y.h
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using hdi
  ·
    intro s' hres mm hmm
    obtain ⟨b, hb, hrax⟩ := hres
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [unGoBelow, unGoC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨c', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨hm', hs'⟩, hh1⟩ := hh1
    refine hret s' b c' hb (by simpa [afterCall] using hrax) hm' hs' mm ⟨hh, ?_, hh2⟩
    rw [hsp] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [UnCells, y', Reg64s.get64]
    rw [hsplit]
    generalize NumCells y.S c' = N
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' ⟨⟨hg.1.1, hg.1.2.1, hg.1.2.2.1, hg.1.2.2.2.1, hg.1.2.2.2.2⟩, hg.2⟩ hm'
  ·
    intro m ra st h
    refine hway st ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
    have hm := h.2.2.2.2.2.2
    rw [ConLecheX86.F2.Prove.F9.Uc.callEntry_rsp' { s with dmem := m } ra] at hm
    show _ ⊨ WholeCells y (s.regs.rsp.toBitVec - 8#64) ∗ F
    have e : memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 8) (8 - 8 - 0) = emp := memRegion_zero _
    rw [e, emp_sepConj] at hm
    exact hm
  ·
    refine ⟨hrB, hwS, hwN, ?_⟩
    rw [hsp]; exact harea
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by lia)

end ConLecheX86.F2.Prove.F9.Un
