import ConLecheX86.Hand.F2.Prove.Kept.LpMark.C
import ConLecheX86.F2.Prove.F9.LpCuts
import ConLecheX86.Prove.F9.LpCall
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Mech.CallRoom
import X86WP.Heap.Extra

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F9.Lp (LpKind LpSpec PsOK names lpKind callEntry_rsp')
open ConLecheX86.F2.Prove.F9.Lp (LArgs LpCells)

namespace ConLecheX86.Hand.F2.Prove.Kept.LpMark

variable [XHost]

/-- **The call rule of `lp_mark`.** -/
theorem wpS_callMk {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {ans : Handle → Option Bool} (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (lpMarkC ans).Meets 0 f) (y : LArgs) (aws : List (BitVec 64)) (hmem : P ⊢ LpCells y aws s.regs.rsp.toBitVec ∗ F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B) (hbx : s.regs.rbx.toBitVec = y.A + 6291456#64) (h12 : s.regs.r12.toBitVec = y.ps)
    (hdi : s.regs.rdi.toBitVec.toNat = y.h) (hwf : y.st.WF2) (har : ArenaOK2 y.st y.us) (hv : ∃ v, y.st.node? y.h = some v ∧ LpKind v) (hlp : y.st.hasLP y.h = true) (hps : PsOK y.pv)
    (hspec : LpSpec y.st (names y.pv) ans) (hal : aws.length = aWords) (hfr : Fresh y.gen aws)
    (hst : StampsLe y.gen aws) (hlo : y.lo.toNat + 32 ≤ y.lim.toNat) (hA : y.A.toNat + 8 * aWords ≤ 2 ^ 64)
    (hrB : RdOK y.B (4 * y.us.length)) (hrP : RdOK y.ps (4 * y.pv.length)) (hrL : RdOK (y.S + 56#64) 8)
    (hrG : RdOK (y.S + 532#64) 4) (hwA : WrOK y.A (8 * aWords))
    (hneed : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal16 : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (aws' : List (BitVec 64)), MkAns ans y.h (afterCall s s').regs → aws'.length = aWords → StampsLe y.gen aws' →
      (∀ k, k < 16 → k ≠ lpKind → LiveFrom k y.gen aws y.gen aws') →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (LpCells y aws' s.regs.rsp.toBitVec ∗ F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem → a' = Kraken.Labels.label! "cl_exhausted" →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := callEntry_rsp' s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  let y' : LArgs := { y with aws := aws }
  refine wpS_callR' htgt hc (x := y') (F := F) (D := 8) (by omega) (by decide) ?_ hal16 hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗ (LpCells y' aws (callEntry s 0).noMem.regs.rsp.toBitVec ∗ F)
    rw [hsp]
    simp only [LpCells, y']
    rw [hsplit]
    xent
  ·
    refine ⟨?_, ?_, ?_, ?_, ?_, hwf, har, hv, hlp, hps, hspec, hal, hfr, hst, hlo, hA⟩
    · show (callEntry s 0).regs.r14.toBitVec = y.S
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h14
    · show (callEntry s 0).regs.r15.toBitVec = y.B
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h15
    · show (callEntry s 0).regs.rbx.toBitVec = y.A + 6291456#64
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using hbx
    · show (callEntry s 0).regs.r12.toBitVec = y.ps
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h12
    · show (callEntry s 0).regs.rdi.toBitVec.toNat = y.h
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using hdi
  ·
    intro s' hres mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [lpMarkC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨aws', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨hl', hs', hlive'⟩, hh1⟩ := hh1
    refine hret s' aws' hres hl' hs' hlive' mm ⟨hh, ?_, hh2⟩
    rw [hsp] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [LpCells, y', Reg64s.get64]
    rw [hsplit]
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' hg.1 hg.2 hm'
  ·
    refine ⟨hrB, hrP, hrL, hrG, hwA, ?_⟩
    rw [hsp]; exact harea
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by omega)

end ConLecheX86.Hand.F2.Prove.Kept.LpMark
