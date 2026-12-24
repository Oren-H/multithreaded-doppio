import ConLecheX86.F2.Prove.F1.Gap.Tail
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Prove.F1.Gap.Steps
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F1.PaNNum

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Apply (IdCells IdAcc any_absorb any_frame StackAt.call16 Kept.trans')
open ConLecheX86.F2.Prove.F1.Gap ConLecheX86.F2.Prove.F1.IdTail
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.PaNNum (regs Cut)
open ConLecheX86.Prove.F1.Apply (drop3)

namespace ConLecheX86.F2.Prove.F1.Gap.PaNNum

def b0 : Program := ⸨prog|
pa_nnum:
  movq 1072(%r14), %rax
  cmpq %rax, %rdi
  jae cl_decline
  pushq %rdi
  movq 1024(%r14), %r10
  cmpq %rax, %rsi
  jae cl_reject
  movl (%r10,%rsi,4), %edi
  testl %edi, %edi
  je cl_reject
  movq (%rsp), %rcx
  cmpl $0, (%r10,%rcx,4)
  jne cl_reject
  movq %rdx, %rsi
  callq st_mk_nnum
  popq %rcx
  movq 1024(%r14), %rdx
  movl %eax, (%rdx,%rcx,4)
  cmpq 1048(%r14), %rcx
  jne pa_gap
  addq $1, 1048(%r14)
  retq⸩

abbrev code : Program := b0

variable [XHost]

/-- **The contract of `pa_nnum`**: `nameEntryMkF2` on a `num` record. -/
abbrev paNNumG (V : Tables2) : Contract (GArgs V NameRec) := applyG V .name nameEntryMkF2 regs

def cuts (V : Tables2) (dg : Nat) (x : GArgs V NameRec) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pa_nnum"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (paNNumG V).args x s ∧ (paNNumG V).acc x s ∧ StackAt (dg + 16) s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ ((paNNumG V).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dg : Nat) (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkNNumVC V).Meets dg (Kraken.Labels.label! "st_mk_nnum"))
    (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) (x : GArgs V NameRec) {u c : Nat} (hx : x.r = .num u c) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dg x R ra t).Region ((paNNumG V).Outcome (dg + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hdr, hsaved, hdf, hkept, hal, ⟨hok, hvok, hdi, hrg⟩, ⟨hsa, hva, hia, hnam⟩, hstk⟩ := hpre
  have hrR : RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk (by lia)
  have hS := hsa.state
  have hNm := hia.1
  have hLv := hia.2.1
  have hsv := hsaved
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [hx] at hrg
  simp only [regs] at hrg
  have hlen := hok.nm.len
  have hle := hok.nm.le
  have hlen1 := hok.nm.len
  have hcap := hok.cap
  generalize hT : (paNNumG V).Outcome (dg + 16) x R ra t = T
  simp only [paNNumG, applyG, IdCells, GCells]
  rw [← h14, ← h15, grant_pad_call _ _ hdg]
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := StackAt.pad hstk hdg
  xrun hk
  rotate_left 2
  · rename_i a1 a2
    have hic := ult_cap hcap a1
    have huc := ult_cap hcap a2
    have hi : s.regs.rdi.toBitVec.toNat < x.ids.nm.cells.length := Nat.lt_of_lt_of_le hic hlen
    have hu : s.regs.rsi.toBitVec.toNat < x.ids.nm.cells.length := Nat.lt_of_lt_of_le huc hlen1
    xrun hk
    rotate_left 2
    · rename_i a3 a4
      have ju := idx_of_cap (a := s.regs.rsi.toBitVec) hcap huc
      have ji := idx_of_cap (a := s.regs.rdi.toBitVec) hcap hic
      rw [ju] at a3 ⊢
      rw [ji] at a4 ⊢
      rw [hdi] at a4 hi
      have hne : x.ids.nm.cells.getD s.regs.rsi.toBitVec.toNat 0#32 ≠ 0#32 := by simpa using a3
      have hlk := hok.nm.look hne
      have hdu := hok.nmDec _ (hok.nm.look_mem hne)
      xcallHe hmk with (⟨x.p.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
      case hd => lia
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.mkNNumVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        have e1 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e1]
        xent
      case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hacc => exact ⟨hsa, hva, trivial⟩
      case hstk =>
        show StackAt dg (s.regs.rsp.toBitVec - 8#64 - 8)
        rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact StackAt.call16 hstk (by lia)
      case hargs =>
        refine ⟨hok.st, hvok, ?_⟩
        simp only [callEntry, Reg64s.get64, Reg64s.set64]
        rw [zext_word]
        exact hdu
      case hend =>
        intro ra' a' s' hends hm'
        subst hT
        exact Runs.done (Or.inl (Or.inr ⟨⟨Or.inr (Or.inr hends.1), hends.2.2.1.trans h14, hends.2.2.2.1.trans h15, hends.2.2.2.2.1, Kept.trans' hkept hends.2.2.2.2.2⟩,
          any_absorb (any_absorb (any_absorb hm'))⟩))
      case hret =>
        intro s' _
        show wpS (⸨prog| popq %rcx⸩ ++ tailName) _ _ _ _
        refine maker_backA (end_name hgap (fun _ => _)) hdg (F := R) (T := (cuts V dg x R ra t).Tgt T 0) (fun st h => Or.inl (hT ▸ h)) hok (hdr ▸ hdi) (hdi ▸ hic) a4 (by rw [← h14, ← h15]; exact hsa) hia (by rw [← h14]; exact hnam) (by rw [← hsp]; exact hal)
          (by rw [← hsp]; exact hstk) ?_ ?_ ?_ (fun h st' hm1 => ?_) ?_
        · show s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 8#64
          rw [hsp]
        · exact ⟨hbx, hbp, h12, h13, h14, h15⟩
        · exact hkept
        · simp only [callEntry, Reg64s.get64, Reg64s.set64] at hm1
          rw [zext_word] at hm1
          obtain ⟨lu, hlu⟩ := Option.isSome_iff_exists.1 hdu
          obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkNNum2_spec hok.st.wf hlu hm1
          refine ⟨hX, by simp only [decs, hdec, Option.isSome_some], covers_name (by rw [hdec]; rfl) _, fun hf hn => ⟨_, _, renLine_name hf _, ?_⟩⟩
          rw [hx, ← hrg.1, ← hrg.2]
          exact entry_nnum hn hlk hm1
        · rw [← hsp, ← hdr, ← h14]
          simp only [ConLecheX86.F2.Prove.F1.Gap.GCells, IdCells]
          xent
    all_goals
      xend
      subst hT
      exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, hdf, hkept⟩, away4 hm⟩
  all_goals
    xend
    subst hT
    first
      | exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.decline, h14, h15, hdf, hkept⟩, drop3 hm⟩
      | exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, hdf, hkept⟩, away4 hm⟩

omit [XHost] in
theorem regs_num {r : NameRec} {t : MachineData} (h : regs r t) : ∃ u c, r = .num u c := by
  cases r <;> first | exact ⟨_, _, rfl⟩ | exact h.elim

end ConLecheX86.F2.Prove.F1.Gap.PaNNum
