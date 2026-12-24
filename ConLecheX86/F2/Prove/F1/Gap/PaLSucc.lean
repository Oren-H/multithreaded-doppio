import ConLecheX86.F2.Prove.F1.Gap.LevelMask
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Prove.F1.Gap.Steps
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F1.PaLSucc

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Apply (IdCells IdAcc any_absorb any_frame StackAt.call16 Kept.trans')
open ConLecheX86.F2.Prove.F1.Gap ConLecheX86.F2.Prove.F1.IdTail
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.PaLSucc (regs)
open ConLecheX86.F2.Prove.F1.Masks (Covers NamesOf lmask beyond)
open ConLecheX86.Prove.F1.Apply (drop3)

namespace ConLecheX86.F2.Prove.F1.Gap.PaLSucc

/-- `pa_lsucc:` up to the mask of the operand. -/
def b0 : Program := ⸨prog|
pa_lsucc:
  movq 1072(%r14), %rax
  cmpq %rax, %rdi
  jae cl_decline
  pushq %rdi
  movq 1032(%r14), %r10
  cmpq %rax, %rsi
  jae cl_reject
  movl $-2147483648, %r9d
  cmpq $131072, %rsi
  jae pa_lsucc__lmask1
  movl 57741376(%r14,%rsi,4), %r9d⸩

/-- `pa_lsucc__lmask1:` the operand, the maker, the end up to the level's mask. -/
def b1 : Program := ⸨prog|
pa_lsucc__lmask1:
  movl %r9d, 4032(%r14)
  movl (%r10,%rsi,4), %edi
  testl %edi, %edi
  je cl_reject
  movq (%rsp), %rcx
  cmpl $0, (%r10,%rcx,4)
  jne cl_reject
  callq st_mk_lsucc
  popq %rcx
  movq 1032(%r14), %rdx
  movl %eax, (%rdx,%rcx,4)
  cmpq $131072, %rcx
  jae pa_lsucc__nomask
  movl 4032(%r14), %r8d
  movl %r8d, 57741376(%r14,%rcx,4)⸩

/-- `pa_lsucc__nomask:` the counter. -/
abbrev b2 : Program := halfLevel "pa_lsucc__nomask"

abbrev code : Program := b0 ++ b1 ++ b2

variable [XHost]

/-- **The contract of `pa_lsucc`**: `levelEntryF2` on a `succ` record. -/
abbrev paLSuccG (V : Tables2) : Contract (GArgs V LevelRec) := applyG V .level levelEntryF2 regs

inductive Cut | entry | mask1

def cuts (V : Tables2) (dg : Nat) (x : GArgs V LevelRec) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pa_lsucc" | .mask1 => "pa_lsucc__lmask1"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ Asked (paLSuccG V) (dg + 16) x t
    | .mask1 => fun s => Asked (paLSuccG V) (dg + 16) x t ∧ PushRegs x.ids.cap x.ids.lv.base t s ∧ t.regs.rdi.toBitVec.toNat < x.ids.cap ∧ t.regs.rsi.toBitVec.toNat < x.ids.cap ∧
        BitVec.setWidth 32 s.regs.r9.toBitVec = lmask x.ids.lvm t.regs.rsi.toBitVec.toNat
  mem
    | .entry => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ ((paLSuccG V).pre x t.noMem ∗ R))
    | .mask1 => fun _ => SepProp.Satisfies (PushMem dg x.img x.vi (GCells t.regs.r14.toBitVec x.ids x.g) R ra t)
  meas
    | .entry => fun _ => 1
    | .mask1 => fun _ => 0

theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dg : Nat) (hdg : dg + 16 < 2 ^ 64) (x : GArgs V LevelRec) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dg x R ra t).Region ((paLSuccG V).Outcome (dg + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hr, hdf, hkept, hA⟩ := hpre
  have hA' := hA
  obtain ⟨hal, ⟨hok, hvok, hdi, hrg⟩, ⟨hsa, hva, hia, hnam⟩, hstk⟩ := hA
  have hS := hsa.state
  have hLM := hnam.2
  have hcap := hok.cap
  have hll := hok.masks.llen
  have hsaved : Kraken.X64.SysV.SavedRegs t s := ⟨congrArg Reg64s.rbx hr, congrArg Reg64s.rbp hr, congrArg Reg64s.r12 hr, congrArg Reg64s.r13 hr, congrArg Reg64s.r14 hr, congrArg Reg64s.r15 hr⟩
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by rw [hr]; exact StackAt.pad hstk hdg
  generalize hT : (paLSuccG V).Outcome (dg + 16) x R ra t = T
  simp only [paLSuccG, applyG, IdCells, GCells, ConLecheX86.Prove.F1.Apply.MaskCells, ConLecheX86.Prove.F1.Apply.xmB, ConLecheX86.Prove.F1.Apply.lmB]
  rw [← hr] at hS hLM ⊢
  rw [grant_pad_call _ _ hdg]
  xstep 11
  all_goals try (
    xend
    subst hT
    first
      | exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.decline, by rw [hr], by rw [hr], hdf, hkept⟩, drop3 hm⟩
      | exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, by rw [hr], by rw [hr], hdf, hkept⟩, away4 hm⟩)
  ·
    rename_i a1 a2 a3
    xcut .mask1
    · exact ⟨hA', ⟨by rw [← hr], hsaved, hdf, hkept, by rw [← hr], by rw [← hr], rfl, rfl⟩, ult_cap hcap (hr ▸ a1), ult_cap hcap (hr ▸ a2), lmask_of_ge hll (hr ▸ a3)⟩
    · simp only [PushMem, IdCells, GCells, ConLecheX86.Prove.F1.Apply.MaskCells, ConLecheX86.Prove.F1.Apply.xmB, ConLecheX86.Prove.F1.Apply.lmB]
      rw [← hr]
      xsep hm
  · rename_i a1 a2 a3
    obtain ⟨h1, h2⟩ := lmask_of_lt hll a3
    have hlt : s.regs.rsi.toBitVec.toNat < 131072 := by rw [hll] at h1; exact h1
    refine ConLecheX86.F2.Prove.F1.Masks.mask_look 57741376 (S := s.regs.r14.toBitVec) (idx := s.regs.rsi.toBitVec) (vs := x.ids.lvm) (n := 2 ^ 17) (by xent) h1 hLM (by decide) (by lia) (fun hm1 ha1 => ?_)
    xrun hk
    xcut .mask1
    · refine ⟨hA', ⟨by rw [← hr], hsaved, hdf, hkept, by rw [← hr], by rw [← hr], rfl, rfl⟩, ult_cap hcap (hr ▸ a1), ult_cap hcap (hr ▸ a2), ?_⟩
      rw [← hr, ← h2]
    · simp only [PushMem, IdCells, GCells, ConLecheX86.Prove.F1.Apply.MaskCells, ConLecheX86.Prove.F1.Apply.xmB, ConLecheX86.Prove.F1.Apply.lmB]
      rw [← hr]
      xsep hm

theorem r_mask1 {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dg : Nat) (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets dg (Kraken.Labels.label! "st_mk_lsucc"))
    (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) (x : GArgs V LevelRec) {u : Nat} (hx : x.r = .succ u) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dg x R ra t).Region ((paLSuccG V).Outcome (dg + 16) x R ra t) .mask1 := by
  have hk2 : XInfixAt b2 (k + b0.length + b1.length) := infix_right_at (A := b0 ++ b1) hk (by rw [List.length_append]; lia)
  xenter hk
  obtain ⟨⟨hal, ⟨hok, hvok, hdi, hrg⟩, ⟨hsa, hva, hia, hnam⟩, hstk⟩, ⟨hsp, hsaved, hdf, hkept, esi, -, hax, hr10⟩, hi, hu, hr9⟩ := hpre
  have hS := hsa.state
  have hLv := hia.2.1
  have hcap := hok.cap
  have hlen := hok.lv.len
  have hsv := hsaved
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [hx] at hrg
  simp only [regs] at hrg
  have hw8 : WrOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact StackAt.pad hstk hdg
  have hr8 := RdOK.of_wr hw8
  have ju := idx_of_cap (a := s.regs.rsi.toBitVec) hcap (by rw [esi]; exact hu)
  have ji := idx_of_cap (a := t.regs.rdi.toBitVec) hcap hi
  have hu1 : s.regs.rsi.toBitVec.toNat < x.ids.cap := by rw [esi]; exact hu
  have hu' : s.regs.rsi.toBitVec.toNat < x.ids.lv.cells.length := by rw [esi]; exact Nat.lt_of_lt_of_le hu hlen
  have hi' : t.regs.rdi.toBitVec.toNat < x.ids.lv.cells.length := Nat.lt_of_lt_of_le hi hlen
  have hLv' : WrOK s.regs.r10.toBitVec (4 * x.ids.cap) := by rw [hr10]; exact hLv
  have hS' : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hS
  rw [← esi] at hrg hr9
  generalize hT : (paLSuccG V).Outcome (dg + 16) x R ra t = T
  show wpS _ _ _ _ (SepProp.Satisfies (PushMem dg x.img x.vi (GCells t.regs.r14.toBitVec x.ids x.g) R ra t))
  simp only [PushMem, IdCells, GCells, ConLecheX86.Prove.F1.Apply.MaskScr]
  rw [← h14, ← h15, ← hsp, ← hr10]
  xrun hk
  rotate_left 2
  · rename_i a3 a4
    rw [ju] at a3 ⊢
    rw [ji] at a4 ⊢
    rw [hdi] at a4
    have hne : x.ids.lv.cells.getD s.regs.rsi.toBitVec.toNat 0#32 ≠ 0#32 := by simpa using a3
    have hlk := hok.lv.look hne
    have hdu := hok.lvDec _ (hok.lv.look_mem hne)
    have hcv := hok.masks.lv.lmask hne
    rw [← hr9] at hcv
    xcallHe hmk with (⟨x.p.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkLSuccVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [show t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec - 8 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hacc => exact ⟨by rw [h14, h15]; exact hsa, by rw [h14]; exact hva, trivial⟩
    case hstk =>
      show StackAt dg (s.regs.rsp.toBitVec - 8)
      rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 16#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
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
        any_absorb (any_absorb (any_absorb (any_absorb hm')))⟩))
    case hret =>
      intro s' _
      show wpS (⸨prog| popq %rcx⸩ ++ tailLevel "pa_lsucc__nomask") _ _ _ _
      refine maker_back (end_level hgap hk2) (k := BitVec.setWidth 32 s.regs.r9.toBitVec) hdg (F := R) (T := (cuts V dg x R ra t).Tgt T 0) (fun st h => Or.inl (hT ▸ h)) hok hdi (hdi ▸ hi) a4 hsa hia hnam hal hstk hsp
        hsv hkept (fun h st' hm1 => ?_) ?_
      · simp only [callEntry, Reg64s.get64, Reg64s.set64] at hm1
        rw [zext_word] at hm1
        obtain ⟨lu, hlu⟩ := Option.isSome_iff_exists.1 hdu
        obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkLSucc2_spec hok.st.wf hlu hm1
        refine ⟨hX, by simp only [decs, hdec, Option.isSome_some], fun _ => ConLecheX86.F2.Prove.F1.Masks.covers_lsucc hok.st.wf hdu hm1 hcv, fun hf hn => ⟨_, _, renLine_level hf _, ?_⟩⟩
        rw [hx, ← hrg]
        exact entry_lsucc hn hlk hm1
      · rw [← hsp, ← h14]
        simp only [ConLecheX86.F2.Prove.F1.Gap.GCellsK, IdCells]
        rw [← hr10]
        xent
  all_goals
    xend
    subst hT
    refine Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, hdf, hkept⟩, away8 hm⟩

omit [XHost] in
theorem regs_succ {r : LevelRec} {t : MachineData} (h : regs r t) : ∃ u, r = .succ u := by
  cases r <;> first | exact ⟨_, rfl⟩ | exact h.elim

end ConLecheX86.F2.Prove.F1.Gap.PaLSucc
