import ConLecheX86.F2.Prove.F1.Gap.LevelMask
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Prove.F1.Gap.Steps
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F1.PaLIMax

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Apply (IdCells IdAcc any_absorb any_frame StackAt.call16 Kept.trans')
open ConLecheX86.F2.Prove.F1.Gap ConLecheX86.F2.Prove.F1.IdTail
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.PaLIMax (regs)
open ConLecheX86.F2.Prove.F1.Masks (Covers NamesOf lmask beyond)
open ConLecheX86.Prove.F1.Apply (drop3)

namespace ConLecheX86.F2.Prove.F1.Gap.PaLIMax

/-- `pa_limax:` up to the first operand's mask. -/
def b0 : Program := ⸨prog|
pa_limax:
  movq 1072(%r14), %rax
  cmpq %rax, %rdi
  jae cl_decline
  pushq %rdi
  movq 1032(%r14), %r10
  cmpq %rax, %rsi
  jae cl_reject
  movl $-2147483648, %r9d
  cmpq $131072, %rsi
  jae pa_limax__lmask1
  movl 57741376(%r14,%rsi,4), %r9d⸩

/-- `pa_limax__lmask1:` the first operand, up to the second's mask. -/
def b1 : Program := ⸨prog|
pa_limax__lmask1:
  movl %r9d, 4032(%r14)
  movl (%r10,%rsi,4), %edi
  testl %edi, %edi
  je cl_reject
  cmpq %rax, %rdx
  jae cl_reject
  movl $-2147483648, %r9d
  cmpq $131072, %rdx
  jae pa_limax__lmask2
  movl 57741376(%r14,%rdx,4), %r9d⸩

/-- `pa_limax__lmask2:` the second operand, the maker, the end up to the level's mask. -/
def b2 : Program := ⸨prog|
pa_limax__lmask2:
  orl %r9d, 4032(%r14)
  movl (%r10,%rdx,4), %esi
  testl %esi, %esi
  je cl_reject
  movq (%rsp), %rcx
  cmpl $0, (%r10,%rcx,4)
  jne cl_reject
  callq st_mk_limax
  popq %rcx
  movq 1032(%r14), %rdx
  movl %eax, (%rdx,%rcx,4)
  cmpq $131072, %rcx
  jae pa_limax__nomask
  movl 4032(%r14), %r8d
  movl %r8d, 57741376(%r14,%rcx,4)⸩

/-- `pa_limax__nomask:` the counter. -/
abbrev b3 : Program := halfLevel "pa_limax__nomask"

abbrev code : Program := b0 ++ b1 ++ b2 ++ b3

variable [XHost]

/-- **The contract of `pa_limax`**: `levelEntryF2` on a `imax` record. -/
abbrev paLIMaxG (V : Tables2) : Contract (GArgs V LevelRec) := applyG V .level levelEntryF2 regs

inductive Cut | entry | mask1 | mask2

def cuts (V : Tables2) (dg : Nat) (x : GArgs V LevelRec) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pa_limax" | .mask1 => "pa_limax__lmask1" | .mask2 => "pa_limax__lmask2"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ Asked (paLIMaxG V) (dg + 16) x t
    | .mask1 => fun s => Asked (paLIMaxG V) (dg + 16) x t ∧ PushRegs x.ids.cap x.ids.lv.base t s ∧ t.regs.rdi.toBitVec.toNat < x.ids.cap ∧ t.regs.rsi.toBitVec.toNat < x.ids.cap ∧
        BitVec.setWidth 32 s.regs.r9.toBitVec = lmask x.ids.lvm t.regs.rsi.toBitVec.toNat
    | .mask2 => fun s => Asked (paLIMaxG V) (dg + 16) x t ∧ PushRegs x.ids.cap x.ids.lv.base t s ∧ t.regs.rdi.toBitVec.toNat < x.ids.cap ∧ t.regs.rdx.toBitVec.toNat < x.ids.cap ∧
        BitVec.setWidth 32 s.regs.r9.toBitVec = lmask x.ids.lvm t.regs.rdx.toBitVec.toNat ∧ x.ids.lv.cells.getD t.regs.rsi.toBitVec.toNat 0#32 ≠ 0#32 ∧
          s.regs.rdi.toBitVec = BitVec.setWidth 64 (x.ids.lv.cells.getD t.regs.rsi.toBitVec.toNat 0#32)
  mem
    | .entry => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ ((paLIMaxG V).pre x t.noMem ∗ R))
    | .mask1 => fun _ => SepProp.Satisfies (PushMem dg x.img x.vi (GCells t.regs.r14.toBitVec x.ids x.g) R ra t)
    | .mask2 => fun _ => SepProp.Satisfies (PushMem dg x.img x.vi (GCellsK t.regs.r14.toBitVec x.ids x.g (lmask x.ids.lvm t.regs.rsi.toBitVec.toNat)) R ra t)
  meas
    | .entry => fun _ => 2
    | .mask1 => fun _ => 1
    | .mask2 => fun _ => 0

theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dg : Nat) (hdg : dg + 16 < 2 ^ 64) (x : GArgs V LevelRec) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dg x R ra t).Region ((paLIMaxG V).Outcome (dg + 16) x R ra t) .entry := by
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
  generalize hT : (paLIMaxG V).Outcome (dg + 16) x R ra t = T
  simp only [paLIMaxG, applyG, IdCells, GCells, ConLecheX86.Prove.F1.Apply.MaskCells, ConLecheX86.Prove.F1.Apply.xmB, ConLecheX86.Prove.F1.Apply.lmB]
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

theorem r_mask1 {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dg : Nat) (hdg : dg + 16 < 2 ^ 64) (x : GArgs V LevelRec) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dg x R ra t).Region ((paLIMaxG V).Outcome (dg + 16) x R ra t) .mask1 := by
  xenter hk
  obtain ⟨hA, ⟨hsp, hsaved, hdf, hkept, esi, edx, hax, hr10⟩, hi, hu, hr9⟩ := hpre
  have hA' := hA
  obtain ⟨hal, ⟨hok, hvok, hdi, hrg⟩, ⟨hsa, hva, hia, hnam⟩, hstk⟩ := hA
  have hS := hsa.state
  have hLv := hia.2.1
  have hLM := hnam.2
  have hcap := hok.cap
  have hlen := hok.lv.len
  have hll := hok.masks.llen
  have hsv := hsaved
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hw8 : WrOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact StackAt.pad hstk hdg
  have hr8 := RdOK.of_wr hw8
  have hLv' : WrOK s.regs.r10.toBitVec (4 * x.ids.cap) := by rw [hr10]; exact hLv
  have hS' : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hS
  have ji := idx_of_cap (a := t.regs.rdi.toBitVec) hcap hi
  have hi' : t.regs.rdi.toBitVec.toNat < x.ids.lv.cells.length := Nat.lt_of_lt_of_le hi hlen
  have ju := idx_of_cap (a := s.regs.rsi.toBitVec) hcap (by rw [esi]; exact hu)
  have hu1 : s.regs.rsi.toBitVec.toNat < x.ids.cap := by rw [esi]; exact hu
  have hu' : s.regs.rsi.toBitVec.toNat < x.ids.lv.cells.length := by rw [esi]; exact Nat.lt_of_lt_of_le hu hlen
  generalize hT : (paLIMaxG V).Outcome (dg + 16) x R ra t = T
  show wpS _ _ _ _ (SepProp.Satisfies (PushMem dg x.img x.vi (GCells t.regs.r14.toBitVec x.ids x.g) R ra t))
  simp only [PushMem, IdCells, GCells, ConLecheX86.Prove.F1.Apply.MaskScr, ConLecheX86.Prove.F1.Apply.MaskCells, ConLecheX86.Prove.F1.Apply.xmB, ConLecheX86.Prove.F1.Apply.lmB]
  rw [← h14] at hLM
  rw [← h14, ← h15, ← hsp, ← hr10]
  xstep 10
  · xend
    subst hT
    exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, hdf, hkept⟩, away8 hm⟩
  · xend
    subst hT
    exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, hdf, hkept⟩, away8 hm⟩
  ·
    rename_i a1 a2 a3
    rw [ju] at a1
    rw [hax] at a2
    xcut .mask2
    · exact ⟨hA', ⟨hsp, hsv, hdf, hkept, esi, edx, hax, hr10⟩, hi, by rw [← edx]; exact ult_cap hcap a2, by rw [← edx]; exact lmask_of_ge hll a3, by rw [← esi]; simpa using a1, by rw [← esi, ← ju]⟩
    · simp only [PushMem, IdCells, GCellsK, ConLecheX86.Prove.F1.Apply.MaskCells, ConLecheX86.Prove.F1.Apply.xmB, ConLecheX86.Prove.F1.Apply.lmB]
      rw [← hr9, ← h14, ← h15, ← hsp, ← hr10]
      xsep hm
  · rename_i a1 a2 a3
    rw [ju] at a1
    rw [hax] at a2
    obtain ⟨h1, h2⟩ := lmask_of_lt hll a3
    have hlt : s.regs.rdx.toBitVec.toNat < 131072 := by rw [hll] at h1; exact h1
    refine ConLecheX86.F2.Prove.F1.Masks.mask_look 57741376 (S := s.regs.r14.toBitVec) (idx := s.regs.rdx.toBitVec) (vs := x.ids.lvm) (n := 2 ^ 17) (by xent) h1 hLM (by decide) (by lia) (fun hm1 ha1 => ?_)
    xrun hk
    xcut .mask2
    · exact ⟨hA', ⟨hsp, hsv, hdf, hkept, esi, edx, hax, hr10⟩, hi, by rw [← edx]; exact ult_cap hcap a2, by rw [← edx, ← h2], by rw [← esi]; simpa using a1, by rw [← esi, ← ju]⟩
    · simp only [PushMem, IdCells, GCellsK, ConLecheX86.Prove.F1.Apply.MaskCells, ConLecheX86.Prove.F1.Apply.xmB, ConLecheX86.Prove.F1.Apply.lmB]
      rw [← hr9, ← h14, ← h15, ← hsp, ← hr10]
      xsep hm

theorem r_mask2 {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dg : Nat) (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkLIMaxVC V).Meets dg (Kraken.Labels.label! "st_mk_limax"))
    (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) (x : GArgs V LevelRec) {u v : Nat} (hx : x.r = .imax u v) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dg x R ra t).Region ((paLIMaxG V).Outcome (dg + 16) x R ra t) .mask2 := by
  have hk2 : XInfixAt b3 (k + b0.length + b1.length + b2.length) := infix_right_at (A := b0 ++ b1 ++ b2) hk (by simp only [List.length_append]; lia)
  xenter hk
  obtain ⟨⟨hal, ⟨hok, hvok, hdi, hrg⟩, ⟨hsa, hva, hia, hnam⟩, hstk⟩, ⟨hsp, hsaved, hdf, hkept, esi, edx, hax, hr10⟩, hi, hv, hr9, hne, erdi⟩ := hpre
  have hS := hsa.state
  have hLv := hia.2.1
  have hLM := hnam.2
  have hcap := hok.cap
  have hlen := hok.lv.len
  have hll := hok.masks.llen
  have hsv := hsaved
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hw8 : WrOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact StackAt.pad hstk hdg
  have hr8 := RdOK.of_wr hw8
  have hLv' : WrOK s.regs.r10.toBitVec (4 * x.ids.cap) := by rw [hr10]; exact hLv
  have hS' : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hS
  have ji := idx_of_cap (a := t.regs.rdi.toBitVec) hcap hi
  have hi' : t.regs.rdi.toBitVec.toNat < x.ids.lv.cells.length := Nat.lt_of_lt_of_le hi hlen
  rw [hx] at hrg
  simp only [regs] at hrg
  have jv := idx_of_cap (a := s.regs.rdx.toBitVec) hcap (by rw [edx]; exact hv)
  have hv1 : s.regs.rdx.toBitVec.toNat < x.ids.cap := by rw [edx]; exact hv
  have hv' : s.regs.rdx.toBitVec.toNat < x.ids.lv.cells.length := by rw [edx]; exact Nat.lt_of_lt_of_le hv hlen
  generalize hT : (paLIMaxG V).Outcome (dg + 16) x R ra t = T
  show wpS _ _ _ _ (SepProp.Satisfies (PushMem dg x.img x.vi (GCellsK t.regs.r14.toBitVec x.ids x.g (lmask x.ids.lvm t.regs.rsi.toBitVec.toNat)) R ra t))
  simp only [PushMem, IdCells, GCellsK]
  rw [← h14, ← h15, ← hsp, ← hr10]
  xrun hk
  rotate_left 2
  · rename_i a3 a4
    rw [jv] at a3 ⊢
    rw [ji] at a4 ⊢
    rw [hdi] at a4
    rw [edx] at a3 ⊢
    have hlk := hok.lv.look hne
    have hdu := hok.lvDec _ (hok.lv.look_mem hne)
    have hne2 : x.ids.lv.cells.getD t.regs.rdx.toBitVec.toNat 0#32 ≠ 0#32 := by simpa using a3
    have hlk2 := hok.lv.look hne2
    have hdv := hok.lvDec _ (hok.lv.look_mem hne2)
    have hcu := hok.masks.lv.lmask hne
    have hcv := hok.masks.lv.lmask hne2
    rw [← hr9] at hcv
    xcallHe hmk with (⟨x.p.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkLIMaxVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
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
      rw [erdi, zext_word, zext_word]
      exact ⟨hdu, hdv⟩
    case hend =>
      intro ra' a' s' hends hm'
      subst hT
      exact Runs.done (Or.inl (Or.inr ⟨⟨Or.inr (Or.inr hends.1), hends.2.2.1.trans h14, hends.2.2.2.1.trans h15, hends.2.2.2.2.1, Kept.trans' hkept hends.2.2.2.2.2⟩,
        any_absorb (any_absorb (any_absorb (any_absorb hm')))⟩))
    case hret =>
      intro s' _
      show wpS (⸨prog| popq %rcx⸩ ++ tailLevel "pa_limax__nomask") _ _ _ _
      refine maker_back (end_level hgap hk2) (k := lmask x.ids.lvm t.regs.rsi.toBitVec.toNat ||| BitVec.setWidth 32 s.regs.r9.toBitVec) hdg (F := R) (T := (cuts V dg x R ra t).Tgt T 0)
        (fun st h => Or.inl (hT ▸ h)) hok hdi (hdi ▸ hi) a4 hsa hia hnam hal hstk hsp hsv hkept (fun h st' hm1 => ?_) ?_
      · simp only [callEntry, Reg64s.get64, Reg64s.set64] at hm1
        rw [erdi, zext_word, zext_word] at hm1
        obtain ⟨lu, hlu⟩ := Option.isSome_iff_exists.1 hdu
        obtain ⟨lv, hlv⟩ := Option.isSome_iff_exists.1 hdv
        obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkLIMax2_spec hok.st.wf hlu hlv hm1
        refine ⟨hX, by simp only [decs, hdec, Option.isSome_some], fun _ => ConLecheX86.F2.Prove.F1.Masks.covers_limax hok.st.wf hdu hdv hm1 hcu hcv, fun hf hn => ⟨_, _, renLine_level hf _, ?_⟩⟩
        rw [hx, ← hrg.1, ← hrg.2]
        exact entry_limax hn hlk hlk2 hm1
      · rw [← hsp, ← h14]
        simp only [ConLecheX86.F2.Prove.F1.Gap.GCellsK, IdCells]
        rw [← hr10]
        xent
  all_goals
    xend
    subst hT
    exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, hdf, hkept⟩, away8 hm⟩

omit [XHost] in
theorem regs_imax {r : LevelRec} {t : MachineData} (h : regs r t) : ∃ u v, r = .imax u v := by
  cases r <;> first | exact ⟨_, _, rfl⟩ | exact h.elim

end ConLecheX86.F2.Prove.F1.Gap.PaLIMax
