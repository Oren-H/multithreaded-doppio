import ConLecheX86.F2.Prove.F1.Gap.LevelMask
import ConLecheX86.F2.Prove.F1.Gap.MaskLive
import ConLecheX86.F2.Prove.F1.MaskTab
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Prove.F1.Gap.Steps
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F1.PaLParam

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Apply (IdCells IdAcc any_absorb any_frame StackAt.call16 Kept.trans')
open ConLecheX86.F2.Prove.F1.Gap ConLecheX86.F2.Prove.F1.IdTail
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.PaLParam (regs)
open ConLecheX86.F2.Prove.F1.Masks (NTab Covers NamesOf beyond bitsOf TabCells tab_key tab_bit tab_ok tab_put_key tab_put_bit tab_wok hash_lt step_place)
open ConLecheX86.Prove.F1.Apply (drop3)

namespace ConLecheX86.F2.Prove.F1.Gap.PaLParam

/-- `pa_lparam:` the two ids, the name's hash. -/
def b0 : Program := ⸨prog|
pa_lparam:
  movq 1072(%r14), %rax
  cmpq %rax, %rdi
  jae cl_decline
  pushq %rdi
  movq 1032(%r14), %r10
  movq 1024(%r14), %r11
  cmpq %rax, %rsi
  jae cl_reject
  movl (%r11,%rsi,4), %edi
  testl %edi, %edi
  je cl_reject
  movq (%rsp), %rcx
  cmpl $0, (%r10,%rcx,4)
  jne cl_reject
  imull $-1640531535, %edi, %ecx
  shrl $24, %ecx⸩

/-- `pa_lparam__look:` the look for the name's place. -/
def b1 : Program := ⸨prog|
pa_lparam__look:
  movl 3133440(%r14,%rcx,8), %r8d
  testl %r8d, %r8d
  je pa_lparam__none
  cmpl %edi, %r8d
  je pa_lparam__found
  addl $1, %ecx
  andl $255, %ecx
  jmp pa_lparam__look⸩

/-- `pa_lparam__none:` a new name: the next number's bits, if there is one. -/
def b2 : Program := ⸨prog|
pa_lparam__none:
  movl %ecx, %r10d
  movl $-2147483648, %r9d
  movl 4036(%r14), %ecx
  cmpl $79, %ecx
  jae pa_lparam__has
  addl $1, 4036(%r14)
  movl $1, %r9d
  cmpl $15, %ecx
  jb pa_lparam__one
  subl $15, %ecx
  movl %ecx, %r8d
  shrl $3, %r8d
  andl $7, %ecx
  addl $23, %ecx
  shlq %cl, %r9
  leal 15(%r8), %ecx
  movl $1, %r8d
  shlq %cl, %r8
  orl %r8d, %r9d
  jmp pa_lparam__put⸩

/-- `pa_lparam__one:` one of the first fifteen. -/
def b3 : Program := ⸨prog|
pa_lparam__one:
  shlq %cl, %r9⸩

/-- `pa_lparam__put:` the name takes its place. -/
def b4 : Program := ⸨prog|
pa_lparam__put:
  movl %edi, 3133440(%r14,%r10,8)
  movl %r9d, 3133444(%r14,%r10,8)
  jmp pa_lparam__has⸩

/-- `pa_lparam__found:` its bits. -/
def b5 : Program := ⸨prog|
pa_lparam__found:
  movl 3133444(%r14,%rcx,8), %r9d⸩

/-- `pa_lparam__has:` the maker, the end up to the level's mask. -/
def b6 : Program := ⸨prog|
pa_lparam__has:
  movl %r9d, 4032(%r14)
  callq st_mk_lparam
  popq %rcx
  movq 1032(%r14), %rdx
  movl %eax, (%rdx,%rcx,4)
  cmpq $131072, %rcx
  jae pa_lparam__nomask
  movl 4032(%r14), %r8d
  movl %r8d, 57741376(%r14,%rcx,4)⸩

/-- `pa_lparam__nomask:` the counter. -/
abbrev b7 : Program := halfLevel "pa_lparam__nomask"

abbrev code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7

variable [XHost]

/-- **The contract of `pa_lparam`**: `levelEntryF2` on a `param` record. -/
abbrev paLParamG (V : Tables2) : Contract (GArgs V LevelRec) := applyG V .level levelEntryF2 regs

omit [XHost] in
set_option maxRecDepth 8000 in
/-- The bits of one of the first fifteen numbers, as the shift makes them. -/
theorem bits_one : ∀ n, n < 15 → BitVec.setWidth 32 (1#64 <<< ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.ofNat 32 n))).toNat &&& 63)) = bitsOf n := by decide

omit [XHost] in
set_option maxRecDepth 8000 in
/-- The bits of the others: the place in the page, the page. -/
theorem bits_two : ∀ n, n < 79 → 15 ≤ n →
    (BitVec.setWidth 32 (1#64 <<< ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 ((BitVec.ofNat 32 n - 15#32 &&& 7#32) + 23#32))).toNat &&& 63)) |||
      BitVec.setWidth 32 (1#64 <<< ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 ((BitVec.ofNat 32 n - 15#32) >>> 3) + 15#64)))).toNat &&& 63))) = bitsOf n := by
  decide

/-- A store's fact before the next step. -/
theorem wpS_given {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} {M : DataMem → Prop}
    (hw : X86WP.MemWr (Satisfies P) a w v M) (k : X86WP.MemWr (Satisfies P) a w v M → X86WP.wpS p Q E s (Satisfies P)) : X86WP.wpS p Q E s (Satisfies P) := k hw

omit [XHost] in
/-- The image with another names' table. -/
abbrev tabbed (ids : ConLecheX86.Prove.F1.Apply.IdImg) (tb : NTab) : ConLecheX86.Prove.F1.Apply.IdImg := { ids with tab := tb }

inductive Cut | entry | look | put (c : Nat) | has (tb : NTab) (m : BitVec 32)

/-- What the entry has asked: the line's id is free and below the capacity, the name `w` is bound. -/
structure Held {V : Tables2} (dg : Nat) (x : GArgs V LevelRec) (w : BitVec 32) (t s : MachineData) : Prop where
  ask : Asked (paLParamG V) (dg + 16) x t
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64
  saved : Kraken.X64.SysV.SavedRegs t s
  df : s.df = false
  kept : Kept t s
  rdi : s.regs.rdi.toBitVec = BitVec.setWidth 64 w
  below : x.i < x.ids.cap
  free : x.ids.lv.cells.getD x.i 0#32 = 0#32
  word : w = x.ids.nm.cells.getD t.regs.rsi.toBitVec.toNat 0#32
  ne : w ≠ 0#32

theorem Held.next {V : Tables2} {dg : Nat} {x : GArgs V LevelRec} {w : BitVec 32} {t s s' : MachineData} (h : Held dg x w t s) (e1 : s'.regs.rsp = s.regs.rsp) (e2 : s'.regs.rbx = s.regs.rbx)
    (e3 : s'.regs.rbp = s.regs.rbp) (e4 : s'.regs.r12 = s.regs.r12) (e5 : s'.regs.r13 = s.regs.r13) (e6 : s'.regs.r14 = s.regs.r14) (e7 : s'.regs.r15 = s.regs.r15) (_ : True = True)
    (hdf : s'.df = false) (hdi : s'.regs.rdi.toBitVec = BitVec.setWidth 64 w) : Held dg x w t s' :=
  have ⟨a1, a2, a3, a4, a5, a6⟩ := h.saved
  ⟨h.ask, by rw [e1]; exact h.rsp, ⟨e2.trans a1, e3.trans a2, e4.trans a3, e5.trans a4, e6.trans a5, e7.trans a6⟩, hdf, Kept.intro, hdi, h.below, h.free, h.word, h.ne⟩

/-- The cut table; `z`: an empty place of the names' table. -/
def cuts (V : Tables2) (dg : Nat) (x : GArgs V LevelRec) (R : SepProp) (ra : Int64) (t : MachineData) (z : Nat) : Cuts Cut where
  lab | .entry => "pa_lparam" | .look => "pa_lparam__look" | .put _ => "pa_lparam__put" | .has .. => "pa_lparam__has"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ Asked (paLParamG V) (dg + 16) x t
    | .look => fun s => ∃ w, Held dg x w t s ∧ s.regs.rcx.toBitVec.toNat < 256
    | .put c => fun s => ∃ w, Held dg x w t s ∧ c < 256 ∧ s.regs.r10.toBitVec.toNat = c ∧ x.ids.tab.key c = 0#32 ∧ x.ids.tab.n < 79 ∧ BitVec.setWidth 32 s.regs.r9.toBitVec = bitsOf x.ids.tab.n
    | .has tb m => fun s => ∃ w, Held dg x w t s ∧ tb.OK ∧ x.ids.tab.Le tb ∧ BitVec.setWidth 32 s.regs.r9.toBitVec = m ∧ Covers tb m (· = w.toNat)
  mem
    | .entry => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ ((paLParamG V).pre x t.noMem ∗ R))
    | .look => fun _ => SepProp.Satisfies (PushMem dg x.img x.vi (GCells t.regs.r14.toBitVec x.ids x.g) R ra t)
    | .put _ => fun _ => SepProp.Satisfies (PushMem dg x.img x.vi (GCells t.regs.r14.toBitVec (tabbed x.ids ⟨x.ids.tab.keys, x.ids.tab.bits, x.ids.tab.n + 1⟩) x.g) R ra t)
    | .has tb _ => fun _ => SepProp.Satisfies (PushMem dg x.img x.vi (GCells t.regs.r14.toBitVec (tabbed x.ids tb) x.g) R ra t)
  meas
    | .entry => fun _ => 1000
    | .look => fun s => 2 + (z + 256 - s.regs.rcx.toBitVec.toNat) % 256
    | .put _ => fun _ => 1
    | .has .. => fun _ => 0

theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dg : Nat) (hdg : dg + 16 < 2 ^ 64) (x : GArgs V LevelRec) (R : SepProp) (ra : Int64) (t : MachineData) (z : Nat) :
    (cuts V dg x R ra t z).Region ((paLParamG V).Outcome (dg + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hr, hdf, hkept, hA⟩ := hpre
  have hA' := hA
  obtain ⟨hal, ⟨hok, hvok, hdi, hrg⟩, ⟨hsa, hva, hia, hnam⟩, hstk⟩ := hA
  have hS := hsa.state
  have hcap := hok.cap
  have hNm := hia.1
  have hLv := hia.2.1
  have hlen := hok.lv.len
  have hlen1 := hok.nm.len
  have hsaved : Kraken.X64.SysV.SavedRegs t s := ⟨congrArg Reg64s.rbx hr, congrArg Reg64s.rbp hr, congrArg Reg64s.r12 hr, congrArg Reg64s.r13 hr, congrArg Reg64s.r14 hr, congrArg Reg64s.r15 hr⟩
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by rw [hr]; exact StackAt.pad hstk hdg
  have hr8 := RdOK.of_wr hw8
  generalize hT : (paLParamG V).Outcome (dg + 16) x R ra t = T
  simp only [paLParamG, applyG, IdCells, GCells]
  rw [← hr] at hS hdi ⊢
  rw [grant_pad_call _ _ hdg]
  xrun hk
  rotate_left 2
  · rename_i a1 a2
    have hi : s.regs.rdi.toBitVec.toNat < x.ids.lv.cells.length := Nat.lt_of_lt_of_le (ult_cap hcap a1) hlen
    have hi1 := ult_cap hcap a1
    have hu1 := ult_cap hcap a2
    have hu : s.regs.rsi.toBitVec.toNat < x.ids.nm.cells.length := Nat.lt_of_lt_of_le hu1 hlen1
    have ju := idx_of_cap (a := s.regs.rsi.toBitVec) hcap hu1
    have ji := idx_of_cap (a := s.regs.rdi.toBitVec) hcap (ult_cap hcap a1)
    xrun hk
    rotate_left 2
    · have a3 := ‹(x.ids.nm.cells.getD ((s.regs.rsi.toBitVec * 4#64).toNat / 4) 0#32 == 0#32) = false›
      have a4 := ‹x.ids.lv.cells.getD ((s.regs.rdi.toBitVec * 4#64).toNat / 4) 0#32 = 0#32›
      rw [ju] at a3 ⊢
      rw [ji, hdi] at a4
      xcut .look
      · refine ⟨_, ⟨hA', by rw [← hr], hsaved, hdf, hkept, rfl, by rw [← hdi]; exact ult_cap hcap a1, a4, by rw [← hr], by simpa using a3⟩, hash_lt _⟩
      · simp only [PushMem, IdCells, GCells]
        rw [← hr]
        xsep hm
      · show 2 + _ % 256 < 1000
        lia
    all_goals
      xend
      subst hT
      exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, by rw [hr], by rw [hr], hdf, hkept⟩, away4 hm⟩
  all_goals
    xend
    subst hT
    first
      | exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.decline, by rw [hr], by rw [hr], hdf, hkept⟩, drop3 hm⟩
      | exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, by rw [hr], by rw [hr], hdf, hkept⟩, away4 hm⟩

/-- **The look.** -/
theorem r_look {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dg : Nat) (x : GArgs V LevelRec) (R : SepProp) (ra : Int64) (t : MachineData) (z : Nat) (hz : z < 256) (hz0 : x.ids.tab.key z = 0#32) :
    (cuts V dg x R ra t z).Region ((paLParamG V).Outcome (dg + 16) x R ra t) .look := by
  xenter hk
  obtain ⟨w, hH, hc⟩ := hpre
  have hsv := hH.saved
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsv
  obtain ⟨hal, ⟨hok, hvok, hdi, hrg⟩, ⟨hsa, hva, hia, hnam⟩, hstk⟩ := id hH.ask
  have hS := hsa.state
  have hTok := hok.masks.tab
  have hTR : WrOK (s.regs.r14.toBitVec + 3133440#64) 2048 := by rw [h14]; exact hnam.1
  have hn79 := hTok.nle
  rw [← h14] at hS
  show wpS _ _ _ _ (SepProp.Satisfies (PushMem dg x.img x.vi (GCells t.regs.r14.toBitVec x.ids x.g) R ra t))
  have hP : ∃ G, PushMem dg x.img x.vi (GCells t.regs.r14.toBitVec x.ids x.g) R ra t ⊢ TabCells s.regs.r14.toBitVec x.ids.tab ∗ G := by
    simp only [PushMem, IdCells, GCells, ConLecheX86.Prove.F1.Apply.MaskCells, ConLecheX86.Prove.F1.Apply.xmB, ConLecheX86.Prove.F1.Apply.lmB, TabCells]
    rw [← h14]
    exact ⟨_, by xent⟩
  obtain ⟨G, hG⟩ := hP
  have m1 := tab_key hTok hG hc
  have M2 : Unit → _ := fun _ => tab_bit hTok hG hc
  obtain ⟨k1, k2⟩ := tab_ok (RdOK.of_wr hTR) hc
  have K2 : Unit → _ := fun _ => k2
  clear k2
  simp only [PushMem, IdCells, GCells, ConLecheX86.Prove.F1.Apply.MaskCells, ConLecheX86.Prove.F1.Apply.xmB, ConLecheX86.Prove.F1.Apply.lmB] at m1 M2 ⊢
  rw [← h14] at m1 M2 ⊢
  xstep 2
  clear m1 k1
  xstep 2
  ·
    rename_i h0
    clear M2 K2
    have h0' : x.ids.tab.key s.regs.rcx.toBitVec.toNat = 0#32 := by simpa using h0
    have hnn : (BitVec.ofNat 32 x.ids.tab.n).toNat = x.ids.tab.n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    have hcsw : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = s.regs.rcx.toBitVec.toNat := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; lia
    xrun hk
    ·
      rename_i h79
      xcut (.has x.ids.tab beyond)
      · exact ⟨w, hH.next rfl rfl rfl rfl rfl rfl rfl rfl hH.df hH.rdi, hTok, .refl _, rfl, .beyond _ _⟩
      · simp only [PushMem, IdCells, GCells, ConLecheX86.Prove.F1.Apply.MaskCells, ConLecheX86.Prove.F1.Apply.xmB, ConLecheX86.Prove.F1.Apply.lmB]
        rw [← h14]
        xsep hm
      · show 0 < 2 + _
        lia
    ·
      have h79 := ‹(BitVec.ofNat 32 x.ids.tab.n).ult 79#32 = true›
      have h15 := ‹(BitVec.ofNat 32 x.ids.tab.n).ult 15#32 = false›
      simp only [BitVec.ult, hnn, decide_eq_true_eq, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h79 h15
      xcut (.put s.regs.rcx.toBitVec.toNat)
      · exact ⟨w, hH.next rfl rfl rfl rfl rfl rfl rfl rfl hH.df hH.rdi, hc, hcsw, h0', by lia, bits_two _ (by lia) (by lia)⟩
      · simp only [PushMem, IdCells, GCells, ConLecheX86.Prove.F1.Apply.MaskCells, ConLecheX86.Prove.F1.Apply.xmB, ConLecheX86.Prove.F1.Apply.lmB]
        rw [← h14, show BitVec.ofNat 32 (x.ids.tab.n + 1) = BitVec.ofNat 32 x.ids.tab.n + 1#32 from BitVec.ofNat_add ..]
        xsep hm
      · show 1 < 2 + _
        lia
    ·
      have h79 := ‹(BitVec.ofNat 32 x.ids.tab.n).ult 79#32 = true›
      have h15 := ‹(BitVec.ofNat 32 x.ids.tab.n).ult 15#32 = true›
      simp only [BitVec.ult, hnn, decide_eq_true_eq, BitVec.toNat_ofNat] at h79 h15
      xcut (.put s.regs.rcx.toBitVec.toNat)
      · exact ⟨w, hH.next rfl rfl rfl rfl rfl rfl rfl rfl hH.df hH.rdi, hc, hcsw, h0', by lia, bits_one _ (by lia)⟩
      · simp only [PushMem, IdCells, GCells, ConLecheX86.Prove.F1.Apply.MaskCells, ConLecheX86.Prove.F1.Apply.xmB, ConLecheX86.Prove.F1.Apply.lmB]
        rw [← h14, show BitVec.ofNat 32 (x.ids.tab.n + 1) = BitVec.ofNat 32 x.ids.tab.n + 1#32 from BitVec.ofNat_add ..]
        xsep hm
      · show 1 < 2 + _
        lia
  · rename_i h0
    have hkne : x.ids.tab.key s.regs.rcx.toBitVec.toNat ≠ 0#32 := by simpa using h0
    have hsw : BitVec.setWidth 32 s.regs.rdi.toBitVec = w := by rw [hH.rdi]; exact BitVec.setWidth_setWidth_of_le _ (by decide)
    xstep 2
    ·
      rename_i he
      have m2 := M2 ()
      have k2 := K2 ()
      clear M2 K2
      xrun hk
      xcut (.has x.ids.tab (x.ids.tab.bit s.regs.rcx.toBitVec.toNat))
      · refine ⟨w, hH.next rfl rfl rfl rfl rfl rfl rfl rfl hH.df hH.rdi, hTok, .refl _, rfl, .found ⟨hkne, by rw [he, hsw]⟩⟩
      · simp only [PushMem, IdCells, GCells, ConLecheX86.Prove.F1.Apply.MaskCells, ConLecheX86.Prove.F1.Apply.xmB, ConLecheX86.Prove.F1.Apply.lmB]
        rw [← h14]
        xsep hm
      · show 0 < 2 + _
        lia
    · clear M2 K2
      xrun hk
      have hcz : s.regs.rcx.toBitVec.toNat ≠ z := fun e => hkne (by rw [e]; exact hz0)
      xcut .look
      · exact ⟨w, hH.next rfl rfl rfl rfl rfl rfl rfl rfl hH.df hH.rdi, by rw [step_place]; exact Nat.mod_lt _ (by decide)⟩
      · simp only [PushMem, IdCells, GCells, ConLecheX86.Prove.F1.Apply.MaskCells, ConLecheX86.Prove.F1.Apply.xmB, ConLecheX86.Prove.F1.Apply.lmB]
        rw [← h14]
        xsep hm
      · show 2 + _ % 256 < 2 + _ % 256
        rw [step_place]; lia

/-- **The name takes the empty place.** -/
theorem r_put {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dg : Nat) (x : GArgs V LevelRec) (R : SepProp) (ra : Int64) (t : MachineData) (z c : Nat) :
    (cuts V dg x R ra t z).Region ((paLParamG V).Outcome (dg + 16) x R ra t) (.put c) := by
  xenter hk
  obtain ⟨w, hH, hc, hr10, hk0, hn79, hr9⟩ := hpre
  have hsv := hH.saved
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsv
  obtain ⟨hal, ⟨hok, hvok, hdi, hrg⟩, ⟨hsa, hva, hia, hnam⟩, hstk⟩ := id hH.ask
  have hTok := hok.masks.tab
  have hTR : WrOK (s.regs.r14.toBitVec + 3133440#64) 2048 := by rw [h14]; exact hnam.1
  have hsw : BitVec.setWidth 32 s.regs.rdi.toBitVec = w := by rw [hH.rdi]; exact BitVec.setWidth_setWidth_of_le _ (by decide)
  have hc' : s.regs.r10.toBitVec.toNat < 256 := by rw [hr10]; exact hc
  obtain ⟨k1, k2⟩ := tab_wok hTR hc'
  have K2 : Unit → _ := fun _ => k2
  clear k2
  show wpS _ _ _ _ (SepProp.Satisfies (PushMem dg x.img x.vi (GCells t.regs.r14.toBitVec (tabbed x.ids ⟨x.ids.tab.keys, x.ids.tab.bits, x.ids.tab.n + 1⟩) x.g) R ra t))
  simp only [PushMem, IdCells, GCells, ConLecheX86.Prove.F1.Apply.MaskCells, ConLecheX86.Prove.F1.Apply.xmB, ConLecheX86.Prove.F1.Apply.lmB]
  rw [← h14]
  xstep 1
  refine wpS_given (tab_put_key (S := s.regs.r14.toBitVec) (c := s.regs.r10.toBitVec) (ks := x.ids.tab.keys) (bs := x.ids.tab.bits) hTok.klen hTok.blen (by xent) hc' (BitVec.setWidth 32 s.regs.rdi.toBitVec)) (fun w0 => ?_)
  xstep 1
  clear w0 k1
  have k2 := K2 ()
  clear K2
  refine wpS_given (tab_put_bit (S := s.regs.r14.toBitVec) (c := s.regs.r10.toBitVec) (ks := x.ids.tab.keys.set s.regs.r10.toBitVec.toNat (BitVec.setWidth 32 s.regs.rdi.toBitVec))
    (bs := x.ids.tab.bits) (by rw [List.length_set]; exact hTok.klen) hTok.blen (by xent) hc'
    (BitVec.setWidth 32 s.regs.r9.toBitVec)) (fun w1 => ?_)
  xrun hk
  xcut (.has (x.ids.tab.put c w) (bitsOf x.ids.tab.n))
  · exact ⟨w, hH.next rfl rfl rfl rfl rfl rfl rfl rfl hH.df hH.rdi, hTok.put hc hk0 hn79 w, NTab.le_put hTok hc hk0 w, hr9, Covers.put hTok hc hH.ne⟩
  · simp only [PushMem, IdCells, GCells, ConLecheX86.Prove.F1.Apply.MaskCells, ConLecheX86.Prove.F1.Apply.xmB, ConLecheX86.Prove.F1.Apply.lmB, NTab.put]
    rw [hr10, hsw, hr9] at hm
    rw [← h14]
    xsep hm

/-- **The maker**, with the name's mask, and the end. -/
theorem r_has {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dg : Nat) (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkLParamVC V).Meets dg (Kraken.Labels.label! "st_mk_lparam"))
    (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) (x : GArgs V LevelRec) {u : Nat} (hx : x.r = .param u) (R : SepProp) (ra : Int64) (t : MachineData) (z : Nat) (tb : NTab) (m : BitVec 32) :
    (cuts V dg x R ra t z).Region ((paLParamG V).Outcome (dg + 16) x R ra t) (.has tb m) := by
  have hk2 : XInfixAt b7 (k + (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6).length) := infix_right_at (A := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6) hk rfl
  xenter hk
  obtain ⟨w, hH, htb, hle, hr9, hcov⟩ := hpre
  have hsv := hH.saved
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsv
  obtain ⟨hal, ⟨hok, hvok, hdi, hrg⟩, ⟨hsa, hva, hia, hnam⟩, hstk⟩ := id hH.ask
  have hsp := hH.rsp
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.state
  rw [hx] at hrg
  simp only [regs] at hrg
  have hne : x.ids.nm.cells.getD t.regs.rsi.toBitVec.toNat 0#32 ≠ 0#32 := hH.word ▸ hH.ne
  have hlk := hok.nm.look hne
  have hdu := hok.nmDec _ (hok.nm.look_mem hne)
  rw [← hH.word] at hlk hdu
  have hokT : GapOK x.p x.m x.img (tabbed x.ids tb) x.g :=
    { hok with masks := hok.masks.grow htb hle hok.st.wf (.refl _) hok.live_ex hok.live_lv, room := { hok.room with } }
  generalize hT : (paLParamG V).Outcome (dg + 16) x R ra t = T
  show wpS _ _ _ _ (SepProp.Satisfies (PushMem dg x.img x.vi (GCells t.regs.r14.toBitVec (tabbed x.ids tb) x.g) R ra t))
  simp only [PushMem, IdCells, GCells, ConLecheX86.Prove.F1.Apply.MaskScr]
  rw [← h14, ← h15, ← hsp]
  xrun hk
  xcallHe hmk with (⟨x.p.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
  case hd => lia
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkLParamVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [show t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec - 8 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hH.df
  case hacc => exact ⟨by show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img; rw [h14, h15]; exact hsa, by show V.acc s.regs.r14.toBitVec x.vi; rw [h14]; exact hva, trivial⟩
  case hstk =>
    show StackAt dg (s.regs.rsp.toBitVec - 8)
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 16#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact StackAt.call16 hstk (by lia)
  case hargs =>
    refine ⟨hok.st, hvok, ?_⟩
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    rw [hH.rdi, zext_word]
    exact hdu
  case hend =>
    intro ra' a' s' hends hm'
    subst hT
    exact Runs.done (Or.inl (Or.inr ⟨⟨Or.inr (Or.inr hends.1), hends.2.2.1.trans h14, hends.2.2.2.1.trans h15, hends.2.2.2.2.1, Kept.trans' hH.kept hends.2.2.2.2.2⟩,
      any_absorb (any_absorb (any_absorb (any_absorb hm')))⟩))
  case hret =>
    intro s' _
    show wpS (⸨prog| popq %rcx⸩ ++ tailLevel "pa_lparam__nomask") _ _ _ _
    refine maker_backT (end_level hgap hk2) (k := BitVec.setWidth 32 s.regs.r9.toBitVec) hdg (F := R) (tb := tb) (T := (cuts V dg x R ra t z).Tgt T 0) (fun st h => Or.inl (hT ▸ h)) hokT hle hdi hH.below hH.free hsa
      hia hnam hal hstk hsp hsv hH.kept (fun h st' hm1 => ?_) ?_
    · simp only [callEntry, Reg64s.get64, Reg64s.set64] at hm1
      rw [hH.rdi, zext_word] at hm1
      obtain ⟨lu, hlu⟩ := Option.isSome_iff_exists.1 hdu
      obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkLParam2_spec hok.st.wf hlu hm1
      refine ⟨hX, by simp only [decs, hdec, Option.isSome_some], fun _ => ConLecheX86.F2.Prove.F1.Masks.covers_lparam hok.st.wf hdu hm1 (hr9 ▸ hcov), fun hf hn => ⟨_, _, renLine_level hf _, ?_⟩⟩
      rw [hx, ← hrg]
      exact entry_lparam hn hlk hm1
    · rw [← hsp, ← h14]
      simp only [ConLecheX86.F2.Prove.F1.Gap.GCellsK, IdCells]
      xent

omit [XHost] in
theorem regs_param {r : LevelRec} {t : MachineData} (h : regs r t) : ∃ u, r = .param u := by
  cases r <;> first | exact ⟨_, rfl⟩ | exact h.elim

end ConLecheX86.F2.Prove.F1.Gap.PaLParam
