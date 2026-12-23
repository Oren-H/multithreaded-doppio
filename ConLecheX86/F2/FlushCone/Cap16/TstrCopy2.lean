import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.Prove.F1.Line
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.F1
open ConLecheX86.F2.Prove.Cap16.Code

namespace ConLecheX86.F2.Prove.Cap16.TstrCopy
open_if_ns ConLecheX86.Prove.Cap16.TstrCopy ConLecheX86.Prove.Cap16 ConLecheX86.Prove

/-- The cut of the loop: `r` bytes still to copy, the buffer holding `T`. -/
inductive Cut | left (r : Nat) (T : List (BitVec 8))

/-- What the loop does not touch: every general register but `rax`, `rsi`, `rdi`, `r10`, the vector registers,
`df` and `Kept`, as in `t0`. -/
def KeptCopy (t0 s : MachineData) : Prop :=
  s.regs.rbx = t0.regs.rbx ∧ s.regs.rcx = t0.regs.rcx ∧ s.regs.rdx = t0.regs.rdx ∧
    s.regs.rbp = t0.regs.rbp ∧ s.regs.rsp = t0.regs.rsp ∧ s.regs.r8 = t0.regs.r8 ∧
    s.regs.r9 = t0.regs.r9 ∧ s.regs.r11 = t0.regs.r11 ∧ s.regs.r12 = t0.regs.r12 ∧
    s.regs.r13 = t0.regs.r13 ∧ s.regs.r14 = t0.regs.r14 ∧ s.regs.r15 = t0.regs.r15 ∧
    s.zmms = t0.zmms ∧ s.df = t0.df ∧ Kept t0 s

variable [XHost]

/-- The cut table of the loop. -/
def cuts (t0 : MachineData) (src buf : BitVec 64) (bs : List (BitVec 8)) (F : SepProp) : Cuts Cut where
  lab _ := "cap_promote_go__tstr_copy"
  pre
    | .left r T => fun s => KeptCopy t0 s ∧ r ≤ bs.length ∧
        s.regs.r10.toBitVec = BitVec.ofNat 64 r ∧
        s.regs.rsi.toBitVec = src + BitVec.ofNat 64 (bs.length - r) ∧
        s.regs.rdi.toBitVec = buf + BitVec.ofNat 64 (bs.length - r) ∧
        T.length = bs.length ∧ T.take (bs.length - r) = bs.take (bs.length - r)
  mem
    | .left _ T => fun _ => Satisfies ((buf ↦ₛ T) ∗ F)
  meas
    | .left r _ => fun _ => r

/-- Where the loop ends: at `cap_promote_go__tstr_mk`, the kept registers as at `t0`, the buffer holding `bs`. -/
def post (t0 : MachineData) (buf : BitVec 64) (bs : List (BitVec 8)) (F : SepProp) (st : MachineState) : Prop :=
  st.pc = Kraken.Labels.label! "cap_promote_go__tstr_mk" ∧ KeptCopy t0 st.data ∧
    Satisfies ((buf ↦ₛ bs) ∗ F) st.data.dmem

omit [XHost] in
theorem wob8_c (b : BitVec 8) : wordOfBytes .W8 [b] = b :=
  BitVec.eq_of_toNat_eq (wob8_toNat b)

omit [XHost] in
theorem bytesW8_c (b : BitVec 8) : bytesW .W8 b = [b] := by
  rw [bytesW_W8]; congr 1; apply BitVec.eq_of_toNat_eq; simp

omit [XHost] in
/-- One more byte of `C` in the buffer. -/
theorem take_rw_c {T C : List (BitVec 8)} {i : Nat} (hi : i < C.length) (hT : i < T.length)
    (h : T.take i = C.take i) {b : BitVec 8} (hb : C[i] = b) :
    (replaceWindow T i 1 [b]).take (i + 1) = C.take (i + 1) := by
  have e1 : C.take (i + 1) = C.take i ++ [b] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, hb]; rfl
  have hl : (T.take i).length = i := by simp only [List.length_take]; omega
  rw [e1, ← h]
  simp only [replaceWindow, List.append_assoc]
  rw [List.take_append, hl, List.take_take, show min (i + 1) i = i by omega, show i + 1 - i = 1 by omega]
  simp

omit [XHost] in
theorem len_rw_c {T : List (BitVec 8)} {i : Nat} (hT : i < T.length) (b : BitVec 8) :
    (replaceWindow T i 1 [b]).length = T.length := by
  simp only [replaceWindow, List.length_append, List.length_take, List.length_drop, List.length_cons,
    List.length_nil]
  omega

set_option maxHeartbeats 4000000 in
/-- **The region of the loop's cut.** -/
theorem r_left {k : Nat} (hk : XInfixAt b_cap_promote_go__tstr_copy k) (t0 : MachineData)
    (src buf : BitVec 64) (bs : List (BitVec 8)) (F : SepProp) (hn : bs.length < 2 ^ 64)
    (hrd : ∀ T : List (BitVec 8), T.length = bs.length → ∀ i, i < bs.length →
      MemRd (Satisfies ((buf ↦ₛ T) ∗ F)) (src + BitVec.ofNat 64 i) .W8
        (wordOfBytes .W8 (List.take 1 (List.drop i bs))))
    (hR : RdOK src bs.length) (hW : WrOK buf bs.length) (r : Nat) (T : List (BitVec 8)) :
    (cuts t0 src buf bs F).Region (post t0 buf bs F) (.left r T) := by
  xenter hk
  obtain ⟨hK, hr, h10, hsi, hdi, hTl, hTk⟩ := hpre
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  ·
    subst h0
    xrun hk
    · rename_i hz
      xend
      refine ⟨rfl, hK, ?_⟩
      have hT : T = bs := by
        have e := hTk
        simp only [Nat.sub_zero] at e
        rwa [List.take_of_length_le (show T.length ≤ bs.length by omega),
          List.take_of_length_le (Nat.le_refl _)] at e
      rw [← hT]; exact hm
  ·
    have hj : bs.length - r < bs.length := by omega
    have r0 : MemRd (Satisfies ((buf ↦ₛ T) ∗ F)) s.regs.rsi.toBitVec .W8
        (wordOfBytes .W8 (List.take 1 (List.drop (bs.length - r) bs))) := by
      rw [hsi]; exact hrd T hTl _ hj
    have hrd1 : X86WP.RdOK s.regs.rsi.toBitVec 1 := by rw [hsi]; exact hR.sub _ 1 (by omega)
    have hwd1 : X86WP.WrOK s.regs.rdi.toBitVec 1 := by rw [hdi]; exact hW.sub _ 1 (by omega)
    have w0 : MemWr (Satisfies ((buf ↦ₛ T) ∗ F)) s.regs.rdi.toBitVec .W8
        (wordOfBytes .W8 (List.take 1 (List.drop (bs.length - r) bs)))
        (Satisfies ((buf ↦ₛ replaceWindow T (bs.length - r) 1
          (bytesW .W8 (wordOfBytes .W8 (List.take 1 (List.drop (bs.length - r) bs))))) ∗ F)) := by
      rw [hdi]
      exact MemWr.of_bytes_at (P := (buf ↦ₛ T) ∗ F) (F := F) (a := buf) (bs := T) (off := bs.length - r)
        (w := .W8) (fun _ h => h) (by simp only [Width.bytes]; omega)
    xrun hk
    · rename_i hz
      exfalso
      rw [h10] at hz
      have := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      omega
    · rename_i hz
      xcut (.left (r - 1) (replaceWindow T (bs.length - r) 1
        (bytesW .W8 (wordOfBytes .W8 (List.take 1 (List.drop (bs.length - r) bs))))))
      · refine ⟨hK, by omega, ?_, ?_, ?_, ?_, ?_⟩
        · show s.regs.r10.toBitVec - 1#64 = _
          rw [h10]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        · show s.regs.rsi.toBitVec + 1#64 = _
          rw [hsi, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · show s.regs.rdi.toBitVec + 1#64 = _
          rw [hdi, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · rw [take1_of_lt hj, wob8_c, bytesW8_c, len_rw_c (by omega), hTl]
        · rw [take1_of_lt hj, wob8_c, bytesW8_c, show bs.length - (r - 1) = bs.length - r + 1 by omega]
          exact take_rw_c hj (by omega) hTk rfl
      · exact hm
      · omega

/-- **The loop, from its first round**: from the block's label with `r10 = n`, `rsi = src`, `rdi = buf` and the
buffer `(buf ↦ₛ old) ∗ F` (`old` of length `n`), every run reaches `cap_promote_go__tstr_mk` with the buffer
`(buf ↦ₛ bs) ∗ F` and the kept registers as at `t0`. -/
theorem copy_runs {k : Nat} (hk : XInfixAt b_cap_promote_go__tstr_copy k) (t0 : MachineData)
    (src buf : BitVec 64) (bs old : List (BitVec 8)) (F : SepProp) (hn : bs.length < 2 ^ 64)
    (hrd : ∀ T : List (BitVec 8), T.length = bs.length → ∀ i, i < bs.length →
      MemRd (Satisfies ((buf ↦ₛ T) ∗ F)) (src + BitVec.ofNat 64 i) .W8
        (wordOfBytes .W8 (List.take 1 (List.drop i bs))))
    (hR : RdOK src bs.length) (hW : WrOK buf bs.length) (hold : old.length = bs.length)
    {s : MachineData} (hK : KeptCopy t0 s) (h10 : s.regs.r10.toBitVec = BitVec.ofNat 64 bs.length)
    (hsi : s.regs.rsi.toBitVec = src) (hdi : s.regs.rdi.toBitVec = buf)
    (hm : Satisfies ((buf ↦ₛ old) ∗ F) s.dmem) :
    Runs (Kraken.Labels.label! "cap_promote_go__tstr_copy") s (post t0 buf bs F) := by
  refine (cuts t0 src buf bs F).runs_label (fun i => ?_) (.left bs.length old) rfl
    ⟨hK, Nat.le_refl _, h10, ?_, ?_, hold, by simp⟩ hm
  · cases i with
    | left r T => exact r_left hk t0 src buf bs F hn hrd hR hW r T
  · rw [hsi, Nat.sub_self]; simp
  · rw [hdi, Nat.sub_self]; simp

end ConLecheX86.F2.Prove.Cap16.TstrCopy
