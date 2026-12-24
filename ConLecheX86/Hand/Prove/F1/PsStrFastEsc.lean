import ConLecheX86.Hand.Prove.F1.PsStrFastBase

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Hand.Prove.F1.PsStrFast

open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PsStr
open ConLecheX86.Prove.F1.PsStrC16 (StrArgs StrOut StrWhere StrRes clsAddr psStrC)

variable [XHost]

omit [XHost] in
theorem rw_snoc (A T D : List (BitVec 8)) (v : BitVec 8) :
    replaceWindow (A ++ T ++ D) (A.length + T.length) 1 [v] = A ++ (T ++ [v]) ++ D.drop 1 := by
  unfold replaceWindow
  rw [List.append_assoc A T D, List.take_length_add_append, List.take_append_length, Nat.add_assoc,
    List.drop_length_add_append, List.drop_length_add_append]
  simp only [List.append_assoc]

omit [XHost] in
theorem win_store {A L buf : List (BitVec 8)} {j i : Nat} (hji : j + i < L.length) (v : BitVec 8)
    (hv : v = L.getD (j + i) 0#8) :
    replaceWindow (A ++ (L.drop j).take i ++ buf.drop (A.length + i)) (A.length + i) 1 (bytesW .W8 v) =
      A ++ (L.drop j).take (i + 1) ++ buf.drop (A.length + (i + 1)) := by
  have hT : ((L.drop j).take i).length = i := by simp; omega
  have hb : bytesW .W8 v = [v] := by
    rw [bytesW_W8]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  have h1 : (L.drop j).take (i + 1) = (L.drop j).take i ++ [v] := by
    rw [List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem hji, hv]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hji]
  have e := rw_snoc A ((L.drop j).take i) (buf.drop (A.length + i)) v
  rw [hT] at e
  rw [hb, e, h1, List.drop_drop, Nat.add_assoc]

omit [XHost] in
/-- A store into writable bytes at an address written as the rule computes it (a base and a register). -/
theorem wr_in {P F : SepProp} {a ea : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {w : Width} {v : w.type}
    (h : P ⊢ (a ↦ₛ bs) ∗ F) (hk : ea = a + BitVec.ofNat 64 off) (hoff : off + w.bytes ≤ bs.length) :
    X86WP.MemWr (SepProp.Satisfies P) ea w v
      (SepProp.Satisfies ((a ↦ₛ replaceWindow bs off w.bytes (bytesW w v)) ∗ F)) :=
  hk ▸ X86WP.Heap.MemWr.of_bytes_at h hoff

omit [XHost] in
theorem rsub (a b : BitVec 64) : a + b - a = b := by rw [BitVec.add_comm, BitVec.add_sub_cancel]

omit [XHost] in
theorem cnt_ne {v : Nat} (h : (BitVec.setWidth 32 (BitVec.ofNat 64 v) == 1#32) = false) : v ≠ 1 := by
  rintro rfl; exact absurd h (by decide)

omit [XHost] in
theorem cnt_eq {v : Nat} (h : BitVec.setWidth 32 (BitVec.ofNat 64 v) = 1#32) (hv : v < 2 ^ 32) : v = 1 := by
  have := congrArg BitVec.toNat h; simp at this; omega

omit [XHost] in
theorem cnt_sub {v : Nat} (hv : 1 ≤ v) (hv' : v < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 v) - 1#32) = BitVec.ofNat 64 (v - 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega

omit [XHost] in
theorem ofNat_succ (a : Nat) : BitVec.ofNat 64 a + 1#64 = BitVec.ofNat 64 (a + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

theorem r_ucl {k : Nat} (hk : XInfixAt code k) (x : StrArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (j n i : Nat) (A : List (BitVec 8)) :
    (cuts x R ra t).Region (psStrC.Outcome 0 x R ra t) (.ucl j n i A) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, h9, hrax, h10, h11,
    hin, hn4, hroom, hnolf, hcopy, hseq, hwr⟩ := hpre
  have hjn := lf_bound hinv hnolf
  have hL := hinv.2
  have r0 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ (x.L.drop j).take i ++ x.buf.drop (A.length + i)))) ∗ R)) (addr := s.regs.rdx.toBitVec) (j + i) .W8 (by xent)
    (by simp only [Width.bytes]; omega) hdx
  have hrd : X86WP.RdOK s.regs.rdx.toBitVec 1 := X86WP.RdOK.within hrL (by rw [hdx, off_toNat (by omega)]; omega)
  have hwd : X86WP.WrOK (s.regs.r10.toBitVec + s.regs.r9.toBitVec) 1 :=
    X86WP.WrOK.within hwr (by rw [rsub, h9, BitVec.toNat_ofNat]; omega)
  rw [show Width.W8.bytes = 1 from rfl, load8 _ _ (by omega)] at r0
  have w0 := wr_in (P := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ (x.L.drop j).take i ++ x.buf.drop (A.length + i)))) ∗ R)) (a := s.regs.r10.toBitVec)
    (ea := s.regs.r10.toBitVec + s.regs.r9.toBitVec)
    (bs := A ++ (x.L.drop j).take i ++ x.buf.drop (A.length + i)) (off := A.length + i) (w := .W8)
    (v := x.L.getD (j + i) 0#8) (by xent) (by rw [h9])
    (by simp only [Width.bytes, List.length_append, List.length_take, List.length_drop]; omega)
  rw [win_store (by omega) _ rfl] at w0
  xrun hk
  ·
    rename_i hne
    rw [hrax] at hne
    have hne' := cnt_ne hne
    xcut (.ucl j n (i + 1) A)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, ?_, ?_, ?_, h10, h11,
        by omega, hn4, hroom, hnolf, hcopy, hseq, hwr⟩
      · rw [hdx]; exact padd x.p (j + i) 1
      · rw [h9, ofNat_succ, Nat.add_assoc]
      · rw [hrax, cnt_sub (by omega) (by omega), Nat.sub_sub]
    · xsep hm
    · exact lex_lt_of_lt (by decide) (by omega)
  ·
    rename_i heq
    rw [hrax] at heq
    have hni := cnt_eq heq (by omega)
    obtain rfl : n = i + 1 := by omega
    obtain ⟨c, hc, he⟩ := hseq
    have hlen : (A ++ (x.L.drop j).take (i + 1)).length = A.length + (i + 1) := by
      simp only [List.length_append, List.length_take, List.length_drop]; omega
    xcut (.copy (j + (i + 1)) (A ++ (x.L.drop j).take (i + 1)))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, ?_, ?_, h10, h11,
        by omega, hnolf, hcopy.plain hc he rfl, hwr⟩
      · rw [hdx]; exact padd x.p (j + i) 1
      · rw [h9, ofNat_succ, hlen, Nat.add_assoc]
    · rw [hlen]
      xsep hm
    · exact lex_lt_of_lt (by decide) (by omega)

omit [XHost] in
/-- The prefix copy's store: byte `j` of the line after its first `j` bytes. -/
theorem win_store0 {L buf : List (BitVec 8)} {j : Nat} (hj : j < L.length) :
    replaceWindow (L.take j ++ buf.drop j) j 1 (bytesW .W8 (L.getD j 0#8)) = L.take (j + 1) ++ buf.drop (j + 1) := by
  have hb : bytesW .W8 (L.getD j 0#8) = [L.getD j 0#8] := by
    rw [bytesW_W8]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  have e := rw_snoc [] (L.take j) (buf.drop j) (L.getD j 0#8)
  simp only [List.nil_append, List.length_nil, Nat.zero_add, List.length_take] at e
  rw [Nat.min_eq_left (by omega)] at e
  rw [hb, e, List.take_add_one, List.getElem?_eq_getElem hj]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

omit [XHost] in
theorem off_inj {p : BitVec 64} {j k : Nat} (hj : j < 2 ^ 64) (hk : k < 2 ^ 64)
    (h : p + BitVec.ofNat 64 j = p + BitVec.ofNat 64 k) : j = k := by
  have := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp h)
  simp only [BitVec.toNat_ofNat] at this; omega

theorem r_ctest {k : Nat} (hk : XInfixAt code k) (x : StrArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (i j : Nat) : (cuts x R ra t).Region (psStrC.Outcome 0 x R ra t) (.ctest i j) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdi, hdx, hcx, h9, h10,
    h11, hji, hi28, hbs, hnolf, hfast, hwr⟩ := hpre
  have hi9 := lf_bound hinv hnolf
  have hL := hinv.2
  xrun hk stops ["ps_str__cloop"]
  ·
    rename_i hne
    have hjk : j < i := by
      rcases Nat.lt_or_eq_of_le hji with h | h
      · exact h
      · subst h; rw [hcx, hdx] at hne; simp at hne
    have r0 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (x.L.take j ++ x.buf.drop j))) ∗ R)) (addr := s.regs.rcx.toBitVec) j .W8 (by xent)
      (by simp only [Width.bytes]; omega) hcx
    have hrd : X86WP.RdOK s.regs.rcx.toBitVec 1 := X86WP.RdOK.within hrL (by rw [hcx, off_toNat (by omega)]; omega)
    have hwd : X86WP.WrOK (s.regs.r10.toBitVec + s.regs.r9.toBitVec) 1 :=
      X86WP.WrOK.within hwr (by rw [rsub, h9, BitVec.toNat_ofNat]; omega)
    rw [show Width.W8.bytes = 1 from rfl, load8 _ _ (by omega)] at r0
    have w0 := wr_in (P := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (x.L.take j ++ x.buf.drop j))) ∗ R)) (a := s.regs.r10.toBitVec)
      (ea := s.regs.r10.toBitVec + s.regs.r9.toBitVec)
      (bs := x.L.take j ++ x.buf.drop j) (off := j) (w := .W8)
      (v := x.L.getD j 0#8) (by xent) (by rw [h9])
      (by simp only [Width.bytes, List.length_append, List.length_take, List.length_drop]; omega)
    rw [win_store0 (by omega)] at w0
    xrun hk
    xcut (.ctest i (j + 1))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdi, hdx,
        by rw [hcx]; exact padd x.p j 1, by rw [h9, ofNat_succ], h10, h11, by omega, hi28, hbs, hnolf, hfast, hwr⟩
    · xsep hm
    · exact lex_lt_of_eq (by omega)
  ·
    rename_i heq
    rw [hcx, hdx] at heq
    obtain rfl := off_inj (by omega) (by omega) heq
    have hlen : (x.L.take j).length = j := by simp; omega
    xcut (.esc j (x.L.take j))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, ?_, h10, h11,
        by omega, hbs, hnolf, CopyOk.of_fast hfast, hwr⟩
      rw [h9, hlen]
    · rw [hlen]; exact hm
    · exact lex_lt_of_eq (by omega)

omit [XHost] in
/-- A decoded byte stored after the `|A|` bytes written. -/
theorem win_store1 (A buf : List (BitVec 8)) (v : BitVec 8) :
    replaceWindow (A ++ buf.drop A.length) A.length 1 (bytesW .W8 v) = A ++ [v] ++ buf.drop (A ++ [v]).length := by
  have hb : bytesW .W8 v = [v] := by
    rw [bytesW_W8]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  have e := rw_snoc A [] (buf.drop A.length) v
  simp only [List.append_nil, List.length_nil, Nat.add_zero, List.nil_append, List.drop_drop] at e
  rw [hb, e, List.length_append, List.length_singleton]

omit [XHost] in
/-- COPY mode's return: the closing quote at `k`, the decoded string in STRBUF. -/
theorem copy_res {x : StrArgs} {k : Nat} {A : List (BitVec 8)} (hkL : k < x.L.length)
    (hnolf : 0x0A#8 ∉ x.L.take k) (hcopy : CopyOk x.L k A) (hA : A.length ≤ x.cap)
    (hbuf : x.buf.length = x.cap) (hq : x.L.getD k 0#8 = 0x22#8) :
    StrRes x (BitVec.ofNat 64 A.length) (x.p + BitVec.ofNat 64 k + 1#64) x.base (A ++ x.buf.drop A.length) := by
  obtain ⟨cs, hsc, hb⟩ := hcopy
  have hsize : (String.ofList cs).utf8ByteSize = A.length := by
    rw [ofList_size, hb, bytesU_length]
  have hq' : x.L[k] = 0x22#8 := by
    rw [← hq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkL]; rfl
  refine ⟨k + 1, String.ofList cs, ⟨str_end hkL hnolf hq' hsc, by omega,
    nmem_succ hkL hnolf (by rw [hq]; decide), padd x.p k 1, by rw [hsize]⟩,
    Or.inr ⟨rfl, ?_, ?_, ?_⟩⟩
  · simp only [List.length_append, List.length_drop]; omega
  · rw [hsize, List.take_left' rfl, ofList_toUTF8, hb]
  · rw [hsize, List.drop_left' rfl]

set_option linter.unusedSimpArgs false in
theorem r_copy {k : Nat} (hk : XInfixAt code k) (x : StrArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (i : Nat) (A : List (BitVec 8)) :
    (cuts x R ra t).Region (psStrC.Outcome 0 x R ra t) (.copy i A) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, h9, h10, h11, hA, hnolf, hcopy, hwr⟩ := hpre
  have hi8 := lf_bound hinv hnolf
  have hL := hinv.2
  have hiL : i < x.L.length := by omega
  have r0 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (addr := s.regs.rdx.toBitVec) i .W8 (by xent) (by simp only [Width.bytes]; omega) hdx
  have hrd : X86WP.RdOK s.regs.rdx.toBitVec 1 := X86WP.RdOK.within hrL (by rw [hdx, off_toNat (by omega)]; omega)
  rw [show Width.W8.bytes = 1 from rfl, load8 _ _ hiL] at r0
  have haddr : s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (x.L.getD i 0#8)) =
      clsAddr + BitVec.ofNat 64 (x.L.getD i 0#8).toNat := by rw [h8, sw64_sw32]
  have r1 := cls_rd (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (by xent) byte_lt haddr
  have hrc : X86WP.RdOK (s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (x.L.getD i 0#8))) 1 := by
    rw [haddr]; exact X86WP.RdOK.within hrC (by rw [off_toNat (by have := @byte_lt x.L i; omega)]; have := @byte_lt x.L i; omega)
  have hc5 := clsOfN_lt (x.L.getD i 0#8).toNat
  have hb256 := @byte_lt x.L i
  generalize hc : clsOfN (x.L.getD i 0#8).toNat = c at r1 hc5
  have hcases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  ·
    obtain ⟨h20, h80, hq, hbs⟩ := cls0 hc
    xrun hk
    · xend
      exact ps_end (by first | exact rej | exact exh) hsaved hdf hkept hm
    rename_i hroom
    have hA' : A.length < x.cap := by
      rw [h9] at hroom
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hroom; omega
    have hwd : X86WP.WrOK (s.regs.r10.toBitVec + s.regs.r9.toBitVec) 1 :=
      X86WP.WrOK.within hwr (by rw [rsub, h9, BitVec.toNat_ofNat]; omega)
    have w0 := wr_in (P := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (a := s.regs.r10.toBitVec)
      (ea := s.regs.r10.toBitVec + s.regs.r9.toBitVec)
      (bs := A ++ x.buf.drop A.length) (off := A.length) (w := .W8)
      (v := x.L.getD i 0#8) (by xent) (by rw [h9])
      (by simp only [Width.bytes, List.length_append, List.length_drop]; omega)
    rw [win_store1] at w0
    xrun hk
    obtain ⟨c, hc, he⟩ := ascii_plain h20 h80 hq hbs
    have hlen : (A ++ [x.L.getD i 0#8]).length = A.length + 1 := by simp
    xcut (.copy (i + 1) (A ++ [x.L.getD i 0#8]))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, by rw [hdx]; exact padd x.p i 1, by rw [h9, ofNat_succ, hlen], h10, h11, by omega,
        nmem_succ hiL hnolf (byte_ne (by decide) (by omega)), hcopy.plain hc (by rw [bytesU_one hiL, he]) ?_, hwr⟩
      rw [bytesU_one hiL]; simp only [bytesU, List.map_cons, List.map_nil, u8_eq]
    · xsep hm
    · exact lex_lt_of_lt (by decide) (by omega)
  ·
    have hq := byte_eq (by decide) (cls1 hc)
    xrun hk
    xend
    rw [hsp] at hm
    refine ps_ret (ptr := x.base) (buf' := A ++ x.buf.drop A.length)
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ ?_
    · show StrRes x s.regs.r9.toBitVec (s.regs.rdx.toBitVec + 1#64) x.base (A ++ x.buf.drop A.length)
      rw [hdx, h9]
      exact copy_res hiL hnolf hcopy hA hbuf hq
    · rw [h14, hsi, h10] at hm
      dsimp only
      xsep hm
  ·
    have hbs := byte_eq (by decide) (cls2 hc)
    xrun hk
    xcut (.esc i A)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, h9, h10, h11, hA, hbs, nmem_succ hiL hnolf (by rw [hbs]; decide), hcopy, hwr⟩
    · exact hm
    · exact lex_lt_of_eq (by omega)
  ·
    xrun hk
    xend
    exact ps_end (by first | exact rej | exact exh) hsaved hdf hkept hm
  ·
    have h80 := cls4 hc
    xrun hk
    xcut (.utf8C i A)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, h9, h10, h11, hA, nmem_succ hiL hnolf (byte_ne (by decide) (by omega)), hcopy, hwr,
        sw64_sw32 _⟩
    · exact hm
    · exact lex_lt_of_eq (by omega)

omit [XHost] in
theorem sw32_eq {b : BitVec 8} {e : Nat} (he : e < 256) (h : BitVec.setWidth 32 b = BitVec.ofNat 32 e) :
    b.toNat = e := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  have := b.isLt; omega

theorem r_esc {k : Nat} (hk : XInfixAt code k) (x : StrArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (i : Nat) (A : List (BitVec 8)) :
    (cuts x R ra t).Region (psStrC.Outcome 0 x R ra t) (.esc i A) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, h9, h10, h11, hA, hbs, hnolf, hcopy, hwr⟩ := hpre
  have hi9 := lf_bound hinv hnolf
  have hL := hinv.2
  have r1 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (addr := s.regs.rdx.toBitVec + 1#64) (i + 1) .W8 (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx]; exact padd x.p i 1)
  have a1 : X86WP.RdOK (s.regs.rdx.toBitVec + 1#64) 1 :=
    X86WP.RdOK.within hrL (by rw [hdx, padd, off_toNat (by omega)]; omega)
  rw [show Width.W8.bytes = 1 from rfl, load8 _ _ (by omega)] at r1
  have hb1l := (x.L.getD (i + 1) 0#8).isLt
  xrun hk
  ·
    rename_i he
    have he' := sw32_eq (by decide) he
    xcut (.u i A)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, h9, h10, h11, hA, hbs, byte_eq (by decide) he',
        nmem_succ (by omega) hnolf (byte_ne (by decide) (by omega)), hcopy, hwr⟩
    · exact hm
    · exact lex_lt_of_eq (by omega)
  · rename_i he
    have he' := sw32_eq (by decide) he
    xcut (.estore i A 34)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, h9, h10, h11, hA, by first | rfl | trivial, by unfold ShortEsc; omega, hbs, hnolf,
        hcopy, hwr⟩
    · exact hm
    · exact lex_lt_of_eq (by omega)
  · rename_i he
    have he' := sw32_eq (by decide) he
    xcut (.estore i A 92)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, h9, h10, h11, hA, by first | rfl | trivial, by unfold ShortEsc; omega, hbs, hnolf,
        hcopy, hwr⟩
    · exact hm
    · exact lex_lt_of_eq (by omega)
  · rename_i he
    have he' := sw32_eq (by decide) he
    xcut (.estore i A 47)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, h9, h10, h11, hA, by first | rfl | trivial, by unfold ShortEsc; omega, hbs, hnolf,
        hcopy, hwr⟩
    · exact hm
    · exact lex_lt_of_eq (by omega)
  · rename_i he
    have he' := sw32_eq (by decide) he
    xcut (.estore i A 8)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, h9, h10, h11, hA, by first | rfl | trivial, by unfold ShortEsc; omega, hbs, hnolf,
        hcopy, hwr⟩
    · exact hm
    · exact lex_lt_of_eq (by omega)
  · rename_i he
    have he' := sw32_eq (by decide) he
    xcut (.estore i A 12)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, h9, h10, h11, hA, by first | rfl | trivial, by unfold ShortEsc; omega, hbs, hnolf,
        hcopy, hwr⟩
    · exact hm
    · exact lex_lt_of_eq (by omega)
  · rename_i he
    have he' := sw32_eq (by decide) he
    xcut (.estore i A 10)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, h9, h10, h11, hA, by first | rfl | trivial, by unfold ShortEsc; omega, hbs, hnolf,
        hcopy, hwr⟩
    · exact hm
    · exact lex_lt_of_eq (by omega)
  · rename_i he
    have he' := sw32_eq (by decide) he
    xcut (.estore i A 13)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, h9, h10, h11, hA, by first | rfl | trivial, by unfold ShortEsc; omega, hbs, hnolf,
        hcopy, hwr⟩
    · exact hm
    · exact lex_lt_of_eq (by omega)
  ·
    xend
    exact ps_end (by first | exact rej | exact exh) hsaved hdf hkept hm
  · rename_i he
    have he' := sw32_eq (by decide) he
    xcut (.estore i A 9)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, h9, h10, h11, hA, by first | rfl | trivial, by unfold ShortEsc; omega, hbs, hnolf,
        hcopy, hwr⟩
    · exact hm
    · exact lex_lt_of_eq (by omega)

omit [XHost] in
theorem short_w_lt {e w : Nat} (h : ShortEsc e w) : w < 256 := by
  unfold ShortEsc at h; omega

omit [XHost] in
/-- The short escape at `k`: two bytes read, one written. -/
theorem copy_short {L A : List (BitVec 8)} {k w : Nat} (hk : k + 2 ≤ L.length) (hcopy : CopyOk L k A)
    (hbs : L.getD k 0#8 = 0x5C#8) (hse : ShortEsc (L.getD (k + 1) 0#8).toNat w) :
    CopyOk L (k + 2) (A ++ [BitVec.ofNat 8 w]) := by
  obtain ⟨c, hc, he⟩ := short_esc hse
  refine hcopy.step (c := c) ?_ ?_
  · rw [win2 hk, hbs]; exact hc
  · rw [he]; simp only [bytesU, List.map_cons, List.map_nil, u8_eq, BitVec.toNat_ofNat]
    have := short_w_lt hse
    congr 2; omega

theorem r_estore {k : Nat} (hk : XInfixAt code k) (x : StrArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (i : Nat) (A : List (BitVec 8)) (w : Nat) :
    (cuts x R ra t).Region (psStrC.Outcome 0 x R ra t) (.estore i A w) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, h9, h10, h11, hA, hcx, hse, hbs, hnolf, hcopy, hwr⟩ := hpre
  have hi9 := lf_bound hinv hnolf
  have hL := hinv.2
  have hw := short_w_lt hse
  xrun hk
  · xend
    exact ps_end (by first | exact rej | exact exh) hsaved hdf hkept hm
  rename_i hroom
  have hA' : A.length < x.cap := by
    rw [h9] at hroom
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hroom; omega
  have hwd : X86WP.WrOK (s.regs.r10.toBitVec + s.regs.r9.toBitVec) 1 :=
    X86WP.WrOK.within hwr (by rw [rsub, h9, BitVec.toNat_ofNat]; omega)
  have w0 := wr_in (P := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (a := s.regs.r10.toBitVec)
    (ea := s.regs.r10.toBitVec + s.regs.r9.toBitVec)
    (bs := A ++ x.buf.drop A.length) (off := A.length) (w := .W8)
    (v := BitVec.setWidth 8 s.regs.rcx.toBitVec) (by xent) (by rw [h9])
    (by simp only [Width.bytes, List.length_append, List.length_drop]; omega)
  rw [win_store1] at w0
  xrun hk
  have hv : BitVec.setWidth 8 s.regs.rcx.toBitVec = BitVec.ofNat 8 w := by
    rw [hcx]; apply BitVec.eq_of_toNat_eq; simp
  have hlen : (A ++ [BitVec.ofNat 8 w]).length = A.length + 1 := by simp
  have hne : x.L.getD (i + 1) 0#8 ≠ 0x0A#8 := fun e => short_esc_ne_lf hse (by rw [e]; rfl)
  xcut (.copy (i + 2) (A ++ [BitVec.ofNat 8 w]))
  · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, by rw [hdx]; exact padd x.p i 2, by rw [h9, ofNat_succ, hlen], h10, h11, by omega,
      nmem_succ (by omega) hnolf hne, copy_short (by omega) hcopy hbs hse, hwr⟩
  · rw [hv] at hm
    xsep hm
  · exact lex_lt_of_lt (by decide) (by omega)

/-- The hexadecimal-digit table's entry for a byte `b`, as `movzbl 256(%r8,%rax)` reads it. -/
theorem hex_rd {Q F : SepProp} (h : Q ⊢ (clsAddr ↦ᵣ clsBytes) ∗ F) {b : Nat} (hb : b < 256) {addr : BitVec 64}
    (haddr : addr = clsAddr + BitVec.ofNat 64 (256 + b)) :
    X86WP.MemRd (SepProp.Satisfies Q) addr .W8 (BitVec.ofNat 8 (hexOfN b)) := by
  have r := rd_at (256 + b) .W8 h (by simp only [Width.bytes, clsBytes_length]; omega) haddr
  rwa [show Width.W8.bytes = 1 from rfl, hex_at hb, wob8_eq] at r

omit [XHost] in
theorem hex_addr {r8 a : BitVec 64} {b : BitVec 8} (h8 : r8 = a) :
    r8 + BitVec.setWidth 64 (BitVec.setWidth 32 b) + 256#64 = a + BitVec.ofNat 64 (256 + b.toNat) := by
  rw [h8, sw64_sw32, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

omit [XHost] in
theorem or_disjoint {a b k : Nat} (hb : b < 2 ^ k) (ha : 2 ^ k ∣ a) : a ||| b = a + b := by
  obtain ⟨q, rfl⟩ := ha
  exact (Nat.two_pow_add_eq_or_of_lt hb q).symm

omit [XHost] in
/-- One more hexadecimal digit, as `shll $4; orl` adds it. -/
theorem sl_or {a : BitVec 32} {v : Nat} (ha : a.toNat < 2 ^ 28) (hv : v ≤ 15) :
    (a <<< 4 ||| BitVec.setWidth 32 (BitVec.ofNat 8 v)).toNat = a.toNat * 16 + v := by
  have h1 : (a <<< 4).toNat = a.toNat * 16 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have h2 : (BitVec.setWidth 32 (BitVec.ofNat 8 v)).toNat = v := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_or, h1, h2]
  exact or_disjoint (k := 4) (by omega) ⟨a.toNat, by omega⟩

omit [XHost] in
/-- The four digits of `\\uXXXX`, as the code combines them. -/
theorem hex4_val {v2 v3 v4 v5 : Nat} (h2 : v2 ≤ 15) (h3 : v3 ≤ 15) (h4 : v4 ≤ 15) (h5 : v5 ≤ 15) :
    ((BitVec.setWidth 32 (BitVec.ofNat 8 v2) <<< 4 ||| BitVec.setWidth 32 (BitVec.ofNat 8 v3)) <<< 4 |||
      BitVec.setWidth 32 (BitVec.ofNat 8 v4)) <<< 4 ||| BitVec.setWidth 32 (BitVec.ofNat 8 v5) =
    BitVec.ofNat 32 (hex4N v2 v3 v4 v5) := by
  apply BitVec.eq_of_toNat_eq
  have e2 : (BitVec.setWidth 32 (BitVec.ofNat 8 v2)).toNat = v2 := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have e3 := sl_or (a := BitVec.setWidth 32 (BitVec.ofNat 8 v2)) (by omega) h3
  rw [e2] at e3
  have e4 := sl_or (a := BitVec.setWidth 32 (BitVec.ofNat 8 v2) <<< 4 ||| BitVec.setWidth 32 (BitVec.ofNat 8 v3))
    (by omega) h4
  rw [e3] at e4
  have e5 := sl_or (a := (BitVec.setWidth 32 (BitVec.ofNat 8 v2) <<< 4 ||| BitVec.setWidth 32 (BitVec.ofNat 8 v3))
    <<< 4 ||| BitVec.setWidth 32 (BitVec.ofNat 8 v4)) (by omega) h5
  rw [e4] at e5
  rw [e5, BitVec.toNat_ofNat, hex4N]; omega

omit [XHost] in
theorem hex_le {v : Nat} (hl : v ≤ 255) (h : (15#32).ult (BitVec.setWidth 32 (BitVec.ofNat 8 v)) = false) :
    v ≤ 15 := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
  omega

omit [XHost] in
theorem hex4_lt {v2 v3 v4 v5 : Nat} (h2 : v2 ≤ 15) (h3 : v3 ≤ 15) (h4 : v4 ≤ 15) (h5 : v5 ≤ 15) :
    hex4N v2 v3 v4 v5 < 0x10000 := by
  unfold hex4N; omega

omit [XHost] in
theorem sw_ofNat {u : Nat} (h : u < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 u) = BitVec.ofNat 64 u := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

omit [XHost] in
/-- A digit byte is no LF: one more byte without LF. -/
theorem nolf_hex {L : List (BitVec 8)} {j v : Nat} (hj : j < L.length) (h : 0x0A#8 ∉ L.take j)
    (hh : hexOfN (L.getD j 0#8).toNat = v) (hv : v ≤ 15) : 0x0A#8 ∉ L.take (j + 1) :=
  nmem_succ hj h (byte_ne (by decide) (hex_ne_lf (by rw [hh]; exact hv) (L.getD j 0#8).isLt))

omit [XHost] in
/-- A digit byte's table value is its digit value. -/
theorem hex_some {b : BitVec 8} {v : Nat} (hh : hexOfN b.toNat = v) (hv : v ≤ 15) :
    ConLeche.Json.hexValue? (UInt8.ofNat b.toNat) = some v := by
  have := (hex_ok (by rw [hh]; exact hv)).1
  rwa [hh] at this

omit [XHost] in
theorem win6 {L : List (BitVec 8)} {k : Nat} (hk : k + 6 ≤ L.length) :
    bytesU ((L.drop k).take 6) = [UInt8.ofNat (L.getD k 0#8).toNat, UInt8.ofNat (L.getD (k + 1) 0#8).toNat,
      UInt8.ofNat (L.getD (k + 2) 0#8).toNat, UInt8.ofNat (L.getD (k + 3) 0#8).toNat,
      UInt8.ofNat (L.getD (k + 4) 0#8).toNat, UInt8.ofNat (L.getD (k + 5) 0#8).toNat] := by
  rw [take_succ_drop L k 5 (by omega), take_succ_drop L (k + 1) 4 (by omega),
    take_succ_drop L (k + 1 + 1) 3 (by omega), take_succ_drop L (k + 1 + 1 + 1) 2 (by omega),
    take_succ_drop L (k + 1 + 1 + 1 + 1) 1 (by omega), take_succ_drop L (k + 1 + 1 + 1 + 1 + 1) 0 (by omega),
    List.take_zero]
  simp only [bytesU, List.map_cons, List.map_nil, u8_eq]

omit [XHost] in
/-- `\\uXXXX` of the basic plane at `i`: con-leche's character. -/
theorem bmp_char {L : List (BitVec 8)} {i v2 v3 v4 v5 : Nat} (hk : i + 6 ≤ L.length)
    (hbs : L.getD i 0#8 = 92#8) (hbu : L.getD (i + 1) 0#8 = 117#8)
    (hh2 : hexOfN (L.getD (i + 2) 0#8).toNat = v2) (hh3 : hexOfN (L.getD (i + 3) 0#8).toNat = v3)
    (hh4 : hexOfN (L.getD (i + 4) 0#8).toNat = v4) (hh5 : hexOfN (L.getD (i + 5) 0#8).toNat = v5)
    (h2 : v2 ≤ 15) (h3 : v3 ≤ 15) (h4 : v4 ≤ 15) (h5 : v5 ≤ 15)
    (hs : hex4N v2 v3 v4 v5 < 0xD800 ∨ 0xE000 ≤ hex4N v2 v3 v4 v5) :
    ConLeche.Json.StrChar (bytesU ((L.drop i).take 6)) (Char.ofNat (hex4N v2 v3 v4 v5)) := by
  rw [win6 hk, hbs, hbu]
  exact uni_bmp (hex_some hh2 h2) (hex_some hh3 h3) (hex_some hh4 h4) (hex_some hh5 h5) hs

omit [XHost] in
theorem pair_val {u lo : Nat} (h1 : 0xD800 ≤ u) (h2 : u < 0xDC00) (h3 : 0xDC00 ≤ lo) (h4 : lo < 0xE000) :
    BitVec.ofNat 32 lo - 56320#32 + (BitVec.setWidth 32 (BitVec.ofNat 64 u) - 55296#32) <<< 10 + 65536#32 =
      BitVec.ofNat 32 (pairN u lo) := by
  have e1 : BitVec.setWidth 32 (BitVec.ofNat 64 u) - 55296#32 = BitVec.ofNat 32 (u - 55296) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have e2 : BitVec.ofNat 32 (u - 55296) <<< 10 = BitVec.ofNat 32 ((u - 55296) * 1024) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have e3 : BitVec.ofNat 32 lo - 56320#32 = BitVec.ofNat 32 (lo - 56320) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [e1, e2, e3]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  unfold pairN
  omega

omit [XHost] in
theorem lo_range {lo : Nat} (hlo : lo < 65536) (h : (1023#32).ult (BitVec.ofNat 32 lo - 56320#32) = false) :
    0xDC00 ≤ lo ∧ lo < 0xE000 := by
  rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
  omega

omit [XHost] in
theorem nat_or_low {a b k : Nat} (hb : b < 2 ^ k) (ha : 2 ^ k ∣ a) : b ||| a = a + b := by
  rw [Nat.or_comm]; exact or_disjoint hb ha

omit [XHost] in
theorem shr_toNat {c : Nat} (n : Nat) (h : c < 2 ^ 32) : (BitVec.ofNat 32 c >>> n).toNat = c / 2 ^ n := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt h]

omit [XHost] in
/-- The first byte of a 4-byte UTF-8 sequence, as `shrl $18; orl $240` makes it. -/
theorem st0 {c : Nat} (h : c < 0x110000) :
    BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 18 ||| 240#32) = BitVec.ofNat 8 (c / 262144 + 0xF0) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_or, shr_toNat 18 (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (240 : Nat) % 2 ^ 32 = 240 from rfl, show (2 : Nat) ^ 18 = 262144 from rfl,
    nat_or_low (k := 4) (by omega) ⟨15, rfl⟩]
  omega

omit [XHost] in
/-- A continuation byte, as `andl $63; orl $128` makes it. -/
theorem st_lo (y : BitVec 32) :
    BitVec.setWidth 8 (y &&& 63#32 ||| 128#32) = BitVec.ofNat 8 (y.toNat % 64 + 0x80) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, show (63 : Nat) % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (128 : Nat) % 2 ^ 32 = 128 from rfl,
    nat_or_low (k := 7) (by have := Nat.mod_lt y.toNat (show 2 ^ 6 > 0 by decide); omega) ⟨1, rfl⟩]
  omega

omit [XHost] in
theorem st1 {c : Nat} (h : c < 0x110000) :
    BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 12 &&& 63#32 ||| 128#32) = BitVec.ofNat 8 (c / 4096 % 64 + 0x80) := by
  rw [st_lo, shr_toNat 12 (by omega)]

omit [XHost] in
theorem st2 {c : Nat} (h : c < 0x110000) :
    BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 6 &&& 63#32 ||| 128#32) = BitVec.ofNat 8 (c / 64 % 64 + 0x80) := by
  rw [st_lo, shr_toNat 6 (by omega)]

omit [XHost] in
theorem st3 {c : Nat} (h : c < 0x110000) :
    BitVec.setWidth 8 (BitVec.ofNat 32 c &&& 63#32 ||| 128#32) = BitVec.ofNat 8 (c % 64 + 0x80) := by
  rw [st_lo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega)]

omit [XHost] in
theorem bytesU_ofNat4 (a b c d : Nat) :
    bytesU [BitVec.ofNat 8 a, BitVec.ofNat 8 b, BitVec.ofNat 8 c, BitVec.ofNat 8 d] =
      [UInt8.ofNat a, UInt8.ofNat b, UInt8.ofNat c, UInt8.ofNat d] := rfl

omit [XHost] in
theorem win12 {L : List (BitVec 8)} {k : Nat} (hk : k + 12 ≤ L.length) :
    bytesU ((L.drop k).take 12) = [
      UInt8.ofNat (L.getD (k) 0#8).toNat,
      UInt8.ofNat (L.getD (k + 1) 0#8).toNat,
      UInt8.ofNat (L.getD (k + 2) 0#8).toNat,
      UInt8.ofNat (L.getD (k + 3) 0#8).toNat,
      UInt8.ofNat (L.getD (k + 4) 0#8).toNat,
      UInt8.ofNat (L.getD (k + 5) 0#8).toNat,
      UInt8.ofNat (L.getD (k + 6) 0#8).toNat,
      UInt8.ofNat (L.getD (k + 7) 0#8).toNat,
      UInt8.ofNat (L.getD (k + 8) 0#8).toNat,
      UInt8.ofNat (L.getD (k + 9) 0#8).toNat,
      UInt8.ofNat (L.getD (k + 10) 0#8).toNat,
      UInt8.ofNat (L.getD (k + 11) 0#8).toNat] := by
  rw [take_succ_drop L (k) 11 (by omega),
    take_succ_drop L (k + 1) 10 (by omega),
    take_succ_drop L (k + 1 + 1) 9 (by omega),
    take_succ_drop L (k + 1 + 1 + 1) 8 (by omega),
    take_succ_drop L (k + 1 + 1 + 1 + 1) 7 (by omega),
    take_succ_drop L (k + 1 + 1 + 1 + 1 + 1) 6 (by omega),
    take_succ_drop L (k + 1 + 1 + 1 + 1 + 1 + 1) 5 (by omega),
    take_succ_drop L (k + 1 + 1 + 1 + 1 + 1 + 1 + 1) 4 (by omega),
    take_succ_drop L (k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) 3 (by omega),
    take_succ_drop L (k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) 2 (by omega),
    take_succ_drop L (k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) 1 (by omega),
    take_succ_drop L (k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) 0 (by omega), List.take_zero]
  simp only [bytesU, List.map_cons, List.map_nil, u8_eq]

omit [XHost] in
/-- `\\uXXXX\\uXXXX`, a surrogate pair at `i`: con-leche's character. -/
theorem pair_char {L : List (BitVec 8)} {i v2 v3 v4 v5 v8 v9 v10 v11 : Nat} (hk : i + 12 ≤ L.length)
    (hbs : L.getD i 0#8 = 92#8) (hbu : L.getD (i + 1) 0#8 = 117#8)
    (hb6 : L.getD (i + 6) 0#8 = 92#8) (hb7 : L.getD (i + 7) 0#8 = 117#8)
    (hh2 : hexOfN (L.getD (i + 2) 0#8).toNat = v2) (hh3 : hexOfN (L.getD (i + 3) 0#8).toNat = v3)
    (hh4 : hexOfN (L.getD (i + 4) 0#8).toNat = v4) (hh5 : hexOfN (L.getD (i + 5) 0#8).toNat = v5)
    (hh8 : hexOfN (L.getD (i + 8) 0#8).toNat = v8) (hh9 : hexOfN (L.getD (i + 9) 0#8).toNat = v9)
    (hh10 : hexOfN (L.getD (i + 10) 0#8).toNat = v10) (hh11 : hexOfN (L.getD (i + 11) 0#8).toNat = v11)
    (h2 : v2 ≤ 15) (h3 : v3 ≤ 15) (h4 : v4 ≤ 15) (h5 : v5 ≤ 15)
    (h8 : v8 ≤ 15) (h9 : v9 ≤ 15) (h10 : v10 ≤ 15) (h11 : v11 ≤ 15)
    (a1 : 0xD800 ≤ hex4N v2 v3 v4 v5) (a2 : hex4N v2 v3 v4 v5 < 0xDC00)
    (a3 : 0xDC00 ≤ hex4N v8 v9 v10 v11) (a4 : hex4N v8 v9 v10 v11 < 0xE000) :
    ConLeche.Json.StrChar (bytesU ((L.drop i).take 12))
      (Char.ofNat (pairN (hex4N v2 v3 v4 v5) (hex4N v8 v9 v10 v11))) := by
  rw [win12 hk, hbs, hbu, hb6, hb7]
  exact uni_pair (hex_some hh2 h2) (hex_some hh3 h3) (hex_some hh4 h4) (hex_some hh5 h5)
    (hex_some hh8 h8) (hex_some hh9 h9) (hex_some hh10 h10) (hex_some hh11 h11) a1 a2 a3 a4

omit [XHost] in
theorem padd0 (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

/-- The stores of `ps_str__u`'s surrogate pair (`b11` from its 58th entry; no label there either). -/
def bU3 : Program := ⸨prog|
  subl $55296, %eax
  shll $10, %eax
  addl %edi, %eax
  addl $65536, %eax
  leaq 4(%r9), %rcx
  cmpq 2176(%r14), %rcx
  ja cl_exhausted
  movl %eax, %ecx
  shrl $18, %ecx
  orl $240, %ecx
  movb %cl, (%r10,%r9)
  movl %eax, %ecx
  shrl $12, %ecx
  andl $63, %ecx
  orl $128, %ecx
  movb %cl, 1(%r10,%r9)
  movl %eax, %ecx
  shrl $6, %ecx
  andl $63, %ecx
  orl $128, %ecx
  movb %cl, 2(%r10,%r9)
  andl $63, %eax
  orl $128, %eax
  movb %al, 3(%r10,%r9)
  addq $4, %r9
  addq $12, %rdx
  jmp ps_str__copy⸩

set_option maxRecDepth 20000 in
/-- A surrogate pair `u`, `lo` at `i`: the four bytes of its character stored, on in COPY mode. -/
theorem u_store {k : Nat} (x : StrArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (i : Nat) (A : List (BitVec 8)) (s : MachineData) (u lo : Nat) (hC : Common x t s)
    (hdx : s.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 i) (h9 : s.regs.r9.toBitVec = BitVec.ofNat 64 A.length)
    (h10 : s.regs.r10.toBitVec = x.base) (h11 : s.regs.r11.toBitVec = 1#64) (hA : A.length ≤ x.cap)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 u)
    (hrdi : s.regs.rdi.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 lo - 56320#32))
    (hhi : 0xD800 ≤ u ∧ u < 0xDC00) (hlr : 0xDC00 ≤ lo ∧ lo < 0xE000)
    (hchar : ConLeche.Json.StrChar (bytesU ((x.L.drop i).take 12)) (Char.ofNat (pairN u lo)))
    (hn12 : 0x0A#8 ∉ x.L.take (i + 12)) (hcopy : CopyOk x.L i A)
    (hwr : X86WP.WrOK s.regs.r10.toBitVec (x.cap)) :
    X86WP.wpS bU3
      (fun s' => X86WP.Runs (Host.addrOf (k + List.length b0 + List.length b1 + List.length b2 + List.length b3 + List.length b4 + List.length b5 + List.length b6 + List.length b7 + List.length b8 + List.length b9 + List.length b10 + List.length b11)) s'
        ((cuts x R ra t).Tgt (psStrC.Outcome 0 x R ra t) (lex W (x.L.length - i) 4)))
      (fun a s' => X86WP.Runs a s' ((cuts x R ra t).Tgt (psStrC.Outcome 0 x R ra t) (lex W (x.L.length - i) 4)))
      s (SepProp.Satisfies (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R))) := by
  obtain ⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩ := hC
  have hL := hinv.2
  have hi20 := lf_bound hinv hn12
  xstep 10
  · xend
    exact ps_end (by first | exact rej | exact exh) hsaved hdf hkept hm
  have hroom : A.length + 4 ≤ x.cap := by
    have q : (BitVec.ofNat 64 x.cap).ult (s.regs.r9.toBitVec + 4#64) = false := ‹_›
    rw [h9, BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat] at q
    omega
  rw [hrax, hrdi]
  xnorm
  rw [pair_val hhi.1 hhi.2 hlr.1 hlr.2]
  have hc1 : 0x10000 ≤ pairN u lo ∧ pairN u lo < 0x110000 := by unfold pairN; omega
  generalize hc : pairN u lo = c at hc1 hchar ⊢
  have hwd0 : X86WP.WrOK (s.regs.r10.toBitVec + s.regs.r9.toBitVec) 1 :=
    X86WP.WrOK.within hwr (by rw [rsub, h9, BitVec.toNat_ofNat]; omega)
  have w0 := wr_in (P := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (a := s.regs.r10.toBitVec)
    (ea := s.regs.r10.toBitVec + s.regs.r9.toBitVec)
    (bs := A ++ x.buf.drop A.length) (off := A.length) (w := .W8)
    (v := BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 18 ||| 240#32)) (by xent) (by rw [h9])
    (by simp only [Width.bytes, List.length_append, List.length_drop]; omega)
  rw [win_store1] at w0
  xstep 5
  clear w0 hwd0
  have hq1 : (A ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 18 ||| 240#32)]).length = A.length + 1 := by
    simp only [List.length_append, List.length_singleton] <;> omega
  have hwd1 : X86WP.WrOK (s.regs.r10.toBitVec + s.regs.r9.toBitVec + 1#64) 1 :=
    X86WP.WrOK.within hwr (by rw [BitVec.add_assoc, rsub, h9, padd0, BitVec.toNat_ofNat]; omega)
  have w1 := wr_in (P := (s.regs.r10.toBitVec ↦ₛ (A ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 18 ||| 240#32)] ++ x.buf.drop (A ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 18 ||| 240#32)]).length)) ∗
        s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
          (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
            (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1)) ∗ R)) (a := s.regs.r10.toBitVec)
    (ea := s.regs.r10.toBitVec + s.regs.r9.toBitVec + 1#64)
    (bs := A ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 18 ||| 240#32)] ++ x.buf.drop (A ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 18 ||| 240#32)]).length) (off := (A ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 18 ||| 240#32)]).length) (w := .W8)
    (v := BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 12 &&& 63#32 ||| 128#32)) (by xent) (by rw [h9, padd, hq1])
    (by simp only [Width.bytes, List.length_append, List.length_drop, List.length_singleton]; omega)
  rw [win_store1] at w1
  xstep 5
  clear w1 hwd1
  have hq2 : (A ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 18 ||| 240#32)] ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 12 &&& 63#32 ||| 128#32)]).length = A.length + 2 := by
    simp only [List.length_append, List.length_singleton] <;> omega
  have hwd2 : X86WP.WrOK (s.regs.r10.toBitVec + s.regs.r9.toBitVec + 2#64) 1 :=
    X86WP.WrOK.within hwr (by rw [BitVec.add_assoc, rsub, h9, padd0, BitVec.toNat_ofNat]; omega)
  have w2 := wr_in (P := (s.regs.r10.toBitVec ↦ₛ (A ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 18 ||| 240#32)] ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 12 &&& 63#32 ||| 128#32)] ++ x.buf.drop (A ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 18 ||| 240#32)] ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 12 &&& 63#32 ||| 128#32)]).length)) ∗
        s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
          (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
            (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1)) ∗ R)) (a := s.regs.r10.toBitVec)
    (ea := s.regs.r10.toBitVec + s.regs.r9.toBitVec + 2#64)
    (bs := A ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 18 ||| 240#32)] ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 12 &&& 63#32 ||| 128#32)] ++ x.buf.drop (A ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 18 ||| 240#32)] ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 12 &&& 63#32 ||| 128#32)]).length) (off := (A ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 18 ||| 240#32)] ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 12 &&& 63#32 ||| 128#32)]).length) (w := .W8)
    (v := BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 6 &&& 63#32 ||| 128#32)) (by xent) (by rw [h9, padd, hq2])
    (by simp only [Width.bytes, List.length_append, List.length_drop, List.length_singleton]; omega)
  rw [win_store1] at w2
  xstep 3
  clear w2 hwd2
  have hq3 : (A ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 18 ||| 240#32)] ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 12 &&& 63#32 ||| 128#32)] ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 6 &&& 63#32 ||| 128#32)]).length = A.length + 3 := by
    simp only [List.length_append, List.length_singleton] <;> omega
  have hwd3 : X86WP.WrOK (s.regs.r10.toBitVec + s.regs.r9.toBitVec + 3#64) 1 :=
    X86WP.WrOK.within hwr (by rw [BitVec.add_assoc, rsub, h9, padd0, BitVec.toNat_ofNat]; omega)
  have w3 := wr_in (P := (s.regs.r10.toBitVec ↦ₛ (A ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 18 ||| 240#32)] ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 12 &&& 63#32 ||| 128#32)] ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 6 &&& 63#32 ||| 128#32)] ++ x.buf.drop (A ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 18 ||| 240#32)] ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 12 &&& 63#32 ||| 128#32)] ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 6 &&& 63#32 ||| 128#32)]).length)) ∗
        s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
          (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
            (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1)) ∗ R)) (a := s.regs.r10.toBitVec)
    (ea := s.regs.r10.toBitVec + s.regs.r9.toBitVec + 3#64)
    (bs := A ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 18 ||| 240#32)] ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 12 &&& 63#32 ||| 128#32)] ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 6 &&& 63#32 ||| 128#32)] ++ x.buf.drop (A ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 18 ||| 240#32)] ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 12 &&& 63#32 ||| 128#32)] ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 6 &&& 63#32 ||| 128#32)]).length) (off := (A ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 18 ||| 240#32)] ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 12 &&& 63#32 ||| 128#32)] ++ [BitVec.setWidth 8 (BitVec.ofNat 32 c >>> 6 &&& 63#32 ||| 128#32)]).length) (w := .W8)
    (v := BitVec.setWidth 8 (BitVec.ofNat 32 c &&& 63#32 ||| 128#32)) (by xent) (by rw [h9, padd, hq3])
    (by simp only [Width.bytes, List.length_append, List.length_drop, List.length_singleton]; omega)
  rw [win_store1] at w3
  xstep 4
  clear w3 hwd3
  rw [st0 hc1.2, st1 hc1.2, st2 hc1.2, st3 hc1.2]
  have hw : bytesU [BitVec.ofNat 8 (c / 262144 + 0xF0), BitVec.ofNat 8 (c / 4096 % 64 + 0x80), BitVec.ofNat 8 (c / 64 % 64 + 0x80), BitVec.ofNat 8 (c % 64 + 0x80)] = String.utf8EncodeChar (Char.ofNat c) := by
    rw [enc4 hc1.1 hc1.2]; exact bytesU_ofNat4 _ _ _ _
  have hlen : (A ++ [BitVec.ofNat 8 (c / 262144 + 0xF0), BitVec.ofNat 8 (c / 4096 % 64 + 0x80), BitVec.ofNat 8 (c / 64 % 64 + 0x80), BitVec.ofNat 8 (c % 64 + 0x80)]).length = A.length + 4 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  have hlist : A ++ [BitVec.ofNat 8 (c / 262144 + 0xF0)] ++ [BitVec.ofNat 8 (c / 4096 % 64 + 0x80)] ++
      [BitVec.ofNat 8 (c / 64 % 64 + 0x80)] ++ [BitVec.ofNat 8 (c % 64 + 0x80)] = A ++ [BitVec.ofNat 8 (c / 262144 + 0xF0), BitVec.ofNat 8 (c / 4096 % 64 + 0x80), BitVec.ofNat 8 (c / 64 % 64 + 0x80), BitVec.ofNat 8 (c % 64 + 0x80)] := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  generalize hb0 : BitVec.ofNat 8 (c / 262144 + 0xF0) = b0 at hw hlen hlist ⊢
  generalize hb1 : BitVec.ofNat 8 (c / 4096 % 64 + 0x80) = b1 at hw hlen hlist ⊢
  generalize hb2 : BitVec.ofNat 8 (c / 64 % 64 + 0x80) = b2 at hw hlen hlist ⊢
  generalize hb3 : BitVec.ofNat 8 (c % 64 + 0x80) = b3 at hw hlen hlist ⊢
  xcut (.copy (i + 12) (A ++ [b0, b1, b2, b3]))
  · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, by rw [hdx]; exact padd x.p i 12, by rw [h9, padd0, hlen], h10, h11, by omega,
      hn12, hcopy.step hchar hw, hwr⟩
  · rw [hlist] at hm
    xsep hm
  · exact lex_lt_of_lt (by decide) (by omega)

/-- The tail of `ps_str__u` from the test for a second `\u` on (`b11` from its 29th entry). The block has no
label there, so this part of the region of `.u` is a lemma of its own; `r_u` applies it to its last goal. -/
def bU2 : Program := ⸨prog|
  cmpb $92, 6(%rdx)
  jne ps_str__bad
  cmpb $117, 7(%rdx)
  jne ps_str__bad
  movzbl 8(%rdx), %edi
  movzbl 256(%r8,%rdi), %edi
  cmpl $15, %edi
  ja cl_reject
  movzbl 9(%rdx), %ecx
  movzbl 256(%r8,%rcx), %ecx
  cmpl $15, %ecx
  ja cl_reject
  shll $4, %edi
  orl %ecx, %edi
  movzbl 10(%rdx), %ecx
  movzbl 256(%r8,%rcx), %ecx
  cmpl $15, %ecx
  ja cl_reject
  shll $4, %edi
  orl %ecx, %edi
  movzbl 11(%rdx), %ecx
  movzbl 256(%r8,%rcx), %ecx
  cmpl $15, %ecx
  ja cl_reject
  shll $4, %edi
  orl %ecx, %edi
  subl $56320, %edi
  cmpl $1023, %edi
  ja ps_str__bad
  subl $55296, %eax
  shll $10, %eax
  addl %edi, %eax
  addl $65536, %eax
  leaq 4(%r9), %rcx
  cmpq 2176(%r14), %rcx
  ja cl_exhausted
  movl %eax, %ecx
  shrl $18, %ecx
  orl $240, %ecx
  movb %cl, (%r10,%r9)
  movl %eax, %ecx
  shrl $12, %ecx
  andl $63, %ecx
  orl $128, %ecx
  movb %cl, 1(%r10,%r9)
  movl %eax, %ecx
  shrl $6, %ecx
  andl $63, %ecx
  orl $128, %ecx
  movb %cl, 2(%r10,%r9)
  andl $63, %eax
  orl $128, %eax
  movb %al, 3(%r10,%r9)
  addq $4, %r9
  addq $12, %rdx
  jmp ps_str__copy⸩

/-- `\uXXXX` with a high surrogate `u`: the low one, the four bytes of the character, on in COPY mode. -/
theorem u_low {k : Nat} (x : StrArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (i : Nat) (A : List (BitVec 8)) (s : MachineData) (u v2 v3 v4 v5 : Nat) (hC : Common x t s)
    (hdx : s.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 i) (h9 : s.regs.r9.toBitVec = BitVec.ofNat 64 A.length)
    (h10 : s.regs.r10.toBitVec = x.base) (h11 : s.regs.r11.toBitVec = 1#64) (hA : A.length ≤ x.cap)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 u)
    (hbs : x.L.getD i 0#8 = 92#8) (hbu : x.L.getD (i + 1) 0#8 = 117#8)
    (hh2 : hexOfN (x.L.getD (i + 2) 0#8).toNat = v2) (hh3 : hexOfN (x.L.getD (i + 3) 0#8).toNat = v3)
    (hh4 : hexOfN (x.L.getD (i + 4) 0#8).toNat = v4) (hh5 : hexOfN (x.L.getD (i + 5) 0#8).toNat = v5)
    (hv2 : v2 ≤ 15) (hv3 : v3 ≤ 15) (hv4 : v4 ≤ 15) (hv5 : v5 ≤ 15) (hu : hex4N v2 v3 v4 v5 = u)
    (hhi : 0xD800 ≤ u ∧ u < 0xDC00) (hn6 : 0x0A#8 ∉ x.L.take (i + 6)) (hcopy : CopyOk x.L i A)
    (hwr : X86WP.WrOK s.regs.r10.toBitVec (x.cap)) :
    X86WP.wpS bU2
      (fun s' => X86WP.Runs (Host.addrOf (k + List.length b0 + List.length b1 + List.length b2 + List.length b3 + List.length b4 + List.length b5 + List.length b6 + List.length b7 + List.length b8 + List.length b9 + List.length b10 + List.length b11)) s'
        ((cuts x R ra t).Tgt (psStrC.Outcome 0 x R ra t) (lex W (x.L.length - i) 4)))
      (fun a s' => X86WP.Runs a s' ((cuts x R ra t).Tgt (psStrC.Outcome 0 x R ra t) (lex W (x.L.length - i) 4)))
      s (SepProp.Satisfies (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R))) := by
  obtain ⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩ := hC
  have hL := hinv.2
  have hi14 := lf_bound hinv hn6
  have r6 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (addr := s.regs.rdx.toBitVec + 6#64) (i + 6) .W8 (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx]; exact padd x.p i 6)
  have a6 : X86WP.RdOK (s.regs.rdx.toBitVec + 6#64) 1 :=
    X86WP.RdOK.within hrL (by rw [hdx, padd, off_toNat (by omega)]; omega)
  rw [show Width.W8.bytes = 1 from rfl, load8 _ _ (by omega)] at r6
  have r7 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (addr := s.regs.rdx.toBitVec + 7#64) (i + 7) .W8 (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx]; exact padd x.p i 7)
  have a7 : X86WP.RdOK (s.regs.rdx.toBitVec + 7#64) 1 :=
    X86WP.RdOK.within hrL (by rw [hdx, padd, off_toNat (by omega)]; omega)
  rw [show Width.W8.bytes = 1 from rfl, load8 _ _ (by omega)] at r7
  xstep 4
  · xcut (.bad i (((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗ (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗
          ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗ (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, nmem_le hn6 (by omega)⟩
    · exact hm
    · exact lex_lt_of_eq (by omega)
  · xcut (.bad i (((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗ (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗
          ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗ (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, nmem_le hn6 (by omega)⟩
    · exact hm
    · exact lex_lt_of_eq (by omega)
  clear r6 a6 r7 a7
  have hb6 : x.L.getD (i + 6) 0#8 = 92#8 := ‹_›
  have hb7 : x.L.getD (i + 7) 0#8 = 117#8 := ‹_›
  have hn7 : 0x0A#8 ∉ x.L.take (i + 7) := nmem_succ (by omega) hn6 (by rw [hb6]; decide)
  have hn8 : 0x0A#8 ∉ x.L.take (i + 8) := nmem_succ (by omega) hn7 (by rw [hb7]; decide)
  have r8 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (addr := s.regs.rdx.toBitVec + 8#64) (i + 8) .W8 (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx]; exact padd x.p i 8)
  have a8 : X86WP.RdOK (s.regs.rdx.toBitVec + 8#64) 1 :=
    X86WP.RdOK.within hrL (by rw [hdx, padd, off_toNat (by omega)]; omega)
  rw [show Width.W8.bytes = 1 from rfl, load8 _ _ (by omega)] at r8
  have x8 := hex_rd (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (by xent) (x.L.getD (i + 8) 0#8).isLt (hex_addr h8)
  have c8 : X86WP.RdOK (s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (x.L.getD (i + 8) 0#8)) +
      256#64) 1 := by
    rw [hex_addr h8]; exact X86WP.RdOK.within hrC (by rw [off_toNat (by have := (x.L.getD (i + 8) 0#8).isLt; omega)]; have := (x.L.getD (i + 8) 0#8).isLt; omega)
  have hl8 := hexOfN_le (x.L.getD (i + 8) 0#8).toNat
  generalize hh8 : hexOfN (x.L.getD (i + 8) 0#8).toNat = v8 at x8 hl8
  xstep 4
  · xend
    exact ps_end (by first | exact rej | exact exh) hsaved hdf hkept hm
  clear r8 a8 x8 c8
  have r9 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (addr := s.regs.rdx.toBitVec + 9#64) (i + 9) .W8 (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx]; exact padd x.p i 9)
  have a9 : X86WP.RdOK (s.regs.rdx.toBitVec + 9#64) 1 :=
    X86WP.RdOK.within hrL (by rw [hdx, padd, off_toNat (by omega)]; omega)
  rw [show Width.W8.bytes = 1 from rfl, load8 _ _ (by omega)] at r9
  have x9 := hex_rd (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (by xent) (x.L.getD (i + 9) 0#8).isLt (hex_addr h8)
  have c9 : X86WP.RdOK (s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (x.L.getD (i + 9) 0#8)) +
      256#64) 1 := by
    rw [hex_addr h8]; exact X86WP.RdOK.within hrC (by rw [off_toNat (by have := (x.L.getD (i + 9) 0#8).isLt; omega)]; have := (x.L.getD (i + 9) 0#8).isLt; omega)
  have hl9 := hexOfN_le (x.L.getD (i + 9) 0#8).toNat
  generalize hh9 : hexOfN (x.L.getD (i + 9) 0#8).toNat = v9 at x9 hl9
  xstep 6
  · xend
    exact ps_end (by first | exact rej | exact exh) hsaved hdf hkept hm
  clear r9 a9 x9 c9
  have r10 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (addr := s.regs.rdx.toBitVec + 10#64) (i + 10) .W8 (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx]; exact padd x.p i 10)
  have a10 : X86WP.RdOK (s.regs.rdx.toBitVec + 10#64) 1 :=
    X86WP.RdOK.within hrL (by rw [hdx, padd, off_toNat (by omega)]; omega)
  rw [show Width.W8.bytes = 1 from rfl, load8 _ _ (by omega)] at r10
  have x10 := hex_rd (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (by xent) (x.L.getD (i + 10) 0#8).isLt (hex_addr h8)
  have c10 : X86WP.RdOK (s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (x.L.getD (i + 10) 0#8)) +
      256#64) 1 := by
    rw [hex_addr h8]; exact X86WP.RdOK.within hrC (by rw [off_toNat (by have := (x.L.getD (i + 10) 0#8).isLt; omega)]; have := (x.L.getD (i + 10) 0#8).isLt; omega)
  have hl10 := hexOfN_le (x.L.getD (i + 10) 0#8).toNat
  generalize hh10 : hexOfN (x.L.getD (i + 10) 0#8).toNat = v10 at x10 hl10
  xstep 6
  · xend
    exact ps_end (by first | exact rej | exact exh) hsaved hdf hkept hm
  clear r10 a10 x10 c10
  have r11 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (addr := s.regs.rdx.toBitVec + 11#64) (i + 11) .W8 (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx]; exact padd x.p i 11)
  have a11 : X86WP.RdOK (s.regs.rdx.toBitVec + 11#64) 1 :=
    X86WP.RdOK.within hrL (by rw [hdx, padd, off_toNat (by omega)]; omega)
  rw [show Width.W8.bytes = 1 from rfl, load8 _ _ (by omega)] at r11
  have x11 := hex_rd (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (by xent) (x.L.getD (i + 11) 0#8).isLt (hex_addr h8)
  have c11 : X86WP.RdOK (s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (x.L.getD (i + 11) 0#8)) +
      256#64) 1 := by
    rw [hex_addr h8]; exact X86WP.RdOK.within hrC (by rw [off_toNat (by have := (x.L.getD (i + 11) 0#8).isLt; omega)]; have := (x.L.getD (i + 11) 0#8).isLt; omega)
  have hl11 := hexOfN_le (x.L.getD (i + 11) 0#8).toNat
  generalize hh11 : hexOfN (x.L.getD (i + 11) 0#8).toNat = v11 at x11 hl11
  xstep 7
  · xend
    exact ps_end (by first | exact rej | exact exh) hsaved hdf hkept hm
  clear r11 a11 x11 c11
  have hv8 := hex_le hl8 ‹_›
  have hv9 := hex_le hl9 ‹_›
  have hv10 := hex_le hl10 ‹_›
  have hv11 := hex_le hl11 ‹_›
  rw [hex4_val hv8 hv9 hv10 hv11]
  have hlo16 := hex4_lt hv8 hv9 hv10 hv11
  generalize hlo : hex4N v8 v9 v10 v11 = lo at hlo16 ⊢
  xstep 2
  · xcut (.bad i (((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗ (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗
          ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗ (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, nmem_le hn6 (by omega)⟩
    · exact hm
    · exact lex_lt_of_eq (by omega)
  have hlr := lo_range hlo16 ‹_›
  have hn9 := nolf_hex (by omega) hn8 hh8 hv8
  have hn10 := nolf_hex (by omega) hn9 hh9 hv9
  have hn11 := nolf_hex (by omega) hn10 hh10 hv10
  have hn12 : 0x0A#8 ∉ x.L.take (i + 12) := nolf_hex (by omega) hn11 hh11 hv11
  have hchar : ConLeche.Json.StrChar (bytesU ((x.L.drop i).take 12)) (Char.ofNat (pairN u lo)) := by
    rw [← hu, ← hlo]
    exact pair_char (by omega) hbs hbu hb6 hb7 hh2 hh3 hh4 hh5 hh8 hh9 hh10 hh11 hv2 hv3 hv4 hv5 hv8 hv9 hv10
      hv11 (by rw [hu]; exact hhi.1) (by rw [hu]; exact hhi.2) (by rw [hlo]; exact hlr.1) (by rw [hlo]; exact hlr.2)
  exact u_store x R ra t i A _ u lo (by exact ⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩) (by exact hdx) (by exact h9) (by exact h10)
    (by exact h11) hA (by exact hrax) (by rfl) hhi hlr hchar hn12 hcopy (by exact hwr)

theorem r_u {k : Nat} (hk : XInfixAt code k) (x : StrArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (i : Nat) (A : List (BitVec 8)) :
    (cuts x R ra t).Region (psStrC.Outcome 0 x R ra t) (.u i A) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, h9, h10, h11, hA, hbs, hbu, hnolf, hcopy, hwr⟩ := hpre
  have hi10 := lf_bound hinv hnolf
  have hL := hinv.2
  have r2 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (addr := s.regs.rdx.toBitVec + 2#64) (i + 2) .W8 (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx]; exact padd x.p i 2)
  have a2 : X86WP.RdOK (s.regs.rdx.toBitVec + 2#64) 1 :=
    X86WP.RdOK.within hrL (by rw [hdx, padd, off_toNat (by omega)]; omega)
  rw [show Width.W8.bytes = 1 from rfl, load8 _ _ (by omega)] at r2
  have x2 := hex_rd (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (by xent) (x.L.getD (i + 2) 0#8).isLt (hex_addr h8)
  have c2 : X86WP.RdOK (s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (x.L.getD (i + 2) 0#8)) +
      256#64) 1 := by
    rw [hex_addr h8]; exact X86WP.RdOK.within hrC (by rw [off_toNat (by have := (x.L.getD (i + 2) 0#8).isLt; omega)]; have := (x.L.getD (i + 2) 0#8).isLt; omega)
  have hl2 := hexOfN_le (x.L.getD (i + 2) 0#8).toNat
  generalize hh2 : hexOfN (x.L.getD (i + 2) 0#8).toNat = v2 at x2 hl2
  xstep 5
  · xend
    exact ps_end (by first | exact rej | exact exh) hsaved hdf hkept hm
  clear r2 a2 x2 c2
  have r3 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (addr := s.regs.rdx.toBitVec + 3#64) (i + 3) .W8 (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx]; exact padd x.p i 3)
  have a3 : X86WP.RdOK (s.regs.rdx.toBitVec + 3#64) 1 :=
    X86WP.RdOK.within hrL (by rw [hdx, padd, off_toNat (by omega)]; omega)
  rw [show Width.W8.bytes = 1 from rfl, load8 _ _ (by omega)] at r3
  have x3 := hex_rd (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (by xent) (x.L.getD (i + 3) 0#8).isLt (hex_addr h8)
  have c3 : X86WP.RdOK (s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (x.L.getD (i + 3) 0#8)) +
      256#64) 1 := by
    rw [hex_addr h8]; exact X86WP.RdOK.within hrC (by rw [off_toNat (by have := (x.L.getD (i + 3) 0#8).isLt; omega)]; have := (x.L.getD (i + 3) 0#8).isLt; omega)
  have hl3 := hexOfN_le (x.L.getD (i + 3) 0#8).toNat
  generalize hh3 : hexOfN (x.L.getD (i + 3) 0#8).toNat = v3 at x3 hl3
  xstep 6
  · xend
    exact ps_end (by first | exact rej | exact exh) hsaved hdf hkept hm
  clear r3 a3 x3 c3
  have r4 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (addr := s.regs.rdx.toBitVec + 4#64) (i + 4) .W8 (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx]; exact padd x.p i 4)
  have a4 : X86WP.RdOK (s.regs.rdx.toBitVec + 4#64) 1 :=
    X86WP.RdOK.within hrL (by rw [hdx, padd, off_toNat (by omega)]; omega)
  rw [show Width.W8.bytes = 1 from rfl, load8 _ _ (by omega)] at r4
  have x4 := hex_rd (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (by xent) (x.L.getD (i + 4) 0#8).isLt (hex_addr h8)
  have c4 : X86WP.RdOK (s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (x.L.getD (i + 4) 0#8)) +
      256#64) 1 := by
    rw [hex_addr h8]; exact X86WP.RdOK.within hrC (by rw [off_toNat (by have := (x.L.getD (i + 4) 0#8).isLt; omega)]; have := (x.L.getD (i + 4) 0#8).isLt; omega)
  have hl4 := hexOfN_le (x.L.getD (i + 4) 0#8).toNat
  generalize hh4 : hexOfN (x.L.getD (i + 4) 0#8).toNat = v4 at x4 hl4
  xstep 6
  · xend
    exact ps_end (by first | exact rej | exact exh) hsaved hdf hkept hm
  clear r4 a4 x4 c4
  have r5 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (addr := s.regs.rdx.toBitVec + 5#64) (i + 5) .W8 (by xent)
    (by simp only [Width.bytes]; omega) (by rw [hdx]; exact padd x.p i 5)
  have a5 : X86WP.RdOK (s.regs.rdx.toBitVec + 5#64) 1 :=
    X86WP.RdOK.within hrL (by rw [hdx, padd, off_toNat (by omega)]; omega)
  rw [show Width.W8.bytes = 1 from rfl, load8 _ _ (by omega)] at r5
  have x5 := hex_rd (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (by xent) (x.L.getD (i + 5) 0#8).isLt (hex_addr h8)
  have c5 : X86WP.RdOK (s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (x.L.getD (i + 5) 0#8)) +
      256#64) 1 := by
    rw [hex_addr h8]; exact X86WP.RdOK.within hrC (by rw [off_toNat (by have := (x.L.getD (i + 5) 0#8).isLt; omega)]; have := (x.L.getD (i + 5) 0#8).isLt; omega)
  have hl5 := hexOfN_le (x.L.getD (i + 5) 0#8).toNat
  generalize hh5 : hexOfN (x.L.getD (i + 5) 0#8).toNat = v5 at x5 hl5
  xstep 7
  · xend
    exact ps_end (by first | exact rej | exact exh) hsaved hdf hkept hm
  clear r5 a5 x5 c5
  have hv2 := hex_le hl2 ‹_›
  have hv3 := hex_le hl3 ‹_›
  have hv4 := hex_le hl4 ‹_›
  have hv5 := hex_le hl5 ‹_›
  rw [hex4_val hv2 hv3 hv4 hv5]
  have hu16 := hex4_lt hv2 hv3 hv4 hv5
  generalize hu : hex4N v2 v3 v4 v5 = u at hu16 ⊢
  rw [sw_ofNat (by omega)]
  have hn3 := nolf_hex (by omega) hnolf hh2 hv2
  have hn4 := nolf_hex (by omega) hn3 hh3 hv3
  have hn5 := nolf_hex (by omega) hn4 hh4 hv4
  have hn6 : 0x0A#8 ∉ x.L.take (i + 6) := nolf_hex (by omega) hn5 hh5 hv5
  xstep 5
  ·
    rename_i hlt
    have hlt' : u < 0xD800 := by simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hlt; omega
    xcut (.ubmp i A u)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, h9, h10, h11, hA,
        by first | rfl | trivial, hu16, Or.inl hlt', ?_, hn6, hcopy, hwr⟩
      rw [← hu]; exact bmp_char (by omega) hbs hbu hh2 hh3 hh4 hh5 hv2 hv3 hv4 hv5 (by rw [hu]; exact Or.inl hlt')
    · exact hm
    · exact lex_lt_of_eq (by omega)
  ·
    rename_i hge
    have hge' : 0xE000 ≤ u := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hge
      omega
    xcut (.ubmp i A u)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, h9, h10, h11, hA,
        by first | rfl | trivial, hu16, Or.inr hge', ?_, hn6, hcopy, hwr⟩
      rw [← hu]; exact bmp_char (by omega) hbs hbu hh2 hh3 hh4 hh5 hv2 hv3 hv4 hv5 (by rw [hu]; exact Or.inr hge')
    · exact hm
    · exact lex_lt_of_eq (by omega)
  · xcut (.bad i (((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗ (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗
          ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗ (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, nmem_le hnolf (by omega)⟩
    · exact hm
    · exact lex_lt_of_eq (by omega)
  have q1 : (BitVec.ofNat 32 u).ult 55296#32 = false := ‹_›
  have q3 : (BitVec.setWidth 32 (BitVec.ofNat 64 u)).ult 56320#32 = true := ‹_›
  have hhi : 0xD800 ≤ u ∧ u < 0xDC00 := by simp only [BitVec.ult, decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at q1 q3; omega
  exact u_low x R ra t i A _ u v2 v3 v4 v5 (by exact ⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩) (by exact hdx) (by exact h9) (by exact h10)
    (by exact h11) hA (by rfl) hbs hbu hh2 hh3 hh4 hh5 hv2 hv3 hv4 hv5 hu hhi hn6 hcopy (by exact hwr)

omit [XHost] in
theorem sw32_ofNat (u : Nat) : BitVec.setWidth 32 (BitVec.ofNat 64 u) = BitVec.ofNat 32 u := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem sw8_ofNat (u : Nat) : BitVec.setWidth 8 (BitVec.ofNat 64 u) = BitVec.ofNat 8 u := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- `cmpl $n, %eax` with `jb` taken, `eax` the character `u`. -/
theorem u_lt {w : BitVec 64} {u n : Nat} (hw : w = BitVec.ofNat 64 u) (hu : u < 2 ^ 32) (hn : n < 2 ^ 32)
    (h : (BitVec.setWidth 32 w).ult (BitVec.ofNat 32 n) = true) : u < n := by
  subst hw
  rw [sw32_ofNat u] at h
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h
  omega

omit [XHost] in
/-- `cmpl $n, %eax` with `jae` taken. -/
theorem u_ge {w : BitVec 64} {u n : Nat} (hw : w = BitVec.ofNat 64 u) (hu : u < 2 ^ 32) (hn : n < 2 ^ 32)
    (h : (BitVec.setWidth 32 w).ult (BitVec.ofNat 32 n) = false) : n ≤ u := by
  subst hw
  rw [sw32_ofNat u] at h
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat] at h
  omega

omit [XHost] in
/-- The first byte of a 2-byte UTF-8 sequence, as `shrl $6; orl $192` makes it. -/
theorem sb0 {u : Nat} (h : u < 0x800) :
    BitVec.setWidth 8 (BitVec.ofNat 32 u >>> 6 ||| 192#32) = BitVec.ofNat 8 (u / 64 + 0xC0) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_or, shr_toNat 6 (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (192 : Nat) % 2 ^ 32 = 192 from rfl, show (2 : Nat) ^ 6 = 64 from rfl,
    nat_or_low (k := 6) (by omega) ⟨3, rfl⟩]
  omega

omit [XHost] in
/-- The first byte of a 3-byte UTF-8 sequence, as `shrl $12; orl $224` makes it. -/
theorem sc0 {u : Nat} (h : u < 0x10000) :
    BitVec.setWidth 8 (BitVec.ofNat 32 u >>> 12 ||| 224#32) = BitVec.ofNat 8 (u / 4096 + 0xE0) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_or, shr_toNat 12 (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (224 : Nat) % 2 ^ 32 = 224 from rfl, show (2 : Nat) ^ 12 = 4096 from rfl,
    nat_or_low (k := 5) (by omega) ⟨7, rfl⟩]
  omega

theorem r_ubmp {k : Nat} (hk : XInfixAt code k) (x : StrArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (i : Nat) (A : List (BitVec 8)) (u : Nat) :
    (cuts x R ra t).Region (psStrC.Outcome 0 x R ra t) (.ubmp i A u) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, h9, h10, h11, hA, hrax, hu, hsur, hchar, hnolf, hcopy, hwr⟩ := hpre
  have hi6 := lf_bound hinv hnolf
  have hL := hinv.2
  xrun hk
  · xend
    exact ps_end (by first | exact rej | exact exh) hsaved hdf hkept hm
  ·
    rename_i hlt hroom
    have hu1 : u < 128 := u_lt hrax (by omega) (by decide) hlt
    have hA' : A.length < x.cap := by
      rw [h9] at hroom
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hroom; omega
    have hwd0 : X86WP.WrOK (s.regs.r10.toBitVec + s.regs.r9.toBitVec) 1 :=
      X86WP.WrOK.within hwr (by rw [rsub, h9, BitVec.toNat_ofNat]; omega)
    have w0 := wr_in (P := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (a := s.regs.r10.toBitVec)
      (ea := s.regs.r10.toBitVec + s.regs.r9.toBitVec)
      (bs := A ++ x.buf.drop A.length) (off := A.length) (w := .W8)
      (v := BitVec.setWidth 8 s.regs.rax.toBitVec) (by xent) (by rw [h9])
      (by simp only [Width.bytes, List.length_append, List.length_drop]; omega)
    rw [win_store1] at w0
    xrun hk
    clear w0 hwd0
    rw [hrax, sw8_ofNat]
    have hw : bytesU [BitVec.ofNat 8 u] = String.utf8EncodeChar (Char.ofNat u) := by
      rw [enc1 hu1]; rfl
    have hlen : (A ++ [BitVec.ofNat 8 u]).length = A.length + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil]
    generalize hb0 : BitVec.ofNat 8 u = b0 at hw hlen ⊢
    xcut (.copy (i + 6) (A ++ [b0]))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩,
        by rw [hdx]; exact padd x.p i 6, by rw [h9, ofNat_succ, hlen], h10, h11, by omega,
        hnolf, hcopy.step hchar hw, hwr⟩
    · xsep hm
    · exact lex_lt_of_lt (by decide) (by omega)
  · xend
    exact ps_end (by first | exact rej | exact exh) hsaved hdf hkept hm
  ·
    have hu1 : 128 ≤ u :=
      u_ge hrax (by omega) (by decide) ‹(BitVec.setWidth 32 s.regs.rax.toBitVec).ult 128#32 = false›
    have hu2 : u < 2048 :=
      u_lt hrax (by omega) (by decide) ‹(BitVec.setWidth 32 s.regs.rax.toBitVec).ult 2048#32 = true›
    have hroom : (BitVec.ofNat 64 x.cap).ult (s.regs.r9.toBitVec + 2#64) = false := ‹_›
    have hA' : A.length + 2 ≤ x.cap := by
      rw [h9] at hroom
      exact room_ok hcap hA (by decide) hroom
    have hwd0 : X86WP.WrOK (s.regs.r10.toBitVec + s.regs.r9.toBitVec) 1 :=
      X86WP.WrOK.within hwr (by rw [rsub, h9, BitVec.toNat_ofNat]; omega)
    have w0 := wr_in (P := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (a := s.regs.r10.toBitVec)
      (ea := s.regs.r10.toBitVec + s.regs.r9.toBitVec)
      (bs := A ++ x.buf.drop A.length) (off := A.length) (w := .W8)
      (v := BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 6 ||| 192#32)) (by xent) (by rw [h9])
      (by simp only [Width.bytes, List.length_append, List.length_drop]; omega)
    rw [win_store1] at w0
    xrun hk
    clear w0 hwd0
    have hq1 : (A ++ [BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 6 ||| 192#32)]).length = A.length + 1 := by
      simp only [List.length_append, List.length_singleton] <;> omega
    have hwd1 : X86WP.WrOK (s.regs.r10.toBitVec + s.regs.r9.toBitVec + 1#64) 1 :=
      X86WP.WrOK.within hwr (by rw [BitVec.add_assoc, rsub, h9, padd0, BitVec.toNat_ofNat]; omega)
    have w1 := wr_in (P := (s.regs.r10.toBitVec ↦ₛ (A ++ [BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 6 ||| 192#32)] ++ x.buf.drop (A ++ [BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 6 ||| 192#32)]).length)) ∗
          s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
          (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
            (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1)) ∗ R)) (a := s.regs.r10.toBitVec)
      (ea := s.regs.r10.toBitVec + s.regs.r9.toBitVec + 1#64)
      (bs := A ++ [BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 6 ||| 192#32)] ++ x.buf.drop (A ++ [BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 6 ||| 192#32)]).length) (off := (A ++ [BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 6 ||| 192#32)]).length) (w := .W8)
      (v := BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec &&& 63#32 ||| 128#32)) (by xent) (by rw [h9, padd, hq1])
      (by simp only [Width.bytes, List.length_append, List.length_drop, List.length_singleton]; omega)
    rw [win_store1] at w1
    xrun hk
    clear w1 hwd1
    rw [hrax, sw32_ofNat u]
    rw [sb0 hu2, st3 (c := u) (by omega)]
    have hw : bytesU [BitVec.ofNat 8 (u / 64 + 0xC0), BitVec.ofNat 8 (u % 64 + 0x80)] = String.utf8EncodeChar (Char.ofNat u) := by
      rw [enc2 hu1 hu2]; rfl
    have hlen : (A ++ [BitVec.ofNat 8 (u / 64 + 0xC0), BitVec.ofNat 8 (u % 64 + 0x80)]).length = A.length + 2 := by
      simp only [List.length_append, List.length_cons, List.length_nil]
    have hlist : A ++ [BitVec.ofNat 8 (u / 64 + 0xC0)] ++ [BitVec.ofNat 8 (u % 64 + 0x80)] = A ++ [BitVec.ofNat 8 (u / 64 + 0xC0), BitVec.ofNat 8 (u % 64 + 0x80)] := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    generalize hb0 : BitVec.ofNat 8 (u / 64 + 0xC0) = b0 at hw hlen hlist ⊢
    generalize hb1 : BitVec.ofNat 8 (u % 64 + 0x80) = b1 at hw hlen hlist ⊢
    xcut (.copy (i + 6) (A ++ [b0, b1]))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩,
        by rw [hdx]; exact padd x.p i 6, by rw [h9, padd0, hlen], h10, h11, by omega,
        hnolf, hcopy.step hchar hw, hwr⟩
    · rw [hlist] at hm
      xsep hm
    · exact lex_lt_of_lt (by decide) (by omega)
  · xend
    exact ps_end (by first | exact rej | exact exh) hsaved hdf hkept hm
  ·
    have hu2 : 2048 ≤ u :=
      u_ge hrax (by omega) (by decide) ‹(BitVec.setWidth 32 s.regs.rax.toBitVec).ult 2048#32 = false›
    have hroom : (BitVec.ofNat 64 x.cap).ult (s.regs.r9.toBitVec + 3#64) = false := ‹_›
    have hA' : A.length + 3 ≤ x.cap := by
      rw [h9] at hroom
      exact room_ok hcap hA (by decide) hroom
    have hwd0 : X86WP.WrOK (s.regs.r10.toBitVec + s.regs.r9.toBitVec) 1 :=
      X86WP.WrOK.within hwr (by rw [rsub, h9, BitVec.toNat_ofNat]; omega)
    have w0 := wr_in (P := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R)) (a := s.regs.r10.toBitVec)
      (ea := s.regs.r10.toBitVec + s.regs.r9.toBitVec)
      (bs := A ++ x.buf.drop A.length) (off := A.length) (w := .W8)
      (v := BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 12 ||| 224#32)) (by xent) (by rw [h9])
      (by simp only [Width.bytes, List.length_append, List.length_drop]; omega)
    rw [win_store1] at w0
    xrun hk
    clear w0 hwd0
    have hq1 : (A ++ [BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 12 ||| 224#32)]).length = A.length + 1 := by
      simp only [List.length_append, List.length_singleton] <;> omega
    have hwd1 : X86WP.WrOK (s.regs.r10.toBitVec + s.regs.r9.toBitVec + 1#64) 1 :=
      X86WP.WrOK.within hwr (by rw [BitVec.add_assoc, rsub, h9, padd0, BitVec.toNat_ofNat]; omega)
    have w1 := wr_in (P := (s.regs.r10.toBitVec ↦ₛ (A ++ [BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 12 ||| 224#32)] ++ x.buf.drop (A ++ [BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 12 ||| 224#32)]).length)) ∗
          s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
          (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
            (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1)) ∗ R)) (a := s.regs.r10.toBitVec)
      (ea := s.regs.r10.toBitVec + s.regs.r9.toBitVec + 1#64)
      (bs := A ++ [BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 12 ||| 224#32)] ++ x.buf.drop (A ++ [BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 12 ||| 224#32)]).length) (off := (A ++ [BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 12 ||| 224#32)]).length) (w := .W8)
      (v := BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 6 &&& 63#32 ||| 128#32)) (by xent) (by rw [h9, padd, hq1])
      (by simp only [Width.bytes, List.length_append, List.length_drop, List.length_singleton]; omega)
    rw [win_store1] at w1
    xrun hk
    clear w1 hwd1
    have hq2 : (A ++ [BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 12 ||| 224#32)] ++ [BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 6 &&& 63#32 ||| 128#32)]).length = A.length + 2 := by
      simp only [List.length_append, List.length_singleton] <;> omega
    have hwd2 : X86WP.WrOK (s.regs.r10.toBitVec + s.regs.r9.toBitVec + 2#64) 1 :=
      X86WP.WrOK.within hwr (by rw [BitVec.add_assoc, rsub, h9, padd0, BitVec.toNat_ofNat]; omega)
    have w2 := wr_in (P := (s.regs.r10.toBitVec ↦ₛ (A ++ [BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 12 ||| 224#32)] ++ [BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 6 &&& 63#32 ||| 128#32)] ++ x.buf.drop (A ++ [BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 12 ||| 224#32)] ++ [BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 6 &&& 63#32 ||| 128#32)]).length)) ∗
          s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
          (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
            (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1)) ∗ R)) (a := s.regs.r10.toBitVec)
      (ea := s.regs.r10.toBitVec + s.regs.r9.toBitVec + 2#64)
      (bs := A ++ [BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 12 ||| 224#32)] ++ [BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 6 &&& 63#32 ||| 128#32)] ++ x.buf.drop (A ++ [BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 12 ||| 224#32)] ++ [BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 6 &&& 63#32 ||| 128#32)]).length) (off := (A ++ [BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 12 ||| 224#32)] ++ [BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec >>> 6 &&& 63#32 ||| 128#32)]).length) (w := .W8)
      (v := BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rax.toBitVec &&& 63#32 ||| 128#32)) (by xent) (by rw [h9, padd, hq2])
      (by simp only [Width.bytes, List.length_append, List.length_drop, List.length_singleton]; omega)
    rw [win_store1] at w2
    xrun hk
    clear w2 hwd2
    rw [hrax, sw32_ofNat u]
    rw [sc0 hu, st2 (c := u) (by omega), st3 (c := u) (by omega)]
    have hw : bytesU [BitVec.ofNat 8 (u / 4096 + 0xE0), BitVec.ofNat 8 (u / 64 % 64 + 0x80), BitVec.ofNat 8 (u % 64 + 0x80)] = String.utf8EncodeChar (Char.ofNat u) := by
      rw [enc3 hu2 hu hsur]; rfl
    have hlen : (A ++ [BitVec.ofNat 8 (u / 4096 + 0xE0), BitVec.ofNat 8 (u / 64 % 64 + 0x80), BitVec.ofNat 8 (u % 64 + 0x80)]).length = A.length + 3 := by
      simp only [List.length_append, List.length_cons, List.length_nil]
    have hlist : A ++ [BitVec.ofNat 8 (u / 4096 + 0xE0)] ++ [BitVec.ofNat 8 (u / 64 % 64 + 0x80)] ++ [BitVec.ofNat 8 (u % 64 + 0x80)] = A ++ [BitVec.ofNat 8 (u / 4096 + 0xE0), BitVec.ofNat 8 (u / 64 % 64 + 0x80), BitVec.ofNat 8 (u % 64 + 0x80)] := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    generalize hb0 : BitVec.ofNat 8 (u / 4096 + 0xE0) = b0 at hw hlen hlist ⊢
    generalize hb1 : BitVec.ofNat 8 (u / 64 % 64 + 0x80) = b1 at hw hlen hlist ⊢
    generalize hb2 : BitVec.ofNat 8 (u % 64 + 0x80) = b2 at hw hlen hlist ⊢
    xcut (.copy (i + 6) (A ++ [b0, b1, b2]))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩,
        by rw [hdx]; exact padd x.p i 6, by rw [h9, padd0, hlen], h10, h11, by omega,
        hnolf, hcopy.step hchar hw, hwr⟩
    · rw [hlist] at hm
      xsep hm
    · exact lex_lt_of_lt (by decide) (by omega)

end ConLecheX86.Hand.Prove.F1.PsStrFast
