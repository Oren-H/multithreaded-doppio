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

theorem r_fast {k : Nat} (hk : XInfixAt code k) (x : StrArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (i : Nat) : (cuts x R ra t).Region (psStrC.Outcome 0 x R ra t) (.fast i) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdi, hdx, h11,
    hnolf, hfast⟩ := hpre
  have hi8 := lf_bound hinv hnolf
  have hL := hinv.2
  have r0 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗ (x.base ↦ₛ x.buf)) ∗ R))
    (addr := s.regs.rdx.toBitVec) i .W8 (by xent) (by simp only [Width.bytes]; omega) hdx
  have hrd : X86WP.RdOK s.regs.rdx.toBitVec 1 := X86WP.RdOK.within hrL (by rw [hdx]; rw [off_toNat (by omega)]; omega)
  have hiL : i < x.L.length := by omega
  have hax := ld_byte hiL
  have haddr : s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (wordOfBytes .W8 ((x.L.drop i).take 1))) =
      clsAddr + BitVec.ofNat 64 (x.L.getD i 0#8).toNat := by rw [h8, hax]
  have r1 := cls_rd (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗ (x.base ↦ₛ x.buf)) ∗ R))
    (by xent) byte_lt haddr
  have hrc : X86WP.RdOK (s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32
      (wordOfBytes .W8 ((x.L.drop i).take 1)))) 1 := by
    rw [haddr]; exact X86WP.RdOK.within hrC (by rw [off_toNat (by have := @byte_lt x.L i; omega)]; have := @byte_lt x.L i; omega)
  have hc5 := clsOfN_lt (x.L.getD i 0#8).toNat
  have hb256 := @byte_lt x.L i
  generalize hc : clsOfN (x.L.getD i 0#8).toNat = c at r1 hc5
  have hcases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
  obtain ⟨hnobs, hfast⟩ := hfast
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  ·
    obtain ⟨h20, h80, hq, hbs⟩ := cls0 hc
    xrun hk
    xcut (.fast (i + 1))
    · obtain ⟨c, hc, he⟩ := ascii_plain h20 h80 hq hbs
      refine ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdi,
        by rw [hdx]; exact padd x.p i 1, h11, nmem_succ hiL hnolf (byte_ne (by decide) (by omega)),
        nmem_succ hiL hnobs (byte_ne (by decide) hbs), hfast.step hc (by rw [bytesU_one hiL, he])⟩
    · exact hm
    · exact lex_lt_of_lt (by decide) (by omega)
  ·
    have hq := byte_eq (by decide) (cls1 hc)
    xrun hk
    xend
    rw [hsp] at hm
    refine ps_ret (ptr := s.regs.rdi.toBitVec) (buf' := x.buf) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp])
      hdf hsaved hkept ?_ ?_
    · show StrRes x (s.regs.rdx.toBitVec - s.regs.rdi.toBitVec) (s.regs.rdx.toBitVec + 1#64) s.regs.rdi.toBitVec x.buf
      rw [hdx, hdi]
      exact fast_res hiL hnolf hnobs hfast hq
    · rw [h14, hsi] at hm
      dsimp only
      xsep hm
  ·
    have hbs := byte_eq (by decide) (cls2 hc)
    xrun hk
    · xend
      exact ps_end (by first | exact rej | exact exh) hsaved hdf hkept hm
    · rename_i hult
      rw [hdx, hdi, psub] at hult
      have hi28 := ult_false (by omega) hult
      xcut (.ctest i 0)
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdi, hdx,
          by first | exact hdi | (rw [hdi]; simp), trivial, rfl, trivial, by omega, by omega, hbs,
          nmem_succ hiL hnolf (by rw [hbs]; decide), hfast, hwB⟩
      · simp only [List.take_zero, List.drop_zero, List.nil_append]
        exact hm
      · exact lex_lt_of_eq (by omega)
  ·
    xrun hk
    xend
    exact ps_end (by first | exact rej | exact exh) hsaved hdf hkept hm
  ·
    have h80 := cls4 hc
    xrun hk
    xcut (.utf8F i)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdi, hdx, h11,
        nmem_succ hiL hnolf (byte_ne (by decide) (by omega)), hnobs, hfast, hax⟩
    · exact hm
    · exact lex_lt_of_eq (by omega)

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem r_utf8F {k : Nat} (hk : XInfixAt code k) (x : StrArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (i : Nat) : (cuts x R ra t).Region (psStrC.Outcome 0 x R ra t) (.utf8F i) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdi, hdx, h11,
    hnolf, hnobs, hfast, hrax⟩ := hpre
  have hi9 := lf_bound hinv hnolf
  have hL := hinv.2
  have r1 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗ (x.base ↦ₛ x.buf)) ∗ R))
    (addr := s.regs.rdx.toBitVec + 1#64) (i + 1) .W8 (by xent) (by simp only [Width.bytes]; omega)
    (by rw [hdx]; exact padd x.p i 1)
  have r2 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗ (x.base ↦ₛ x.buf)) ∗ R))
    (addr := s.regs.rdx.toBitVec + 2#64) (i + 2) .W8 (by xent) (by simp only [Width.bytes]; omega)
    (by rw [hdx]; exact padd x.p i 2)
  have r3 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗ (x.base ↦ₛ x.buf)) ∗ R))
    (addr := s.regs.rdx.toBitVec + 3#64) (i + 3) .W8 (by xent) (by simp only [Width.bytes]; omega)
    (by rw [hdx]; exact padd x.p i 3)
  have a1 : X86WP.RdOK (s.regs.rdx.toBitVec + 1#64) 1 :=
    X86WP.RdOK.within hrL (by rw [hdx, padd, off_toNat (by omega)]; omega)
  have a2 : X86WP.RdOK (s.regs.rdx.toBitVec + 2#64) 1 :=
    X86WP.RdOK.within hrL (by rw [hdx, padd, off_toNat (by omega)]; omega)
  have a3 : X86WP.RdOK (s.regs.rdx.toBitVec + 3#64) 1 :=
    X86WP.RdOK.within hrL (by rw [hdx, padd, off_toNat (by omega)]; omega)
  rw [show Width.W8.bytes = 1 from rfl, load8 _ _ (by omega)] at r1 r2 r3
  generalize hb1 : x.L.getD (i + 1) 0#8 = b1 at r1
  generalize hb2 : x.L.getD (i + 2) 0#8 = b2 at r2
  generalize hb3 : x.L.getD (i + 3) 0#8 = b3 at r3
  have hb0l := (x.L.getD i 0#8).isLt
  have hb1l := b1.isLt
  have hb2l := b2.isLt
  have hb3l := b3.isLt
  have hnolf0 := nmem_le hnolf (Nat.le_succ i)
  xrun hk
  all_goals try exact (r11z h11 ‹_›).elim
  all_goals first
    | (xcut (.bad i (((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗ (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗
          ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗ (x.base ↦ₛ x.buf)))
       exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, hnolf0⟩
       exact hm
       exact lex_lt_of_eq (by omega))
    | skip
  iterate 3
    have hs : Seq x.L i 4 := by
      refine seq4 (by omega) hb1 hb2 hb3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals (simp only [hrax, BitVec.ult, decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_setWidth,
            BitVec.toNat_sub, BitVec.toNat_ofNat, beq_iff_eq, beq_eq_false_iff_ne, ne_eq, BitVec.toNat_eq] at *; omega)
    xcut (.fast (i + 4))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdi,
        by rw [hdx]; exact padd x.p i 4, h11, nmem_seq (by decide) hnolf0 hs, nmem_seq (by decide) hnobs hs,
        fastOk_seq hfast hs⟩
    · exact hm
    · exact lex_lt_of_lt (by decide) (by omega)
  iterate 3
    have hs : Seq x.L i 3 := by
      refine seq3 (by omega) hb1 hb2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals (simp only [hrax, BitVec.ult, decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_setWidth,
            BitVec.toNat_sub, BitVec.toNat_ofNat, beq_iff_eq, beq_eq_false_iff_ne, ne_eq, BitVec.toNat_eq] at *; omega)
    xcut (.fast (i + 3))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdi,
        by rw [hdx]; exact padd x.p i 3, h11, nmem_seq (by decide) hnolf0 hs, nmem_seq (by decide) hnobs hs,
        fastOk_seq hfast hs⟩
    · exact hm
    · exact lex_lt_of_lt (by decide) (by omega)
  iterate 1
    have hs : Seq x.L i 2 := by
      refine seq2 (by omega) hb1 ?_ ?_ ?_ ?_
      all_goals (simp only [hrax, BitVec.ult, decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_setWidth,
            BitVec.toNat_sub, BitVec.toNat_ofNat, beq_iff_eq, beq_eq_false_iff_ne, ne_eq, BitVec.toNat_eq] at *; omega)
    xcut (.fast (i + 2))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdi,
        by rw [hdx]; exact padd x.p i 2, h11, nmem_seq (by decide) hnolf0 hs, nmem_seq (by decide) hnobs hs,
        fastOk_seq hfast hs⟩
    · exact hm
    · exact lex_lt_of_lt (by decide) (by omega)

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem r_utf8C {k : Nat} (hk : XInfixAt code k) (x : StrArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (i : Nat) (A : List (BitVec 8)) :
    (cuts x R ra t).Region (psStrC.Outcome 0 x R ra t) (.utf8C i A) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, h9, h10, h11,
    hA, hnolf, hcopy, hwr, hrax⟩ := hpre
  have hi9 := lf_bound hinv hnolf
  have hL := hinv.2
  have r1 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R))
    (addr := s.regs.rdx.toBitVec + 1#64) (i + 1) .W8 (by xent) (by simp only [Width.bytes]; omega)
    (by rw [hdx]; exact padd x.p i 1)
  have r2 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R))
    (addr := s.regs.rdx.toBitVec + 2#64) (i + 2) .W8 (by xent) (by simp only [Width.bytes]; omega)
    (by rw [hdx]; exact padd x.p i 2)
  have r3 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
          (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗
          (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))) ∗ R))
    (addr := s.regs.rdx.toBitVec + 3#64) (i + 3) .W8 (by xent) (by simp only [Width.bytes]; omega)
    (by rw [hdx]; exact padd x.p i 3)
  have a1 : X86WP.RdOK (s.regs.rdx.toBitVec + 1#64) 1 :=
    X86WP.RdOK.within hrL (by rw [hdx, padd, off_toNat (by omega)]; omega)
  have a2 : X86WP.RdOK (s.regs.rdx.toBitVec + 2#64) 1 :=
    X86WP.RdOK.within hrL (by rw [hdx, padd, off_toNat (by omega)]; omega)
  have a3 : X86WP.RdOK (s.regs.rdx.toBitVec + 3#64) 1 :=
    X86WP.RdOK.within hrL (by rw [hdx, padd, off_toNat (by omega)]; omega)
  rw [show Width.W8.bytes = 1 from rfl, load8 _ _ (by omega)] at r1 r2 r3
  generalize hb1 : x.L.getD (i + 1) 0#8 = b1 at r1
  generalize hb2 : x.L.getD (i + 2) 0#8 = b2 at r2
  generalize hb3 : x.L.getD (i + 3) 0#8 = b3 at r3
  have hb0l := (x.L.getD i 0#8).isLt
  have hb1l := b1.isLt
  have hb2l := b2.isLt
  have hb3l := b3.isLt
  have hnolf0 := nmem_le hnolf (Nat.le_succ i)
  xrun hk
  all_goals try exact (r11o h11 ‹_›).elim
  all_goals first
    | (xcut (.bad i (((s.regs.r14.toBitVec + 1616#64) ↦₆₄ᵣ x.base) ∗ ((s.regs.r14.toBitVec + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗ (s.regs.rsi.toBitVec ↦₆₄ x.w0) ∗
          ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ x.w1) ∗ (s.regs.r10.toBitVec ↦ₛ (A ++ x.buf.drop A.length))))
       exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, hnolf0⟩
       exact hm
       exact lex_lt_of_eq (by omega))
    | skip
  iterate 3
    xend
    exact ps_end (by first | exact rej | exact exh) hsaved hdf hkept hm
    rename_i hroom
    rw [h9] at hroom
    have hs : Seq x.L i 4 := by
      refine seq4 (by omega) hb1 hb2 hb3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals (simp only [hrax, BitVec.ult, decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_setWidth,
            BitVec.toNat_sub, BitVec.toNat_ofNat, beq_iff_eq, beq_eq_false_iff_ne, ne_eq, BitVec.toNat_eq] at *; omega)
    xcut (.ucl i 4 0 A)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, ?_, ?_, ?_, h10, h11,
        by decide, by decide, ?_, nmem_seq (by decide) hnolf0 hs, hcopy, hs.2.1, hwr⟩
      · rw [hdx]; rfl
      · rw [h9]; rfl
      · first | trivial | rfl
      · have := room_ok hcap hA (by decide) hroom; omega
    · simp only [List.take_zero, List.append_nil, Nat.add_zero]
      exact hm
    · simp only [Nat.add_zero]
      exact lex_lt_of_eq (by omega)
  iterate 3
    xend
    exact ps_end (by first | exact rej | exact exh) hsaved hdf hkept hm
    rename_i hroom
    rw [h9] at hroom
    have hs : Seq x.L i 3 := by
      refine seq3 (by omega) hb1 hb2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals (simp only [hrax, BitVec.ult, decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_setWidth,
            BitVec.toNat_sub, BitVec.toNat_ofNat, beq_iff_eq, beq_eq_false_iff_ne, ne_eq, BitVec.toNat_eq] at *; omega)
    xcut (.ucl i 3 0 A)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, ?_, ?_, ?_, h10, h11,
        by decide, by decide, ?_, nmem_seq (by decide) hnolf0 hs, hcopy, hs.2.1, hwr⟩
      · rw [hdx]; rfl
      · rw [h9]; rfl
      · first | trivial | rfl
      · have := room_ok hcap hA (by decide) hroom; omega
    · simp only [List.take_zero, List.append_nil, Nat.add_zero]
      exact hm
    · simp only [Nat.add_zero]
      exact lex_lt_of_eq (by omega)
  iterate 1
    xend
    exact ps_end (by first | exact rej | exact exh) hsaved hdf hkept hm
    rename_i hroom
    rw [h9] at hroom
    have hs : Seq x.L i 2 := by
      refine seq2 (by omega) hb1 ?_ ?_ ?_ ?_
      all_goals (simp only [hrax, BitVec.ult, decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_setWidth,
            BitVec.toNat_sub, BitVec.toNat_ofNat, beq_iff_eq, beq_eq_false_iff_ne, ne_eq, BitVec.toNat_eq] at *; omega)
    xcut (.ucl i 2 0 A)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, ?_, ?_, ?_, h10, h11,
        by decide, by decide, ?_, nmem_seq (by decide) hnolf0 hs, hcopy, hs.2.1, hwr⟩
      · rw [hdx]; rfl
      · rw [h9]; rfl
      · first | trivial | rfl
      · have := room_ok hcap hA (by decide) hroom; omega
    · simp only [List.take_zero, List.append_nil, Nat.add_zero]
      exact hm
    · simp only [Nat.add_zero]
      exact lex_lt_of_eq (by omega)

theorem r_bad {k : Nat} (hk : XInfixAt code k) (x : StrArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (i : Nat) (Fr : SepProp) :
    (cuts x R ra t).Region (psStrC.Outcome 0 x R ra t) (.bad i Fr) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩, hdx, hnolf⟩ := hpre
  have hi8 := lf_bound hinv hnolf
  have hL := hinv.2
  have hiL : i < x.L.length := by omega
  have r0 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ Fr) ∗ R)) (addr := s.regs.rdx.toBitVec) i .W8 (by xent) (by simp only [Width.bytes]; omega) hdx
  have hrd : X86WP.RdOK s.regs.rdx.toBitVec 1 := X86WP.RdOK.within hrL (by rw [hdx, off_toNat (by omega)]; omega)
  have hax := ld_byte hiL
  have haddr : s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (wordOfBytes .W8 ((x.L.drop i).take 1))) =
      clsAddr + BitVec.ofNat 64 (x.L.getD i 0#8).toNat := by rw [h8, hax]
  have r1 := cls_rd (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ Fr) ∗ R)) (by xent) byte_lt haddr
  have hrc : X86WP.RdOK (s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32
      (wordOfBytes .W8 ((x.L.drop i).take 1)))) 1 := by
    rw [haddr]; exact X86WP.RdOK.within hrC (by rw [off_toNat (by have := @byte_lt x.L i; omega)]; have := @byte_lt x.L i; omega)
  have hc5 := clsOfN_lt (x.L.getD i 0#8).toNat
  have hb256 := @byte_lt x.L i
  generalize hc : clsOfN (x.L.getD i 0#8).toNat = c at r1 hc5
  have hcases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  ·
    have h20 := (cls0 hc).1
    xrun hk
    xcut (.bad (i + 1) Fr)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩,
        by rw [hdx]; exact padd x.p i 1, nmem_succ hiL hnolf (byte_ne (by decide) (by omega))⟩
    · exact hm
    · exact lex_lt_of_lt (by decide) (by omega)
  ·
    xrun hk
    xend
    exact ps_end rej hsaved hdf hkept hm
  ·
    have hbs := byte_eq (by decide) (cls2 hc)
    have hnolf1 := nmem_succ hiL hnolf (by rw [hbs]; decide)
    have hi9 := lf_bound hinv hnolf1
    have r2 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ Fr) ∗ R)) (addr := s.regs.rdx.toBitVec + 1#64) (i + 1) .W8 (by xent)
      (by simp only [Width.bytes]; omega) (by rw [hdx]; exact padd x.p i 1)
    have a2 : X86WP.RdOK (s.regs.rdx.toBitVec + 1#64) 1 :=
      X86WP.RdOK.within hrL (by rw [hdx, padd, off_toNat (by omega)]; omega)
    rw [show Width.W8.bytes = 1 from rfl, load8 _ _ (by omega)] at r2
    xrun hk
    · xend
      exact ps_end (by first | exact rej | exact exh) hsaved hdf hkept hm
    · rename_i h32
      have h32' : 32 ≤ (x.L.getD (i + 1) 0#8).toNat := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt] at h32; omega
      xcut (.bad (i + 2) Fr)
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩,
          by rw [hdx]; exact padd x.p i 2, nmem_succ (by omega) hnolf1 (byte_ne (by decide) (by omega))⟩
      · exact hm
      · exact lex_lt_of_lt (by decide) (by omega)
  ·
    xrun hk
    xend
    exact ps_end (by first | exact rej | exact exh) hsaved hdf hkept hm
  ·
    have h80 := cls4 hc
    xrun hk
    xcut (.bad (i + 1) Fr)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hinv, hbuf, h8, hsi, h14, hrL, hrC, hrS, hwS, hwB, hrsp, hrK, hcap⟩,
        by rw [hdx]; exact padd x.p i 1, nmem_succ hiL hnolf (byte_ne (by decide) (by omega))⟩
    · exact hm
    · exact lex_lt_of_lt (by decide) (by omega)

end ConLecheX86.Hand.Prove.F1.PsStrFast
