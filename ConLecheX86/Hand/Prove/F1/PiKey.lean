import ConLecheX86Text.Version14
import ConLecheX86.Prove.F1.PiKey

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Hand.Prove.F1.PiKey

open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.Key hiding code Cut cuts r_entry r_next r_char r_scan piKey_meets_code

def bn8 : Program := ⸨prog|
pi_key__n8:
  movzbl (%rdi), %r9d
  cmpl $34, %r9d
  je pi_key__end
  cmpl $92, %r9d
  je pi_key__esc
  addq $1, %rdi
  movl %r9d, %r10d
  orl $32, %r10d
  subl $97, %r10d
  cmpl $25, %r10d
  ja cl_reject
  shlq $8, %rax
  orq %r9, %rax
  addl $1, %ecx
  cmpl $8, %ecx
  jb pi_key__n8⸩

def code : Program := Key.b0 ++ bn8 ++ Key.b1 ++ Key.b2 ++ Key.b3 ++ Key.b4 ++ Key.b5 ++ Key.b6 ++ Key.b7 ++
    Key.b8

variable [XHost]

inductive Cut
  | entry
  /-- the first decode loop: `i` bytes read, `cs` decoded from raw letters, fewer than 8 of them, `r8` zero -/
  | n8 (i : Nat) (cs : List Char)
  /-- the decode loop: `i` bytes read (the quote and the raw text of `cs`) -/
  | next (i : Nat) (cs : List Char)
  | char (i j : Nat) (cs : List Char) (v : Nat)
  /-- the row scan: the key's `n` bytes and its characters `cs` -/
  | scan (n : Nat) (cs : List Char)

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "pi_key" | .n8 _ _ => "pi_key__n8" | .next _ _ => "pi_key__next" | .char _ _ _ _ => "pi_key__char"
    | .scan _ _ => "pi_key__scan"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        keyC.args x s ∧ keyC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .n8 i cs => fun s => Common x t s ∧ DecInv x i cs ∧ DecRegs x cs i s ∧ cs.length < 8 ∧
        s.regs.r8.toBitVec = 0#64
    | .next i cs => fun s => Common x t s ∧ DecInv x i cs ∧ DecRegs x cs i s
    | .char i j cs v => fun s => Common x t s ∧ DecInv x i cs ∧ DecRegs x cs j s ∧ cs.length < 15 ∧
        i < j ∧ j ≤ x.L.length ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 v ∧ v < 256 ∧
        (IsLetterN v → 0x0A#8 ∉ (x.L.drop i).take (j - i) ∧
          ConLeche.Json.StrChar (bytesU ((x.L.drop i).take (j - i))) (Char.ofNat v))
    | .scan n cs => fun s => Common x t s ∧ 1 ≤ n ∧ n ≤ x.L.length ∧ 0x0A#8 ∉ x.L.take n ∧
        ConLeche.Json.StringText (bytesU (x.L.take n)) (String.ofList cs) ∧ (∀ c ∈ cs, IsLetter c) ∧
        cs.length ≤ 15 ∧ s.regs.r11.toBitVec = x.p + BitVec.ofNat 64 n ∧
        s.regs.r10.toBitVec.toNat ≤ x.m ∧
        s.regs.rsi.toBitVec = x.rs + BitVec.ofNat 64 (32 * s.regs.r10.toBitVec.toNat) ∧
        s.regs.r8.toBitVec.toNat * 2 ^ 64 + s.regs.rax.toBitVec.toNat = PACK cs ∧
        ∀ j < s.regs.r10.toBitVec.toNat, rowPack x.W j ≠ PACK cs
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (keyC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 * x.L.length + x.m + 10
    | .n8 i _ => fun _ => 2 * (x.L.length - i) + x.m + 3
    | .next i _ => fun _ => 2 * (x.L.length - i) + x.m + 3
    | .char _ j _ _ => fun _ => 2 * (x.L.length - j) + x.m + 4
    | .scan _ _ => fun s => x.m - s.regs.r10.toBitVec.toNat

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) : (cuts x R ra t).Region (keyC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, ⟨⟨e, he, hlen⟩, hL64⟩, hsi, hdx, hm31, hW⟩, hacc, hrS⟩ := hpre
  simp only [keyC] at hmem
  have r0 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 0 ∗
      keyC.pre x t.noMem ∗ R) (addr := s.regs.rdi.toBitVec) 0 .W8 (by simp only [keyC]; xent)
    (by simp only [Width.bytes]; omega) (by rw [hdi]; simp)
  rw [show Width.W8.bytes = 1 from rfl, load8 x.L 0 (by omega)] at r0
  generalize hb0 : x.L.getD 0 0#8 = b0 at r0
  have hrd : X86WP.RdOK s.regs.rdi.toBitVec x.L.length := hdi ▸ hacc.1
  xrun hk
  · xend; exact key_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  · rename_i hq0 _ _ _
    xcut (.n8 1 [])
    · refine ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩,
        ⟨Nat.le_refl 1, by omega, ?_, ?_, ?_, by simp, by simp⟩, ⟨?_, hsi, ?_, ?_⟩, by first | trivial | simp, by first | trivial | simp⟩
      · have := take_one_drop x.L 0 (by omega)
        rwa [List.drop_zero, hb0, hq0] at this
      · have := take_one_drop x.L 0 (by omega)
        rw [List.drop_zero, hb0, hq0] at this
        rw [this]; decide
      · exact ConLeche.Json.StrChars.nil
      · show s.regs.rdi.toBitVec + 1#64 = _
        rw [hdi]
      · rfl
      · show (0#64 : BitVec 64).toNat * 2 ^ 64 + (0#64 : BitVec 64).toNat = packNat []
        simp [packNat]
    · exact hm
    · omega

omit [XHost] in
/-- The count test `cmpl $8, %ecx` of the first decode loop, after the count is incremented. -/
theorem ult8_all : ∀ n, n < 8 →
    (BitVec.setWidth 32 (BitVec.ofNat 64 n) + 1#32).ult 8#32 = decide (n + 1 < 8) := by
  decide +kernel

omit [XHost] in
/-- One step of the first decode loop's packing, `shlq $8, lo; lo |= v`, while `lo` is below `2^56`. -/
theorem pack_step0 (lo : BitVec 64) (v : Nat) (hv : v < 256) (hlo : lo.toNat < 2 ^ 56) :
    (lo <<< 8 ||| BitVec.ofNat 64 v).toNat = lo.toNat * 256 + v := by
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have e1 : lo.toNat * 2 ^ 8 % 2 ^ 64 = lo.toNat * 2 ^ 8 := Nat.mod_eq_of_lt (by omega)
  have hv' : v % 2 ^ 64 = v := Nat.mod_eq_of_lt (by omega)
  rw [e1, hv', or_disjoint (show v < 2 ^ 8 by omega) ⟨lo.toNat, by rw [Nat.mul_comm]⟩]

omit [XHost] in
/-- At most 7 letters, packed: below `2^56`. -/
theorem lo_lt56 {lo : BitVec 64} {cs : List Char} (hpk : lo.toNat = packNat cs) (hcs : cs.length < 8)
    (hlet : ∀ c ∈ cs, IsLetter c) : lo.toNat < 2 ^ 56 := by
  have h1 := packNat_lt cs (fun c hc => by have := hlet c hc; unfold IsLetter at this; omega)
  have h2 : 256 ^ cs.length ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : (256 : Nat) ^ 7 = 2 ^ 56 := by rfl
  omega

theorem r_n8 {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (i : Nat) (cs : List Char) :
    (cuts x R ra t).Region (keyC.Outcome 0 x R ra t) (.n8 i cs) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩,
    ⟨hi1, hiL, hq, hnolf, hsc, hlet, hcs15⟩, ⟨hdi, hsi, hcx, hpk⟩, hcs8, hr8⟩ := hpre
  simp only [keyC] at hmem
  have hi8 := lf_bound he hlen hnolf
  have r0 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 0 ∗
      keyC.pre x t.noMem ∗ R) (addr := s.regs.rdi.toBitVec) i .W8 (by simp only [keyC]; xent)
    (by simp only [Width.bytes]; omega) hdi
  have r1 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 0 ∗
      keyC.pre x t.noMem ∗ R) (addr := s.regs.rdi.toBitVec + 1#64) (i + 1) .W8 (by simp only [keyC]; xent)
    (by simp only [Width.bytes]; omega) (by rw [hdi]; exact addr_off _ _ 1)
  have r2 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 0 ∗
      keyC.pre x t.noMem ∗ R) (addr := s.regs.rdi.toBitVec + 2#64) (i + 2) .W8 (by simp only [keyC]; xent)
    (by simp only [Width.bytes]; omega) (by rw [hdi]; exact addr_off _ _ 2)
  have r3 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 0 ∗
      keyC.pre x t.noMem ∗ R) (addr := s.regs.rdi.toBitVec + 3#64) (i + 3) .W8 (by simp only [keyC]; xent)
    (by simp only [Width.bytes]; omega) (by rw [hdi]; exact addr_off _ _ 3)
  have r4 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 0 ∗
      keyC.pre x t.noMem ∗ R) (addr := s.regs.rdi.toBitVec + 4#64) (i + 4) .W8 (by simp only [keyC]; xent)
    (by simp only [Width.bytes]; omega) (by rw [hdi]; exact addr_off _ _ 4)
  have r5 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 0 ∗
      keyC.pre x t.noMem ∗ R) (addr := s.regs.rdi.toBitVec + 5#64) (i + 5) .W8 (by simp only [keyC]; xent)
    (by simp only [Width.bytes]; omega) (by rw [hdi]; exact addr_off _ _ 5)
  rw [show Width.W8.bytes = 1 from rfl, load8 x.L i (by omega)] at r0
  rw [show Width.W8.bytes = 1 from rfl, load8 x.L (i + 1) (by omega)] at r1
  rw [show Width.W8.bytes = 1 from rfl, load8 x.L (i + 2) (by omega)] at r2
  rw [show Width.W8.bytes = 1 from rfl, load8 x.L (i + 3) (by omega)] at r3
  rw [show Width.W8.bytes = 1 from rfl, load8 x.L (i + 4) (by omega)] at r4
  rw [show Width.W8.bytes = 1 from rfl, load8 x.L (i + 5) (by omega)] at r5
  generalize hb0 : x.L.getD i 0#8 = b0 at r0
  generalize hb1 : x.L.getD (i + 1) 0#8 = b1 at r1
  generalize hb2 : x.L.getD (i + 2) 0#8 = b2 at r2
  generalize hb3 : x.L.getD (i + 3) 0#8 = b3 at r3
  generalize hb4 : x.L.getD (i + 4) 0#8 = b4 at r4
  generalize hb5 : x.L.getD (i + 5) 0#8 = b5 at r5
  have hhi := hi_lt hpk hcs15 hlet
  have hrd : X86WP.RdOK s.regs.rdi.toBitVec (x.L.length - i) := rd_from hacc.1 hdi hiL (by omega)
  xrun hk
  · xend; exact key_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  ·
    rename_i hq0 hb92 _ hL _ _ _ hlt8
    rw [sw32_eq_ofNat b0, letter_test b0.toNat b0.isLt] at hL
    obtain ⟨hcv, -, -, -, -⟩ := letter_facts_all b0.toNat b0.isLt hL
    have hch : 0x0A#8 ∉ (x.L.drop i).take (i + 1 - i) ∧
        ConLeche.Json.StrChar (bytesU ((x.L.drop i).take (i + 1 - i))) (Char.ofNat b0.toNat) := by
      rw [show i + 1 - i = 1 by omega, take_one_drop _ _ (by omega), hb0]
      exact letter_char b0 hL
    obtain ⟨hnl, hsch⟩ := hch
    have hpk0 : s.regs.rax.toBitVec.toNat = packNat cs := by
      rw [hr8] at hpk; simpa using hpk
    have hlo := lo_lt56 hpk0 hcs8 hlet
    rw [hcx, ult8_all _ hcs8] at hlt8
    simp only [decide_eq_true_eq] at hlt8
    xcut (.n8 (i + 1) (cs ++ [Char.ofNat b0.toNat]))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩,
        ⟨by omega, by omega, hq, nolf_app x.L (by omega) hnolf hnl, ?_, ?_, ?_⟩, ⟨?_, hsi, ?_, ?_⟩, ?_, ?_⟩
      · rw [body_snoc _ hi1 (by omega), bytesU_append]
        exact strChars_snoc hsc hsch
      · intro c hc
        rcases List.mem_append.1 hc with hc | hc
        · exact hlet c hc
        · rw [List.mem_singleton] at hc
          subst hc
          unfold IsLetter; rw [hcv]; exact hL
      · simp only [List.length_append, List.length_singleton]; omega
      · show s.regs.rdi.toBitVec + 1#64 = _
        rw [hdi]; exact addr_off _ _ _
      · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec + 1#32) = _
        rw [hcx, inc32 _ (by omega), List.length_append, List.length_singleton]
      · show s.regs.r8.toBitVec.toNat * 2 ^ 64 +
          (s.regs.rax.toBitVec <<< 8 ||| BitVec.setWidth 64 (BitVec.setWidth 32 b0)).toNat = _
        rw [hr8, sw64_sw32 b0, pack_step0 _ _ b0.isLt hlo, hpk0, packNat_snoc, hcv]
        simp
      · simp only [List.length_append, List.length_singleton]; omega
      · first | exact hr8 | trivial | simp [hr8]
    · exact hm
    · omega
  ·
    rename_i hq0 hb92 _ hL _ _ _ hlt8
    rw [sw32_eq_ofNat b0, letter_test b0.toNat b0.isLt] at hL
    obtain ⟨hcv, -, -, -, -⟩ := letter_facts_all b0.toNat b0.isLt hL
    have hch : 0x0A#8 ∉ (x.L.drop i).take (i + 1 - i) ∧
        ConLeche.Json.StrChar (bytesU ((x.L.drop i).take (i + 1 - i))) (Char.ofNat b0.toNat) := by
      rw [show i + 1 - i = 1 by omega, take_one_drop _ _ (by omega), hb0]
      exact letter_char b0 hL
    obtain ⟨hnl, hsch⟩ := hch
    have hpk0 : s.regs.rax.toBitVec.toNat = packNat cs := by
      rw [hr8] at hpk; simpa using hpk
    have hlo := lo_lt56 hpk0 hcs8 hlet
    rw [hcx, ult8_all _ hcs8] at hlt8
    simp only [decide_eq_false_iff_not] at hlt8
    xcut (.next (i + 1) (cs ++ [Char.ofNat b0.toNat]))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩,
        ⟨by omega, by omega, hq, nolf_app x.L (by omega) hnolf hnl, ?_, ?_, ?_⟩, ⟨?_, hsi, ?_, ?_⟩⟩
      · rw [body_snoc _ hi1 (by omega), bytesU_append]
        exact strChars_snoc hsc hsch
      · intro c hc
        rcases List.mem_append.1 hc with hc | hc
        · exact hlet c hc
        · rw [List.mem_singleton] at hc
          subst hc
          unfold IsLetter; rw [hcv]; exact hL
      · simp only [List.length_append, List.length_singleton]; omega
      · show s.regs.rdi.toBitVec + 1#64 = _
        rw [hdi]; exact addr_off _ _ _
      · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec + 1#32) = _
        rw [hcx, inc32 _ (by omega), List.length_append, List.length_singleton]
      · show s.regs.r8.toBitVec.toNat * 2 ^ 64 +
          (s.regs.rax.toBitVec <<< 8 ||| BitVec.setWidth 64 (BitVec.setWidth 32 b0)).toNat = _
        rw [hr8, sw64_sw32 b0, pack_step0 _ _ b0.isLt hlo, hpk0, packNat_snoc, hcv]
        simp
    · exact hm
    · omega
  ·
    rename_i hq0 _ _ _ _
    have hq0 := e_sw32 b0 (by omega) hq0
    xcut (.scan (i + 1) cs)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩, trivial,
        show i + 1 ≤ x.L.length by omega,
        nolf_quote x.L i (by omega) hnolf (by rw [hb0]; exact hq0),
        key_text x.L i cs hi1 (by omega) hq (by rw [hb0]; exact hq0) hsc, hlet, hcs15, ?_, ?_, ?_, ?_, ?_⟩
      · show s.regs.rdi.toBitVec + 1#64 = _
        rw [hdi]; exact addr_off _ _ _
      · exact Nat.zero_le _
      · exact hsi
      · rw [pack_end _ _ hhi (by rw [hcx, BitVec.toNat_ofNat]; omega), hcx, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show cs.length < 2 ^ 64 by omega)]
        unfold PACK
        rw [← hpk, show (18446744073709551616 : Nat) = 2 ^ 64 from rfl,
          show (2 : Nat) ^ 120 = 2 ^ 56 * 2 ^ 64 from by rw [← Nat.pow_add], Nat.add_mul, Nat.mul_assoc,
          Nat.add_assoc]
      · exact fun j hj => absurd hj (Nat.not_lt_zero _)
    · exact hm
    · omega
  · xend; exact key_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  · xend; exact key_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  · xend; exact key_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  · xend; exact key_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  · xend; exact key_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  ·
    rename_i hq0 h92 h117 h48a h48b hhx hlo _ _ _
    have h0 := e_sw32 b0 (by omega) h92
    obtain ⟨ehi, vhi, ahi, nhi⟩ := hex_hi b4 hhx
    obtain ⟨elo, vlo, alo, nlo⟩ := hex_lo_digit b5 hlo
    xcut (.char i (i + 6) cs ((b4.toNat - 48) * 16 + (b5.toNat - 48)))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩,
        ⟨hi1, hiL, hq, hnolf, hsc, hlet, hcs15⟩, ⟨?_, hsi, hcx, hpk⟩, by omega, by omega, by omega,
        ?_, by omega, fun _ => ?_⟩
      · show s.regs.rdi.toBitVec + 6#64 = _
        rw [hdi]; exact addr_off _ _ _
      · show BitVec.setWidth 64 ((BitVec.setWidth 32 b4 - 48#32) <<< 4 ||| BitVec.setWidth 32 b5 - 48#32) = _
        rw [ehi, elo]; exact hex_r9 _ _ ahi alo
      · rw [show i + 6 - i = 6 by omega, take_six_drop _ _ (by omega), hb0, hb1, hb2, hb3, hb4, hb5]
        exact esc_char b0 b1 b2 b3 b4 b5 h0 h117 h48a h48b _ _ ahi alo vhi vlo nhi nlo
    · exact hm
    · omega
  ·
    rename_i hq0 h92 h117 h48a h48b hhx _ _ h5 _ _ _
    have h0 := e_sw32 b0 (by omega) h92
    obtain ⟨ehi, vhi, ahi, nhi⟩ := hex_hi b4 hhx
    obtain ⟨elo, vlo, alo, nlo⟩ := hex_lo_letter b5 h5
    xcut (.char i (i + 6) cs ((b4.toNat - 48) * 16 + ((b5.toNat ||| 32) - 87)))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩,
        ⟨hi1, hiL, hq, hnolf, hsc, hlet, hcs15⟩, ⟨?_, hsi, hcx, hpk⟩, by omega, by omega, by omega,
        ?_, by omega, fun _ => ?_⟩
      · show s.regs.rdi.toBitVec + 6#64 = _
        rw [hdi]; exact addr_off _ _ _
      · show BitVec.setWidth 64 ((BitVec.setWidth 32 b4 - 48#32) <<< 4 ||| BitVec.setWidth 32
          (BitVec.setWidth 64 ((BitVec.setWidth 32 b5 ||| 32#32) - 97#32) + 10#64)) = _
        rw [ehi, elo]; exact hex_r9 _ _ ahi alo
      · rw [show i + 6 - i = 6 by omega, take_six_drop _ _ (by omega), hb0, hb1, hb2, hb3, hb4, hb5]
        exact esc_char b0 b1 b2 b3 b4 b5 h0 h117 h48a h48b _ _ ahi alo vhi vlo nhi nlo
    · exact hm
    · omega

theorem r_next {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (i : Nat) (cs : List Char) :
    (cuts x R ra t).Region (keyC.Outcome 0 x R ra t) (.next i cs) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩,
    ⟨hi1, hiL, hq, hnolf, hsc, hlet, hcs15⟩, hdi, hsi, hcx, hpk⟩ := hpre
  simp only [keyC] at hmem
  have hi8 := lf_bound he hlen hnolf
  have r0 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 0 ∗
      keyC.pre x t.noMem ∗ R) (addr := s.regs.rdi.toBitVec) i .W8 (by simp only [keyC]; xent)
    (by simp only [Width.bytes]; omega) hdi
  have r1 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 0 ∗
      keyC.pre x t.noMem ∗ R) (addr := s.regs.rdi.toBitVec + 1#64) (i + 1) .W8 (by simp only [keyC]; xent)
    (by simp only [Width.bytes]; omega) (by rw [hdi]; exact addr_off _ _ 1)
  have r2 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 0 ∗
      keyC.pre x t.noMem ∗ R) (addr := s.regs.rdi.toBitVec + 2#64) (i + 2) .W8 (by simp only [keyC]; xent)
    (by simp only [Width.bytes]; omega) (by rw [hdi]; exact addr_off _ _ 2)
  have r3 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 0 ∗
      keyC.pre x t.noMem ∗ R) (addr := s.regs.rdi.toBitVec + 3#64) (i + 3) .W8 (by simp only [keyC]; xent)
    (by simp only [Width.bytes]; omega) (by rw [hdi]; exact addr_off _ _ 3)
  have r4 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 0 ∗
      keyC.pre x t.noMem ∗ R) (addr := s.regs.rdi.toBitVec + 4#64) (i + 4) .W8 (by simp only [keyC]; xent)
    (by simp only [Width.bytes]; omega) (by rw [hdi]; exact addr_off _ _ 4)
  have r5 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 0 ∗
      keyC.pre x t.noMem ∗ R) (addr := s.regs.rdi.toBitVec + 5#64) (i + 5) .W8 (by simp only [keyC]; xent)
    (by simp only [Width.bytes]; omega) (by rw [hdi]; exact addr_off _ _ 5)
  rw [show Width.W8.bytes = 1 from rfl, load8 x.L i (by omega)] at r0
  rw [show Width.W8.bytes = 1 from rfl, load8 x.L (i + 1) (by omega)] at r1
  rw [show Width.W8.bytes = 1 from rfl, load8 x.L (i + 2) (by omega)] at r2
  rw [show Width.W8.bytes = 1 from rfl, load8 x.L (i + 3) (by omega)] at r3
  rw [show Width.W8.bytes = 1 from rfl, load8 x.L (i + 4) (by omega)] at r4
  rw [show Width.W8.bytes = 1 from rfl, load8 x.L (i + 5) (by omega)] at r5
  generalize hb0 : x.L.getD i 0#8 = b0 at r0
  generalize hb1 : x.L.getD (i + 1) 0#8 = b1 at r1
  generalize hb2 : x.L.getD (i + 2) 0#8 = b2 at r2
  generalize hb3 : x.L.getD (i + 3) 0#8 = b3 at r3
  generalize hb4 : x.L.getD (i + 4) 0#8 = b4 at r4
  generalize hb5 : x.L.getD (i + 5) 0#8 = b5 at r5
  have hhi := hi_lt hpk hcs15 hlet
  have hrd : X86WP.RdOK s.regs.rdi.toBitVec (x.L.length - i) := rd_from hacc.1 hdi hiL (by omega)
  xrun hk
  · xend; exact key_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  ·
    rename_i hq0 hlt hb92
    rw [q34] at hq0
    rw [hcx, ult15_all _ (by omega)] at hlt
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hq0 hlt
    xcut (.char i (i + 1) cs b0.toNat)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩,
        ⟨hi1, hiL, hq, hnolf, hsc, hlet, hcs15⟩, ⟨?_, hsi, hcx, hpk⟩, hlt, by omega, by omega,
        sw64_sw32 b0, b0.isLt, fun hL => ?_⟩
      · show s.regs.rdi.toBitVec + 1#64 = _
        rw [hdi]; exact addr_off _ _ _
      · rw [show i + 1 - i = 1 by omega, take_one_drop _ _ (by omega), hb0]
        exact letter_char b0 hL
    · exact hm
    · omega
  ·
    rename_i hq0 _ _ _ _
    have hq0 := e_sw32 b0 (by omega) hq0
    xcut (.scan (i + 1) cs)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩, trivial,
        show i + 1 ≤ x.L.length by omega,
        nolf_quote x.L i (by omega) hnolf (by rw [hb0]; exact hq0),
        key_text x.L i cs hi1 (by omega) hq (by rw [hb0]; exact hq0) hsc, hlet, hcs15, ?_, ?_, ?_, ?_, ?_⟩
      · show s.regs.rdi.toBitVec + 1#64 = _
        rw [hdi]; exact addr_off _ _ _
      · exact Nat.zero_le _
      · exact hsi
      · rw [pack_end _ _ hhi (by rw [hcx, BitVec.toNat_ofNat]; omega), hcx, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show cs.length < 2 ^ 64 by omega)]
        unfold PACK
        rw [← hpk, show (18446744073709551616 : Nat) = 2 ^ 64 from rfl,
          show (2 : Nat) ^ 120 = 2 ^ 56 * 2 ^ 64 from by rw [← Nat.pow_add], Nat.add_mul, Nat.mul_assoc,
          Nat.add_assoc]
      · exact fun j hj => absurd hj (Nat.not_lt_zero _)
    · exact hm
    · omega
  · xend; exact key_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  · xend; exact key_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  · xend; exact key_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  · xend; exact key_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  · xend; exact key_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  ·
    rename_i hq0 hlt h92 h117 h48a h48b hhx hlo _ _ _
    rw [hcx, ult15_all _ (by omega)] at hlt
    simp only [decide_eq_true_eq] at hlt
    have h0 := e_sw32 b0 (by omega) h92
    obtain ⟨ehi, vhi, ahi, nhi⟩ := hex_hi b4 hhx
    obtain ⟨elo, vlo, alo, nlo⟩ := hex_lo_digit b5 hlo
    xcut (.char i (i + 6) cs ((b4.toNat - 48) * 16 + (b5.toNat - 48)))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩,
        ⟨hi1, hiL, hq, hnolf, hsc, hlet, hcs15⟩, ⟨?_, hsi, hcx, hpk⟩, hlt, by omega, by omega,
        ?_, by omega, fun _ => ?_⟩
      · show s.regs.rdi.toBitVec + 6#64 = _
        rw [hdi]; exact addr_off _ _ _
      · show BitVec.setWidth 64 ((BitVec.setWidth 32 b4 - 48#32) <<< 4 ||| BitVec.setWidth 32 b5 - 48#32) = _
        rw [ehi, elo]; exact hex_r9 _ _ ahi alo
      · rw [show i + 6 - i = 6 by omega, take_six_drop _ _ (by omega), hb0, hb1, hb2, hb3, hb4, hb5]
        exact esc_char b0 b1 b2 b3 b4 b5 h0 h117 h48a h48b _ _ ahi alo vhi vlo nhi nlo
    · exact hm
    · omega
  ·
    rename_i hq0 hlt h92 h117 h48a h48b hhx _ _ h5 _ _ _
    rw [hcx, ult15_all _ (by omega)] at hlt
    simp only [decide_eq_true_eq] at hlt
    have h0 := e_sw32 b0 (by omega) h92
    obtain ⟨ehi, vhi, ahi, nhi⟩ := hex_hi b4 hhx
    obtain ⟨elo, vlo, alo, nlo⟩ := hex_lo_letter b5 h5
    xcut (.char i (i + 6) cs ((b4.toNat - 48) * 16 + ((b5.toNat ||| 32) - 87)))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩,
        ⟨hi1, hiL, hq, hnolf, hsc, hlet, hcs15⟩, ⟨?_, hsi, hcx, hpk⟩, hlt, by omega, by omega,
        ?_, by omega, fun _ => ?_⟩
      · show s.regs.rdi.toBitVec + 6#64 = _
        rw [hdi]; exact addr_off _ _ _
      · show BitVec.setWidth 64 ((BitVec.setWidth 32 b4 - 48#32) <<< 4 ||| BitVec.setWidth 32
          (BitVec.setWidth 64 ((BitVec.setWidth 32 b5 ||| 32#32) - 97#32) + 10#64)) = _
        rw [ehi, elo]; exact hex_r9 _ _ ahi alo
      · rw [show i + 6 - i = 6 by omega, take_six_drop _ _ (by omega), hb0, hb1, hb2, hb3, hb4, hb5]
        exact esc_char b0 b1 b2 b3 b4 b5 h0 h117 h48a h48b _ _ ahi alo vhi vlo nhi nlo
    · exact hm
    · omega

theorem r_char {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (i j : Nat) (cs : List Char) (v : Nat) :
    (cuts x R ra t).Region (keyC.Outcome 0 x R ra t) (.char i j cs v) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩,
    ⟨hi1, hiL, hq, hnolf, hsc, hlet, hcs15⟩, ⟨hdi, hsi, hcx, hpk⟩, hlt, hij, hjL, hr9, hv, hchar⟩ := hpre
  have hhi := hi_lt hpk hcs15 hlet
  xrun hk
  · xend; exact key_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  · rename_i hL _ _ _ _ _ _ _ _
    rw [hr9, sw32_ofNat64 _ (by omega), letter_test v hv] at hL
    obtain ⟨hnl, hsch⟩ := hchar hL
    obtain ⟨hcv, -, -, -, -⟩ := letter_facts_all v hv hL
    xcut (.next j (cs ++ [Char.ofNat v]))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩,
        ⟨by omega, hjL, hq, nolf_app x.L (by omega) hnolf hnl, ?_, ?_, ?_⟩, ⟨hdi, hsi, ?_, ?_⟩⟩
      · rw [body_snoc _ hi1 (by omega), bytesU_append]
        exact strChars_snoc hsc hsch
      · intro c hc
        rcases List.mem_append.1 hc with hc | hc
        · exact hlet c hc
        · rw [List.mem_singleton] at hc
          subst hc
          unfold IsLetter; rw [hcv]; exact hL
      · simp only [List.length_append, List.length_singleton]; omega
      · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec + 1#32) = _
        rw [hcx, inc32 _ (by omega), List.length_append, List.length_singleton]
      · show (s.regs.r8.toBitVec <<< 8 ||| s.regs.rax.toBitVec >>> 56).toNat * 2 ^ 64 +
          (s.regs.rax.toBitVec <<< 8 ||| s.regs.r9.toBitVec).toNat = _
        rw [hr9, pack_step _ _ v hv hhi, hpk, packNat_snoc, hcv]
    · exact hm
    · omega

theorem r_scan {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (n : Nat) (cs : List Char) :
    (cuts x R ra t).Region (keyC.Outcome 0 x R ra t) (.scan n cs) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩, hn1, hnL, hnolf, htxt, hlet, hcs15,
    hr11, hr10, hsi, hpk, hnone⟩ := hpre
  simp only [keyC] at hmem
  xrun hk
  · xend; exact key_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  · rename_i hlt
    rw [sw32_ult] at hlt
    simp only [decide_eq_true_eq] at hlt
    have hr : s.regs.r10.toBitVec.toNat < x.m := by omega
    have w0 := rdw_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 0 ∗
        keyC.pre x t.noMem ∗ R) (addr := s.regs.rsi.toBitVec) (4 * s.regs.r10.toBitVec.toNat)
      (by simp only [keyC]; xent) (by omega) (by rw [hsi]; congr 2; omega)
    have w1 := rdw_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 0 ∗
        keyC.pre x t.noMem ∗ R) (addr := s.regs.rsi.toBitVec + 8#64) (4 * s.regs.r10.toBitVec.toNat + 1)
      (by simp only [keyC]; xent) (by omega)
      (by rw [hsi, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega)
    have hr1 := inc32' _ (show s.regs.r10.toBitVec.toNat < 2 ^ 31 by omega)
    have hrs : X86WP.RdOK s.regs.rsi.toBitVec (8 * x.W.length - 32 * s.regs.r10.toBitVec.toNat) :=
      rd_from hacc.2 hsi (by omega) (by omega)
    have hrs16 : X86WP.RdOK s.regs.rsi.toBitVec 16 := hrs.sub 0 16 (by omega) |>.within (by simp)
    xrun hk
    ·
      rename_i hne
      have hne : ¬ s.regs.rax.toBitVec = x.W.getD (4 * s.regs.r10.toBitVec.toNat) 0#64 := by simpa using hne
      xcut (.scan n cs)
      · refine ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩, hn1, hnL, hnolf, htxt, hlet,
          hcs15, hr11, ?_, ?_, hpk, ?_⟩
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r10.toBitVec + 1#32)).toNat ≤ x.m
          omega
        · show s.regs.rsi.toBitVec + 32#64 =
            x.rs + BitVec.ofNat 64 (32 * (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r10.toBitVec + 1#32)).toNat)
          rw [hr1, hsi, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
          congr 2
        · show ∀ j < (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r10.toBitVec + 1#32)).toNat,
            rowPack x.W j ≠ PACK cs
          rw [hr1]
          intro j hj heq
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
          · exact hnone j hj heq
          · subst hj
            unfold rowPack at heq
            have hs := row_split (lo := s.regs.rax.toBitVec) (hi := s.regs.r8.toBitVec)
              (a := x.W.getD (4 * s.regs.r10.toBitVec.toNat) 0#64)
              (b := x.W.getD (4 * s.regs.r10.toBitVec.toNat + 1) 0#64) (by omega)
            exact hne hs.1.symm
      · exact hm
      · show x.m - (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r10.toBitVec + 1#32)).toNat <
          x.m - s.regs.r10.toBitVec.toNat
        omega
    ·
      rename_i hlo hhi
      xend
      rw [hsp] at hm
      refine key_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
      refine ⟨n, cs, s.regs.r10.toBitVec.toNat, hr11, sw64_sw32' _ (by omega), hr, hnL, hnolf, htxt, hlet,
        hcs15, ?_⟩
      unfold rowPack
      rw [← hlo, ← hhi, ← hpk]
      omega
    ·
      rename_i hlo hne
      have hne : ¬ s.regs.r8.toBitVec = x.W.getD (4 * s.regs.r10.toBitVec.toNat + 1) 0#64 := by simpa using hne
      xcut (.scan n cs)
      · refine ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩, hn1, hnL, hnolf, htxt, hlet,
          hcs15, hr11, ?_, ?_, hpk, ?_⟩
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r10.toBitVec + 1#32)).toNat ≤ x.m
          omega
        · show s.regs.rsi.toBitVec + 32#64 =
            x.rs + BitVec.ofNat 64 (32 * (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r10.toBitVec + 1#32)).toNat)
          rw [hr1, hsi, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
          congr 2
        · show ∀ j < (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r10.toBitVec + 1#32)).toNat,
            rowPack x.W j ≠ PACK cs
          rw [hr1]
          intro j hj heq
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
          · exact hnone j hj heq
          · subst hj
            unfold rowPack at heq
            have hs := row_split (lo := s.regs.rax.toBitVec) (hi := s.regs.r8.toBitVec)
              (a := x.W.getD (4 * s.regs.r10.toBitVec.toNat) 0#64)
              (b := x.W.getD (4 * s.regs.r10.toBitVec.toNat + 1) 0#64) (by omega)
            exact hne hs.2.symm
      · exact hm
      · show x.m - (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r10.toBitVec + 1#32)).toNat <
          x.m - s.regs.r10.toBitVec.toNat
        omega

/-- **`pi_key` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem piKey_meets_code {k : Nat} (hk : XInfixAt code k) :
    keyC.Meets 0 (Kraken.Labels.label! "pi_key") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun
      | .entry => r_entry hk x R ra t
      | .n8 i cs => r_n8 hk x R ra t i cs
      | .next i cs => r_next hk x R ra t i cs
      | .char i j cs v => r_char hk x R ra t i j cs v
      | .scan n cs => r_scan hk x R ra t n cs)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩ hmem

omit [XHost] in
/-- The hand-written blocks are the reader's reading of `pi_key.s` in the text set. -/
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.pi_key := by rfl

/-- **`pi_key` meets its contract**: the code the reader reads from the pinned text of `pi_key`, placed anywhere in any
host program. -/
theorem pi_key_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pi_key k) :
    keyC.Meets 0 (Kraken.Labels.label! "pi_key") :=
  piKey_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Hand.Prove.F1.PiKey
