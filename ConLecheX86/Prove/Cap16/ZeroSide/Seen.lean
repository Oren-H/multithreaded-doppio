import ConLecheX86.Prove.Cap16.ZeroSide.Words

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.Prove.Cap16.ZeroSide.Seen

open ConLecheX86.Prove.Cap16.ZeroSide

def b0 : Program := ⸨prog|
cap_zero_seen:
  addq %rsi, %rdi
  xorl %eax, %eax
  subq %rsi, %rax⸩

def b1 : Program := ⸨prog|
cap_zero_seen__loop:
  movq (%rdi,%rax), %rcx
  orq 8(%rdi,%rax), %rcx
  orq 16(%rdi,%rax), %rcx
  orq 24(%rdi,%rax), %rcx
  orq 32(%rdi,%rax), %rcx
  orq 40(%rdi,%rax), %rcx
  orq 48(%rdi,%rax), %rcx
  orq 56(%rdi,%rax), %rcx
  jne cap_zero_seen__fill
  addq $64, %rax
  jne cap_zero_seen__loop⸩

def b2 : Program := ⸨prog|
cap_zero_seen__end:
  subq %rsi, %rdi
  movq %rsi, %rax
  retq⸩

def b3 : Program := ⸨prog|
cap_zero_seen__fill:
  xorl %ecx, %ecx⸩

def b4 : Program := ⸨prog|
cap_zero_seen__line:
  movq %rcx, (%rdi,%rax)
  movq %rcx, 8(%rdi,%rax)
  movq %rcx, 16(%rdi,%rax)
  movq %rcx, 24(%rdi,%rax)
  movq %rcx, 32(%rdi,%rax)
  movq %rcx, 40(%rdi,%rax)
  movq %rcx, 48(%rdi,%rax)
  movq %rcx, 56(%rdi,%rax)
  addq $64, %rax
  testl $4095, %eax
  jne cap_zero_seen__line
  testq %rax, %rax
  jne cap_zero_seen__loop
  jmp cap_zero_seen__end⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

/-! ## The words of a line -/

theorem or_eq_zero {a b : BitVec 64} : a ||| b = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    constructor <;> refine BitVec.eq_of_getLsbD_eq fun i hi => ?_ <;>
      · have := congrArg (fun x => x.getLsbD i) h
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this ⊢
        first | exact this.1 | exact this.2
  · rintro ⟨rfl, rfl⟩; rfl

/-- A stretch of words in two. -/
theorem words_app : ∀ (a : BitVec 64) (xs ys : List (BitVec 64)), (a ↦₆₄* (xs ++ ys)) = ((a ↦₆₄* xs) ∗ ((a + BitVec.ofNat 64 (8 * xs.length)) ↦₆₄* ys))
  | a, [], ys => by simp [pointsToWords64_nil, emp_sepConj]
  | a, w :: xs, ys => by
      rw [List.cons_append, pointsToWords64_cons, pointsToWords64_cons, words_app (a + 8#64) xs ys, sepConj_assoc, List.length_cons,
        show a + 8#64 + BitVec.ofNat 64 (8 * xs.length) = a + BitVec.ofNat 64 (8 * (xs.length + 1)) by
          rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega]

/-- A line in front, cell by cell. -/
theorem words_line (a w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) (ws : List (BitVec 64)) :
    (a ↦₆₄* (w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: ws)) = ((a ↦₆₄ w0) ∗ ((a + 8#64) ↦₆₄ w1) ∗ ((a + 16#64) ↦₆₄ w2) ∗ ((a + 24#64) ↦₆₄ w3) ∗
      ((a + 32#64) ↦₆₄ w4) ∗ ((a + 40#64) ↦₆₄ w5) ∗ ((a + 48#64) ↦₆₄ w6) ∗ ((a + 56#64) ↦₆₄ w7) ∗ ((a + 64#64) ↦₆₄* ws)) := by
  simp only [pointsToWords64_cons, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd]

/-- The next line of a list that has one. -/
theorem line_of {ws : List (BitVec 64)} {i : Nat} (h : 8 * i + 8 ≤ ws.length) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7, ws.drop (8 * i) = w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: ws.drop (8 * (i + 1)) := by
  refine ⟨ws[8 * i], ws[8 * i + 1], ws[8 * i + 2], ws[8 * i + 3], ws[8 * i + 4], ws[8 * i + 5], ws[8 * i + 6], ws[8 * i + 7], ?_⟩
  rw [show 8 * (i + 1) = 8 * i + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 from rfl, List.drop_eq_getElem_cons (by omega : 8 * i < ws.length), List.drop_eq_getElem_cons (by omega : 8 * i + 1 < ws.length), List.drop_eq_getElem_cons (by omega : 8 * i + 1 + 1 < ws.length),
    List.drop_eq_getElem_cons (by omega : 8 * i + 1 + 1 + 1 < ws.length), List.drop_eq_getElem_cons (by omega : 8 * i + 1 + 1 + 1 + 1 < ws.length),
    List.drop_eq_getElem_cons (by omega : 8 * i + 1 + 1 + 1 + 1 + 1 < ws.length), List.drop_eq_getElem_cons (by omega : 8 * i + 1 + 1 + 1 + 1 + 1 + 1 < ws.length),
    List.drop_eq_getElem_cons (by omega : 8 * i + 1 + 1 + 1 + 1 + 1 + 1 + 1 < ws.length)]

/-- **The zero words behind a turn**: those before it and the line. -/
theorem zeros_line {p a : BitVec 64} {i : Nat} (ha : a = p + BitVec.ofNat 64 (64 * i)) :
    (p ↦₆₄* List.replicate (8 * (i + 1)) 0#64) = ((p ↦₆₄* List.replicate (8 * i) 0#64) ∗ (a ↦₆₄ 0#64) ∗ ((a + 8#64) ↦₆₄ 0#64) ∗ ((a + 16#64) ↦₆₄ 0#64) ∗ ((a + 24#64) ↦₆₄ 0#64) ∗
      ((a + 32#64) ↦₆₄ 0#64) ∗ ((a + 40#64) ↦₆₄ 0#64) ∗ ((a + 48#64) ↦₆₄ 0#64) ∗ ((a + 56#64) ↦₆₄ 0#64)) := by
  have e := words_line a 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 []
  rw [pointsToWords64_nil, sepConj_emp] at e
  rw [show 8 * (i + 1) = 8 * i + 8 by omega, ← List.replicate_append_replicate, words_app, List.length_replicate, show 8 * (8 * i) = 64 * i by omega, ← ha]
  exact congrArg _ e

variable [XHost]

/-! ## The cut table -/

/-- The places where a run is taken up: the entry; the head of the loop that reads and that of the loop that writes, each with `i` lines behind it. -/
inductive Cut | entry | loop (i : Nat) | line (i : Nat)

def LoopRegs (x : ZwArgs) (t : MachineData) (i : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  (s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11) ∧
  x.ws.length = 8 * x.m ∧ t.regs.rdi.toBitVec = x.p ∧ s.regs.rdi.toBitVec = x.p + BitVec.ofNat 64 x.n ∧ s.regs.rsi.toBitVec.toNat = x.n ∧
  s.regs.rax.toBitVec = BitVec.ofNat 64 (64 * i) - BitVec.ofNat 64 x.n ∧ i < x.m ∧ WrOK x.p x.n ∧ RdOK s.regs.rsp.toBitVec 8

def cuts (x : ZwArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "cap_zero_seen" | .loop _ => "cap_zero_seen__loop" | .line _ => "cap_zero_seen__line"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
        Kept t s ∧ ArgsKept t s ∧ zwC.args x s ∧ zwC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .loop i => fun s => LoopRegs x t i s
    | .line i => fun s => LoopRegs x t i s ∧ s.regs.rcx.toBitVec = 0#64
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (zwC.pre x t.noMem ∗ R))
    | .loop i => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (x.p ↦₆₄* List.replicate (8 * i) 0#64) ∗ ((s.regs.rdi.toBitVec + s.regs.rax.toBitVec) ↦₆₄* x.ws.drop (8 * i)) ∗ R)
    | .line i => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (x.p ↦₆₄* List.replicate (8 * i) 0#64) ∗ ((s.regs.rdi.toBitVec + s.regs.rax.toBitVec) ↦₆₄* x.ws.drop (8 * i)) ∗ R)
  meas
    | .entry => fun _ => 2 * x.m + 2
    | .loop i => fun _ => 2 * (x.m - i) + 1
    | .line i => fun _ => 2 * (x.m - i)

/-! ## The arithmetic of a turn -/

omit [XHost] in
/-- The line's address, from the stretch's end and the distance to it. -/
theorem line_addr {p a r : BitVec 64} {n i : Nat} (hr : r = p + BitVec.ofNat 64 n) (ha : a = BitVec.ofNat 64 (64 * i) - BitVec.ofNat 64 n) : r + a = p + BitVec.ofNat 64 (64 * i) := by
  subst hr ha
  rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 n), BitVec.sub_add_cancel]

omit [XHost] in
/-- The distance behind a turn; it is 0 at the stretch's end and nowhere before. -/
theorem next_dist {a : BitVec 64} {n m i : Nat} (hn : n = 64 * m) (h64 : n < 2 ^ 64) (hi : i < m) (ha : a = BitVec.ofNat 64 (64 * i) - BitVec.ofNat 64 n) :
    a + 64#64 = BitVec.ofNat 64 (64 * (i + 1)) - BitVec.ofNat 64 n ∧ (a + 64#64 = 0#64 ↔ i + 1 = m) := by
  have e : a + 64#64 = BitVec.ofNat 64 (64 * (i + 1)) - BitVec.ofNat 64 n := by
    subst ha
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨e, ?_⟩
  rw [e]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this; omega
  · rintro rfl; rw [← hn, BitVec.sub_self]

/-! ## The three regions -/

/-- The memory said in another way before the next step. -/
theorem wpS_said {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P P' : SepProp} (h : P ⊢ P') (k : wpS p Q E s (SepProp.Satisfies P')) :
    wpS p Q E s (SepProp.Satisfies P) := fun m hm => k m (SepProp.Satisfies.mono h hm)

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : ZwArgs) (R : SepProp) (ra : Int64) (t : MachineData) : (cuts x R ra t).Region (zwC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargk, ⟨hal, ⟨m, hm1, hlen⟩, hnw, hdi, hsi⟩, hacc, hrS⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨kdi, ksi, kdx, k8, k9, k10, k11⟩ := hargk
  have hm' : x.m = m := by rw [ZwArgs.m, hlen]; omega
  have hsi' : s.regs.rsi.toBitVec = BitVec.ofNat 64 x.n := by rw [← hsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  xrun hk
  xcut (.loop 0)
  · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨ksi, kdx, k8, k9, k10, k11⟩, by rw [hlen, hm'], by rw [← kdi]; exact hdi, by show _ + _ = _; rw [hdi, hsi', BitVec.add_comm], hsi,
      by show _ - _ = _; rw [hsi'], by omega, hacc, hrS⟩
  · show m ⊨ (_ ∗ (x.p ↦₆₄* []) ∗ ((s.regs.rsi.toBitVec + s.regs.rdi.toBitVec + (0#64 - s.regs.rsi.toBitVec)) ↦₆₄* x.ws) ∗ R)
    rw [pointsToWords64_nil, emp_sepConj, show s.regs.rsi.toBitVec + s.regs.rdi.toBitVec + (0#64 - s.regs.rsi.toBitVec) = x.p by
      rw [hdi, BitVec.add_comm s.regs.rsi.toBitVec, BitVec.add_assoc, BitVec.add_comm s.regs.rsi.toBitVec, BitVec.sub_add_cancel, BitVec.add_zero]]
    exact hm
  · omega

set_option maxHeartbeats 2000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : ZwArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) :
    (cuts x R ra t).Region (zwC.Outcome 0 x R ra t) (.loop i) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨ksi, kdx, k8, k9, k10, k11⟩, hlen, htp, hdi, hsi, hrax, hi, hacc, hrS⟩ := hpre
  have hn64 : x.n = 64 * x.m := by show 8 * x.ws.length = 64 * x.m; omega
  have hlt : x.n < 2 ^ 64 := by rw [← hsi]; exact s.regs.rsi.toBitVec.isLt
  have hA := line_addr hdi hrax
  obtain ⟨hnx, hz0⟩ := next_dist hn64 hlt hi hrax
  have hA64 : s.regs.rdi.toBitVec + (s.regs.rax.toBitVec + 64#64) = s.regs.rdi.toBitVec + s.regs.rax.toBitVec + 64#64 := (BitVec.add_assoc _ _ _).symm
  have hwL : WrOK (s.regs.rdi.toBitVec + s.regs.rax.toBitVec) 64 := by rw [hA]; exact hacc.sub _ _ (by omega)
  have hrL : RdOK (s.regs.rdi.toBitVec + s.regs.rax.toBitVec) 64 := RdOK.of_wr hwL
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hws⟩ := line_of (ws := x.ws) (i := i) (by omega)
  have hback : s.regs.rdi.toBitVec - s.regs.rsi.toBitVec = x.p := by
    rw [hdi, show s.regs.rsi.toBitVec = BitVec.ofNat 64 x.n by rw [← hsi, BitVec.ofNat_toNat, BitVec.setWidth_eq], BitVec.add_sub_cancel]
  have hlast : i + 1 = x.m → x.ws.drop (8 * (i + 1)) = [] ∧ 8 * (i + 1) = x.ws.length := fun h => by
    have : 8 * (i + 1) = x.ws.length := by omega
    exact ⟨List.drop_eq_nil_of_le (by omega), this⟩
  refine wpS_said (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (x.p ↦₆₄* List.replicate (8 * i) 0#64) ∗ (((s.regs.rdi.toBitVec + s.regs.rax.toBitVec) ↦₆₄ w0) ∗
      ((s.regs.rdi.toBitVec + s.regs.rax.toBitVec + 8#64) ↦₆₄ w1) ∗ ((s.regs.rdi.toBitVec + s.regs.rax.toBitVec + 16#64) ↦₆₄ w2) ∗ ((s.regs.rdi.toBitVec + s.regs.rax.toBitVec + 24#64) ↦₆₄ w3) ∗
      ((s.regs.rdi.toBitVec + s.regs.rax.toBitVec + 32#64) ↦₆₄ w4) ∗ ((s.regs.rdi.toBitVec + s.regs.rax.toBitVec + 40#64) ↦₆₄ w5) ∗
      ((s.regs.rdi.toBitVec + s.regs.rax.toBitVec + 48#64) ↦₆₄ w6) ∗ ((s.regs.rdi.toBitVec + s.regs.rax.toBitVec + 56#64) ↦₆₄ w7) ∗
      ((s.regs.rdi.toBitVec + s.regs.rax.toBitVec + 64#64) ↦₆₄* x.ws.drop (8 * (i + 1)))) ∗ R) (by rw [hws, words_line]; exact entails_refl _) ?_
  xrun hk
  ·
    have hor : w0 ||| w1 ||| w2 ||| w3 ||| w4 ||| w5 ||| w6 ||| w7 = 0#64 := by assumption
    simp only [or_eq_zero] at hor
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hor
    have hne : ¬ i + 1 = x.m := fun h => by have := hz0.mpr h; simp_all
    xcut (.loop (i + 1))
    · exact ⟨hsp, hsaved, hdf, hkept, ⟨ksi, kdx, k8, k9, k10, k11⟩, hlen, htp, hdi, hsi, hnx, by omega, hacc, hrS⟩
    · rw [zeros_line hA, hA64]
      xsep hm
    · omega
  ·
    xcut (.line i)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, ⟨ksi, kdx, k8, k9, k10, k11⟩, hlen, htp, hdi, hsi, hrax, hi, hacc, hrS⟩, trivial⟩
    · rw [hws, words_line]
      xsep hm
    · omega
  ·
    have hor : w0 ||| w1 ||| w2 ||| w3 ||| w4 ||| w5 ||| w6 ||| w7 = 0#64 := by assumption
    have hor' := hor
    simp only [or_eq_zero] at hor'
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hor'
    have hend : i + 1 = x.m := hz0.mp (by assumption)
    obtain ⟨hl1, hl2⟩ := hlast hend
    xend
    rw [hl1, pointsToWords64_nil] at hm
    refine zw_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨hsi, by exact hor, UInt64.eq_of_toBitVec_eq (hback.trans htp.symm), ksi, kdx, k8, k9, k10, k11⟩ ?_
    show m ⊨ _
    rw [hsp] at hm
    rw [← hl2, zeros_line hA]
    xsep hm

set_option maxHeartbeats 2000000 in
theorem r_line {k : Nat} (hk : XInfixAt code k) (x : ZwArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) :
    (cuts x R ra t).Region (zwC.Outcome 0 x R ra t) (.line i) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨ksi, kdx, k8, k9, k10, k11⟩, hlen, htp, hdi, hsi, hrax, hi, hacc, hrS⟩, hcx⟩ := hpre
  have hn64 : x.n = 64 * x.m := by show 8 * x.ws.length = 64 * x.m; omega
  have hlt : x.n < 2 ^ 64 := by rw [← hsi]; exact s.regs.rsi.toBitVec.isLt
  have hA := line_addr hdi hrax
  obtain ⟨hnx, hz0⟩ := next_dist hn64 hlt hi hrax
  have hA64 : s.regs.rdi.toBitVec + (s.regs.rax.toBitVec + 64#64) = s.regs.rdi.toBitVec + s.regs.rax.toBitVec + 64#64 := (BitVec.add_assoc _ _ _).symm
  have hwL : WrOK (s.regs.rdi.toBitVec + s.regs.rax.toBitVec) 64 := by rw [hA]; exact hacc.sub _ _ (by omega)
  have hrL : RdOK (s.regs.rdi.toBitVec + s.regs.rax.toBitVec) 64 := RdOK.of_wr hwL
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hws⟩ := line_of (ws := x.ws) (i := i) (by omega)
  have hback : s.regs.rdi.toBitVec - s.regs.rsi.toBitVec = x.p := by
    rw [hdi, show s.regs.rsi.toBitVec = BitVec.ofNat 64 x.n by rw [← hsi, BitVec.ofNat_toNat, BitVec.setWidth_eq], BitVec.add_sub_cancel]
  have hlast : i + 1 = x.m → x.ws.drop (8 * (i + 1)) = [] ∧ 8 * (i + 1) = x.ws.length := fun h => by
    have : 8 * (i + 1) = x.ws.length := by omega
    exact ⟨List.drop_eq_nil_of_le (by omega), this⟩
  refine wpS_said (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (x.p ↦₆₄* List.replicate (8 * i) 0#64) ∗ (((s.regs.rdi.toBitVec + s.regs.rax.toBitVec) ↦₆₄ w0) ∗
      ((s.regs.rdi.toBitVec + s.regs.rax.toBitVec + 8#64) ↦₆₄ w1) ∗ ((s.regs.rdi.toBitVec + s.regs.rax.toBitVec + 16#64) ↦₆₄ w2) ∗ ((s.regs.rdi.toBitVec + s.regs.rax.toBitVec + 24#64) ↦₆₄ w3) ∗
      ((s.regs.rdi.toBitVec + s.regs.rax.toBitVec + 32#64) ↦₆₄ w4) ∗ ((s.regs.rdi.toBitVec + s.regs.rax.toBitVec + 40#64) ↦₆₄ w5) ∗
      ((s.regs.rdi.toBitVec + s.regs.rax.toBitVec + 48#64) ↦₆₄ w6) ∗ ((s.regs.rdi.toBitVec + s.regs.rax.toBitVec + 56#64) ↦₆₄ w7) ∗
      ((s.regs.rdi.toBitVec + s.regs.rax.toBitVec + 64#64) ↦₆₄* x.ws.drop (8 * (i + 1)))) ∗ R) (by rw [hws, words_line]; exact entails_refl _) ?_
  xrun hk
  ·
    have hne : ¬ i + 1 = x.m := fun h => by have := hz0.mpr h; simp_all
    xcut (.line (i + 1))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, ⟨ksi, kdx, k8, k9, k10, k11⟩, hlen, htp, hdi, hsi, hnx, by omega, hacc, hrS⟩, hcx⟩
    · rw [zeros_line hA, hA64]
      simp only [hcx] at hm
      xsep hm
    · omega
  ·
    have hne : ¬ i + 1 = x.m := fun h => by have := hz0.mpr h; simp_all
    xcut (.loop (i + 1))
    · exact ⟨hsp, hsaved, hdf, hkept, ⟨ksi, kdx, k8, k9, k10, k11⟩, hlen, htp, hdi, hsi, hnx, by omega, hacc, hrS⟩
    · rw [zeros_line hA, hA64]
      simp only [hcx] at hm
      xsep hm
    · omega
  ·
    have hend : i + 1 = x.m := hz0.mp (by assumption)
    obtain ⟨hl1, hl2⟩ := hlast hend
    xend
    simp only [hcx] at hm
    rw [hl1, pointsToWords64_nil] at hm
    refine zw_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨hsi, by exact hcx, UInt64.eq_of_toBitVec_eq (hback.trans htp.symm), ksi, kdx, k8, k9, k10, k11⟩ ?_
    show m ⊨ _
    rw [hsp] at hm
    rw [← hl2, zeros_line hA]
    xsep hm

/-- **`cap_zero_seen` meets `zwC`** at every placement of its text, with reservation 0. -/
theorem zs_meets_code {k : Nat} (hk : XInfixAt code k) : zwC.Meets 0 (Kraken.Labels.label! "cap_zero_seen") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop i => r_loop hk x R ra t i | .line i => r_line hk x R ra t i)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩ hmem

end ConLecheX86.Prove.Cap16.ZeroSide.Seen
