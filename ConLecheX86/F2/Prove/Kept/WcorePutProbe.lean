import ConLecheX86.F2.Prove.Kept.SidePut
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.XPutFind
import ConLecheX86Text.F2
import ConLecheX86Text.Version14

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept

namespace ConLecheX86.F2.Prove.Kept.WcorePut

/-- `kr_wcore_put:` (4 instructions). -/
def b0 : Program := ⸨prog|
kr_wcore_put:
  cmpb $0, 1240(%r14)
  jne kr_wcore_put__eager
  testl $1024, 0(%r15,%rdi,4)
  jne kr_wcore_put__fresh⸩

/-- `kr_wcore_put__write:` (6 instructions). -/
def b1 : Program := ⸨prog|
kr_wcore_put__write:
  movzbl 0(%r15,%rdi,4), %eax
  subl $5, %eax
  cmpl $2, %eax
  jbe kr_wcore_put__t2m
  movl %esi, 20(%r15,%rdi,4)
  retq⸩

/-- `kr_wcore_put__t2m:` (6 instructions). -/
def b2 : Program := ⸨prog|
kr_wcore_put__t2m:
  movabsq $11400714819323198485, %rax
  imulq %rdi, %rax
  movzbl 1512(%r14), %ecx
  shrq %cl, %rax
  andq $-8, %rax
  movq 1496(%r14), %r8⸩

/-- `kr_wcore_put__probe:` (8 instructions). -/
def b3 : Program := ⸨prog|
kr_wcore_put__probe:
  movq (%r8,%rax), %rcx
  testq %rcx, %rcx
  je kr_wcore_put__new
  cmpl %edi, %ecx
  je kr_wcore_put__store
  addq $8, %rax
  andq 1504(%r14), %rax
  jmp kr_wcore_put__probe⸩

/-- `kr_wcore_put__new:` (5 instructions). -/
def b4 : Program := ⸨prog|
kr_wcore_put__new:
  movq 1520(%r14), %rcx
  cmpq 1528(%r14), %rcx
  jae kr_wcore_put__done
  addq $1, 1520(%r14)
  movl %edi, (%r8,%rax)⸩

/-- `kr_wcore_put__store:` (1 instruction). -/
def b5 : Program := ⸨prog|
kr_wcore_put__store:
  movl %esi, 4(%r8,%rax)⸩

/-- `kr_wcore_put__done:` (1 instructions). -/
def b6 : Program := ⸨prog|
kr_wcore_put__done:
  retq⸩

/-- `kr_wcore_put__fresh:` (12 instructions). -/
def b7 : Program := ⸨prog|
kr_wcore_put__fresh:
  pushq %rdi
  pushq %rsi
  subq $8, %rsp
  callq kr_fresh
  addq $8, %rsp
  popq %rsi
  popq %rdi
  testl $1024, 0(%r15,%rdi,4)
  je kr_wcore_put__write
  cmpq $0, 536(%r14)
  jne kr_wcore_put__phase
  retq⸩

/-- `kr_wcore_put__phase:` (3 instructions). -/
def b8 : Program := ⸨prog|
kr_wcore_put__phase:
  movl %esi, %edx
  movl $7, %r9d
  jmp lm_put⸩

/-- `kr_wcore_put__eager:` (3 instructions). -/
def b9 : Program := ⸨prog|
kr_wcore_put__eager:
  movl %esi, %edx
  movl $2, %esi
  jmp kr_x_put⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9

theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.kr_wcore_put := by rfl

/-! ## The slot after the four-byte stores -/

open X86WP.Heap in
/-- A four-byte store at byte 0 of a word: the stored value in the low half, the high half kept. -/
theorem putW_lo32_toNat (x : BitVec 64) (a : BitVec 32) :
    (putW x 0 .W32 a).toNat = a.toNat + x.toNat / 2 ^ 32 * 2 ^ 32 := by
  have hb : Width.W32.bytes = 4 := rfl
  have h0 : (8 : Nat) * 0 = 0 := by omega
  have h1 : (8 : Nat) * (0 + 4) = 32 := by omega
  rw [toNat_putW x 0 .W32 a (by decide), hb, h0, h1, Nat.pow_zero, Nat.mod_one, Nat.mul_one, Nat.zero_add]

open X86WP.Heap in
/-- A four-byte store at byte 4 of a word: the low half kept, the stored value in the high half. -/
theorem putW_hi32_toNat (x : BitVec 64) (b : BitVec 32) :
    (putW x 4 .W32 b).toNat = x.toNat % 2 ^ 32 + b.toNat * 2 ^ 32 := by
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hb : Width.W32.bytes = 4 := rfl
  have h0 : (8 : Nat) * 4 = 32 := by omega
  have h1 : (8 : Nat) * (4 + 4) = 64 := by omega
  rw [toNat_putW x 4 .W32 b (by decide), hb, h0, h1, Nat.div_eq_of_lt hx, Nat.zero_mul, Nat.add_zero]

open X86WP.Heap in
/-- A new key's slot after `movl %edi, (%r8,%rax)` and `movl %esi, 4(%r8,%rax)`: `sideWord h v`, whatever the
slot held. -/
theorem word_two {w d r : BitVec 64} {h v : Nat} (hd : d.toNat = h) (hh : h < 2 ^ 32)
    (hr : r.toNat % 2 ^ 32 = v) :
    putW (putW w 0 .W32 (BitVec.setWidth 32 d)) 4 .W32 (BitVec.setWidth 32 r) = sideWord h v := by
  apply BitVec.eq_of_toNat_eq
  rw [putW_hi32_toNat, putW_lo32_toNat, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hd, hr]
  unfold sideWord
  rw [BitVec.toNat_ofNat]
  have hv : v < 2 ^ 32 := by rw [← hr]; exact Nat.mod_lt _ (by decide)
  omega

open X86WP.Heap in
/-- A hit's slot after `movl %esi, 4(%r8,%rax)`: the slot's low half is the key `h` (the probe's `cmpl`), so the
slot is `sideWord h v`. -/
theorem word_hi {w r : BitVec 64} {h v : Nat} (hl : w.toNat % 2 ^ 32 = h) (hr : r.toNat % 2 ^ 32 = v) :
    putW w 4 .W32 (BitVec.setWidth 32 r) = sideWord h v := by
  apply BitVec.eq_of_toNat_eq
  rw [putW_hi32_toNat, BitVec.toNat_setWidth, hl, hr]
  unfold sideWord
  rw [BitVec.toNat_ofNat]
  have hv : v < 2 ^ 32 := by rw [← hr]; exact Nat.mod_lt _ (by decide)
  have hh : h < 2 ^ 32 := by rw [← hl]; exact Nat.mod_lt _ (by decide)
  omega

open X86WP.Heap in
/-- Two writes at one index of a word list, the second a four-byte store at byte 4 into the first's word: one
write. -/
theorem set_set_putW {ws : List (BitVec 64)} {j : Nat} (hj : j < ws.length) (A : BitVec 64) (b : BitVec 32) :
    (ws.set j A).set j (putW ((ws.set j A).getD j 0#64) 4 .W32 b) = ws.set j (putW A 4 .W32 b) := by
  rw [List.set_set, List.getD_eq_getElem?_getD, List.getElem?_set_self hj]
  rfl

variable [XHost]

/-- The end of the piece: a return to `ra` from the state `s0` at `kr_wcore_put__t2m`, with `rsp` one cell above,
the callee-saved registers, DF and `Kept` as at `s0`, and T2M's image `m'` in place of the one at `s0`. -/
def Done (s0 : MachineData) (ra : Int64) (m' : SideImg) (F : SepProp) : MachineState → Prop := fun st =>
  st.pc = ra ∧ st.data.regs.rsp.toBitVec = s0.regs.rsp.toBitVec + 8#64 ∧
    Kraken.X64.SysV.SavedRegs s0 st.data ∧ st.data.df = s0.df ∧ Kept s0 st.data ∧
    st.data.dmem ⊨ (s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (T2MCells s0.regs.r14.toBitVec m' ∗ F)

inductive PCut | t2m | probe (d : Nat)

/-- What holds of the registers everywhere in the piece (`s0` the state at `kr_wcore_put__t2m`). -/
def PRegs (s0 : MachineData) (h v : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = s0.regs.rsp ∧ Kraken.X64.SysV.SavedRegs s0 s ∧ s.df = s0.df ∧ Kept s0 s ∧
  s.regs.rdi.toBitVec.toNat = h ∧ s.regs.rsi.toBitVec.toNat % 2 ^ 32 = v ∧
  WrOK s.regs.r14.toBitVec 4096 ∧ RdOK s.regs.rsp.toBitVec 8

/-- The cut table of the piece: its head and the probe loop's head after `d` probes. -/
def pcuts (s0 : MachineData) (m : SideImg) (h v : Nat) (F : SepProp) (ra : Int64) : Cuts PCut where
  lab | .t2m => "kr_wcore_put__t2m" | .probe _ => "kr_wcore_put__probe"
  pre
    | .t2m => PRegs s0 h v
    | .probe d => fun s => PRegs s0 h v s ∧ s.regs.r8.toBitVec = m.base ∧
        s.regs.rax.toBitVec.toNat = 8 * (SX m).walk ((SX m).home h) d ∧ d < (SX m).n ∧
        (SX m).stopAux h ((SX m).n - d) d = (SX m).stop h ∧
        (∀ e, e < d → (SX m).slot ((SX m).walk ((SX m).home h) e) ≠ 0#64)
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (T2MCells s.regs.r14.toBitVec m ∗ F))
  meas
    | .t2m => fun _ => 2 ^ 64
    | .probe d => fun _ => (SX m).n - d

omit [XHost] in
theorem done_of {s0 s st : MachineData} {ra : Int64} {m' : SideImg} {F : SepProp}
    (hsp : s.regs.rsp = s0.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs s0 s) (hdf : s.df = s0.df)
    (hkept : Kept s0 s) (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64)
    (hsv : Kraken.X64.SysV.SavedRegs s st) (hdf' : st.df = s.df) (hk' : Kept s st)
    (hm : st.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (T2MCells s.regs.r14.toBitVec m' ∗ F)) :
    Done s0 ra m' F ⟨st, ra⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsaved
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv
  obtain ⟨k1, k2, k3, k4⟩ := hkept
  obtain ⟨j1, j2, j3, j4⟩ := hk'
  refine ⟨rfl, by rw [hrsp, hsp], ⟨g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩,
    hdf'.trans hdf, ⟨j1.trans k1, j2.trans k2, j3.trans k3, j4.trans k4⟩, ?_⟩
  rw [← hsp, ← h5]
  exact hm

set_option maxHeartbeats 4000000 in
theorem r_t2m {k : Nat} (hk : XInfixAt code k) (s0 : MachineData) {T : SideImg} {h v : Nat} (F : SepProp)
    (ra : Int64) (hok : SideOK T) :
    (pcuts s0 T h v F ra).Region (Done s0 ra (sidePut T h v) F) .t2m := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hS, hrs⟩ := hpre
  simp only [T2MCells, SideCells]
  have hr0 := XGet.XB.rax0 (SX T) hdi hok.lg_pos hok.lg_le
  have hf0 : (SX T).stopAux h ((SX T).n - 0) 0 = (SX T).stop h := by rw [Nat.sub_zero]; rfl
  xrun hk
  xcut (.probe 0)
  · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hS, hrs⟩, rfl, hr0, Nat.two_pow_pos _, hf0,
      fun e he => absurd he (Nat.not_lt_zero e)⟩
  · simp only [T2MCells, SideCells]; xsep hm
  · show (SX T).n - 0 < 2 ^ 64
    have : (SX T).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.lg_le
    omega

set_option maxHeartbeats 4000000 in
theorem r_probe {k : Nat} (hk : XInfixAt code k) (s0 : MachineData) {T : SideImg} {h v : Nat} (F : SepProp)
    (ra : Int64) (hok : SideOK T) (hh : h < 2 ^ 32) (hM : WrOK T.base (8 * T.slots.length)) (d : Nat) :
    (pcuts s0 T h v F ra).Region (Done s0 ra (sidePut T h v) F) (.probe d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hS, hrs⟩, hr8, hrax, hd, hstop, hprev⟩ := hpre
  simp only [T2MCells, SideCells]
  rw [← hr8]
  rw [← hr8] at hM
  have hwl' : (SX T).walk ((SX T).home h) d < (SX T).n := XGet.XL.walk_lt _ _ _
  have hlen : T.slots.length = (SX T).n := hok.len
  have hwl : (SX T).walk ((SX T).home h) d < T.slots.length := by rw [hlen]; exact hwl'
  have hi : s.regs.rax.toBitVec.toNat / 8 = (SX T).walk ((SX T).home h) d := by omega
  have hmw : s.regs.r8.toBitVec.toNat + 8 * T.slots.length < 2 ^ 64 := by rw [hr8]; exact hok.wrap
  have hnd : (SX T).n - d = ((SX T).n - (d + 1)) + 1 := by omega
  have hsl : T.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = (SX T).slot ((SX T).walk ((SX T).home h) d) := by
    rw [hi]; rfl
  have hax0 : s.regs.rax.toBitVec.toNat % 8 = 0 := by omega
  have hj8 : s.regs.rax.toBitVec.toNat / 8 < T.slots.length := by rw [hi]; exact hwl
  have hax4i : (s.regs.rax.toBitVec.toNat + 4) / 8 = s.regs.rax.toBitVec.toNat / 8 := by omega
  have hax4m : (s.regs.rax.toBitVec.toNat + 4) % 8 = 4 := by omega
  xrun hk
  ·
    have hnz := XGet.XB.ne_of_beq0 (by assumption)
    have hne := XGet.XB.lo32_of_ne hdi hh (by assumption)
    rw [hsl] at hnz hne
    have hd1 : d + 1 < (SX T).n := by
      refine Nat.lt_of_not_le fun hc => ?_
      obtain ⟨de, hde, hz⟩ := SP.exists_empty hok ((SX T).home h)
      rcases Nat.lt_or_ge de d with h' | h'
      · exact hprev de h' hz
      · have : de = d := by omega
        subst this; exact hnz hz
    xcut (.probe (d + 1))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hS, hrs⟩, hr8, ?_, hd1, ?_, ?_⟩
      · show ((s.regs.rax.toBitVec + 8#64) &&& BitVec.ofNat 64 (((SX T).n - 1) * 8)).toNat =
          8 * (SX T).walk ((SX T).home h) (d + 1)
        rw [XGet.XB.wrap8 (SX T) hrax hwl' hok.lg_le, XGet.XL.walk_succ]
      · rw [← hstop, hnd, ConLecheX86.Prove.Kept.XPut.PL.stopAux_next (SX T) hnz hne]
      · intro e he
        rcases Nat.lt_or_ge e d with h' | h'
        · exact hprev e h'
        · have : e = d := by omega
          subst this; exact hnz
    · simp only [T2MCells, SideCells]
      rw [hr8] at hm
      xsep hm
    · show (SX T).n - (d + 1) < (SX T).n - d
      omega
  ·
    have hz : (SX T).slot ((SX T).walk ((SX T).home h) d) = 0#64 := by rw [← hsl]; assumption
    have hstop' : (SX T).stop h = (SX T).walk ((SX T).home h) d := by
      rw [← hstop, hnd, ConLecheX86.Prove.Kept.XPut.PL.stopAux_empty (SX T) hz]
    have hc : (BitVec.ofNat 64 T.count).ult (BitVec.ofNat 64 T.limit) = false := by assumption
    have hpow : (SX T).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.lg_le
    have hlt : T.limit < 2 ^ 64 := by have := hok.limit_lt; have : (SX T).n = T.n := rfl; omega
    have hct : T.count < 2 ^ 64 := by have := hok.limit; omega
    rw [ConLecheX86.Prove.Kept.XPut.PL.ult_ofNat hct hlt] at hc
    have heq : sidePut T h v = T := SP.sidePut_full T (by rw [hstop']; exact hz)
      (fun hc' => by simp only [decide_eq_false_iff_not] at hc; exact hc hc')
    xend
    rw [heq]
    refine done_of hsp hsaved hdf hkept rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ ?_
    rw [hr8] at hm
    simp only [T2MCells, SideCells]; xsep hm
  ·
    have hz : (SX T).slot ((SX T).walk ((SX T).home h) d) = 0#64 := by rw [← hsl]; assumption
    have hstop' : (SX T).stop h = (SX T).walk ((SX T).home h) d := by
      rw [← hstop, hnd, ConLecheX86.Prove.Kept.XPut.PL.stopAux_empty (SX T) hz]
    have hc : (BitVec.ofNat 64 T.count).ult (BitVec.ofNat 64 T.limit) = true := by assumption
    have hpow : (SX T).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.lg_le
    have hlt : T.limit < 2 ^ 64 := by have := hok.limit_lt; have : (SX T).n = T.n := rfl; omega
    have hct : T.count < 2 ^ 64 := by have := hok.limit; omega
    rw [ConLecheX86.Prove.Kept.XPut.PL.ult_ofNat hct hlt, decide_eq_true_iff] at hc
    have heq := SP.sidePut_new T (v := v) (by rw [hstop']; exact hz) hc
    xend
    rw [heq]
    refine done_of hsp hsaved hdf hkept rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ ?_
    simp only [hax0, hax4i, hax4m] at hm
    rw [set_set_putW hj8, word_two hdi hh hsi, hr8, hi, ← hstop', BitVec.ofNat_add_ofNat] at hm
    simp only [T2MCells, SideCells, SideImg.n] at hm ⊢
    xsep hm
  ·
    have hnz := XGet.XB.ne_of_beq0 (by assumption)
    have hl0 := XGet.XB.lo32_of_eq hdi hh (by assumption)
    have hl := hl0
    rw [hsl] at hnz hl
    have hstop' : (SX T).stop h = (SX T).walk ((SX T).home h) d := by
      rw [← hstop, hnd, ConLecheX86.Prove.Kept.XPut.PL.stopAux_hit (SX T) hnz hl]
    have heq := SP.sidePut_hit T (v := v) (by rw [hstop']; exact hnz)
    have hlo : (T.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64).toNat % 2 ^ 32 = h := by
      have e : lo32 (T.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) = h := hl0
      simpa only [lo32, X86WP.Heap.fld, Nat.pow_zero, Nat.div_one] using e
    xend
    rw [heq]
    refine done_of hsp hsaved hdf hkept rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ ?_
    simp only [hax4i, hax4m] at hm
    rw [word_hi hlo hsi, hr8, hi, ← hstop'] at hm
    simp only [T2MCells, SideCells, SideImg.n] at hm ⊢
    xsep hm

/-- **The piece from `kr_wcore_put__t2m`**: with the key `h < 2^32` in `rdi`, the value in `esi` (`v` = its low 32
bits), T2M's image `T` (`SideOK`) and any frame `F`, the return cell holding `ra`, and the access facts, every run
returns to `ra` with T2M's image `sidePut T h v`. -/
theorem t2m_runs {k : Nat} (hk : XInfixAt code k) {s : MachineData} {m : DataMem} {T : SideImg} {h v : Nat}
    {F : SepProp} {ra : Int64}
    (hok : SideOK T) (hdi : s.regs.rdi.toBitVec.toNat = h) (hh : h < 2 ^ 32)
    (hsi : s.regs.rsi.toBitVec.toNat % 2 ^ 32 = v)
    (hS : WrOK s.regs.r14.toBitVec 4096) (hM : WrOK T.base (8 * T.slots.length)) (hrs : RdOK s.regs.rsp.toBitVec 8)
    (hm : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (T2MCells s.regs.r14.toBitVec T ∗ F)) :
    Runs (Kraken.Labels.label! "kr_wcore_put__t2m") { s with dmem := m } (Done s ra (sidePut T h v) F) :=
  (pcuts s T h v F ra).runs_label
    (fun | .t2m => r_t2m hk s F ra hok | .probe d => r_probe hk s F ra hok hh hM d)
    .t2m rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩, hdi, hsi, hS, hrs⟩ hm

end ConLecheX86.F2.Prove.Kept.WcorePut
