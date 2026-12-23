import ConLecheX86Text.Version14
import ConLecheX86.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.XGetC
import ConLecheX86.Prove.Kept.XGetL
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.XPut
open ConLecheX86.Prove.Kept

def b0 : Program := ⸨prog|
kr_x_put:
  cmpb $0, 1240(%r14)
  jne kr_x_put__eager
  movl $0, %r9d
  cmpl $0, %esi
  je kr_x_put__guard
  movl $1, %r9d
  cmpl $1, %esi
  je kr_x_put__guard
  retq⸩

def b1 : Program := ⸨prog|
kr_x_put__eager:
  movl $2, %r9d
  cmpl $2, %esi
  je kr_x_put__guard
  movl $3, %r9d
  cmpl $0, %esi
  je kr_x_put__guard
  movl $4, %r9d
  cmpl $3, %esi
  je kr_x_put__guard
  movl $5, %r9d
  cmpl $1, %esi
  je kr_x_put__guard
  retq⸩

def b2 : Program := ⸨prog|
kr_x_put__guard:
  testl $1024, 0(%r15,%rdi,4)
  jne kr_x_put__fresh⸩

def b3 : Program := ⸨prog|
kr_x_put__find:
  movabsq $11400714819323198485, %rax
  imulq %rdi, %rax
  movzbl 568(%r14), %ecx
  shrq %cl, %rax
  andq $-8, %rax
  movq 880(%r14), %r8⸩

def b4 : Program := ⸨prog|
kr_x_put__probe:
  movq (%r8,%rax), %rcx
  testq %rcx, %rcx
  je kr_x_put__new
  cmpl %edi, %ecx
  je kr_x_put__hit
  addq $8, %rax
  andq 560(%r14), %rax
  jmp kr_x_put__probe⸩

def b5 : Program := ⸨prog|
kr_x_put__hit:
  shrq $32, %rcx
  shlq $5, %rcx
  addq 888(%r14), %rcx
  movl %edx, (%rcx,%r9,4)
  retq⸩

def b6 : Program := ⸨prog|
kr_x_put__new:
  movq 576(%r14), %rcx
  cmpq 584(%r14), %rcx
  jae kr_x_put__done
  movq 552(%r14), %r10
  cmpq 2152(%r14), %r10
  jae kr_x_put__done
  addq $1, 576(%r14)
  addq $1, 552(%r14)
  movq %r10, %rsi
  shlq $32, %rsi
  orq %rdi, %rsi
  movq %rsi, (%r8,%rax)
  shlq $5, %r10
  addq 888(%r14), %r10
  movq $0, (%r10)
  movq $0, 8(%r10)
  movq $0, 16(%r10)
  movq $0, 24(%r10)
  movl %edx, (%r10,%r9,4)⸩

def b7 : Program := ⸨prog|
kr_x_put__done:
  retq⸩

def b8 : Program := ⸨prog|
kr_x_put__fresh:
  pushq %rdi
  pushq %rdx
  pushq %r9
  callq kr_fresh
  popq %r9
  popq %rdx
  popq %rdi
  testl $1024, 0(%r15,%rdi,4)
  je kr_x_put__find
  cmpq $0, 536(%r14)
  jne lm_put
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8

theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.kr_x_put := by rfl

/-! ## The probe's stop (pure) -/

namespace PL

open ConLecheX86.Prove.Kept.XGet

theorem stopAux_empty (t : XImg) {h f d : Nat} (hz : t.slot (t.walk (t.home h) d) = 0#64) :
    t.stopAux h (f + 1) d = t.walk (t.home h) d := by
  simp only [XImg.stopAux, hz, ↓reduceIte]

theorem stopAux_hit (t : XImg) {h f d : Nat} (hz : t.slot (t.walk (t.home h) d) ≠ 0#64)
    (hl : lo32 (t.slot (t.walk (t.home h) d)) = h) :
    t.stopAux h (f + 1) d = t.walk (t.home h) d := by
  simp only [XImg.stopAux, hz, hl, ↓reduceIte]

theorem stopAux_next (t : XImg) {h f d : Nat} (hz : t.slot (t.walk (t.home h) d) ≠ 0#64)
    (hl : lo32 (t.slot (t.walk (t.home h) d)) ≠ h) :
    t.stopAux h (f + 1) d = t.stopAux h f (d + 1) := by
  simp only [XImg.stopAux, hz, hl, ↓reduceIte]

theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- `putK` at an empty stop slot without room. -/
theorem putK_full (t : XImg) {k h v : Nat} (hz : t.slot (t.stop h) = 0#64)
    (hc : ¬ (t.count < t.limit ∧ t.top < t.rlim)) : t.putK k h v = t := by
  simp only [XImg.putK, hz, ne_eq, not_true_eq_false, ↓reduceIte, hc]

theorem putK_hit (t : XImg) {k h v : Nat} (hnz : t.slot (t.stop h) ≠ 0#64) :
    t.putK k h v = { t with recs := XImg.setRec t.recs (hi32 (t.slot (t.stop h))) k v } := by
  simp only [XImg.putK, ne_eq, hnz, not_false_eq_true, ↓reduceIte]

/-- `putK` at an empty stop slot with room: the new record. -/
theorem putK_new (t : XImg) {k h v : Nat} (hz : t.slot (t.stop h) = 0#64)
    (hc : t.count < t.limit ∧ t.top < t.rlim) :
    t.putK k h v = { t with
      slots := t.slots.set (t.stop h) (BitVec.ofNat 64 (h + 2 ^ 32 * t.top))
      count := t.count + 1
      top := t.top + 1
      recs := XImg.setRec ((((t.recs.set (4 * t.top) 0#64).set (4 * t.top + 1) 0#64).set (4 * t.top + 2) 0#64).set
        (4 * t.top + 3) 0#64) t.top k v } := by
  simp only [XImg.putK, hz, ne_eq, not_true_eq_false, ↓reduceIte, hc.1, hc.2, and_self]

theorem setWidth32_of {r : BitVec 64} {v : Nat} (h : r.toNat % 2 ^ 32 = v) :
    BitVec.setWidth 32 r = BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, ← h, Nat.mod_mod]

theorem new_addr {b : BitVec 64} {x : Nat} (hx : x < 2 ^ 30) (hb : b.toNat + 32 * x < 2 ^ 64) :
    (b + BitVec.ofNat 64 x <<< 5).toNat = b.toNat + 32 * x := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (by omega)
  rw [this]
  omega

theorem sub_off {A b : BitVec 64} {c : Nat} (hA : A.toNat = b.toNat + c) : (A - b).toNat = c := by
  rw [BitVec.toNat_sub, hA]
  have := A.isLt
  omega

theorem sub_off8 {A b : BitVec 64} {c : Nat} (hA : A.toNat = b.toNat + c) (hc : b.toNat + c + 8 < 2 ^ 64) :
    (A + 8#64 - b).toNat = c + 8 := by
  rw [BitVec.toNat_sub, BitVec.toNat_add, hA, BitVec.toNat_ofNat]
  omega

theorem sub_off16 {A b : BitVec 64} {c : Nat} (hA : A.toNat = b.toNat + c) (hc : b.toNat + c + 16 < 2 ^ 64) :
    (A + 16#64 - b).toNat = c + 16 := by
  rw [BitVec.toNat_sub, BitVec.toNat_add, hA, BitVec.toNat_ofNat]
  omega

theorem sub_off24 {A b : BitVec 64} {c : Nat} (hA : A.toNat = b.toNat + c) (hc : b.toNat + c + 24 < 2 ^ 64) :
    (A + 24#64 - b).toNat = c + 24 := by
  rw [BitVec.toNat_sub, BitVec.toNat_add, hA, BitVec.toNat_ofNat]
  omega

/-- The new slot: `shlq $32` of the top, `orq` the key. -/
theorem slot_val {r : BitVec 64} {h x : Nat} (hr : r.toNat = h) (hh : h < 2 ^ 32) (hx : x < 2 ^ 30) :
    (BitVec.ofNat 64 x <<< 32 ||| r) = BitVec.ofNat 64 (h + 2 ^ 32 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hr, Nat.shiftLeft_eq]
  have e1 : x % 2 ^ 64 * 2 ^ 32 % 2 ^ 64 = 2 ^ 32 * x := by
    rw [Nat.mod_eq_of_lt (by omega : x < 2 ^ 64)]; omega
  have e2 : (h + 2 ^ 32 * x) % 2 ^ 64 = 2 ^ 32 * x + h := by omega
  rw [e1, e2, Nat.two_pow_add_eq_or_of_lt hh, Nat.or_comm]

end PL

variable [XHost]

/-- The end of the piece: a return to `ra` from the state `s0` at `kr_x_put__find`, with `rsp` one cell above,
the callee-saved registers, DF and `Kept` as at `s0`, and the X-map image `t'` in place of the one at `s0`. -/
def Done (s0 : MachineData) (ra : Int64) (t' : XImg) (F : SepProp) : MachineState → Prop := fun st =>
  st.pc = ra ∧ st.data.regs.rsp.toBitVec = s0.regs.rsp.toBitVec + 8#64 ∧
    Kraken.X64.SysV.SavedRegs s0 st.data ∧ st.data.df = s0.df ∧ Kept s0 st.data ∧
    st.data.dmem ⊨ (s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (XCells s0.regs.r14.toBitVec t' ∗ F)

inductive PCut | find | probe (d : Nat)

/-- What holds of the registers everywhere in the piece (`s0` the state at `kr_x_put__find`). -/
def PRegs (s0 : MachineData) (kk h v : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = s0.regs.rsp ∧ Kraken.X64.SysV.SavedRegs s0 s ∧ s.df = s0.df ∧ Kept s0 s ∧
  s.regs.rdi.toBitVec.toNat = h ∧ s.regs.r9.toBitVec.toNat = kk ∧ s.regs.rdx.toBitVec.toNat % 2 ^ 32 = v ∧
  WrOK s.regs.r14.toBitVec 4096 ∧ RdOK s.regs.rsp.toBitVec 8

/-- The cut table of the piece: its head and the probe loop's head after `d` probes. -/
def pcuts (s0 : MachineData) (t : XImg) (kk h v : Nat) (F : SepProp) (ra : Int64) : Cuts PCut where
  lab | .find => "kr_x_put__find" | .probe _ => "kr_x_put__probe"
  pre
    | .find => PRegs s0 kk h v
    | .probe d => fun s => PRegs s0 kk h v s ∧ s.regs.r8.toBitVec = t.mbase ∧
        s.regs.rax.toBitVec.toNat = 8 * t.walk (t.home h) d ∧ d < t.n ∧
        t.stopAux h (t.n - d) d = t.stop h ∧ (∀ e, e < d → t.slot (t.walk (t.home h) e) ≠ 0#64)
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (XCells s.regs.r14.toBitVec t ∗ F))
  meas
    | .find => fun _ => 2 ^ 64
    | .probe d => fun _ => t.n - d

omit [XHost] in
/-- The end of the piece from the facts at a return. -/
theorem done_of {s0 s st : MachineData} {ra : Int64} {t' : XImg} {F : SepProp}
    (hsp : s.regs.rsp = s0.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs s0 s) (hdf : s.df = s0.df)
    (hkept : Kept s0 s) (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64)
    (hsv : Kraken.X64.SysV.SavedRegs s st) (hdf' : st.df = s.df) (hk' : Kept s st)
    (hm : st.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (XCells s.regs.r14.toBitVec t' ∗ F)) :
    Done s0 ra t' F ⟨st, ra⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsaved
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv
  obtain ⟨k1, k2, k3, k4⟩ := hkept
  obtain ⟨j1, j2, j3, j4⟩ := hk'
  refine ⟨rfl, by rw [hrsp, hsp], ⟨g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩,
    hdf'.trans hdf, ⟨j1.trans k1, j2.trans k2, j3.trans k3, j4.trans k4⟩, ?_⟩
  rw [← hsp, ← h5]
  exact hm

set_option maxHeartbeats 4000000 in
theorem r_find {k : Nat} (hk : XInfixAt code k) (s0 : MachineData) {t : XImg} {kk h v : Nat} (F : SepProp)
    (ra : Int64) (hok : XOK t) :
    (pcuts s0 t kk h v F ra).Region (Done s0 ra (t.putK kk h v) F) .find := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, h9, hdx, hS, hrs⟩ := hpre
  simp only [XCells]
  have hr0 := XGet.XB.rax0 t hdi hok.lg_pos hok.lg_le
  have hf0 : t.stopAux h (t.n - 0) 0 = t.stop h := by rw [Nat.sub_zero]; rfl
  xrun hk
  xcut (.probe 0)
  · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, h9, hdx, hS, hrs⟩, rfl, hr0, Nat.two_pow_pos _, hf0,
      fun e he => absurd he (Nat.not_lt_zero e)⟩
  · simp only [XCells]; xsep hm
  · show t.n - 0 < 2 ^ 64
    have : t.n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.lg_le
    omega

set_option maxHeartbeats 4000000 in
theorem r_probe {k : Nat} (hk : XInfixAt code k) (s0 : MachineData) {t : XImg} {kk h v : Nat} (F : SepProp)
    (ra : Int64) (hok : XOK t) (hh : h < 2 ^ 32) (hkk : kk < 6) (hM : WrOK t.mbase (8 * t.slots.length))
    (hR : WrOK t.rbase (8 * t.recs.length)) (d : Nat) :
    (pcuts s0 t kk h v F ra).Region (Done s0 ra (t.putK kk h v) F) (.probe d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, h9, hdx, hS, hrs⟩, hr8, hrax, hd, hstop, hprev⟩ := hpre
  simp only [XCells]
  rw [← hr8]
  rw [← hr8] at hM
  have hwl' : t.walk (t.home h) d < t.n := XGet.XL.walk_lt _ _ _
  have hwl : t.walk (t.home h) d < t.slots.length := by rw [hok.len]; exact hwl'
  have hi : s.regs.rax.toBitVec.toNat / 8 = t.walk (t.home h) d := by omega
  have hmw : s.regs.r8.toBitVec.toNat + 8 * t.slots.length < 2 ^ 64 := by rw [hr8]; exact hok.mwrap
  have hrw : t.rbase.toNat + 8 * t.recs.length < 2 ^ 64 := hok.rwrap
  have hrl : t.recs.length = 4 * t.rlim := hok.rlen
  have hrc : t.rlim ≤ 2 ^ 29 := hok.rlim_le
  have hnd : t.n - d = (t.n - (d + 1)) + 1 := by omega
  have hsl : t.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = t.slot (t.walk (t.home h) d) := by
    rw [hi]; rfl
  xrun hk
  ·
    have hnz := XGet.XB.ne_of_beq0 (by assumption)
    have hne := XGet.XB.lo32_of_ne hdi hh (by assumption)
    rw [hsl] at hnz hne
    have hd1 : d + 1 < t.n := by
      refine Nat.lt_of_not_le fun hc => ?_
      obtain ⟨de, hde, hz⟩ := XGet.XL.exists_empty hok (t.home h)
      rcases Nat.lt_or_ge de d with h' | h'
      · exact hprev de h' hz
      · have : de = d := by omega
        subst this; exact hnz hz
    xcut (.probe (d + 1))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, h9, hdx, hS, hrs⟩, hr8, ?_, hd1, ?_, ?_⟩
      · show ((s.regs.rax.toBitVec + 8#64) &&& BitVec.ofNat 64 ((t.n - 1) * 8)).toNat =
          8 * t.walk (t.home h) (d + 1)
        rw [XGet.XB.wrap8 t hrax hwl' hok.lg_le, XGet.XL.walk_succ]
      · rw [← hstop, hnd, PL.stopAux_next t hnz hne]
      · intro e he
        rcases Nat.lt_or_ge e d with h' | h'
        · exact hprev e h'
        · have : e = d := by omega
          subst this; exact hnz
    · simp only [XCells]
      rw [hr8] at hm
      xsep hm
    · show t.n - (d + 1) < t.n - d
      omega
  ·
    have hz : t.slot (t.walk (t.home h) d) = 0#64 := by rw [← hsl]; assumption
    have hstop' : t.stop h = t.walk (t.home h) d := by rw [← hstop, hnd, PL.stopAux_empty t hz]
    have hc1 : (BitVec.ofNat 64 t.count).ult (BitVec.ofNat 64 t.limit) = true := by assumption
    have hc2 : (BitVec.ofNat 64 t.top).ult (BitVec.ofNat 64 t.rlim) = true := by assumption
    have hpow : t.n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.lg_le
    have hlt : t.limit < 2 ^ 64 := by have := hok.limit_lt; omega
    have hct : t.count < 2 ^ 64 := by have := hok.limit; omega
    have htl : t.top < 2 ^ 64 := by have := hok.top_le; omega
    have hrl64 : t.rlim < 2 ^ 64 := by omega
    rw [PL.ult_ofNat hct hlt, decide_eq_true_iff] at hc1
    rw [PL.ult_ofNat htl hrl64, decide_eq_true_iff] at hc2
    have hc30 : t.top < 2 ^ 30 := by omega
    have hb34 : t.rbase.toNat + 32 * t.top < 2 ^ 64 := by omega
    have hA' := PL.new_addr hc30 hb34
    generalize hA : t.rbase + BitVec.ofNat 64 t.top <<< 5 = A at *
    have hX2 : 4 * t.top + 3 < t.recs.length := by omega
    xrun hk
    xend
    rw [PL.putK_new t (by rw [hstop']; exact hz) ⟨hc1, hc2⟩]
    refine done_of hsp hsaved hdf hkept rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ ?_
    have ho0 : (A - t.rbase).toNat = 32 * t.top := PL.sub_off hA'
    have ho8 : (A + 8#64 - t.rbase).toNat = 32 * t.top + 8 := PL.sub_off8 hA' (by omega)
    have ho16 : (A + 16#64 - t.rbase).toNat = 32 * t.top + 16 := PL.sub_off16 hA' (by omega)
    have ho24 : (A + 24#64 - t.rbase).toNat = 32 * t.top + 24 := PL.sub_off24 hA' (by omega)
    have hoff := XGet.XB.rec_off32 hA' h9 (by omega) (by omega)
    have e0 : 32 * t.top / 8 = 4 * t.top := by omega
    have e8 : (32 * t.top + 8) / 8 = 4 * t.top + 1 := by omega
    have e16 : (32 * t.top + 16) / 8 = 4 * t.top + 2 := by omega
    have e24 : (32 * t.top + 24) / 8 = 4 * t.top + 3 := by omega
    have e1 : (32 * t.top + 4 * kk) / 8 = 4 * t.top + kk / 2 := by omega
    have e2 : (32 * t.top + 4 * kk) % 8 = 4 * (kk % 2) := by omega
    have hsv := PL.slot_val hdi hh hc30
    rw [ho0, ho8, ho16, ho24, hoff, e0, e8, e16, e24, e1, e2, PL.setWidth32_of hdx, hr8, hi, ← hstop', hsv,
      BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat] at hm
    simp only [XCells, XImg.setRec, XImg.n] at hm ⊢
    xsep hm
  ·
    have hz : t.slot (t.walk (t.home h) d) = 0#64 := by rw [← hsl]; assumption
    have hstop' : t.stop h = t.walk (t.home h) d := by rw [← hstop, hnd, PL.stopAux_empty t hz]
    have hc : (BitVec.ofNat 64 t.count).ult (BitVec.ofNat 64 t.limit) = false := by assumption
    have hpow : t.n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.lg_le
    have hlt : t.limit < 2 ^ 64 := by have := hok.limit_lt; omega
    have hct : t.count < 2 ^ 64 := by have := hok.limit; omega
    rw [PL.ult_ofNat hct hlt] at hc
    have heq : t.putK kk h v = t := PL.putK_full t (by rw [hstop']; exact hz)
      (fun hc' => by simp only [decide_eq_false_iff_not] at hc; exact hc hc'.1)
    xend
    rw [heq]
    refine done_of hsp hsaved hdf hkept rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ ?_
    rw [hr8] at hm
    simp only [XCells]; xsep hm
  ·
    have hz : t.slot (t.walk (t.home h) d) = 0#64 := by rw [← hsl]; assumption
    have hstop' : t.stop h = t.walk (t.home h) d := by rw [← hstop, hnd, PL.stopAux_empty t hz]
    have hc : (BitVec.ofNat 64 t.top).ult (BitVec.ofNat 64 t.rlim) = false := by assumption
    have htl : t.top < 2 ^ 64 := by have := hok.top_le; omega
    rw [PL.ult_ofNat htl (by omega)] at hc
    have heq : t.putK kk h v = t := PL.putK_full t (by rw [hstop']; exact hz)
      (fun hc' => by simp only [decide_eq_false_iff_not] at hc; exact hc hc'.2)
    xend
    rw [heq]
    refine done_of hsp hsaved hdf hkept rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ ?_
    rw [hr8] at hm
    simp only [XCells]; xsep hm
  ·
    have hnz := XGet.XB.ne_of_beq0 (by assumption)
    have hl := XGet.XB.lo32_of_eq hdi hh (by assumption)
    rw [hsl] at hnz hl
    have hstop' : t.stop h = t.walk (t.home h) d := by rw [← hstop, hnd, PL.stopAux_hit t hnz hl]
    have hidx := hok.idx _ hwl' hnz
    have htop := hok.top_le
    generalize hv : t.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = sv at *
    rw [← hsl, XGet.XB.hi32_eq] at hidx
    have hX : sv.toNat / 2 ^ 32 < 2 ^ 30 := by omega
    have hb34 : t.rbase.toNat + 32 * (sv.toNat / 2 ^ 32) < 2 ^ 64 := by omega
    have hA' := XGet.XB.rec_addr32 hX hb34
    generalize hA : t.rbase + sv >>> 32 <<< 5 = A at *
    have hX2 : 4 * (sv.toNat / 2 ^ 32) + 3 < t.recs.length := by omega
    xrun hk
    xend
    have heq : t.putK kk h v = { t with recs := XImg.setRec t.recs (sv.toNat / 2 ^ 32) kk v } := by
      rw [PL.putK_hit t (by rw [hstop']; exact hnz), hstop', ← hsl, XGet.XB.hi32_eq]
    rw [heq]
    refine done_of hsp hsaved hdf hkept rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ ?_
    have hoff := XGet.XB.rec_off32 hA' h9 (by omega) (by omega)
    have e1 : (32 * (sv.toNat / 2 ^ 32) + 4 * kk) / 8 = 4 * (sv.toNat / 2 ^ 32) + kk / 2 := by omega
    have e2 : (32 * (sv.toNat / 2 ^ 32) + 4 * kk) % 8 = 4 * (kk % 2) := by omega
    rw [hoff, e1, e2, PL.setWidth32_of hdx, hr8] at hm
    simp only [XCells, XImg.setRec, XImg.n] at hm ⊢
    xsep hm

theorem find_runs {k : Nat} (hk : XInfixAt code k) {s : MachineData} {m : DataMem} {t : XImg} {kk h v : Nat}
    {F : SepProp} {ra : Int64}
    (hok : XOK t) (hdi : s.regs.rdi.toBitVec.toNat = h) (hh : h < 2 ^ 32)
    (h9 : s.regs.r9.toBitVec.toNat = kk) (hkk : kk < 6) (hdx : s.regs.rdx.toBitVec.toNat % 2 ^ 32 = v)
    (hS : WrOK s.regs.r14.toBitVec 4096) (hM : WrOK t.mbase (8 * t.slots.length))
    (hR : WrOK t.rbase (8 * t.recs.length)) (hrs : RdOK s.regs.rsp.toBitVec 8)
    (hm : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (XCells s.regs.r14.toBitVec t ∗ F)) :
    Runs (Kraken.Labels.label! "kr_x_put__find") { s with dmem := m } (Done s ra (t.putK kk h v) F) :=
  (pcuts s t kk h v F ra).runs_label
    (fun | .find => r_find hk s F ra hok | .probe d => r_probe hk s F ra hok hh hkk hM hR d)
    .find rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩, hdi, h9, hdx, hS, hrs⟩ hm

end ConLecheX86.F2.Prove.Kept.XPut
