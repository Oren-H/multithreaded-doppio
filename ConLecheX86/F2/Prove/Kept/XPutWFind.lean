import ConLecheX86.F2.Prove.Kept.XPutFind
import ConLecheX86.F2.Prove.Kept.SecondUse
import ConLecheX86.F2.Prove.Kept.SecondXC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept.KrFarX
open ConLecheX86.F2.Prove.Kept.SecondX (X1Cells xCells_two)

namespace ConLecheX86.F2.Prove.Kept.XPutW

def c0 : Program := ⸨prog|
kr_x_put_w:
  cmpb $0, 1240(%r14)
  jne kr_x_put_w__old
  testl $1024, 0(%r15,%rdi,4)
  jne kr_x_put_w__old
  leaq 15360(,%rdi,4), %rax
  andq 560(%r14), %rax
  movq 880(%r14), %r8⸩

def c1 : Program := ⸨prog|
kr_x_put_w__probe:
  movq (%r8,%rax), %rcx
  testq %rcx, %rcx
  je kr_x_put_w__new
  cmpl %edi, %ecx
  je kr_x_put_w__hit
  addq $8, %rax
  testb $127, %al
  jne kr_x_put_w__probe
  subq $8, %rsp
  callq kr_far_x
  addq $8, %rsp
  jmp kr_x_put_w__probe⸩

def c2 : Program := ⸨prog|
kr_x_put_w__hit:
  shrq $32, %rcx
  shlq $5, %rcx
  addq 888(%r14), %rcx
  movl %edx, (%rcx)
  retq⸩

def c3 : Program := ⸨prog|
kr_x_put_w__new:
  movq 576(%r14), %rcx
  cmpq 584(%r14), %rcx
  jae kr_x_put_w__full
  movq 552(%r14), %r10
  cmpq 2152(%r14), %r10
  jae kr_x_put_w__full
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
  movl %edx, (%r10)⸩

def c4 : Program := ⸨prog|
kr_x_put_w__done:
  retq⸩

def c5 : Program := ⸨prog|
kr_x_put_w__full:
  cmpq 3768(%r14), %r11
  jne kr_x_put_w__done
  cmpq $0, 536(%r14)
  jne kr_x_put_w__done
  cmpw $0, 2(%r15,%rdi,4)
  jne kr_x_put_w__done
  jmp kr_x2_put⸩

def c6 : Program := ⸨prog|
kr_x_put_w__old:
  movl $0, %esi
  jmp kr_x_put⸩

def code : Program := c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6

def quietW (us : List (BitVec 32)) (h : Nat) (c n ovl : BitVec 64) : Bool := c == n && ovl == 0#64 && BitVec.setWidth 16 (us.getD h 0#32 >>> 16) == 0#16

def WCells (S B : BitVec 64) (us : List (BitVec 32)) (n ovl : BitVec 64) : SepProp :=
  X86WP.Heap.pointsToWords32 B us ∗ ((S + 536#64) ↦₆₄ ovl) ∗ ((S + 3768#64) ↦₆₄ n)

variable [XHost]

def Done (s0 : MachineData) (ra : Int64) (t' : XImg) (F : SepProp) : MachineState → Prop := fun st =>
  st.pc = ra ∧ st.data.regs.rsp.toBitVec = s0.regs.rsp.toBitVec + 8#64 ∧
    Kraken.X64.SysV.SavedRegs s0 st.data ∧ st.data.df = s0.df ∧ Kept s0 st.data ∧
    st.data.dmem ⊨ memRegion s0.regs.rsp.toBitVec 8 ∗ memRegion (s0.regs.rsp.toBitVec - 72#64) 72 ∗ (XCells s0.regs.r14.toBitVec t' ∗ F)

inductive PCut | probe (p : Nat) (far : Bool) | full

def PRegs (s0 : MachineData) (h v : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = s0.regs.rsp ∧ Kraken.X64.SysV.SavedRegs s0 s ∧ s.df = s0.df ∧ Kept s0 s ∧
  s.regs.rdi.toBitVec.toNat = h ∧ s.regs.r11 = s0.regs.r11 ∧ s.regs.rdx.toBitVec.toNat % 2 ^ 32 = v ∧
  WrOK s.regs.r14.toBitVec 4096 ∧ RdOK s.regs.rsp.toBitVec 8 ∧ StackOK 72 s ∧ Kraken.X64.Stack.EntryAligned s

def pcuts (s0 : MachineData) (t : XImg) (h v : Nat) (F : SepProp) (ra : Int64) : Cuts PCut where
  lab | .probe _ _ => "kr_x_put_w__probe" | .full => "kr_x_put_w__full"
  pre
    | .probe p far => fun s => PRegs s0 h v s ∧ s.regs.r8.toBitVec = t.mbase ∧
        s.regs.rax.toBitVec.toNat = 8 * p ∧ (if far then p = t.stop h else t.Front h p)
    | .full => fun s => PRegs s0 h v s ∧ t.slot (t.stop h) = 0#64 ∧ ¬ (t.count < t.limit ∧ t.top < t.rlim)
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 72#64) 72 ∗ (XCells s.regs.r14.toBitVec t ∗ F))
  meas
    | .probe p far => fun _ => if far then 1 else 18 - p % 16
    | .full => fun _ => 0

omit [XHost] in
theorem done_of {s0 s st : MachineData} {ra : Int64} {t' : XImg} {F : SepProp}
    (hsp : s.regs.rsp = s0.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs s0 s) (hdf : s.df = s0.df)
    (hkept : Kept s0 s) (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64)
    (hsv : Kraken.X64.SysV.SavedRegs s st) (hdf' : st.df = s.df) (hk' : Kept s st)
    (hm : st.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 72#64) 72 ∗ (XCells s.regs.r14.toBitVec t' ∗ F)) :
    Done s0 ra t' F ⟨st, ra⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := XPut.done_of hsp hsaved hdf hkept hrsp hsv hdf' hk' hm
  exact ⟨h1, h2, h3, h4, h5, SepProp.Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) h6⟩

omit [XHost] in
theorem putKW_one {t : XImg} {q : Bool} {h v : Nat} (h1 : ¬ (t.slot (t.stop h) = 0#64 ∧ ¬ (t.count < t.limit ∧ t.top < t.rlim))) : t.putKW q h v = t.putK 0 h v := by
  unfold XImg.putKW; rw [ite_eq_right h1]

omit [XHost] in
theorem putKW_full {t : XImg} {q : Bool} {h v : Nat} (h1 : t.slot (t.stop h) = 0#64) (h2 : ¬ (t.count < t.limit ∧ t.top < t.rlim)) :
    t.putKW q h v = if q then { t with m2 := ConLecheX86.F2.Prove.Kept.SecondX.takeIs t.off2 t.m2 h (BitVec.ofNat 32 v) } else t := by
  unfold XImg.putKW; rw [ite_eq_left ⟨h1, h2⟩]

set_option maxHeartbeats 4000000 in
theorem r_probe {k : Nat} (hk : XInfixAt code k) (hfar : farXC.Meets 56 (Kraken.Labels.label! "kr_far_x")) (s0 : MachineData) {t : XImg} {q : Bool} {h v : Nat} (F : SepProp)
    (ra : Int64) (hdf0 : s0.df = false) (hok : XOK t) (hh : h < 2 ^ 32) (hM : WrOK t.mbase (8 * t.slots.length))
    (hR : WrOK t.rbase (8 * t.recs.length)) (p : Nat) (far : Bool) :
    (pcuts s0 t h v F ra).Region (Done s0 ra (t.putKW q h v) F) (.probe p far) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, h11, hdx, hS, hrs, hstk, hal⟩, hr8, hrax, hwhere⟩ := hpre
  have hfree := hok.free
  have hpn : p < t.n := by
    cases far with
    | true => rw [show p = t.stop h from hwhere]; exact XImg.stop_lt _ _
    | false => exact XImg.Front.lt hwhere
  have hstop : ¬ t.Other h p → t.stop h = p := fun hs => by
    cases far with
    | true => exact Eq.symm hwhere
    | false => exact XImg.front_stop hwhere hs
  have hp31 : p < 2 ^ 31 := Nat.lt_of_lt_of_le hpn (Nat.pow_le_pow_right (by decide) hok.lg_le)
  simp only [XCells]
  rw [← hr8]
  rw [← hr8] at hM
  have hwl : p < t.slots.length := by rw [hok.len]; exact hpn
  have hi : s.regs.rax.toBitVec.toNat / 8 = p := by lia
  have hmw : s.regs.r8.toBitVec.toNat + 8 * t.slots.length < 2 ^ 64 := by rw [hr8]; exact hok.mwrap
  have hrw : t.rbase.toNat + 8 * t.recs.length < 2 ^ 64 := hok.rwrap
  have hrl : t.recs.length = 4 * t.rlim := hok.rlen
  have hrc : t.rlim ≤ 2 ^ 29 := hok.rlim_le
  have hsl : t.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = t.slot p := by
    rw [hi]; rfl
  obtain ⟨hsr, hsw⟩ := id hstk
  xrun hk
  ·
    have hnz := XGet.XB.ne_of_beq0 (show (t.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 == 0#64) = false by assumption)
    have hne := XGet.XB.lo32_of_ne hdi hh (by assumption)
    rw [hsl] at hnz hne
    have hoth : t.Other h p := ⟨hnz, hne⟩
    have hp16 : (p + 1) % 16 ≠ 0 := fun h0 => by
      have hb : (BitVec.setWidth 8 (s.regs.rax.toBitVec + 8#64) &&& 127#8 == 0#8) = false := by assumption
      rw [(Path.low7 (r := s.regs.rax.toBitVec + 8#64) (q := p + 1) (by rw [BitVec.toNat_add, hrax]; show (8 * p + 8) % 2 ^ 64 = _; lia)).mpr h0] at hb
      exact absurd hb (by decide)
    cases far with
    | true => exact absurd hoth ((show p = t.stop h from hwhere) ▸ XImg.stop_dec hfree h)
    | false =>
      xcut (.probe (p + 1) false)
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, h11, hdx, hS, hrs, hstk, hal⟩, hr8,
          by show (s.regs.rax.toBitVec + 8#64).toNat = _; rw [BitVec.toNat_add, hrax]; show (8 * p + 8) % 2 ^ 64 = _; lia,
          XImg.front_next hok.ord hok.lg_pos hwhere hoth hp16⟩
      · simp only [XCells]
        rw [hr8] at hm
        xsep hm
      · show 18 - (p + 1) % 16 < 18 - p % 16
        lia
  ·
    have hnz := XGet.XB.ne_of_beq0 (show (t.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 == 0#64) = false by assumption)
    have hne := XGet.XB.lo32_of_ne hdi hh (by assumption)
    rw [hsl] at hnz hne
    have hoth : t.Other h p := ⟨hnz, hne⟩
    have hp16 : (p + 1) % 16 = 0 :=
      (Path.low7 (r := s.regs.rax.toBitVec + 8#64) (q := p + 1) (by rw [BitVec.toNat_add, hrax]; show (8 * p + 8) % 2 ^ 64 = _; lia)).mp (by assumption)
    cases far with
    | true => exact absurd hoth ((show p = t.stop h from hwhere) ▸ XImg.stop_dec hfree h)
    | false =>
      have hbeh := XImg.front_end hok.ord hok.lg_pos hwhere hoth hp16
      obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
      rw [room_far]
      xcallHe hfar with ⟨t, h⟩ (frame := F)
      case hd => lia
      case hmem =>
        simp only [farC, FarCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec - 72#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), ← hr8]
        xent
      case hal =>
        show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
        have := hal; simp only [Kraken.X64.Stack.EntryAligned] at this; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf.trans hdf0
      case hargs => exact ⟨hdi, hh, hok.far, hbeh⟩
      case hend => intro _ _ _ h _; exact h.elim
      case hacc => exact ⟨RdOK.of_wr hS, hr8 ▸ RdOK.of_wr hM⟩
      case hstk =>
        simp only [Reg64s.get64]
        refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hret =>
        intro s' _
        refine wpS_far (fun hφ => ?_)
        obtain ⟨hrax', hkr⟩ := hφ
        have hdi' : s'.regs.rdi = s.regs.rdi := hkr.rdi
        have h8' : s'.regs.r8 = s.regs.r8 := hkr.r8
        have h11' : s'.regs.r11 = s.regs.r11 := hkr.r11
        have hdx' : s'.regs.rdx = s.regs.rdx := hkr.rdx
        have hrax' : s'.regs.rax.toBitVec.toNat = 8 * t.stop h := hrax'
        xrun hk
        xcut (.probe (t.stop h) true)
        · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf0.symm, hkept, by show s'.regs.rdi.toBitVec.toNat = h; rw [hdi']; exact hdi,
            h11'.trans h11, by show s'.regs.rdx.toBitVec.toNat % 2 ^ 32 = v; rw [hdx']; exact hdx, hS, hrs, hstk, hal⟩,
            (congrArg UInt64.toBitVec h8').trans hr8, hrax', rfl⟩
        · simp only [XCells]
          rw [room_far]
          simp only [FarCells] at hm
          xsep hm
        · show 1 < 18 - p % 16
          lia
  ·
    have hz : t.slot p = 0#64 := by rw [← hsl]; assumption
    have hstop' : t.stop h = p := hstop (XImg.not_other.mpr (.inl hz))
    have hc : (BitVec.ofNat 64 t.count).ult (BitVec.ofNat 64 t.limit) = false := by assumption
    have hpow : t.n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.lg_le
    have hlt : t.limit < 2 ^ 64 := by have := hok.limit_lt; lia
    have hct : t.count < 2 ^ 64 := by have := hok.limit; lia
    rw [XPut.PL.ult_ofNat hct hlt] at hc
    xcut .full
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, h11, hdx, hS, hrs, hstk, hal⟩, by rw [hstop']; exact hz, fun hc' => by simp only [decide_eq_false_iff_not] at hc; exact hc hc'.1⟩
    · rw [hr8] at hm
      simp only [XCells]; xsep hm
    · show 0 < if far then 1 else 18 - p % 16
      cases far <;> simp <;> lia
  ·
    have hz : t.slot p = 0#64 := by rw [← hsl]; assumption
    have hstop' : t.stop h = p := hstop (XImg.not_other.mpr (.inl hz))
    have hc : (BitVec.ofNat 64 t.top).ult (BitVec.ofNat 64 t.rlim) = false := by assumption
    have htl : t.top < 2 ^ 64 := by have := hok.top_le; lia
    rw [XPut.PL.ult_ofNat htl (by lia)] at hc
    xcut .full
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, h11, hdx, hS, hrs, hstk, hal⟩, by rw [hstop']; exact hz, fun hc' => by simp only [decide_eq_false_iff_not] at hc; exact hc hc'.2⟩
    · rw [hr8] at hm
      simp only [XCells]; xsep hm
    · show 0 < if far then 1 else 18 - p % 16
      cases far <;> simp <;> lia
  ·
    have hz : t.slot p = 0#64 := by rw [← hsl]; assumption
    have hstop' : t.stop h = p := hstop (XImg.not_other.mpr (.inl hz))
    have hc1 : (BitVec.ofNat 64 t.count).ult (BitVec.ofNat 64 t.limit) = true := by assumption
    have hc2 : (BitVec.ofNat 64 t.top).ult (BitVec.ofNat 64 t.rlim) = true := by assumption
    have hpow : t.n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.lg_le
    have hlt : t.limit < 2 ^ 64 := by have := hok.limit_lt; lia
    have hct : t.count < 2 ^ 64 := by have := hok.limit; lia
    have htl : t.top < 2 ^ 64 := by have := hok.top_le; lia
    have hrl64 : t.rlim < 2 ^ 64 := by lia
    rw [XPut.PL.ult_ofNat hct hlt, decide_eq_true_iff] at hc1
    rw [XPut.PL.ult_ofNat htl hrl64, decide_eq_true_iff] at hc2
    have hc30 : t.top < 2 ^ 30 := by lia
    have hb34 : t.rbase.toNat + 32 * t.top < 2 ^ 64 := by lia
    have hA' := XPut.PL.new_addr hc30 hb34
    generalize hA : t.rbase + BitVec.ofNat 64 t.top <<< 5 = A at *
    have hX2 : 4 * t.top + 3 < t.recs.length := by lia
    xrun hk
    xend
    rw [putKW_one (fun h => h.2 ⟨hc1, hc2⟩), XPut.PL.putK_new t (by rw [hstop']; exact hz) ⟨hc1, hc2⟩]
    refine done_of hsp hsaved hdf hkept rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ ?_
    have ho0 : (A - t.rbase).toNat = 32 * t.top := XPut.PL.sub_off hA'
    have ho8 : (A + 8#64 - t.rbase).toNat = 32 * t.top + 8 := XPut.PL.sub_off8 hA' (by lia)
    have ho16 : (A + 16#64 - t.rbase).toNat = 32 * t.top + 16 := XPut.PL.sub_off16 hA' (by lia)
    have ho24 : (A + 24#64 - t.rbase).toNat = 32 * t.top + 24 := XPut.PL.sub_off24 hA' (by lia)
    have e0 : 32 * t.top / 8 = 4 * t.top := by lia
    have e8 : (32 * t.top + 8) / 8 = 4 * t.top + 1 := by lia
    have e16 : (32 * t.top + 16) / 8 = 4 * t.top + 2 := by lia
    have e24 : (32 * t.top + 24) / 8 = 4 * t.top + 3 := by lia
    have e2 : 32 * t.top % 8 = 0 := by lia
    have hsv := XPut.PL.slot_val hdi hh hc30
    rw [ho0, ho8, ho16, ho24, e0, e8, e16, e24, e2, XPut.PL.setWidth32_of hdx, hr8, hi, ← hstop', hsv,
      BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat] at hm
    simp only [XCells, XImg.setRec, XImg.n] at hm ⊢
    xsep hm
  ·
    have hnz := XGet.XB.ne_of_beq0 (by assumption)
    have hl := XGet.XB.lo32_of_eq hdi hh (by assumption)
    rw [hsl] at hnz hl
    have hstop' : t.stop h = p := hstop (XImg.not_other.mpr (.inr hl))
    have hidx := hok.idx _ hpn hnz
    have htop := hok.top_le
    generalize hv : t.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = sv at *
    rw [← hsl, XGet.XB.hi32_eq] at hidx
    have hX : sv.toNat / 2 ^ 32 < 2 ^ 30 := by lia
    have hb34 : t.rbase.toNat + 32 * (sv.toNat / 2 ^ 32) < 2 ^ 64 := by lia
    have hA' := XGet.XB.rec_addr32 hX hb34
    generalize hA : t.rbase + sv >>> 32 <<< 5 = A at *
    have hX2 : 4 * (sv.toNat / 2 ^ 32) + 3 < t.recs.length := by lia
    xrun hk
    xend
    have heq : t.putKW q h v = { t with recs := XImg.setRec t.recs (sv.toNat / 2 ^ 32) 0 v } := by
      rw [putKW_one (fun h => hnz (by rw [hstop'] at h; exact h.1)), XPut.PL.putK_hit t (by rw [hstop']; exact hnz), hstop', ← hsl, XGet.XB.hi32_eq]
    rw [heq]
    refine done_of hsp hsaved hdf hkept rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ ?_
    have hoff : (A - t.rbase).toNat = 32 * (sv.toNat / 2 ^ 32) := XPut.PL.sub_off hA'
    have e1 : 32 * (sv.toNat / 2 ^ 32) / 8 = 4 * (sv.toNat / 2 ^ 32) := by lia
    have e2 : 32 * (sv.toNat / 2 ^ 32) % 8 = 0 := by lia
    rw [hoff, e1, e2, XPut.PL.setWidth32_of hdx, hr8] at hm
    simp only [XCells, XImg.setRec, XImg.n] at hm ⊢
    xsep hm

end ConLecheX86.F2.Prove.Kept.XPutW
