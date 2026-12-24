import ConLecheX86.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.XGetC
import ConLecheX86.Prove.Kept.XGetL
import ConLecheX86.F2.Prove.Kept.KrFarX
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import AsmRead

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.XPut
open ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept.KrFarX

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
  movl $6, %r9d
  cmpl $4, %esi
  je kr_x_put__want
  retq⸩

def bw : Program := ⸨prog|
kr_x_put__want:
  cmpq $0, 536(%r14)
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
  leaq 15360(,%rdi,4), %rax
  andq 560(%r14), %rax
  movq 880(%r14), %r8⸩

def b4 : Program := ⸨prog|
kr_x_put__probe:
  movq (%r8,%rax), %rcx
  testq %rcx, %rcx
  je kr_x_put__new
  cmpl %edi, %ecx
  je kr_x_put__hit
  addq $8, %rax
  testb $127, %al
  jne kr_x_put__probe
  subq $8, %rsp
  callq kr_far_x
  addq $8, %rsp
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

def code : Program := b0 ++ bw ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8

/-! ## The probe's stop (pure) -/

namespace PL

open ConLecheX86.Prove.Kept.XGet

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
  have : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (by lia)
  rw [this]
  lia

theorem sub_off {A b : BitVec 64} {c : Nat} (hA : A.toNat = b.toNat + c) : (A - b).toNat = c := by
  rw [BitVec.toNat_sub, hA]
  have := A.isLt
  lia

theorem sub_off8 {A b : BitVec 64} {c : Nat} (hA : A.toNat = b.toNat + c) (hc : b.toNat + c + 8 < 2 ^ 64) :
    (A + 8#64 - b).toNat = c + 8 := by
  rw [BitVec.toNat_sub, BitVec.toNat_add, hA, BitVec.toNat_ofNat]
  lia

theorem sub_off16 {A b : BitVec 64} {c : Nat} (hA : A.toNat = b.toNat + c) (hc : b.toNat + c + 16 < 2 ^ 64) :
    (A + 16#64 - b).toNat = c + 16 := by
  rw [BitVec.toNat_sub, BitVec.toNat_add, hA, BitVec.toNat_ofNat]
  lia

theorem sub_off24 {A b : BitVec 64} {c : Nat} (hA : A.toNat = b.toNat + c) (hc : b.toNat + c + 24 < 2 ^ 64) :
    (A + 24#64 - b).toNat = c + 24 := by
  rw [BitVec.toNat_sub, BitVec.toNat_add, hA, BitVec.toNat_ofNat]
  lia

/-- The new slot: `shlq $32` of the top, `orq` the key. -/
theorem slot_val {r : BitVec 64} {h x : Nat} (hr : r.toNat = h) (hh : h < 2 ^ 32) (hx : x < 2 ^ 30) :
    (BitVec.ofNat 64 x <<< 32 ||| r) = BitVec.ofNat 64 (h + 2 ^ 32 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hr, Nat.shiftLeft_eq]
  have e1 : x % 2 ^ 64 * 2 ^ 32 % 2 ^ 64 = 2 ^ 32 * x := by
    rw [Nat.mod_eq_of_lt (by lia : x < 2 ^ 64)]; lia
  have e2 : (h + 2 ^ 32 * x) % 2 ^ 64 = 2 ^ 32 * x + h := by lia
  rw [e1, e2, Nat.two_pow_add_eq_or_of_lt hh, Nat.or_comm]

end PL

variable [XHost]

/-- The end of the piece: a return to `ra` from the state `s0` at `kr_x_put__find`, with `rsp` one cell above,
the callee-saved registers, DF and `Kept` as at `s0`, and the X-map image `t'` in place of the one at `s0`. -/
def Done (s0 : MachineData) (ra : Int64) (t' : XImg) (F : SepProp) : MachineState → Prop := fun st =>
  st.pc = ra ∧ st.data.regs.rsp.toBitVec = s0.regs.rsp.toBitVec + 8#64 ∧
    Kraken.X64.SysV.SavedRegs s0 st.data ∧ st.data.df = s0.df ∧ Kept s0 st.data ∧
    st.data.dmem ⊨ (s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s0.regs.rsp.toBitVec - 72#64) 72 ∗ (XCells s0.regs.r14.toBitVec t' ∗ F)

inductive PCut | find | probe (p : Nat) (far : Bool)

/-- What holds of the registers everywhere in the piece (`s0` the state at `kr_x_put__find`). -/
def PRegs (s0 : MachineData) (kk h v : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = s0.regs.rsp ∧ Kraken.X64.SysV.SavedRegs s0 s ∧ s.df = s0.df ∧ Kept s0 s ∧
  s.regs.rdi.toBitVec.toNat = h ∧ s.regs.r9.toBitVec.toNat = kk ∧ s.regs.rdx.toBitVec.toNat % 2 ^ 32 = v ∧
  WrOK s.regs.r14.toBitVec 4096 ∧ RdOK s.regs.rsp.toBitVec 8 ∧ StackOK 72 s ∧ Kraken.X64.Stack.EntryAligned s

/-- The cut table of the piece: its head and the probe loop's head with the place `p` in `rax`: in the first group of the key's path (`far = false`), or where `kr_far_x` says that the walk stops. -/
def pcuts (s0 : MachineData) (t : XImg) (kk h v : Nat) (F : SepProp) (ra : Int64) : Cuts PCut where
  lab | .find => "kr_x_put__find" | .probe _ _ => "kr_x_put__probe"
  pre
    | .find => PRegs s0 kk h v
    | .probe p far => fun s => PRegs s0 kk h v s ∧ s.regs.r8.toBitVec = t.mbase ∧
        s.regs.rax.toBitVec.toNat = 8 * p ∧ (if far then p = t.stop h else t.Front h p)
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 72#64) 72 ∗ (XCells s.regs.r14.toBitVec t ∗ F))
  meas
    | .find => fun _ => 2 ^ 64
    | .probe p far => fun _ => if far then 1 else 18 - p % 16

omit [XHost] in
/-- The end of the piece from the facts at a return. -/
theorem done_of {s0 s st : MachineData} {ra : Int64} {t' : XImg} {F : SepProp}
    (hsp : s.regs.rsp = s0.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs s0 s) (hdf : s.df = s0.df)
    (hkept : Kept s0 s) (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64)
    (hsv : Kraken.X64.SysV.SavedRegs s st) (hdf' : st.df = s.df) (hk' : Kept s st)
    (hm : st.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 72#64) 72 ∗ (XCells s.regs.r14.toBitVec t' ∗ F)) :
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
    (ra : Int64) (hok : XOK t) (hh : h < 2 ^ 32) :
    (pcuts s0 t kk h v F ra).Region (Done s0 ra (t.putK kk h v) F) .find := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, h9, hdx, hS, hrs, hstk, hal⟩ := hpre
  simp only [XCells]
  have hr0 := XGet.XB.raxN t (D := 15360#64) hok.ord rfl (by decide) hdi hh hok.lg_pos hok.lg_le
  have hfr := t.front_home h
  xrun hk
  xcut (.probe (t.place h 0) false)
  · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, h9, hdx, hS, hrs, hstk, hal⟩, rfl, hr0, hfr⟩
  · simp only [XCells]; xsep hm
  · show 18 - t.place h 0 % 16 < 2 ^ 64
    lia

set_option maxHeartbeats 4000000 in
theorem r_probe {k : Nat} (hk : XInfixAt code k) (hfar : farXC.Meets 56 (Kraken.Labels.label! "kr_far_x")) (s0 : MachineData) {t : XImg} {kk h v : Nat} (F : SepProp)
    (ra : Int64) (hdf0 : s0.df = false) (hok : XOK t) (hh : h < 2 ^ 32) (hkk : kk < 8) (hM : WrOK t.mbase (8 * t.slots.length))
    (hR : WrOK t.rbase (8 * t.recs.length)) (p : Nat) (far : Bool) :
    (pcuts s0 t kk h v F ra).Region (Done s0 ra (t.putK kk h v) F) (.probe p far) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, h9, hdx, hS, hrs, hstk, hal⟩, hr8, hrax, hwhere⟩ := hpre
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
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, h9, hdx, hS, hrs, hstk, hal⟩, hr8,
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
        have h9' : s'.regs.r9 = s.regs.r9 := hkr.r9
        have hdx' : s'.regs.rdx = s.regs.rdx := hkr.rdx
        have hrax' : s'.regs.rax.toBitVec.toNat = 8 * t.stop h := hrax'
        xrun hk
        xcut (.probe (t.stop h) true)
        · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf0.symm, hkept, by show s'.regs.rdi.toBitVec.toNat = h; rw [hdi']; exact hdi,
            by show s'.regs.r9.toBitVec.toNat = kk; rw [h9']; exact h9, by show s'.regs.rdx.toBitVec.toNat % 2 ^ 32 = v; rw [hdx']; exact hdx, hS, hrs, hstk, hal⟩,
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
    have hc1 : (BitVec.ofNat 64 t.count).ult (BitVec.ofNat 64 t.limit) = true := by assumption
    have hc2 : (BitVec.ofNat 64 t.top).ult (BitVec.ofNat 64 t.rlim) = true := by assumption
    have hpow : t.n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.lg_le
    have hlt : t.limit < 2 ^ 64 := by have := hok.limit_lt; lia
    have hct : t.count < 2 ^ 64 := by have := hok.limit; lia
    have htl : t.top < 2 ^ 64 := by have := hok.top_le; lia
    have hrl64 : t.rlim < 2 ^ 64 := by lia
    rw [PL.ult_ofNat hct hlt, decide_eq_true_iff] at hc1
    rw [PL.ult_ofNat htl hrl64, decide_eq_true_iff] at hc2
    have hc30 : t.top < 2 ^ 30 := by lia
    have hb34 : t.rbase.toNat + 32 * t.top < 2 ^ 64 := by lia
    have hA' := PL.new_addr hc30 hb34
    generalize hA : t.rbase + BitVec.ofNat 64 t.top <<< 5 = A at *
    have hX2 : 4 * t.top + 3 < t.recs.length := by lia
    xrun hk
    xend
    rw [PL.putK_new t (by rw [hstop']; exact hz) ⟨hc1, hc2⟩]
    refine done_of hsp hsaved hdf hkept rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ ?_
    have ho0 : (A - t.rbase).toNat = 32 * t.top := PL.sub_off hA'
    have ho8 : (A + 8#64 - t.rbase).toNat = 32 * t.top + 8 := PL.sub_off8 hA' (by lia)
    have ho16 : (A + 16#64 - t.rbase).toNat = 32 * t.top + 16 := PL.sub_off16 hA' (by lia)
    have ho24 : (A + 24#64 - t.rbase).toNat = 32 * t.top + 24 := PL.sub_off24 hA' (by lia)
    have hoff := XGet.XB.rec_off32 hA' h9 (by lia) (by lia)
    have e0 : 32 * t.top / 8 = 4 * t.top := by lia
    have e8 : (32 * t.top + 8) / 8 = 4 * t.top + 1 := by lia
    have e16 : (32 * t.top + 16) / 8 = 4 * t.top + 2 := by lia
    have e24 : (32 * t.top + 24) / 8 = 4 * t.top + 3 := by lia
    have e1 : (32 * t.top + 4 * kk) / 8 = 4 * t.top + kk / 2 := by lia
    have e2 : (32 * t.top + 4 * kk) % 8 = 4 * (kk % 2) := by lia
    have hsv := PL.slot_val hdi hh hc30
    rw [ho0, ho8, ho16, ho24, hoff, e0, e8, e16, e24, e1, e2, PL.setWidth32_of hdx, hr8, hi, ← hstop', hsv,
      BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat] at hm
    simp only [XCells, XImg.setRec, XImg.n] at hm ⊢
    xsep hm
  ·
    have hz : t.slot p = 0#64 := by rw [← hsl]; assumption
    have hstop' : t.stop h = p := hstop (XImg.not_other.mpr (.inl hz))
    have hc : (BitVec.ofNat 64 t.count).ult (BitVec.ofNat 64 t.limit) = false := by assumption
    have hpow : t.n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.lg_le
    have hlt : t.limit < 2 ^ 64 := by have := hok.limit_lt; lia
    have hct : t.count < 2 ^ 64 := by have := hok.limit; lia
    rw [PL.ult_ofNat hct hlt] at hc
    have heq : t.putK kk h v = t := PL.putK_full t (by rw [hstop']; exact hz)
      (fun hc' => by simp only [decide_eq_false_iff_not] at hc; exact hc hc'.1)
    xend
    rw [heq]
    refine done_of hsp hsaved hdf hkept rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ ?_
    rw [hr8] at hm
    simp only [XCells]; xsep hm
  ·
    have hz : t.slot p = 0#64 := by rw [← hsl]; assumption
    have hstop' : t.stop h = p := hstop (XImg.not_other.mpr (.inl hz))
    have hc : (BitVec.ofNat 64 t.top).ult (BitVec.ofNat 64 t.rlim) = false := by assumption
    have htl : t.top < 2 ^ 64 := by have := hok.top_le; lia
    rw [PL.ult_ofNat htl (by lia)] at hc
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
    have heq : t.putK kk h v = { t with recs := XImg.setRec t.recs (sv.toNat / 2 ^ 32) kk v } := by
      rw [PL.putK_hit t (by rw [hstop']; exact hnz), hstop', ← hsl, XGet.XB.hi32_eq]
    rw [heq]
    refine done_of hsp hsaved hdf hkept rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ ?_
    have hoff := XGet.XB.rec_off32 hA' h9 (by lia) (by lia)
    have e1 : (32 * (sv.toNat / 2 ^ 32) + 4 * kk) / 8 = 4 * (sv.toNat / 2 ^ 32) + kk / 2 := by lia
    have e2 : (32 * (sv.toNat / 2 ^ 32) + 4 * kk) % 8 = 4 * (kk % 2) := by lia
    rw [hoff, e1, e2, PL.setWidth32_of hdx, hr8] at hm
    simp only [XCells, XImg.setRec, XImg.n] at hm ⊢
    xsep hm

theorem find_runs {k : Nat} (hk : XInfixAt code k) (hfar : farXC.Meets 56 (Kraken.Labels.label! "kr_far_x")) {s : MachineData} {m : DataMem} {t : XImg} {kk h v : Nat}
    {F : SepProp} {ra : Int64}
    (hok : XOK t) (hdi : s.regs.rdi.toBitVec.toNat = h) (hh : h < 2 ^ 32)
    (h9 : s.regs.r9.toBitVec.toNat = kk) (hkk : kk < 8) (hdx : s.regs.rdx.toBitVec.toNat % 2 ^ 32 = v)
    (hS : WrOK s.regs.r14.toBitVec 4096) (hM : WrOK t.mbase (8 * t.slots.length))
    (hR : WrOK t.rbase (8 * t.recs.length)) (hstk : StackOK 72 s) (hal : Kraken.X64.Stack.EntryAligned s) (hdf : s.df = false)
    (hm : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 72#64) 72 ∗ (XCells s.regs.r14.toBitVec t ∗ F)) :
    Runs (Kraken.Labels.label! "kr_x_put__find") { s with dmem := m } (Done s ra (t.putK kk h v) F) :=
  (pcuts s t kk h v F ra).runs_label
    (fun | .find => r_find hk s F ra hok hh | .probe p far => r_probe hk hfar s F ra hdf hok hh hkk hM hR p far)
    .find rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩, hdi, h9, hdx, hS, hstk.ret (by decide), hstk, hal⟩ hm

end ConLecheX86.F2.Prove.Kept.XPut
