import ConLecheX86.Prove.Cap16.ZeroSide.SeenAt
import ConLecheX86.Prove.Env.Halves
import ConLecheX86.FlushCone.Prove.Cap16.RehashZero
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Env.Halves
open ConLecheX86.Prove.Cap16.ZeroSide (ZwArgs)
open ConLecheX86.Prove.Cap16.ZeroSide.Seen (zwAtC)

namespace ConLecheX86.F2.Prove.F1.MskOff

def b0 : Program := ⸨prog|
msk_off:
  movq 4048(%r14), %r8
  testq %r8, %r8
  je msk_off__cap
  addq %r8, 1072(%r14)
  movq $0, 4048(%r14)
  pushq %rax
  pushq %rdi
  pushq %rsi
  movq 1040(%r14), %rdi
  subq $536868800, %rdi
  movl $536868800, %esi
  callq cap_zero_seen
  popq %rsi
  popq %rdi
  popq %rax⸩

def b1 : Program := ⸨prog|
msk_off__cap:
  movq 1072(%r14), %r8
  movq %r8, %r9
  movq %r8, %r10
  retq⸩

/-- `msk_off`. -/
def code : Program := b0 ++ b1

/-- The ghost values: the base of the expressions' map, the capacity, the number of the expressions with a mask, their masks. -/
structure Args where
  eb : BitVec 64
  cap : Nat
  xl : Nat
  ms : List (BitVec 32)

variable [XHost]

/-- **The contract of `msk_off`** over the words. -/
def mskOffW : Contract Args where
  pre x t := ((t.regs.r14.toBitVec + 1040#64) ↦₆₄ x.eb) ∗ ((t.regs.r14.toBitVec + 1072#64) ↦₆₄ BitVec.ofNat 64 x.cap) ∗ ((t.regs.r14.toBitVec + 4048#64) ↦₆₄ BitVec.ofNat 64 x.xl) ∗
    X86WP.Heap.pointsToWords32 (x.eb - 536868800#64) x.ms
  args x _ := x.ms.length = x.xl ∧ (x.xl = 0 ∨ x.xl = 134217200)
  acc x t := WrOK t.regs.r14.toBitVec 4096 ∧ WrOK (x.eb - 536868800#64) (4 * x.xl)
  post x t _ := ((t.regs.r14.toBitVec + 1040#64) ↦₆₄ x.eb) ∗ ((t.regs.r14.toBitVec + 1072#64) ↦₆₄ BitVec.ofNat 64 (x.cap + x.xl)) ∗ ((t.regs.r14.toBitVec + 4048#64) ↦₆₄ 0#64) ∗
    X86WP.Heap.pointsToWords32 (x.eb - 536868800#64) (List.replicate x.xl 0#32)
  res x t s := s.regs.r8.toBitVec = BitVec.ofNat 64 (x.cap + x.xl) ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 (x.cap + x.xl) ∧ s.regs.r10.toBitVec = BitVec.ofNat 64 (x.cap + x.xl) ∧
    s.regs.rax = t.regs.rax ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.r11 = t.regs.r11

omit [XHost] in
/-- The masks' place as words of 64 bits. -/
theorem place_words (a : BitVec 64) {ms : List (BitVec 32)} (h : ms.length = 134217200) : X86WP.Heap.pointsToWords32 a ms = (a ↦₆₄* join32 ms) := by
  rw [ConLecheX86.Prove.Cap16.hot_cells_as_words a ms (by rw [h])]

omit [XHost] in
theorem place_zero (a : BitVec 64) : X86WP.Heap.pointsToWords32 a (List.replicate (134217200) 0#32) = (a ↦₆₄* List.replicate (67108600) 0#64) := by
  rw [ConLecheX86.Prove.Cap16.zero_words_as_cells a (67108600)]

omit [XHost] in
/-- The three words that were pushed and the call's address are the stack's room again. -/
theorem room32 (r a b c : BitVec 64) : memRegion (r - 32#64) 8 ∗ ((r - 24#64) ↦₆₄ a) ∗ ((r - 16#64) ↦₆₄ b) ∗ ((r - 8#64) ↦₆₄ c) ⊢ memRegion (r - 32#64) 32 := by
  have h1 := memRegion_split (r - 32#64) 8 24 (by decide)
  have h2 := memRegion_split (r - 24#64) 8 16 (by decide)
  have h3 := memRegion_split (r - 16#64) 8 8 (by decide)
  rw [show r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h1
  rw [show r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h2
  rw [show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h3
  refine entails_trans ?_ (Entails.of_eq h1.symm)
  refine sepConj_mono_right (entails_trans (sepConj_mono (pointsTo64_memRegion _ _) ?_) (Entails.of_eq h2.symm))
  exact entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)) (Entails.of_eq h3.symm)

/-- The one place where a run is taken up. -/
inductive Cut | entry

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "msk_off"
  pre | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ mskOffW.args x s ∧ mskOffW.acc x s ∧ StackAt 32 s.regs.rsp.toBitVec
  mem | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 32) 32 ∗ (mskOffW.pre x s.noMem ∗ R))
  meas | .entry => fun _ => 0

/-- The end: the contract's outcome from the registers and the memory. -/
theorem off_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : mskOffW.res x t.noMem st.noMem)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 32#64) 32 ∗ (mskOffW.post x t.noMem st.noMem ∗ R)) :
    mskOffW.Outcome 32 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by lia)
  refine SepProp.Satisfies.mono ?_ hm
  exact sepConj_mono_left (pointsTo64_memRegion _ _)

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hz : zwAtC.Meets 0 (Kraken.Labels.label! "cap_zero_seen")) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (mskOffW.Outcome 32 x R ra t) .entry := by
  xenter hk
  obtain ⟨hregs, hdf, hkept, hal, ⟨hlen, hxl⟩, ⟨hS, hP⟩, hstk⟩ := hpre
  obtain ⟨hsr, hsw⟩ := hstk
  have hwf : (BitVec.ofNat 64 x.xl = 0#64) ↔ x.xl = 0 := by
    constructor
    · intro e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; lia
    · intro e; rw [e]
  obtain ⟨eb, cap, xl, ms⟩ := x
  simp only [mskOffW, MachineData.noMem] at *
  have h14 : s.regs.r14 = t.regs.r14 := by rw [hregs]
  have hrsp : s.regs.rsp = t.regs.rsp := by rw [hregs]
  rcases hxl with rfl | rfl
  ·
    obtain rfl : ms = [] := List.eq_nil_of_length_eq_zero hlen
    xrun hk
    xend
    refine off_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hrsp]) hdf ?_ hkept ⟨rfl, rfl, rfl, ?_⟩ ?_
    · unfold Kraken.X64.SysV.SavedRegs; rw [← hregs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · show s.regs.rax = t.regs.rax ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.r11 = t.regs.r11
      rw [hregs]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · show m ⊨ _
      rw [hrsp, h14] at hm
      simp only [mskOffW, MachineData.noMem]
      exact hm
  ·
    have hj : (join32 ms).length = 67108600 := by rw [length_join32 _ (by rw [hlen]), hlen]
    rw [place_words _ hlen]
    xrun hk
    xcallHe hz with (⟨eb - 536868800#64, join32 ms⟩ : ZwArgs) (frame := F0)
    case hd => lia
    case hmem =>
      simp only [zwAtC, Reg64s.get64, memRegion_zero]
      xnormt
      xent
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs => exact ⟨⟨8388575, by decide, by rw [hj]⟩, rfl,
        by show _ = 8 * (join32 ms).length; rw [hj]; rfl⟩
    case hacc => show WrOK _ (8 * (join32 ms).length); rw [hj]; exact hP
    case hstk =>
      have e : s.regs.rsp.toBitVec - 24#64 - 8 - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      refine ⟨?_, ?_⟩
      · show RdOK (s.regs.rsp.toBitVec - 24#64 - 8 - BitVec.ofNat 64 0) 8
        rw [e]; exact (hsr.sub 0 8 (by decide)).within (by simp)
      · show WrOK (s.regs.rsp.toBitVec - 24#64 - 8 - BitVec.ofNat 64 0) 8
        rw [e]; exact (hsw.sub 0 8 (by decide)).within (by simp)
    case hend => intro _ _ _ h _; exact h.elim
    case hret =>
      intro s1 hres
      obtain ⟨-, -, -, -, kdx, -, -, -, k11⟩ := hres
      have kdx : s1.regs.rdx = s.regs.rdx := kdx
      have k11 : s1.regs.r11 = s.regs.r11 := k11
      simp only [memRegion_zero]
      xrun hk
      xend
      have hcap : BitVec.ofNat 64 cap + 134217200#64 = BitVec.ofNat 64 (cap + 134217200) := BitVec.ofNat_add_ofNat cap 134217200
      refine off_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hrsp]) rfl ?_ hkept ⟨hcap, hcap, hcap, ?_⟩ ?_
      · unfold Kraken.X64.SysV.SavedRegs; rw [← hregs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · show s.regs.rax = t.regs.rax ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s1.regs.rdx = t.regs.rdx ∧ s1.regs.r11 = t.regs.r11
        rw [kdx, k11, hregs]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · show m ⊨ _
        rw [hrsp, h14] at hm
        simp only [mskOffW, MachineData.noMem]
        rw [place_zero, ← hcap]
        refine SepProp.Satisfies.mono ?_ hm
        refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (room32 t.regs.rsp.toBitVec s.regs.rsi.toBitVec s.regs.rdi.toBitVec s.regs.rax.toBitVec)))
        show memRegion _ 8 ∗ ((eb - 536868800#64) ↦₆₄* List.replicate (join32 ms).length 0#64) ∗ _ ⊢ _
        rw [hj]
        xent

/-- **`msk_off` gives the masks up**, when `cap_zero_seen` clears an area. -/
theorem msk_off_words {k : Nat} (hk : XInfixAt code k) (hz : zwAtC.Meets 0 (Kraken.Labels.label! "cap_zero_seen")) : mskOffW.Meets 32 (Kraken.Labels.label! "msk_off") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk hz x R ra t) .entry rfl ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.F2.Prove.F1.MskOff
