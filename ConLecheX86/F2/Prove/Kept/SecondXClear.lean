import ConLecheX86.F2.Prove.Kept.SecondXCode
import ConLecheX86.Prove.Cap16.ZeroSide.SeenAny
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Cap16.ZeroSide (zwAnyC zwC ZwArgs)

namespace ConLecheX86.F2.Prove.Kept.SecondX

variable [XHost]

omit [XHost] in
theorem room32 (r : BitVec 64) :
    memRegion (r - 32#64) 32 = memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  rw [show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide), show r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show (24 : Nat) = 8 + 16 from rfl,
    memRegion_split _ 8 16 (by decide), show r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide),
    show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

omit [XHost] in
theorem places_len {t : X2Img} (h : t.Fit) : t.ws.length = 8 * 2097152 := by rw [h.len]; decide

/-- The one cut: the entry. -/
def zcuts (x : X2Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Unit where
  lab _ := "kr_x2_clear"
  pre _ s := s = t
  mem _ _ := Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 32#64) 32 ∗ (X2Cells t.regs.r14.toBitVec x.t ∗ R))
  meas _ _ := 0

set_option maxHeartbeats 4000000 in
theorem r_z0 {k : Nat} (hk : XInfixAt codeClear k) (hz : zwAnyC.Meets 0 (Kraken.Labels.label! "cap_zero_seen"))
    (x : X2Args) (R : SepProp) (ra : Int64) (t : MachineData) (hargs : x2ClearC.args x t.noMem) (hacc : x2ClearC.acc x t.noMem)
    (hdf : t.df = false) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackOK 32 t) (i : Unit) :
    (zcuts x R ra t).Region (x2ClearC.Outcome 32 x R ra t) i := by
  xenter hk
  subst hpre
  have hr : x.t.Fit := hargs
  have hlen := places_len hr
  obtain ⟨hwS, hwT⟩ := id hacc
  obtain ⟨hsr, hsw⟩ := id hstk
  simp only [X2Cells]
  rw [room32]
  xrun hk
  xcallHe hz with (⟨x.t.base, x.t.ws⟩ : ZwArgs) (frame := Fw)
  case Fw =>
    exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rsi.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ ((s.regs.r14.toBitVec + 3892#64) ↦₃₂ x.t.on) ∗ ((s.regs.r14.toBitVec + 3876#64) ↦₃₂ BitVec.ofNat 32 x.t.top) ∗
      ((s.regs.r14.toBitVec + 3880#64) ↦₆₄ x.t.base) ∗ R
  case hd => decide
  case hmem =>
    simp only [zwAnyC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero, emp_sepConj]
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    generalize s.regs.rsp.toBitVec - 32#64 = r32, s.regs.rsp.toBitVec - 24#64 = r24, s.regs.rsp.toBitVec - 16#64 = r16, s.regs.rsp.toBitVec - 8#64 = r8
    exact Entails.of_eq (by ac_rfl)
  case hal =>
    show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    have h8 : 8 * x.t.ws.length = 134217728 := by rw [hlen]
    refine ⟨⟨2097152, by decide, hlen⟩, ?_, rfl, h8.symm⟩
    show x.t.base.toNat + 8 * x.t.ws.length ≤ 2 ^ 64
    have := hr.wrap; have h9 := x2Bytes_eq
    lia
  case hacc =>
    have h8 : 8 * x.t.ws.length = 134217728 := by rw [hlen]
    exact fun j hj => hwT j (by have h9 : j < 8 * x.t.ws.length := hj; have h7 := x2Bytes_eq; lia)
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8)
    exact ⟨hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s' hres
    obtain ⟨-, -, -, -, hdx', h8', h9', h10', h11'⟩ := hres
    simp only [zwAnyC, zwC, memRegion_zero, emp_sepConj]
    xrun hk
    xend
    have h1 : s'.regs.rdx = s.regs.rdx := hdx'
    have h2 : s'.regs.r8 = s.regs.r8 := h8'
    have h3 : s'.regs.r9 = s.regs.r9 := h9'
    have h4 : s'.regs.r10 = s.regs.r10 := h10'
    have h5 : s'.regs.r11 = s.regs.r11 := h11'
    refine Or.inl ⟨rfl, ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, Kept.intro, ⟨h1, rfl, rfl, h3, h4, h5⟩, h2⟩
    refine sysv_ret_mem (by decide) (Satisfies.mono ?_ hm)
    rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 32#64 from rfl, room32]
    have he := X2Rel.empty (b := x.t.base) hr.wrap
    have hl : x.t.ws.length = 2 ^ x2Lg := hr.len
    rw [hl]
    have hp : ∀ r (v : BitVec 64), (r ↦₆₄ v) ⊢ memRegion r 8 := pointsTo64_memRegion
    refine entails_trans ?_ (sepConj_mono (hp _ ra.toBitVec) (sepConj_mono_left (sepConj_mono (entails_refl _) (sepConj_mono (entails_refl _)
      (sepConj_mono (hp _ s.regs.rsi.toBitVec) (hp _ s.regs.rdi.toBitVec))))))
    refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (Entails.sepExists_right ⟨x.t.base, List.replicate (2 ^ x2Lg) 0#64, 1, 0#32⟩
      (Entails.pure_right ⟨he, rfl⟩ (entails_refl _))))))
    simp only [X2Cells]
    generalize List.replicate (2 ^ x2Lg) 0#64 = zs, s.regs.rsp.toBitVec - 32#64 = r32, s.regs.rsp.toBitVec - 24#64 = r24, s.regs.rsp.toBitVec - 16#64 = r16,
      s.regs.rsp.toBitVec - 8#64 = r8
    exact Entails.of_eq (by ac_rfl)

theorem clear_meets_code {k : Nat} (hk : XInfixAt codeClear k) (hz : zwAnyC.Meets 0 (Kraken.Labels.label! "cap_zero_seen")) :
    x2ClearC.Meets 32 (Kraken.Labels.label! "kr_x2_clear") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (zcuts x R ra t).runs_label (fun i => r_z0 hk hz x R ra t hargs hacc hdf hal hstk i) () rfl rfl hmem

end ConLecheX86.F2.Prove.Kept.SecondX
