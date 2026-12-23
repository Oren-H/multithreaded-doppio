import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86Text.F2
import ConLecheX86.Prove.F9.PinsB.QuotPinHit
import ConLecheX86.F2.Prove.F9.PinsB.QuotPin
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1 exit_tail)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.PinsB.QuotHit (QA h0 h1 h2 h3 l0 l1 l2 p0 p1)
open ConLecheX86.F2.Prove.F9.PinsB.QuotHit (hitSig hitC)
open ConLecheX86.Model.Builtin (recBase)

namespace ConLecheX86.F2.Prove.F9.PinsB.QuotPin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsB
open ConLecheX86.Prove.F9.PinsB.QuotPin (QK codeP codeP_infix CutP pinHit_true pinHit_false rec_off region48
  frame_close48)

variable [XHost]

/-- **A return** of `quot_pin_hit` with the model's answer in `rax`: the cells (fuel `f' ≤ f`), the frame given
back. -/
theorem ph_ret {x : CArgs QK} {R : SepProp} {ra : Int64} {t st : MachineData} {f' : Nat}
    (hf : f' ≤ x.x.f) (hlo : x.x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (b : Bool)
    (hb : quotPinHitH x.x.st x.a.k x.a.cv = some b)
    (hres : st.regs.rax.toBitVec = if b then 1#64 else 0#64)
    {v1 v2 v3 v4 : BitVec 64}
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((((t.regs.rsp.toBitVec - 32#64) ↦₆₄ v4) ∗
      ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ v3) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ v2) ∗
      ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ v1) ∗
      memRegion (t.regs.rsp.toBitVec - 48#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗
      memRegion x.x.lo ((t.regs.rsp.toBitVec - 48#64).toNat - x.x.lo.toNat)) ∗
        (PCells x.x f' ∗ x.a.L.cells) ∗ R)) :
    pinHitC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨b, hb, hres⟩⟩
  apply sysv_ret_mem (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 0 = t.regs.rsp.toBitVec by simp, memRegion_zero, emp_sepConj]
  simp only [pinHitC, pC, qkSig, MachineData.noMem]
  have hm2 : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      ((PCells x.x f' ∗ x.a.L.cells ∗ memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat)) ∗ R) := by
    have h3 := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (frame_close48 _ _ hlo v1 v2 v3 v4))) hm
    simp only [PCells, HCells] at h3 ⊢
    xsep h3
  refine Satisfies.mono ?_ hm2
  refine sepConj_mono_right (sepConj_mono_left ?_)
  refine entails_trans ?_ (sepExists_intro f')
  exact pure_intro hf

omit [XHost] in
/-- **The memory at the tail jump to `quot_hit_at`** (four pushes popped, the pad given back). -/
theorem ph_tail_mem {m : DataMem} {x : CArgs QK} {r : BitVec 64} {ra : Int64} {f' : Nat} {R : SepProp}
    {v1 v2 v3 v4 : BitVec 64} (hlo : x.x.lo.toNat + 48 ≤ r.toNat)
    (hm : m ⊨ (r ↦₆₄ ra.toBitVec) ∗ ((((r - 32#64) ↦₆₄ v4) ∗ ((r - 24#64) ↦₆₄ v3) ∗ ((r - 16#64) ↦₆₄ v2) ∗
      ((r - 8#64) ↦₆₄ v1) ∗ memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8 ∗
      memRegion x.x.lo ((r - 48#64).toNat - x.x.lo.toNat)) ∗
        (PCells x.x f' ∗ x.a.L.cells) ∗ R)) :
    m ⊨ (r ↦₆₄ ra.toBitVec) ∗ memRegion (r - BitVec.ofNat 64 0) 0 ∗
      ((PCells x.x f' ∗ x.a.L.cells ∗ memRegion x.x.lo (r.toNat - x.x.lo.toNat)) ∗ R) := by
  have h3 := Satisfies.mono (sepConj_mono_right (sepConj_mono_left (frame_close48 _ _ hlo v1 v2 v3 v4))) hm
  rw [memRegion_zero]
  simp only [PCells, HCells] at h3 ⊢
  xsep h3

/-- **An outcome of a tail jump from one check of the form `pC` to another** whose state ghost is the first's with
the fuel `f1 ≤ f` the code has left: an outcome of the first, entered in `t`. -/
theorem pc_tail_outF {α β : Type} {sig1 : PSig α} {sig2 : PSig β} {m1 : PArgs → α → Option Bool}
    {m2 : PArgs → β → Option Bool} {x1 : CArgs α} {x2 : CArgs β} {R : SepProp} {ra : Int64}
    {t s : MachineData} {st : MachineState} {f1 : Nat}
    (h : (pC sig1 m1).Outcome 0 x1 R ra s st) (hx : x1.x = { x2.x with f := f1 }) (hf : f1 ≤ x2.x.f)
    (hc : sig1.xcells x1.a = sig2.xcells x2.a) (hm : m1 x1.x x1.a = m2 x2.x x2.a)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s) :
    (pC sig2 m2).Outcome 0 x2 R ra t st := by
  have hpost : (pC sig1 m1).post x1 s.noMem st.data.noMem ∗ R ⊢ (pC sig2 m2).post x2 t.noMem st.data.noMem ∗ R := by
    refine sepConj_mono_left ?_
    simp only [pC, MachineData.noMem, hx, hc, hsp]
    refine sepExists_elim (fun f' => ?_)
    refine pure_elim (fun hf' => ?_)
    refine entails_trans ?_ (sepExists_intro f')
    exact pure_intro (Nat.le_trans hf' hf)
  rcases h with ⟨hpc, ⟨hrsp1, hdf1, hsv1, hm1⟩, hkp1, ⟨b, hb, hr⟩⟩ | ⟨he, hm2⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf1, ?_, ?_⟩, ?_, ⟨b, hm ▸ hb, hr⟩⟩
    · rw [hrsp1, hsp]
    · exact ⟨hsv1.1.trans hsaved.1, hsv1.2.1.trans hsaved.2.1, hsv1.2.2.1.trans hsaved.2.2.1,
        hsv1.2.2.2.1.trans hsaved.2.2.2.1, hsv1.2.2.2.2.1.trans hsaved.2.2.2.2.1,
        hsv1.2.2.2.2.2.trans hsaved.2.2.2.2.2⟩
    · rw [← hsp]
      exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
        (fun _ h' => SepProp.Satisfies.mono hpost h') h) hm1
    · exact ⟨hkp1.1.trans hkept.1, hkp1.2.1.trans hkept.2.1, hkp1.2.2.1.trans hkept.2.2.1,
        hkp1.2.2.2.trans hkept.2.2.2⟩
  · exact Or.inr ⟨GiveUpAt.trans he hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept, hm2⟩

/-! ## `quot_pin_hit` -/

def cutsP (x : CArgs QK) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts CutP where
  lab | .entry => "quot_pin_hit"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ pinHitC.args x s ∧ pinHitC.acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (pinHitC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

/-- The contract's `pre`, unfolded. -/
theorem ph_pre (x : CArgs QK) (t : MachineData) :
    pinHitC.pre x t = PCells x.x x.x.f ∗ x.a.L.cells ∗
      memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat) := rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem rp_entry {k : Nat} (hk : XInfixAt codeP k)
    (hL : liftedC.Meets 0 (Kraken.Labels.label! "quot_lifted"))
    (hH : hitC.Meets 0 (Kraken.Labels.label! "quot_hit_at"))
    (x : CArgs QK) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsP x R ra t).Region (pinHitC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hok⟩, hrep, hneed⟩,
    ⟨hpacc, hlacc, hsa⟩⟩ := hpre
  simp only [qkSig] at hneed hdi hsi hdx hcx hok
  have hk4 : x.a.k.slot ≤ 4 := by cases x.a.k <;> decide
  have hsa0 := hsa
  rw [ph_pre]
  rw [← hsp]
  rw [stack_split x.x.lo s.regs.rsp.toBitVec 48 (by omega), region48]
  have hst : StackAt 48 s.regs.rsp.toBitVec := hsa.guard (by omega)
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  obtain ⟨hrd48, hwr48⟩ := hst
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr48.within (by bv_omega)
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hwr48.within (by bv_omega)
  have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := hwr48.within (by bv_omega)
  have hw32 : WrOK (s.regs.rsp.toBitVec - 32#64) 8 := hwr48.within (by bv_omega)
  have hw48 : WrOK (s.regs.rsp.toBitVec - 48#64) 8 := hwr48.within (by bv_omega)
  xrun hk
  · rename_i hja
    exfalso
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hja
    omega
  xcallHe hL with x (frame := F1)
  case hd => decide
  case hmem =>
    simp only [liftedC, pC, qkSig, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by bv_omega, memRegion_zero]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; bv_omega
  case hdf => exact hdf
  case hargs =>
    refine ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hok⟩, hrep, ?_⟩
    show x.x.lo.toNat + 64 ≤ (s.regs.rsp.toBitVec - 40#64 - 8).toNat
    bv_omega
  case hacc =>
    refine ⟨hpacc, hlacc, ?_⟩
    show StackArea x.x.lo (s.regs.rsp.toBitVec - 40#64 - 8)
    rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 48 by bv_omega]
    exact hsa0.below (by omega)
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
    rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by bv_omega]
    refine ⟨?_, ?_⟩ <;> simp only [BitVec.sub_zero, Nat.zero_add]
    · exact RdOK.of_wr hw48
    · exact hw48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
    intro s1 hres1
    simp only [liftedC, pC]
    refine wpS_open1 (fun f1 hf1 => ?_)
    obtain ⟨b1, hb1, hr1⟩ := hres1
    have hr1' : s1.regs.rax.toBitVec = if b1 then 1#64 else 0#64 := hr1
    simp only [PCells, HCells, qkSig]
    xrun hk
    ·
      rename_i hz _ _ _ _
      have hb1f : b1 = false := by
        cases b1
        · rfl
        · exfalso; rw [hr1'] at hz; simp at hz
      have hmodel : quotPinHitH x.x.st x.a.k x.a.cv = quotPinHitAtH x.x.st (quotPin x.a.k) x.a.cv :=
        pinHit_false (hb1f ▸ hb1)
      refine exit_tail hH (x := (⟨{ x.x with f := f1 },
          ⟨x.a.L, x.a.cv, recBase (11 + x.a.k.slot), quotPin x.a.k⟩⟩ : CArgs QA))
        (R := R) (ra := ra) (by decide) ?_ hal rfl ?_ ⟨hpacc, hlacc, hsa0⟩ (hsa0.guard (slack := 0) (by omega)) ?_
      · intro m' hm'
        show m' ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
          ((PCells x.x f1 ∗ x.a.L.cells ∗ memRegion x.x.lo (s.regs.rsp.toBitVec.toNat - x.x.lo.toNat)) ∗ R)
        refine ph_tail_mem (f' := f1) (v1 := s.regs.rbx.toBitVec) (v2 := s.regs.rbp.toBitVec)
          (v3 := s.regs.r12.toBitVec) (v4 := s.regs.r13.toBitVec) (by omega) ?_
        simp only [PCells, HCells] at hm' ⊢
        xsep hm'
      · refine ⟨h14, h15, ⟨?_, hsi, hdx, hcx, hok, rec_quot x.a.k⟩,
          ⟨hrep.img, hrep.env, hrep.okv, hrep.pins, Nat.lt_of_le_of_lt hf1 hrep.fuel, hrep.slack⟩, ?_⟩
        · show s.regs.r14.toBitVec + s.regs.rdi.toBitVec * 128#64 + 10112#64 =
            x.x.S + BitVec.ofNat 64 (8192 + 4 * recBase (11 + x.a.k.slot))
          rw [h14, rec_off]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hdi]
          omega
        · show x.x.lo.toNat + 64 ≤ s.regs.rsp.toBitVec.toNat
          omega
      · intro m' st hm' ho
        exact Or.inl (pc_tail_outF ho rfl hf1 rfl hmodel.symm hsp hsaved hkept)
    ·
      rename_i hne
      have hb1t : b1 = true := by
        cases b1
        · exfalso; rw [hr1'] at hne; simp at hne
        · rfl
      xend
      rw [hsp] at hm
      refine ph_ret (f' := f1) (v1 := s.regs.rbx.toBitVec) (v2 := s.regs.rbp.toBitVec)
        (v3 := s.regs.r12.toBitVec) (v4 := s.regs.r13.toBitVec) hf1 (by rw [← hsp]; omega)
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept true
        (pinHit_true (hb1t ▸ hb1)) rfl ?_
      simp only [PCells, HCells] at hm ⊢
      xsep hm

theorem pin_hit_meets_code {k : Nat} (hk : XInfixAt codeP k)
    (hL : liftedC.Meets 0 (Kraken.Labels.label! "quot_lifted"))
    (hH : hitC.Meets 0 (Kraken.Labels.label! "quot_hit_at")) :
    pinHitC.Meets 0 (Kraken.Labels.label! "quot_pin_hit") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsP x R ra t).runs_label (fun | .entry => rp_entry hk hL hH x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem quot_pin_hit_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.quot_pin_hit k)
    (hN : LpsNodup.lpsNodupC.Meets 0 (Kraken.Labels.label! "lps_nodup"))
    (hE : ConLecheX86.F2.Prove.F9.PinEq.eqeC.Meets 0 (Kraken.Labels.label! "pin_eqe")) :
    pinHitC.Meets 0 (Kraken.Labels.label! "quot_pin_hit") :=
  let ⟨_, hP⟩ := codeP_infix ((ConLecheX86.Prove.F9.PinsB.QuotHit.code_eq_text.trans
    ConLecheX86.F2.Prove.F9.PinsB.QuotHit.text_eq.symm) ▸ hk)
  pin_hit_meets_code hP (quot_lifted_meets hk hN hE) (ConLecheX86.F2.Prove.F9.PinsB.QuotHit.quot_hit_at_meets hk hN hE)

end ConLecheX86.F2.Prove.F9.PinsB.QuotPin
