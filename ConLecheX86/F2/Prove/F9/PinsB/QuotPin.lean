import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86Text.F2
import ConLecheX86.Prove.F9.PinsB.QuotHit
import ConLecheX86.Prove.F9.PinsB.Forms
import ConLecheX86.Prove.F9.PinsB.QuotPin
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinEqCode2
import ConLecheX86.F2.Prove.F9.PinEqSpec2
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F9.PinsB.QuotHit
import ConLecheX86.F2.Prove.F9.PinsB.Forms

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
open ConLecheX86.Prove.F9.PinsB.QuotPin (QK codeL codeL_infix Cut)

variable [XHost]

/-! ## Two transfers for the form `pC` -/

/-- **A return of a check of the form `pC`** that wrote nothing but its frame: `rax` = the model's `b`. -/
theorem pc_ret {α : Type} {sig : PSig α} {mdl : PArgs → α → Option Bool} {x : CArgs α} {R : SepProp}
    {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (b : Bool)
    (hb : mdl x.x x.a = some b)
    (hres : st.regs.rax.toBitVec = if b then 1#64 else 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((pC sig mdl).pre x t.noMem ∗ R)) :
    (pC sig mdl).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨b, hb, hres⟩⟩
  apply sysv_ret_mem (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 0 = t.regs.rsp.toBitVec by simp, memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left ?_)) hm
  refine entails_trans ?_ (sepExists_intro x.x.f)
  exact pure_intro (Nat.le_refl _)

/-- **An outcome of a tail jump from one check of the form `pC` to another** with the same state ghost and the
same extra cells is an outcome of the first, entered in `t`: the jump state `s` keeps `rsp`, the saved registers
and `Kept` of `t`; the two models agree. -/
theorem pc_tail_out {α β : Type} {sig1 : PSig α} {sig2 : PSig β} {m1 : PArgs → α → Option Bool}
    {m2 : PArgs → β → Option Bool} {x1 : CArgs α} {x2 : CArgs β} {R : SepProp} {ra : Int64}
    {t s : MachineData} {st : MachineState}
    (h : (pC sig1 m1).Outcome 0 x1 R ra s st) (hx : x1.x = x2.x) (hc : sig1.xcells x1.a = sig2.xcells x2.a)
    (hm : m1 x1.x x1.a = m2 x2.x x2.a)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s) :
    (pC sig2 m2).Outcome 0 x2 R ra t st := by
  have hpost : ∀ d, (pC sig1 m1).post x1 s.noMem d = (pC sig2 m2).post x2 t.noMem d := by
    intro d; simp only [pC, MachineData.noMem, hx, hc, hsp]
  rcases h with ⟨hpc, ⟨hrsp1, hdf1, hsv1, hm1⟩, hkp1, ⟨b, hb, hr⟩⟩ | ⟨he, hm2⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf1, ?_, ?_⟩, ?_, ⟨b, hm ▸ hb, hr⟩⟩
    · rw [hrsp1, hsp]
    · exact ⟨hsv1.1.trans hsaved.1, hsv1.2.1.trans hsaved.2.1, hsv1.2.2.1.trans hsaved.2.2.1,
        hsv1.2.2.2.1.trans hsaved.2.2.2.1, hsv1.2.2.2.2.1.trans hsaved.2.2.2.2.1,
        hsv1.2.2.2.2.2.trans hsaved.2.2.2.2.2⟩
    · rw [← hsp]
      rw [hpost] at hm1
      exact hm1
    · exact ⟨hkp1.1.trans hkept.1, hkp1.2.1.trans hkept.2.1, hkp1.2.2.1.trans hkept.2.2.1,
        hkp1.2.2.2.trans hkept.2.2.2⟩
  · exact Or.inr ⟨GiveUpAt.trans he hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept, hm2⟩

/-! ## `quot_lifted` -/

def cutsL (x : CArgs QK) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "quot_lifted"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ liftedC.args x s ∧ liftedC.acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (liftedC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

set_option maxRecDepth 2000 in
theorem rl_entry {k : Nat} (hk : XInfixAt codeL k)
    (hH : hitC.Meets 0 (Kraken.Labels.label! "quot_hit_at"))
    (x : CArgs QK) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsL x R ra t).Region (liftedC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hok⟩, hrep, hneed⟩, hacc⟩ := hpre
  simp only [liftedC, pC, qkSig, MachineData.noMem] at hneed hdi hsi hdx hcx hok
  have hk4 : x.a.k.slot ≤ 4 := by cases x.a.k <;> decide
  have hst0 : StackAt 0 s.regs.rsp.toBitVec := hacc.2.2.guard (slack := 0) (by omega)
  obtain ⟨hrd0, hwr0⟩ := hst0
  have hrd0' : RdOK s.regs.rsp.toBitVec 8 := by simpa using hrd0
  xrun hk
  · rename_i hja
    exfalso
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hja
    omega
  ·
    have hn0 : x.a.k.slot ≠ 0 := by
      intro h; apply (beq_eq_false_iff_ne.mp ‹(s.regs.rdi.toBitVec == 0#64) = false›)
      apply BitVec.eq_of_toNat_eq; rw [hdi, h]; rfl
    have hn4 : x.a.k.slot ≠ 4 := by
      intro h; apply (beq_eq_false_iff_ne.mp ‹(s.regs.rdi.toBitVec == 4#64) = false›)
      apply BitVec.eq_of_toNat_eq; rw [hdi, h]; rfl
    have hb : quotLiftedH x.x.st x.a.k x.a.cv = some false := by
      cases hk' : x.a.k <;> rw [hk'] at hn0 hn4 <;> first | rfl | exact absurd rfl hn0 | exact absurd rfl hn4
    xend
    refine pc_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept false hb rfl ?_
    rw [← hsp]; exact hm
  ·
    have hs0 : x.a.k.slot = 0 := by rw [← hdi, ‹s.regs.rdi.toBitVec = 0#64›]; rfl
    have hkT : x.a.k = .type := by
      cases hk' : x.a.k <;> rw [hk'] at hs0 <;> first | rfl | exact absurd hs0 (by decide)
    refine exit_tail hH (x := (⟨x.x, ⟨x.a.L, x.a.cv, recBase 16, quotAOf true⟩⟩ : CArgs QA)) (R := R) (ra := ra)
      (by decide) ?_ hal hdf ?_ hacc ⟨hrd0, hwr0⟩ ?_
    · intro m' hm'
      rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec by simp, memRegion_zero, emp_sepConj]
      show m' ⊨ _ ∗ ((PCells x.x x.x.f ∗ x.a.L.cells ∗ memRegion x.x.lo (s.regs.rsp.toBitVec.toNat - x.x.lo.toNat)) ∗ R)
      rw [hsp] at hm'; rw [hsp]; exact hm'
    · refine ⟨h14, h15, ⟨?_, hsi, hdx, hcx, hok, rec_lifted_type⟩, hrep, hneed⟩
      show s.regs.r14.toBitVec + 10752#64 = x.x.S + BitVec.ofNat 64 (8192 + 4 * recBase 16)
      rw [h14, show (8192 + 4 * recBase 16 : Nat) = 10752 from rfl]
    · intro m' st hm' ho
      exact Or.inl (pc_tail_out ho rfl rfl (by rw [hkT]; rfl) hsp hsaved hkept)
  ·
    have hs4 : x.a.k.slot = 4 := by rw [← hdi, ‹s.regs.rdi.toBitVec = 4#64›]; rfl
    have hkS : x.a.k = .sound := by
      cases hk' : x.a.k <;> rw [hk'] at hs4 <;> first | rfl | exact absurd hs4 (by decide)
    refine exit_tail hH (x := (⟨x.x, ⟨x.a.L, x.a.cv, recBase 17, quotSoundAOf true⟩⟩ : CArgs QA)) (R := R)
      (ra := ra) (by decide) ?_ hal hdf ?_ hacc ⟨hrd0, hwr0⟩ ?_
    · intro m' hm'
      rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec by simp, memRegion_zero, emp_sepConj]
      show m' ⊨ _ ∗ ((PCells x.x x.x.f ∗ x.a.L.cells ∗ memRegion x.x.lo (s.regs.rsp.toBitVec.toNat - x.x.lo.toNat)) ∗ R)
      rw [hsp] at hm'; rw [hsp]; exact hm'
    · refine ⟨h14, h15, ⟨?_, hsi, hdx, hcx, hok, rec_lifted_sound⟩, hrep, hneed⟩
      show s.regs.r14.toBitVec + 10880#64 = x.x.S + BitVec.ofNat 64 (8192 + 4 * recBase 17)
      rw [h14, show (8192 + 4 * recBase 17 : Nat) = 10880 from rfl]
    · intro m' st hm' ho
      exact Or.inl (pc_tail_out ho rfl rfl (by rw [hkS]; rfl) hsp hsaved hkept)

theorem lifted_meets_code {k : Nat} (hk : XInfixAt codeL k)
    (hH : hitC.Meets 0 (Kraken.Labels.label! "quot_hit_at")) :
    liftedC.Meets 0 (Kraken.Labels.label! "quot_lifted") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsL x R ra t).runs_label (fun | .entry => rl_entry hk hH x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`quot_lifted` meets `liftedC`** (`rax` = M4a's `quotLiftedH st k cv`): the code read from the pinned text, placed anywhere, for every input, every caller's frame and return address.
Relative to `quot_hit_at`'s callees. -/
theorem quot_lifted_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.quot_pin_hit k)
    (hN : LpsNodup.lpsNodupC.Meets 0 (Kraken.Labels.label! "lps_nodup"))
    (hE : ConLecheX86.F2.Prove.F9.PinEq.eqeC.Meets 0 (Kraken.Labels.label! "pin_eqe")) :
    liftedC.Meets 0 (Kraken.Labels.label! "quot_lifted") :=
  let ⟨_, hL⟩ := codeL_infix ((ConLecheX86.Prove.F9.PinsB.QuotHit.code_eq_text.trans
    ConLecheX86.F2.Prove.F9.PinsB.QuotHit.text_eq.symm) ▸ hk)
  lifted_meets_code hL (ConLecheX86.F2.Prove.F9.PinsB.QuotHit.quot_hit_at_meets hk hN hE)

end ConLecheX86.F2.Prove.F9.PinsB.QuotPin
