import ConLecheX86.F2.Prove.F7.Infer.BindArm
import ConLecheX86.F2.Prove.F7.Infer.LetIO
import ConLecheX86.F2.Prove.F7.Infer.Dispatch
import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F7.Infer.BodyRet
import ConLecheX86.F2.Roots.R02Dispatch
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import X86WP.Heap.Narrow
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer.Body
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

section
variable [XHost] (L : Lim2) (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH)

/-- The binder arm's memory at an arrow: the cell at `24(%rsp)` holds some word. -/
theorem entMem_any {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {R : SepProp} {ra : Int64} {t : MachineData}
    {m : DataMem} (h : m ⊨ ArmMem W y R ra t) : ∃ pw, m ⊨ Bind.EntMem W pw y R ra t := by
  have e88 : ∀ b : BitVec 64, memRegion b 56 = memRegion b 24 ∗
      (memRegion (b + 24#64) 8 ∗ memRegion (b + 32#64) 24) := by
    intro b
    have h1 := memRegion_split b 24 32 (by decide)
    have h2 := memRegion_split (b + 24#64) 8 24 (by decide)
    have e : b + 24#64 + BitVec.ofNat 64 8 = b + 32#64 := by rw [BitVec.add_assoc]; rfl
    rw [e] at h2
    rw [show (56 : Nat) = 24 + 32 from rfl, h1, show BitVec.ofNat 64 24 = 24#64 from rfl,
      show (32 : Nat) = 8 + 24 from rfl, h2]
  simp only [ArmMem, BFrame] at h
  rw [e88, memRegion_eight] at h
  have h2 : m ⊨ ∃∗ pw : BitVec 64, Bind.EntMem W pw y R ra t := by
    refine SepProp.Satisfies.mono ?_ h
    simp only [sepConj_assoc, sepExists_sepConj, sepExists_sepConj_left, sepExists_sepConj_right]
    refine sepExists_elim fun pw => X86WP.Heap.Entails.sepExists_right pw ?_
    simp only [Bind.EntMem, Bind.SFrame, sepConj_assoc]
    xent
  obtain ⟨hh, ⟨pw, hpw⟩, hk⟩ := h2
  exact ⟨pw, hh, hpw, hk⟩

/-- **The binder arm at an arrow**, in `infer_body`'s own terms. -/
theorem pi_binders {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {R : SepProp} {ra : Int64}
    {t : MachineData} {ty b : Handle} (h : ∀ pw, Bind.BindGoal L W K 0 pw n y R ra t true ty b) :
    ArmGoal L W K "infer_body__binders" n y R ra t (.forallE ty b) := by
  intro s hpre m hm
  obtain ⟨pw, hm'⟩ := entMem_any W hm
  exact Runs.mono (h pw s hpre m hm') (fun _ ho => armC_out_body L W K rfl ho)

/-- The one cut of the λ label at `io = 0`: the dispatch's state, the wanted type in the upper half of `rsi`. -/
def lam0_cuts (P : Handle) (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (ty b : Handle) : Cuts Unit where
  lab _ := "infer_body__lam"
  pre _ s := ArmPre W n y t (.lam ty b) s ∧ s.regs.rsi.toBitVec.toNat = P * 2 ^ 32
  mem _ _ := SepProp.Satisfies (ArmMem W y R ra t)
  meas _ _ := 0

theorem r_lam0 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat) (P : Handle)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (ty b : Handle)
    (hf : y.a.f = false) (h : ∀ pw, pw.toNat = P → Bind.BindGoal L W K P pw n y R ra t false ty b) :
    (lam0_cuts W P n y R ra t ty b).Region ((armC L W K false P n).Outcome 0 y R ra t) () := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13, hax, hent, hview, hrep, hacc⟩, hsi⟩ := hpre
  have hent' := hent
  obtain ⟨hS, hB, hal, hlim, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent'
  rw [hf] at h13
  have hsw : WrOK s.regs.rsp.toBitVec 56 := harea.2.2.within (by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega)
  simp only [ArmMem, BFrame]
  rw [← hsp]
  xrun hk stops ["infer_body__ret", "infer_body__binders", "infer_body__lam_io"]
  case ht => exact absurd ‹_› (fun h => ConLecheX86.Prove.F7.Infer.Body.LetIO.low32_ne0 h13 h)
  refine exit_runs (fun m1 hm1 => runs_trans (h (s.regs.rsi.toBitVec >>> 32) ?_ _ ?_ m1 ?_)
    (fun st hst => Runs.done (Or.inl hst)))
  · rw [BitVec.toNat_ushiftRight, hsi, Nat.shiftRight_eq_div_pow]; exact Nat.mul_div_cancel P (by decide)
  · exact ⟨hsp, hdf, hkept, h14, h15, hbx, h12, by rw [hf]; exact h13, hax, hent, hview, hrep, hacc⟩
  · simp only [Bind.EntMem, Bind.SFrame]
    rw [← hsp]
    xsep hm1

/-- **`infer_body__lam` at `io = 0`** with the wanted type `P`. -/
theorem lam0_goal {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat) (P : Handle)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (ty b : Handle)
    (hf : y.a.f = false) (h : ∀ pw, pw.toNat = P → Bind.BindGoal L W K P pw n y R ra t false ty b) :
    LamGoal L W K P n y R ra t ty b := by
  intro s hpre hsi m hm
  exact (lam0_cuts W P n y R ra t ty b).runs_label (fun _ => r_lam0 L W K hk n P y R ra t ty b hf h) () rfl
    (s := { s with dmem := m }) ⟨hpre, hsi⟩ hm

/-- **The λ arm of `infer_body` itself**, both values of `io`. -/
theorem lam_goalB {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (ty b : Handle)
    (h0 : y.a.f = false → LamGoal L W K 0 n y R ra t ty b)
    (h1 : y.a.f = true → ArmGoal L W K "infer_body__lam_io" n y R ra t (.lam ty b)) :
    LamGoalB L W K n y R ra t ty b := by
  intro s hpre hsi m hm
  cases hf : y.a.f
  · have hsi0 : s.regs.rsi.toBitVec.toNat = (0 : Handle) * 2 ^ 32 := by rw [hsi, hf]; rfl
    refine Runs.mono (h0 hf s hpre hsi0 m hm) (fun _ ho => armC_out_body L W K ?_ ho)
    have hv : y.σ.store.viewE? y.a.i = some (.lam ty b) := hpre.2.2.2.2.2.2.2.2.2.2.1
    show inferLamWHF2 (K y.fe n y.e) y.a.d 0 y.a.i y.σ = _
    rw [Bind.lamW_zero (fe := y.fe) hv]
    exact Bind.flagF_congr (Bind.bodyM_false hf hv (by simp [tagOf])).symm
  · exact (LetIO.armCuts W n y R ra t (.lam ty b) "infer_body__lam").runs_label
      (fun _ => LetIO.r_lam L W K hk n y R ra t ty b hf (h1 hf)) () rfl hpre hm

end

end ConLecheX86.F2.Prove.F7.Infer.Body
