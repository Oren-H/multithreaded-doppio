import ConLecheX86.F2.Prove.F7.AsksForm
import ConLecheX86.F2.Prove.F7.AsksCode
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F7.Asks (codeRangeBig codeInstLr codeWmLv codeWmLvA codeWmLvB)

namespace ConLecheX86.F2.Prove.F7.AsksForm

variable [XHost]

def jcuts (l : String) (t : MachineData) (w : BitVec 64) (F : SepProp) : Cuts Unit where
  lab _ := l
  pre _ := fun s => s.regs = t.regs ∧ s.df = t.df ∧ Kept t s ∧ WrOK (s.regs.r14.toBitVec + 3768#64) 8
  mem _ := fun s => SepProp.Satisfies (((s.regs.r14.toBitVec + 3768#64) ↦₆₄ w) ∗ F)
  meas _ := fun _ => 1

theorem jump_of {l : String} {X : Int64}
    (h : ∀ (t : MachineData) (w : BitVec 64) (F : SepProp) (Q : MachineState → Prop),
      (∀ s : MachineData, s.regs = t.regs → s.df = t.df → Kept t s → s.dmem ⊨ ((t.regs.r14.toBitVec + 3768#64) ↦₆₄ (w + 1#64)) ∗ F → Runs X s Q) → (jcuts l t w F).Region Q ()) :
    CountJump (Kraken.Labels.label! l) X :=
  fun t w F Q hw hm hQ => (jcuts l t w F).runs_label (fun _ => h t w F Q hQ) () rfl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, hw⟩ hm

theorem jump_range_big {k : Nat} (hk : XInfixAt codeRangeBig k) : CountJump (Kraken.Labels.label! "asks_range_big") (Kraken.Labels.label! "inst_rev_range_c") :=
  jump_of fun t w F Q hQ => by
    xenter hk
    obtain ⟨hr, hdf, hkept, hSw⟩ := hpre
    have hSr := RdOK.of_wr hSw
    xrun hk
    refine exit_runs fun m' hm => Runs.mono (hQ _ hr hdf hkept ?_) fun _ h => Or.inl h
    rw [← hr]
    xsep hm

theorem jump_inst_lr {k : Nat} (hk : XInfixAt codeInstLr k) : CountJump (Kraken.Labels.label! "asks_inst_lr") (Kraken.Labels.label! "inst_lr") :=
  jump_of fun t w F Q hQ => by
    xenter hk
    obtain ⟨hr, hdf, hkept, hSw⟩ := hpre
    have hSr := RdOK.of_wr hSw
    xrun hk
    refine exit_runs fun m' hm => Runs.mono (hQ _ hr hdf hkept ?_) fun _ h => Or.inl h
    rw [← hr]
    xsep hm

theorem jump_wm_lv {k : Nat} (hk : XInfixAt codeWmLv k) : CountJump (Kraken.Labels.label! "asks_wm_lv") (Host.addrOf (k + codeWmLvA.length)) :=
  jump_of fun t w F Q hQ => by
    have hA : XInfixAt codeWmLvA k := hk.append_left
    xenter hA
    obtain ⟨hr, hdf, hkept, hSw⟩ := hpre
    have hSr := RdOK.of_wr hSw
    xrun hA
    refine wpS_nil fun m' hm => Runs.mono (hQ _ hr hdf hkept ?_) fun _ h => Or.inl h
    rw [← hr]
    xsep hm

theorem wm_lv_at {k : Nat} (hk : XInfixAt codeWmLv k) : XInfixAt codeWmLvB (k + codeWmLvA.length) := hk.append_right

end ConLecheX86.F2.Prove.F7.AsksForm
