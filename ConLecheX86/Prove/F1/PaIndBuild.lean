import ConLecheX86.Prove.F1.PaIndBuildFactsSum
import ConLecheX86.Prove.F1.PaIndBuildFactsTy
import ConLecheX86.Prove.F1.PaIndBuildCt
import ConLecheX86.Prove.F1.PaIndBuildRc
import ConLecheX86.Prove.F1.PaIndBuildRu
import ConLecheX86.Prove.F1.PaIndBuildDP

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (end_mem wn Rsv namesR exprsR rawR TysAt CtsAt RcsAt TyAt CtAt RcAt ListAt CountsOK
  OptBoolAt flagsMask)

namespace ConLecheX86.Prove.F1.PaIndBuild

open ConLecheX86.Prove.F1.Apply

variable [XHost]

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (buildC.Outcome 48 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hal, hin, hacc, hstk⟩ := hpre
  obtain ⟨hDA, hNM, hLR, hOW, hIW, hLW, hUW⟩ := hacc
  have hlrl := hin.lrl
  have hw3 := hin.w3
  have hw5 := hin.w5
  have hw6 := hin.w6
  have hw7 := hin.w7
  have hSW : WrOK (s.regs.rsp.toBitVec - 48#64) 56 := hstk.2
  have hSR : RdOK (s.regs.rsp.toBitVec - 48#64) 56 := hstk.1
  simp only [buildC, DeclCells, IdCells, Bufs]
  rw [← h14, ← hdi]
  xrun hk
  · xend
    exact Or.inr ⟨⟨GiveUp.decline, h14, h15, hdf, hkept⟩, give_mem (by simp only [← SepProp.sepConj_assoc] at hm; exact hm)⟩
  · have hsh : (x.LR.getD 3 0#64 ||| x.LR.getD 5 0#64 ||| x.LR.getD 7 0#64) >>> 16 = 0#64 := by assumption
    rw [hw3, hw5, hw7] at hsh
    obtain ⟨a1, a2, a3⟩ := or3_lt hsh
    obtain ⟨c1, c2, c3⟩ := counts64 hin
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2, Nat.mod_eq_of_lt c3] at a1 a2 a3
    have hacc' : buildC.acc x t.noMem := by
      simp only [buildC, MachineData.noMem]; rw [← h14, ← hdi]; exact ⟨hDA, hNM, hLR, hOW, hIW, hLW, hUW⟩
    xcut (.sum 0)
    · refine ⟨⟨by simp only [hsp], hdi, h14, h15, hdf, hkept, hsp ▸ hal, hsp ▸ hstk, hin, hacc', a1, a2, a3⟩,
        Nat.zero_le _, by simp [rulesBefore], ?_, ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      · show x.LR.getD 6 0#64 = _; rw [hw6]
      · show (x.LR.getD 7 0#64).toNat = _; rw [hw7, BitVec.toNat_ofNat, Nat.mod_eq_of_lt c3]; rfl
    · rw [hsp, hbx, hbp, h12, h13] at hm
      simp only [Fr, buildC, DeclCells, IdCells, Bufs]
      rw [← h14, ← hdi]
      xsep hm
    · show 2 ^ 60 + (x.rcs.length - 0) < 2 ^ 64; omega

/-- **`pa_ind_build`, the code blocks.** Placed anywhere, with `pa_lps` and `pa_push` meeting their contracts. -/
theorem pa_ind_build_meets_code {k : Nat} (hk : XInfixAt code k)
    (hlps : PaLps.lpsC.Meets 0 (Kraken.Labels.label! "pa_lps"))
    (hpush : PaPush.pushC.Meets 0 (Kraken.Labels.label! "pa_push")) :
    buildC.Meets 48 (Kraken.Labels.label! "pa_ind_build") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun
      | .entry => r_entry hk x R ra t
      | .sum j => r_sum hk x R ra t j
      | .ty i ws tp => r_ty hk hlps x R ra t i ws tp
      | .ct i ws tp => r_ct hk hlps x R ra t i ws tp
      | .rc j ws tp => r_rc hk hlps x R ra t j ws tp
      | .ru j l q ws tp => r_ru hk x R ra t j l q ws tp
      | .decl ws tp => r_decl hk hlps x R ra t ws tp
      | .push ws tp => r_push hk hpush x R ra t ws tp)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, hal, hargs, hacc,
      hstk⟩ hmem

/-- **`pa_ind_build`, the pinned text.** The code the reader reads from the pinned text of `pa_ind_build`, placed anywhere in any host program, meets `buildC`, given `pa_lps` and `pa_push`. -/
theorem pa_ind_build_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Pa1.fn.pa_ind_build k)
    (hlps : PaLps.lpsC.Meets 0 (Kraken.Labels.label! "pa_lps"))
    (hpush : PaPush.pushC.Meets 0 (Kraken.Labels.label! "pa_push")) :
    buildC.Meets 48 (Kraken.Labels.label! "pa_ind_build") :=
  pa_ind_build_meets_code (code_eq_text ▸ hk) hlps hpush

end ConLecheX86.Prove.F1.PaIndBuild
