import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.F9.LpEntry
import ConLecheX86.F2.Prove.F9.LpScan
import ConLecheX86.F2.Prove.F9.LpCompound
import ConLecheX86.F2.Prove.F9.LpLoop
import ConLecheX86.F2.Prove.F9.LpMark
import ConLecheX86.F2.Prove.F9.LpM3
import ConLecheX86.F2.Prove.F9.LpSet2
import ConLecheX86.F2.Prove.F9.LpSet2Text

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.F9.LpCode

namespace ConLecheX86.F2.Prove.F9.Lp
open_if_ns ConLecheX86.Prove.F9.Lp

variable [XHost]

/-- `lp_go`'s contract below `m` holds below `m' ≤ m`. -/
theorem lpGoB_mono {ans : Handle → Option Bool} {m m' : Nat} {e : Int64}
    (h : (lpGoQ ans fun y _ => y.h < m).Meets 0 e) (hm : m' ≤ m) : (lpGoQ ans fun y _ => y.h < m').Meets 0 e := by
  intro x R ra t hcall hargs hacc hstk
  exact h x R ra t hcall ⟨hargs.1, Nat.lt_of_lt_of_le hargs.2 hm⟩ hacc hstk

/-- `lp_go_set`'s contract below `m` holds below `m' ≤ m`. -/
theorem lpGoSB_mono {ans : Handle → Option Bool} {m m' : Nat} {e : Int64}
    (h : (lpGoSetQ ans fun y => y.h < m).Meets 0 e) (hm : m' ≤ m) : (lpGoSetQ ans fun y => y.h < m').Meets 0 e := by
  intro x R ra t hcall hargs hacc hstk
  exact h x R ra t hcall ⟨hargs.1, hargs.2.1, Nat.lt_of_lt_of_le hargs.2.2 hm⟩ hacc hstk

/-- `lp_go`'s contract for all handles from the contract below every bound. -/
theorem lpGoC_of_below {ans : Handle → Option Bool} {e : Int64} (h : ∀ n, (lpGoQ ans fun y _ => y.h < n).Meets 0 e) :
    (lpGoC ans).Meets 0 e := by
  intro x R ra t hcall hargs hacc hstk
  exact h (x.h + 1) x R ra t hcall ⟨hargs.1, Nat.lt_succ_self _⟩ hacc hstk

/-- **Every region of `gcuts`**, for a ghost whose calls (on handles below `x.h`) meet `lp_go`'s and `lp_go_set`'s
contracts below `x.h`. -/
theorem lp_regions {k : Nat} (hk : XInfixAt codeGo k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp)
    (ra : Int64) (t : MachineData)
    (hb : (lpGoQ ans fun y _ => y.h < x.h).Meets 0 (Kraken.Labels.label! "lp_go"))
    (hbs : (lpGoSetQ ans fun y => y.h < x.h).Meets 0 (Kraken.Labels.label! "lp_go_set")) :
    ∀ i, (gcuts ans x R ra t).Region ((lpGoC ans).Outcome 0 x R ra t) i
  | .entry => r_entry hk ans x R ra t
  | .t1 => r_t1 hk ans x R ra t
  | .scan nm i => r_scan hk ans x R ra t nm i
  | .compound v => r_compound hk ans x R ra t v
  | .miss v => r_miss hk ans x hb R ra t v
  | .second v aws => r_second hk ans x hb R ra t v aws
  | .mark v aws => r_mark hk ans x R ra t v aws
  | .lloop us j aws => r_lloop hk ans x hb R ra t us j aws
  | .c3 v => r_c3 hk ans x R ra t v
  | .m3 v => r_m3 hk ans x hbs R ra t v
  | .k1 v aws => r_k1 hk ans x hbs R ra t v aws

/-- **`lp_go` and `lp_go_set` below every bound** (the induction on the bound). -/
theorem lp_go_below {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.all_lparams_defined k)
    (ans : Handle → Option Bool) :
    ∀ n, (lpGoQ ans fun y _ => y.h < n).Meets 0 (Kraken.Labels.label! "lp_go") ∧
      (lpGoSetQ ans fun y => y.h < n).Meets 0 (Kraken.Labels.label! "lp_go_set") := by
  have hkG : XInfixAt codeGo (k + ConLecheX86.Hand.Prove.Lpu2.TopCode.codeTop.length) := by
    rw [code_eq_text] at hk; exact hk.append_left.append_left.append_right
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro x R ra t _ hargs
      exact absurd hargs.2 (Nat.not_lt_zero _)
    · intro x R ra t _ hargs
      exact absurd hargs.2.2 (Nat.not_lt_zero _)
  | succ n ih =>
    have hreg : ∀ (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData), x.h < n + 1 →
        ∀ i, (gcuts ans x R ra t).Region ((lpGoC ans).Outcome 0 x R ra t) i := fun x R ra t hx =>
      lp_regions hkG ans x R ra t (lpGoB_mono ih.1 (Nat.le_of_lt_succ hx)) (lpGoSB_mono ih.2 (Nat.le_of_lt_succ hx))
    refine ⟨?_, ?_⟩
    · intro x R ra t hcall hargs hacc hstk
      have hmem := sysv_call_heap (by omega) hcall
      obtain ⟨hal, hdf, _⟩ := hcall
      exact (gcuts ans x R ra t).runs_label (hreg x R ra t hargs.2) .entry rfl
        ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs.1, hacc, hal, hstk.ret (by decide)⟩ hmem
    · refine lp_go_set_meets_f2 hk ans _ ?_ ?_
      ·
        intro x R ra t hcall hargs hacc hstk
        have hmem := sysv_call_heap (by omega) hcall
        obtain ⟨hal, hdf, _⟩ := hcall
        obtain ⟨hba, ⟨hlp, hrax, hlim⟩, hx⟩ := hargs
        exact (gcuts ans x R ra t).runs_label (hreg x R ra t hx) .t1 rfl
          ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩,
            ⟨hba, hacc, hal, hlim, hstk.ret (by decide)⟩, hlp, hrax⟩ hmem
      ·
        intro x R ra t hcall hargs hacc hstk
        have hmem := sysv_call_heap (by omega) hcall
        obtain ⟨hal, hdf, _⟩ := hcall
        obtain ⟨hba, ⟨hlp, hrax, hlim⟩, htag, hx⟩ := hargs
        have hba0 := hba
        obtain ⟨-, -, -, -, -, -, har, ⟨v, hv, -⟩, -⟩ := hba0
        have htag8 : BitVec.setWidth 8 t.regs.rax.toBitVec = BitVec.ofNat 8 (tagOf v) := by
          rw [hrax, BitVec.setWidth_setWidth_of_le _ (by decide)]; exact rd_tag2 har hv
        have hc3 : Compound3 v := by
          rcases htag with h | h | h
          · exact compound3_of_tag (tag_eq (htag8.symm.trans h) (by decide)) (by decide)
          · exact compound3_of_tag (tag_eq (htag8.symm.trans h) (by decide)) (by decide)
          · exact compound3_of_tag (tag_eq (htag8.symm.trans h) (by decide)) (by decide)
        exact (gcuts ans x R ra t).runs_label (hreg x R ra t hx) (.c3 v) rfl
          ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩,
            ⟨hba, hacc, hal, hlim, hstk.ret (by decide)⟩, hv, hc3, hlp⟩ hmem

end ConLecheX86.F2.Prove.F9.Lp
