import ConLecheX86.F2.Prove.F7.ProjFieldArgs
import ConLecheX86.F2.Prove.F7.ProjFieldRun
import ConLecheX86.F2.Prove.F7.ProjFieldText
import ConLecheX86.F2.Prove.F7.ProjFieldHead

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.ProjField
open_if_ns ConLecheX86.Prove

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **`proj_field` meets its contract** at every rank at which `whnf_core`, `defeq` and `proj_field_of` meet theirs, `proj_field_def` meeting its own, whatever code calls it. -/
theorem field_meets (hdefn : ∀ m, (ProjFieldHead.defC V m).Meets 0 (Kraken.Labels.label! "proj_field_def")) (na nf : Nat) : FieldMeets V K code na nf := by
  intro k hk n hna hnf hma hfo hwc hdq x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨h14, h15, hregs, hrep, hφn, hφt, hlim, hneed⟩ := hargs
  obtain ⟨hka, -, harea⟩ := hacc
  obtain ⟨hdi, hsi, hdx, hcx, hla, hlb, hlam⟩ := hregs
  obtain ⟨ha, as, hfa, -, haa, hlas⟩ := spine_of_live hrep.1.wf x.a.a hla
  obtain ⟨hb, bs, hfb, -, hab, hlbs⟩ := spine_of_live hrep.1.wf x.a.b hlb
  have hSp : Spines V x ha hb as bs := ⟨hfa, haa, hlas, hfb, hab, hlbs⟩
  refine (cuts V K n x ha hb as bs R ra t).runs_label (fun
    | .entry => r_entry V K hk n x ha hb as bs R ra t
    | .peel m v => r_peel V K hk n x ha hb as bs R ra t m v
    | .value m v => r_value V K hk n x ha hb as bs R ra t hSp hla hlb m v
    | .count q j a b => r_count V K hk n x ha hb as bs R ra t hSp hla q j a b
    | .heads q j a b => r_heads V K hk n x ha hb as bs R ra t hSp hla hlb q j a b
    | .other => r_other V K hk n x ha hb as bs R ra t
    | .args q g r a b => r_args V K hk n x ha hb as bs R ra t q g r a b
    | .argeq q g r a b p1 q1 u w => r_argeq V K hk n x ha hb as bs R ra t hSp q g r a b p1 q1 u w
    | .fld q g f g0 => r_fld V K hk n x ha hb as bs R ra t hdefn hnf hfo q g f g0
    | .one q g f wf => r_one V K hk n x ha hb as bs R ra t q g f wf
    | .two q g w w' => r_two V K hk n x ha hb as bs R ra t q g w w'
    | .make q g i p1 q1 => r_make V K hk n x ha hb as bs R ra t hSp hna hma hwc hdq q g i p1 q1
    | .stuck q g => r_stuck V K hk n x ha hb as bs R ra t q g
    | .ask q g i => r_ask V K hk n x ha hb as bs R ra t hSp hdq q g i
    | .askn q g i => r_askn V K hk n x ha hb as bs R ra t q g i
    | .yes q g => r_yes V K hk n x ha hb as bs R ra t q g
    | .old q g => r_old V K hk n x ha hb as bs R ra t q g
    | .ret q g v => r_ret V K hk n x ha hb as bs R ra t q g v) .entry rfl
    ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, h14, h15, ⟨hdi, hsi, hdx⟩, hrep, hφn, hφt, hlim, hka, harea⟩, hcx, hlam⟩ ?_
  simp only [fieldC, rmC, BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  exact hmem

/-- **`proj_field` at the text**: the file's code, placed anywhere, meets the contract from the contracts of `st_mk_app`, `st_mk_proj`, `whnf_core` and `defeq`. -/
theorem proj_field_meets (W : KView) (nm na nf : Nat) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.proj_field k) (n : Nat) (hnm : nm + 32 ≤ nf)
    (hna : na + 232 ≤ cStackSlack) (hnf : nf + 232 ≤ cStackSlack)
    (hmp : (mkProjK (KView.withEnv W) nm).Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (hma : (mkAppK (KView.withEnv W) na).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hwc : (whnfCoreC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf_core"))
    (hdq : (defeqC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "defeq")) :
    (fieldC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "proj_field") := by
  rw [code_eq_text] at hk
  exact field_meets (KView.withEnv W) K (ProjFieldHead.def_meets W hk.append_right) na nf hk.append_left.append_left n hna hnf hma
    (ProjFieldOf.fieldOf_meets K W nm nf hk.append_left.append_right n hnm hmp hwc) hwc hdq

end ConLecheX86.F2.Prove.F7.ProjField
