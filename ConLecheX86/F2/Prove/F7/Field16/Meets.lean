import ConLecheX86.F2.Prove.F7.Field16.Entry
import ConLecheX86.F2.Prove.F7.Field16.Make
import ConLecheX86.F2.Prove.F7.Field16.Args
import ConLecheX86.F2.Prove.F7.Field16.Row
import ConLecheX86.F2.Prove.F7.Field16.Head
import ConLecheX86.F2.Prove.F7.Field16.Stable
import ConLecheX86.F2.Prove.F7.Field16.Text

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.ProjField16
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.ProjField
open ConLecheX86.F2.Prove.F7.Mask (MaskMeets)

variable [XHost] (K : EnvV → Nat → Bool → KnotH)

/-- **`proj_field` meets its contract** at rank `n`, where `whnf_core` and `defeq` meet theirs at that rank, and `st_mk_app`, `st_mk_proj`, `proj_mask` and `proj_field_def` their own,
whatever code calls it. -/
theorem field_meets (W : KView) {nm na nk : Nat} (hnm : nm + 48 ≤ cStackSlack) (hna : na + 184 ≤ cStackSlack) (hnk : nk + 56 ≤ cStackSlack)
    (hdefn : ∀ (ri rd : UInt64) (m : Nat), (ProjFieldHead16.defC (KView.withEnv W) ri rd m).Meets 0 (Kraken.Labels.label! "proj_field_def"))
    (hmk : MaskMeets (KView.withEnv W) nk) (hmp : (mkProjK (KView.withEnv W) nm).Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (hma : (mkAppK (KView.withEnv W) na).Meets 0 (Kraken.Labels.label! "st_mk_app")) {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (hwc : (whnfCoreC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf_core")) (hdq : (defeqC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "defeq")) :
    (fieldC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "proj_field") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨h14, h15, hregs, hrep, hφn, hφt, hlim, hneed⟩ := hargs
  obtain ⟨hka, -, harea⟩ := hacc
  obtain ⟨hdi, hsi, hdx, hcx, hla, hlb, hlam⟩ := hregs
  have hwf := hrep.1.wf
  obtain ⟨ha, as, hfa, -, haa, hlas⟩ := spine_of_live hwf x.a.a hla
  obtain ⟨hb, bs, hfb, -, hab, hlbs⟩ := spine_of_live hwf x.a.b hlb
  have hSp : Spines (KView.withEnv W) x ha hb as bs := ⟨hfa, haa, hlas, hfb, hab, hlbs⟩
  refine (cutsF (KView.withEnv W) K n x ha hb as bs R ra t).runs_label (fun
    | .entry => r_entry (KView.withEnv W) K hk n x ha hb as bs R ra t
    | .peel m v => r_peel (KView.withEnv W) K hk n x ha hb as bs R ra t m v
    | .value m v => r_value (KView.withEnv W) K hk n x ha hb as bs R ra t hSp hla hlb m v
    | .count q j a b => r_count (KView.withEnv W) K hk n x ha hb as bs R ra t hSp hla q j a b
    | .heads q j a b => r_heads (KView.withEnv W) K hk n x ha hb as bs R ra t hSp hla hlb q j a b
    | .other => r_other (KView.withEnv W) K hk n x ha hb as bs R ra t
    | .args q g r a b => r_args (KView.withEnv W) K hk n x ha hb as bs R ra t hSp (def_stable W) hdefn hnm hmp hwc q g r a b
    | .one q g f => r_one (KView.withEnv W) K hk n x ha hb as bs R ra t hnm hmp hwc q g f
    | .mask q g w => r_mask K hk n ha hb as bs R ra t W x hnk hmk q g w
    | .bit q g w r => r_bit (KView.withEnv W) K hk n x ha hb as bs R ra t q g w r hla hlb haa hab hwf
    | .bitw q g w j i a b r => r_bitw (KView.withEnv W) K hk n x ha hb as bs R ra t hwf q g w j i a b r
    | .bitat q g w j a b r => r_bitat (KView.withEnv W) K hk n x ha hb as bs R ra t hdq hwf q g w j a b r
    | .two q g w w' => r_two (KView.withEnv W) K hk n x ha hb as bs R ra t hla hlb haa hab hwf q g w w'
    | .fill q g w w' r a b => r_fill (KView.withEnv W) K hk n x ha hb as bs R ra t hwf q g w w' r a b
    | .make q g i p1 q1 => r_make (KView.withEnv W) K hk n x ha hb as bs R ra t harea hlas hlbs hna hma hwc hdq q g i p1 q1
    | .stuck q g => r_stuck (KView.withEnv W) K hk n x ha hb as bs R ra t q g
    | .ask q g i => r_ask (KView.withEnv W) K hk n x ha hb as bs R ra t hla hlb haa hab hwf q g i
    | .askw q g j i a b => r_askw (KView.withEnv W) K hk n x ha hb as bs R ra t hwf q g j i a b
    | .askat q g j a b => r_askat (KView.withEnv W) K hk n x ha hb as bs R ra t hdq hwf q g j a b
    | .askn q g i => r_askn (KView.withEnv W) K hk n x ha hb as bs R ra t q g i
    | .yes q g => r_yes (KView.withEnv W) K hk n x ha hb as bs R ra t q g
    | .old q g => r_old (KView.withEnv W) K hk n x ha hb as bs R ra t q g
    | .ret q g v => r_ret (KView.withEnv W) K hk n x ha hb as bs R ra t q g v) .entry rfl
    ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, h14, h15, ⟨hdi, hsi, hdx⟩, hrep, hφn, hφt, hlim, hka, harea⟩, hcx, hlam⟩ ?_
  simp only [fieldC, rmC, BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  exact hmem

/-- **`proj_field` at the text**: the file's code, placed anywhere, meets the contract from the contracts of `st_mk_app`, `st_mk_proj`, `proj_mask`, `whnf_core` and `defeq`. -/
theorem proj_field_meets (W : KView) (nm na nk : Nat) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.proj_field k) (n : Nat) (hnm : nm + 48 ≤ cStackSlack)
    (hna : na + 184 ≤ cStackSlack) (hnk : nk + 56 ≤ cStackSlack) (hmk : MaskMeets (KView.withEnv W) nk)
    (hmp : (mkProjK (KView.withEnv W) nm).Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (hma : (mkAppK (KView.withEnv W) na).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hwc : (whnfCoreC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf_core"))
    (hdq : (defeqC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "defeq")) :
    (fieldC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "proj_field") := by
  rw [code_eq_text] at hk
  exact field_meets K W hnm hna hnk (ProjFieldHead16.def_meets W hk.append_right) hmk hmp hma hk.append_left n hwc hdq

end ConLecheX86.F2.Prove.F7.ProjField16
