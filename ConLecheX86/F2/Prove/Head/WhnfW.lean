import ConLecheX86.F2.Prove.Head.ProjC
import ConLecheX86.F2.Prove.Head.Slot14
import ConLecheX86.F2.Prove.F7.WhnfMeets2
import ConLecheX86.F2.Prove.F7.WhnfMeets2Text

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link.Head ConLeche
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

section

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns)

/-- **`wm_run` as `whnf` calls it**: no field is wanted. -/
theorem runC_of_wmRun {nr f : Nat} (h : (wmRunC L W K C nr f f).Meets 0 (Kraken.Labels.label! "wm_run")) :
    (Whnf.runC (KView.withEnv W) (fun fe e d t => wmRunHF2 L (wmPm C fe e (K fe f e) d) t) nr f).Meets 0 (Kraken.Labels.label! "wm_run") := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hl, hcl⟩, hrep, hn, htop, hlo, hneed⟩ := hargs
  let x : KArgs (KView.withEnv W) RunT := ⟨y.S, y.B, y.fe, y.x, y.σ, y.φ, y.e, y.lo, y.lim, ⟨⟨y.a.d, false, 0, 0, 0, f⟩, y.a.t⟩⟩
  refine h.use (x := x) hcall ⟨h14, h15, ⟨hdi, hsi, hdx, hl, hcl, fun hw => by cases hw⟩, hrep, hn, htop, hlo, hneed⟩ hacc hstk ?_
  intro st hout
  refine Eventually.done _ ?_
  rcases hout with ⟨hpc, ⟨hrsp, hdf, hsv, hm⟩, hk, hr⟩ | hend
  · refine Or.inl ⟨hpc, ⟨hrsp, hdf, hsv, ?_⟩, hk, hr⟩
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => SepProp.Satisfies.mono ?_ h) h) hm
    refine sepConj_mono_left ?_
    refine Entails.sepExists_elim fun v => Entails.sepExists_elim fun σ' => Entails.sepExists_elim fun x' => Entails.sepExists_elim fun φ' => ?_
    refine Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x' (Entails.sepExists_right φ' (sepConj_mono_left ?_))))
    intro h hh
    obtain ⟨hz, ⟨h1, h2, h3⟩, -⟩ := hh
    refine ⟨hz, h1, ?_, h3⟩
    rcases v with _ | ⟨r, b⟩
    · exact h2
    · exact h2
  · exact Or.inr hend

omit [XHost] in
theorem head_slot_run (dq : EnvV → Bool → KnotH → Nat → Handle → Handle → RM Bool) (fe : EnvV) (f : Nat) (e : Bool) (d : Nat) (i : Handle) :
    (headKnot L C dq fe (f + 1) e).whnf d i =
      ConLecheX86.Prove.F7.Whnf.slotH (probeU fe e .whnf) (putUMF2 L fe e .whnf)
        (Whnf.bodyR (fun t => wmRunHF2 L (wmPm C fe e (headKnot L C dq fe f e) d) t) (headKnot L C dq fe f e) fe d) i :=
  (head_whnf_slot L C dq fe f e d i).trans rfl

/-- **`whnf` (the text) meets the knot's contract at the knot that runs the head machine**, relative to `wm_run` at the ranks below, `kr_x_get`, `kr_x_put`,
`reduce_nat` and `whnf_core_ua`. -/
theorem whnf_meets_head (dq : EnvV → Bool → KnotH → Nat → Handle → Handle → RM Bool) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version26.fn.whnf k) (hRn : ReduceNat.RnView (KView.withEnv W))
    {ng nw np nr nua : Nat} (hng : ng + 48 ≤ ConLecheX86.Prove.F7.cStackSlack) (hnw : nw + 48 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hnp : np + 48 ≤ ConLecheX86.Prove.F7.cStackSlack) (hnr : nr + 48 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hnua : nua + 48 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hget : (Whnf.getC (KView.withEnv W) (fun fe e => probeU fe e .whnf) ng).Meets 0 (Kraken.Labels.label! "kr_x_get"))
    (hrun : ∀ f, KnotBelow (KView.withEnv W) (headKnot L C dq) (f + 1) →
      (wmRunC L W (headKnot L C dq) C nw f f).Meets 0 (Kraken.Labels.label! "wm_run"))
    (hput : (Whnf.putC (KView.withEnv W) (fun fe e => putUMF2 L fe e .whnf) np).Meets 0 (Kraken.Labels.label! "kr_x_put"))
    (hrn : ∀ f, KnotBelow (KView.withEnv W) (headKnot L C dq) (f + 1) →
      (Whnf.rnC (KView.withEnv W) (headKnot L C dq) nr f).Meets 0 (Kraken.Labels.label! "reduce_nat"))
    (hua : ∀ f, KnotBelow (KView.withEnv W) (headKnot L C dq) (f + 1) →
      (ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (KView.withEnv W) (headKnot L C dq) nua f).Meets 0 (Kraken.Labels.label! "whnf_core_ua"))
    (n : Nat) (hbelow : KnotBelow (KView.withEnv W) (headKnot L C dq) n) :
    (whnfC (KView.withEnv W) (headKnot L C dq) n).Meets 0 (Kraken.Labels.label! "whnf") :=
  Whnf.whnf_meets (KView.withEnv W) (headKnot L C dq) hk hRn (fun fe e => probeU fe e .whnf) (fun fe e => putUMF2 L fe e .whnf)
    (fun fe e k d t => wmRunHF2 L (wmPm C fe e k d) t) (head_slot_run L C dq) hng hnw hnp hnr hnua hget
    (fun f hb => runC_of_wmRun L W (headKnot L C dq) C (hrun f hb)) hput hrn hua n hbelow

end

end ConLecheX86.F2.Prove.Head
