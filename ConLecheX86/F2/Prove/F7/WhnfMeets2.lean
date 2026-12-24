import ConLecheX86.F2.Prove.F7.WhnfEntry2
import ConLecheX86.F2.Prove.F7.WhnfWc2
import ConLecheX86.F2.Prove.F7.WhnfLoop2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.F2.Prove.F7.Whnf
open_if_ns ConLecheX86.Prove.F7.Whnf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open_if_ns ConLecheX86.F2.Prove.F7

variable (V : KView) (K : EnvV → Nat → Bool → KnotH) [XHost]

/-- **`whnf` meets its contract at rank `n`** on every host that holds its code, at every placement `k`, from the
family below `n` (`whnf_core` at rank `n - 1`), `reduce_nat` and `whnf_core_ua` at rank `n - 1` (from the family
below `n`), and `kr_x_get`, `kr_x_put` at `fuelTop`, when the knot's whnf slot at every level `f + 1` is the memo
slot around M3c's loop over level `f` (`hK`; the model's knot: `today_slot`). -/
theorem whnf_meets_code {k : Nat} (hk : XInfixAt code k) (hRn : ConLecheX86.F2.Prove.F7.ReduceNat.RnView V) (probeW : EnvV → Bool → Handle → RM (Option Handle))
    (putW : EnvV → Bool → BitVec 64 → Handle → Handle → RM Unit)
    (run : EnvV → Bool → KnotH → Nat → Handle → RM (Option (Handle × Bool)))
    (hK : ∀ fe f e d i, (K fe (f + 1) e).whnf d i =
      ConLecheX86.Prove.F7.Whnf.slotW (probeW fe e) (putW fe e) (bodyR (run fe e (K fe f e) d) (K fe f e) fe d) i)
    (hasks : AsksView V) (hcnt : ∀ fe e i σ r σ', probeW fe e i σ = .ok (r, σ') → σ'.hm.w.deepSeen = σ.hm.w.deepSeen)
    {ng nw np nr nua : Nat} (hng : ng + 48 ≤ cStackSlack) (hnw : nw + 48 ≤ cStackSlack) (hnp : np + 48 ≤ cStackSlack)
    (hnr : nr + 48 ≤ cStackSlack) (hnua : nua + 48 ≤ cStackSlack)
    (hget : (getC V probeW ng).Meets 0 (Kraken.Labels.label! "kr_x_get"))
    (hrun : ∀ f, KnotBelow V K (f + 1) → (runC V (fun fe e => run fe e (K fe f e)) nw f).Meets 0 (Kraken.Labels.label! "wm_run"))
    (hput : (putWC V putW np).Meets 0 (Kraken.Labels.label! "kr_x_put_w"))
    (hrn : ∀ f, KnotBelow V K (f + 1) → (rnC V K nr f).Meets 0 (Kraken.Labels.label! "reduce_nat"))
    (hua : ∀ f, KnotBelow V K (f + 1) →
      (ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC V K nua f).Meets 0 (Kraken.Labels.label! "whnf_core_ua"))
    (n : Nat) (hbelow : KnotBelow V K n) :
    (whnfC V K n).Meets 0 (Kraken.Labels.label! "whnf") := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts V K probeW (fun fe e => putW fe e y.σ.hm.w.deepSeen) n y R ra t).runs_label
    (fun
      | .entry => r_entry V K hk probeW putW run hK n y R ra t
      | .full => r_full V K hk probeW putW run hK hasks hcnt hng hnw hget hrun n hbelow y R ra t
      | .loop f σc xc φc mf cur => r_loop V K hk probeW (fun fe e => putW fe e y.σ.hm.w.deepSeen) n hbelow y R ra t f σc xc φc mf cur
      | .wc f σc cur mf σ1 x1 φ1 v1 => r_wc V K hk hRn probeW (fun fe e => putW fe e y.σ.hm.w.deepSeen) n y R ra t f σc cur mf σ1 x1 φ1 v1
      | .rn f σc cur mf σ1 x1 φ1 v1 => r_rn V K hk probeW (fun fe e => putW fe e y.σ.hm.w.deepSeen) hnr hrn n hbelow y R ra t f σc cur mf σ1 x1 φ1 v1
      | .unf f σc cur mf σ1 v1 σ2 x2 φ2 =>
          r_unf V K hk probeW (fun fe e => putW fe e y.σ.hm.w.deepSeen) hnua hua n hbelow y R ra t f σc cur mf σ1 v1 σ2 x2 φ2
      | .put σp xp φp v => r_put V K hk probeW putW hnp hput n y R ra t σp xp φp v)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc,
      hstk.ret (by lia)⟩ hmem

end ConLecheX86.F2.Prove.F7.Whnf
