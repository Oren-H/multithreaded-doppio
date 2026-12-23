import ConLecheX86.F2.Prove.F7.KnotRefine
import ConLecheX86.F2.Prove.F7.IotaBCallees
import ConLecheX86.F2.Prove.F7.DefeqArms

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.IotaB.DefeqListBridge

/-- The ghost record of the caller's form as the callee's. -/
def toL (x : ConLecheX86.Prove.F7.IotaB.PairA) : ConLecheX86.Prove.F7.Arm.LArgs :=
  { pa := x.pa, pb := x.pb, as := x.as, bs := x.bs, d := x.d }

theorem defeqListK_of_listC [XHost] {V : ConLecheX86.F2.Prove.F7.KView} {K : EnvV → Nat → Bool → KnotH} {n : Nat}
    (h : (ConLecheX86.F2.Prove.F7.Arm.listC V K n).Meets 0 (Kraken.Labels.label! "defeq_list")) :
    (ConLecheX86.F2.Prove.F7.IotaB.defeqListK V K n).Meets 0 (Kraken.Labels.label! "defeq_list") := by
  refine ConLecheX86.F2.Prove.F7.rmC_refine toL ?_ (fun _ => rfl) (fun _ hh => hh) (Nat.le_refl _) (fun _ _ _ => rfl)
    (fun _ _ _ hh => hh) h
  intro σ x t hr
  obtain ⟨hdi, hsi, hdx, hbl, hcx, ⟨_, _, hla, hpa⟩, ⟨_, _, _, hpb⟩⟩ := hr
  exact ⟨hdi, hsi, hdx, hcx, hbl, Nat.lt_of_lt_of_le hla (Nat.pow_le_pow_right (by omega) (by omega)), fun c hc => hpa c hc, fun c hc => hpb c hc⟩

end ConLecheX86.F2.Prove.F7.IotaB.DefeqListBridge
