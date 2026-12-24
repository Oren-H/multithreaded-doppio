import ConLecheX86.F2.Prove.F7.Infer.LetNestLoop
import ConLecheX86.F2.Prove.F7.Infer.LetNestCount
import ConLecheX86.F2.Prove.F7.Infer.LetNestCounted
import ConLecheX86.F2.Prove.F7.Infer.LetNestLeaf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLeche.Cached (peelFuel)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.LetNest
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer ConLecheX86.F2.Prove.F7.Infer.Body

section
variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **`infer_body__lets`**: the count starts at the outermost let's body. -/
theorem r_lets {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b : Handle)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) :
    (cuts L W K n y R ra t ty v b).Region ((bodyC L W K n).Outcome 0 y R ra t) (.lets σc xc φc) := by
  xenter hk
  obtain ⟨hsp, ⟨hdf, hkept, h14, h15, h12, hent, hf, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, hbx, hcx, hmod⟩ := hpre
  obtain ⟨-, -, -, -, hvl, hbl⟩ := ConLecheX86.Prove.F7.Infer.Body.LetIO.let_kids hrep.1.wf (hX.viewE? hview)
  xrun hk
  xcut (.count σc xc φc 1 b)
  case pre =>
    exact ⟨⟨hsp, ⟨hdf, hkept, h14, h15, h12, hent, hf, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, hbx, rfl, hcx, hmod, Nat.le_refl 1,
      by omega, rfl, hbl⟩, hvl⟩
  case mem => exact hm

/-- **The nest of lets, whole.** -/
theorem lets_goal {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n) {nir : Nat} (hnir : nir + 512 ≤ cStackSlack)
    (hir : (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nir).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    {nrc : Nat} (hnrc : nrc + 512 ≤ cStackSlack)
    (hrc : (instRevRangeCK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nrc).Meets 0 (Kraken.Labels.label! "inst_rev_range_c"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (hret : RetGoal L W K n y R ra t) : ∀ ty v b, LetIO.LetsGoal L W K n y R ra t ty v b := by
  intro ty v b σ x φ s hpre m hm
  exact (cuts L W K n y R ra t ty v b).runs_label
    (fun | .lets σc xc φc => r_lets L W K hk n y R ra t ty v b σc xc φc
         | .count σc xc φc cnt tc => r_count L W K hk n y R ra t ty v b σc xc φc cnt tc
         | .counted σc xc φc nm tc => r_counted L W K hk n y R ra t ty v b σc xc φc nm tc
         | .loop σc xc φc nm p tp vs gf w16 w8 => r_loop L W K hk n hnir hir hnrc hrc y R ra t ty v b σc xc φc nm p tp vs gf w16 w8
         | .leaf σc xc φc nm tp vs w16 w8 => r_leaf L W K hk n hKM hnir hir hnrc hrc y R ra t ty v b hret σc xc φc nm tp vs w16 w8
         | .tyPut σc xc φc nm p tp vs gf w16 w8 ty' v' b' tyo =>
           r_tyPut L W K hk n hKM hnir hir hnrc hrc y R ra t ty v b σc xc φc nm p tp vs gf w16 w8 ty' v' b' tyo
         | .valPut σc xc φc nm p tp vs gf w16 w8 ty' v' b' tyo vo =>
           r_valPut L W K hk n hKM y R ra t ty v b σc xc φc nm p tp vs gf w16 w8 ty' v' b' tyo vo)
    (.lets σ x φ) rfl hpre hm

end

end ConLecheX86.F2.Prove.F7.Infer.Body.LetNest
