import ConLecheX86.F2.Prove.Head.RegStated
import ConLecheX86.F2.Prove.Head.Fns
import ConLecheX86.F2.Prove.Head.IotaFire
import ConLecheX86.F2.Prove.Head.Named

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.WmIota (WmI wmIotaC)

namespace ConLecheX86.F2.Prove.Head

/-- The iota step's answer has one form. -/
theorem iotaAns_eq : iotaAns = ansOf := by funext v; cases v <;> rfl

variable [XHost] {W : KView} {K : EnvV → Nat → Bool → KnotH} {lr : EnvV → Handle → Handle → Array Handle → RM Handle} {ask : Handle → RM Bool}
  {wm : WMem (KView.withEnv W)} {n : Nat} {y : KArgs (KView.withEnv W) RunA}

/-- **The callees of R4 and R7.** -/
theorem callees_ok (hlr : LrOK (LvS y.fe) (lr y.fe)) (hK : ConLecheX86.Prove.F11.ExtKeep.Knot.KnotKeepsX (K y.fe n y.e)) (hkv : Pj.KvLaw W)
    (force : ∀ m, (forceC GdS LvS lr (KView.withEnv W) wm m).Meets 0 (Kraken.Labels.label! "wm_force"))
    (nat2 : (Loop.natTwoC (KView.withEnv W) K 0 n).Meets 0 (Kraken.Labels.label! "reduce_nat2"))
    (iota : (wmIotaC W K n).Meets 0 (Kraken.Labels.label! "wm_iota")) (iotaRec : (iotaRecC W K n).Meets 0 (Kraken.Labels.label! "iota_rec")) :
    Callees W K (wmC lr ask) lr wm n y where
  force := force
  forceF := fun _ _ => rfl
  forceOK := fun {A i σ v σ'} hr {lo bt hi X} hwf hA hs => (all_specF2 (relOK_safe y.fe) hlr).1 A i σ v σ' hr hi X hwf hA hs
  nat2 := nat2
  numOp := fun _ h h' => numH_op h h'
  iota := iota
  iotaF := fun d c us cv mI rP isK rules m => by
    show (do pure (iotaAns (← ConLecheX86.F2.Prove.F7.WmIota.wmIotaHF2 y.fe y.e (K y.fe n y.e) d c us cv mI isK rules m)) : RM IotaAns) = _
    rw [iotaAns_eq]
  iotaFire := fun {d c us ci m σ σ' body major nf} hr hwf hwf' hl => by
    cases ci with
    | recInfo cv mI rP isK rules =>
      have hr' : (ConLecheX86.F2.Prove.F7.WmIota.wmIotaHF2 y.fe y.e (K y.fe n y.e) d c us cv mI isK rules m >>= fun v => pure (iotaAns v)) σ = .ok (.fire body major nf, σ') := hr
      obtain ⟨v, τ, h1, h2⟩ := ConLecheX86.F2.Prove.F7.WmIota.RM_bind_inv hr'
      cases v with
      | no => cases h2
      | ask => cases h2
      | fire b mj f => cases h2; exact iotaFire_ok hK h1 hwf hwf' hl
    | _ => cases hr
  iotaRec := iotaRec
  iotaRecF := fun _ _ _ _ _ _ _ _ _ => rfl
  num := fun hr hn => num_ok W hr hn
  kept := keptVal_ok hkv
  recs := recLive_ok W

end ConLecheX86.F2.Prove.Head
