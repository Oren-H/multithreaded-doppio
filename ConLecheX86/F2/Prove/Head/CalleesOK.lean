import ConLecheX86.F2.Prove.Head.RegStated
import ConLecheX86.F2.Prove.Head.Fns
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

variable [XHost] {W : KView} {K : EnvV → Nat → Bool → KnotH} {lr : EnvV → Handle → Handle → Array Handle → RM Handle} {ask : Handle → RM Bool}
  {wm : WMem (KView.withEnv W)} {n : Nat} {y : KArgs (KView.withEnv W) RunA}

/-- **The callees of R4 and R7.** -/
theorem callees_ok (hlr : LrOK (LvS y.fe) (lr y.fe)) (hkv : Pj.KvLaw W)
    (force : ∀ m, (forceC GdS LvS lr (KView.withEnv W) wm m).Meets 0 (Kraken.Labels.label! "wm_force"))
    (nat2 : (Loop.natTwoC (KView.withEnv W) K 0 n).Meets 0 (Kraken.Labels.label! "reduce_nat2"))
    (iota : (wmIotaC W K n).Meets 0 (Kraken.Labels.label! "wm_iota")) (iotaRec : (iotaRecC W K n).Meets 0 (Kraken.Labels.label! "iota_rec"))
    (get : (getQC (KView.withEnv W) (fun fe e => probeU fe e .whnf) 72).Meets 0 (Kraken.Labels.label! "kr_x_get")) :
    Callees W K (wmC lr ask) lr wm n y where
  force := force
  forceF := fun _ _ => rfl
  forceOK := fun {A i σ v σ'} hr {lo bt hi X} hwf hA hs => (all_specF2 (relOK_safe y.fe) hlr).1 A i σ v σ' hr hi X hwf hA hs
  nat2 := nat2
  numOp := fun _ h h' => numH_op h h'
  iota := iota
  iotaF := fun _ _ _ _ _ _ _ _ _ => rfl
  iotaRec := iotaRec
  iotaRecF := fun _ _ _ _ _ _ _ _ _ => rfl
  get := get
  num := fun hr hn => num_ok W hr hn
  kept := keptVal_ok hkv
  recs := recLive_ok W

end ConLecheX86.F2.Prove.Head
