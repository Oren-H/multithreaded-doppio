import ConLecheX86.Prove.F11.G4.P4BlockSpec
import ConLecheX86.Prove.F11.Nest.EFormX

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P4

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Dread (readOut)

variable [XHost] (T : TierI)

def cbcOutE (E : ConLecheX86.Prove.Env.EnvImg) (x : CbA) (v : ClassRead × List TargetMajor) (s : MachineData)
    (rt rt' : BitVec 64) : SepProp :=
  ∃∗ RD : BitVec 64, ∃∗ q1 : BitVec 64, ∃∗ K : BitVec 64, ∃∗ q2 : BitVec 64, ∃∗ O : BitVec 64,
  ∃∗ keys : List ClassKey, ∃∗ kw : List (BitVec 64), ∃∗ tms : List (List (BitVec 64)),
    ⌜s.regs.rax.toBitVec = RD ∧ s.regs.rdx.toBitVec = O ∧ rt.toNat ≤ RD.toNat ∧ RD.toNat + 32 ≤ q1.toNat ∧
      q1.toNat ≤ K.toNat ∧ K.toNat + 24 * keys.length ≤ q2.toNat ∧ q2.toNat ≤ O.toNat ∧
      keys.map (·.ind) = (ClassRead.classes v.1.slots).map (·.ind) ∧
      keys.map (·.lvls) = (ClassRead.classes v.1.slots).map (·.lvls) ∧
      keys.map (·.ds.length) = (ClassRead.classes v.1.slots).map (·.ds.length) ∧
      KeysOK keys kw ∧ tms.length = keys.length ∧ v.2.length = keys.length ∧
      O.toNat + 64 * keys.length ≤ rt'.toNat⌝ ∗
    (memRegion rt (RD.toNat - rt.toNat) ∗ readOut RD (some v.1) (RD + 32#64) q1 ∗ ((RD + 24#64) ↦₆₄ O) ∗
      memRegion q1 (K.toNat - q1.toNat) ∗ (K ↦₆₄* kw) ∗
      keySegs kw keys (K + BitVec.ofNat 64 (24 * keys.length)) q2 ∗ memRegion q2 (O.toNat - q2.toNat) ∗
      pointsToWords64 O tms.flatten ∗
      majSegs (x.mj E K keys kw O) v.2 tms (O + BitVec.ofNat 64 (64 * keys.length)) rt')

/-- `cbcOutE E` gives `cbcOut`: the image `E` is the witness of `cbcOut`'s `∃∗ E`. -/
theorem cbcOutE_cbcOut (E : ConLecheX86.Prove.Env.EnvImg) (x : CbA) (v : ClassRead × List TargetMajor)
    (s : MachineData) (rt rt' : BitVec 64) : cbcOutE E x v s rt rt' ⊢ cbcOut x v s rt rt' := by
  unfold cbcOutE cbcOut
  refine sepExists_elim fun RD => sepExists_elim fun q1 => sepExists_elim fun K => sepExists_elim fun q2 =>
    sepExists_elim fun O => sepExists_elim fun keys => sepExists_elim fun kw => sepExists_elim fun tms => ?_
  exact Entails.sepExists_right RD (Entails.sepExists_right q1 (Entails.sepExists_right K
    (Entails.sepExists_right q2 (Entails.sepExists_right O (Entails.sepExists_right keys
      (Entails.sepExists_right kw (Entails.sepExists_right tms (Entails.sepExists_right E (fun _ h => h)))))))))

end ConLecheX86.Prove.F11.G4.P4
