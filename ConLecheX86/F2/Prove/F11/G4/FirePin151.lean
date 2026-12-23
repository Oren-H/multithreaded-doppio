import ConLecheX86.F2.Prove.F11.G4.FireBase151
import ConLecheX86.F2.Roots.ViewE2
import ConLecheX86.F2.Prove.F11.G4.FireLem151
import ConLecheX86.F2.Prove.F11.G4.FireLev151
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KFacts
import X86WP.Rules.AddrArith
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Env.Halves (join32)

namespace ConLecheX86.F2.Prove.F11.G4.AuxFire151
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4

variable (T : TierI) [XHost]

/-- **A local copy** of `ConLecheX86.Prove.F11.IGeom.trans`,
which this file does not import. -/
theorem igeom_trans {a b c : KImg T.V} (h1 : IGeom T a b) (h2 : IGeom T b c) : IGeom T a c :=
  ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1, T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

/-- The free bytes at the `j`-th pin's cell hold that cell and more (a pure `Nat` identity on the unfolded
`qOf` / `nbOf`). -/
theorem pin_split (L P j : Nat) (hj : j < P) :
    8 + 4 * (2 * ((L + 1) / 2) + 2 * ((P + 2) / 2)) - 4 * (2 + 2 * ((L + 1) / 2) + 1 + j) =
      4 + (8 + 4 * (2 * ((L + 1) / 2) + 2 * ((P + 2) / 2)) - 4 * (2 + 2 * ((L + 1) / 2) + 1 + j) - 4) := by
  have h1 : P + 1 ≤ 2 * ((P + 2) / 2) := by omega
  omega

theorem pin_fits (L P j : Nat) (hj : j < P) :
    4 * (2 + 2 * ((L + 1) / 2) + 1 + j) + 4 ≤ 8 + 4 * (2 * ((L + 1) / 2) + 2 * ((P + 2) / 2)) := by
  have h1 : P + 1 ≤ 2 * ((P + 2) / 2) := by omega
  omega

theorem wpS_ent' {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- The loop's counter cell after `subq $1`: one pin fewer is one less. -/
theorem cnt_dec (P i : Nat) (h : i < P) (hP : P < 2 ^ 64) :
    BitVec.ofNat 64 (P - (i + 1)) = BitVec.ofNat 64 (P - i) - 1#64 := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h1]
  omega

end ConLecheX86.F2.Prove.F11.G4.AuxFire151
