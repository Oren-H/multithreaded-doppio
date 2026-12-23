import ConLecheX86.Prove.F11.TierKeepW
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.Nest.Contracts2
import ConLecheX86.Prove.F11.NestN.Forms

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

set_option autoImplicit false

namespace ConLecheX86.Prove.F11.Nest

variable (T : TierI) [XHost]

/-- **`ibKW` with trivial `wargs` gives `ibC`**: the pre differs by `∗ emp`, the arguments by `∧ True`, and the
post drops `x'.env = a.x.env` (`ibKW.toWC`'s argument, at `wpre := fun _ => emp`). -/
theorem ibKW.toC {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β} {d : Nat} {f : Int64}
    (h : (ibKW T sig m (fun _ => True)).Meets d f) : (ibC T sig m).Meets d f := by
  refine Contract.Meets.refine h ?_
  intro y t _ R hargs hacc _
  refine ⟨y, emp, ?_, ⟨hargs, trivial⟩, hacc, ?_, fun _ h => h, fun _ _ h => h⟩
  · rw [sepConj_emp]
    show _ ⊢ KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
      (sig.xcells y.a ∗ emp) ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)
    rw [sepConj_emp]
    exact fun _ h => h
  · intro s
    rw [sepConj_emp]
    refine sepExists_elim fun v => Entails.sepExists_right v ?_
    refine sepExists_elim fun σ' => Entails.sepExists_right σ' ?_
    refine sepExists_elim fun x' => Entails.sepExists_right x' ?_
    refine sepExists_elim fun φ' => Entails.sepExists_right φ' ?_
    refine sepExists_elim fun rt' => Entails.sepExists_right rt' ?_
    intro mm hmm
    rw [pure_sepConj] at hmm ⊢
    exact ⟨hmm.1.1, hmm.2⟩

/-- **`ib_nest_seeds` with the environment image kept**: `NestN.seedsC` in `ibKWC`. -/
def seedsKC : Contract (IArgs T NestN.SdA) :=
  ibKWC T NestN.seedsSig (fun x => NsCells x.X x.ns)
    (fun x fe => @nestSeeds RState T.I x.mode fe x.ctx x.seeds x.ns) (Nest.nestW T (·.ns))

/-- A function that meets `seedsKC` meets `NestN.seedsC`, so the pass's proof is untouched. -/
theorem seedsC_of_keep {d : Nat} {f : Int64} (h : (seedsKC T).Meets d f) : (NestN.seedsC T).Meets d f :=
  ibKWC.toWC T h

/-- **A knot call keeps the environment image** (`KGeom`'s third conjunct), in the equality form the `ibKW` and
`ibKWC` posts ask for. -/
theorem env_eq_of_kgeom {x x' : KImg T.V} (h : KGeom T.V x x') : x'.env = x.env := h.2.2.1

end ConLecheX86.Prove.F11.Nest
