import ConLecheX86.Prove.F11.Hlb
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Tpd3
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open_if_ns ConLecheX86.F2.Prove.F11

/-- **Open fact 1**: every decodable term of a store of the view has loose-bvar bound at most
`65536`. -/
def BvarBound65536 (V : ConLecheX86.F2.Prove.F7.KView) : Prop :=
  ∀ {st : Store} {img : StoreImg2} {tv : V.T.Img}, V.T.ok st img tv → st.WF2 →
    ∀ {h : Handle} {E : ConLeche.Expr}, st.decodeE h = some E → E.bvarBound ≤ 65536

/-- **Open fact 2**: at a decodable handle whose header field is saturated, `bvarB` (the memoized walk) answers
the bound and leaves the state. -/
def SatWalkOK (T : TierI) : Prop :=
  ∀ {σ : RState} {img : StoreImg2} {tv : T.V.T.Img}, T.V.T.ok σ.store img tv → σ.store.WF2 →
    ∀ {h : Handle} {E : ConLeche.Expr}, σ.store.decodeE h = some E → σ.store.lbr h = satLbr →
      @bvarB RState T.I coreWalkFuel h σ = .ok (E.bvarBound, σ)

/-- **The call site's entry**: the machine's `has_loose_bvar_in(0, 4294967295, e)` answered `b` at the knot state
`σ`; then the state is unchanged and the model's `bvarB coreWalkFuel e` runs at `σ` with an answer whose `!= 0`
is `b`. -/
theorem hlb_bvarB (T : TierI) (hbv : BvarBound65536 T.V) (hbw : SatWalkOK T) {fe : EnvV} {x : KImg T.V}
    {σ σ' : RState} {e : Handle} {b : Bool}
    (hrep : KRep T.V fe x σ) (hlive : LiveE σ.store e)
    (h : hasLooseBVarInH 0 4294967295 e σ = .ok (b, σ')) :
    σ' = σ ∧ ∃ r : Nat, @bvarB RState T.I coreWalkFuel e σ = .ok (r, σ) ∧ (r != 0) = b := by
  have hwf2 : σ.store.WF2 := hrep.1.wf2
  have hwf : σ.store.WF := hwf2.toWF
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  obtain ⟨E, hd⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  have hwin : Hlb.HWindowBound E 4294967295 :=
    Nat.le_trans (hbv hrep.2.1 hwf2 hd) (by decide)
  obtain ⟨hs, hb⟩ := Hlb.hasLooseBVarInH_zero_ok hwf hd hwin h
  refine ⟨hs, E.bvarBound, ?_, ?_⟩
  · by_cases hsat : σ.store.lbr e = satLbr
    · exact hbw hrep.2.1 hwf2 hd hsat
    · exact @Hlb.bvarB_run_exact RState T.I σ coreWalkFuel e E
        (by rw [T.store_eq]; exact hwf) (by rw [T.store_eq]; exact hd)
        (by rw [Hlb.HLbrExact, T.store_eq]; exact hsat)
  · rw [hb, Hlb.bne_zero_eq_decide]

end ConLecheX86.F2.Prove.F11.Tpd3
