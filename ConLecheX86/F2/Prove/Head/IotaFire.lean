import ConLecheX86.F2.Prove.Head.WmIotaModel
import ConLecheX86.F2.Prove.F11.ExtKeep.Iota
import ConLecheX86.F2.Prove.F7.DsAppApp
import ConLecheX86.M3c.Link.PropPW

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Red
open ConLecheX86.Prove.F11.EnvKeepRead ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.ExtKeep ConLecheX86.Prove.F11.ExtKeep.Knot
open ConLecheX86.F2.Prove.F7.IotaRec ConLecheX86.F2.Prove.F7.WmIota
open ConLecheX86.Prove.F7 (LiveE)

namespace ConLecheX86.F2.Prove.Head

/-- **A rule that fires finds its constructor applied to the fields at least.** -/
theorem iotaFire_ok {fe : EnvV} {eager : Bool} {k : KnotH} (hK : KnotKeepsX k) {d : Nat} {c us : Handle} {cv : CValH} {mI : Nat} {isK : Bool}
    {rules : List RecRuleH} {m : Handle} {σ σ' : RState} {body major : Handle} {nf : Nat}
    (h : wmIotaHF2 fe eager k d c us cv mI isK rules m σ = .ok (.fire body major nf, σ')) (hwf : σ.store.WF) (hwf' : σ'.store.WF)
    (hl : LiveE σ'.store major) :
    ∃ (H : ConLeche.Expr) (fs : List ConLeche.Expr), σ'.store.decodeE major = some (ConLeche.Expr.mkAppN H fs) ∧ nf ≤ fs.length := by
  rcases wi_front h with ⟨-, hr, -⟩ | ⟨-, v, σ₁, hv, ⟨e, -, hr, -⟩ | ⟨major', cj, usj, cvj, cnP, nF, induct, rfl, hr⟩⟩
  · cases hr
  · cases hr
  rcases hr with ⟨-, hr, -⟩ | ⟨rl, L, -, hL, ⟨-, hr, -⟩ | ⟨hsz, hr⟩⟩
  · cases hr
  · cases hr
  rcases hr with hr | ⟨τ, b, hn, hb, hr⟩
  · cases hr
  cases hr
  have hτ : τ = σ₁ := ConLecheX86.Prove.F11.ExtKeep.Iota.kStateSame_iotaNoCertH _ _ _ _ _ _ _ (noCertNear_true hn)
  subst hτ
  have h1 : ExtTop σ.store τ.store := ConLecheX86.F2.Prove.F11.ExtKeep.Iota.kExtKeep_prepareMajorH hK fe eager d c isK rules m _ _ _ hv
  have h2 : ExtTop τ.store σ'.store :=
    kExtKeep_ruleBodyAtH fe (ConLecheX86.F2.Prove.F11.ExtKeep.Iota.kExtKeep_ruleBodyCompute fe) (c, cj, us) _ _ _ hb
  have hx : τ.store.Ext σ'.store := (h2 (h1.stOK (StOK.of_WF hwf))).2
  have hL' := ConLecheX86.F2.Prove.F7.DefeqStuck.DsAppApp.appArgsAccS_ext hx major [] hL
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hwf' hw)
  obtain ⟨l, hl1, hl2⟩ := ConLecheX86.Link.M3c.PropRdL.appArgsAccS_spec hwf' hE (acc := []) (As := []) rfl
  rw [hL'] at hl1
  cases hl1
  rw [List.append_nil] at hl2
  have hlen := ConLecheX86.Link.M3c.PropRdL.decodeList_length hl2
  refine ⟨E.getAppFn, E.getAppArgs, by rw [ConLeche.Expr.mkAppN_getApp]; exact hE, ?_⟩
  omega

end ConLecheX86.F2.Prove.Head
