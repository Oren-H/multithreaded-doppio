import ConLecheX86.Prove.F11.Blk.CrecMakeAnyForms
import ConLecheX86.Compose.TierF11
import ConLecheX86Text.F2
import ConLecheX86.Prove.F11.Blk.CrecMakeAny
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeWrap
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Compose.Bridge.EnvLinkW
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Compose.TierF11R

open Kraken.X64

namespace ConLecheX86.F2.Compose.Supply.PartCrec

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

variable [XHost]

theorem crecMake_meets_any (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    (CR : ConLecheX86.Prove.Env.EnvImg → BitVec 64 → CInfoH → Prop)
    (hCR : ∀ e r c, ConLecheX86.Prove.F11.Blk.CR0 e r c → CR e r c) (nd : Nat) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_crec_make k) :
    (ConLecheX86.F2.Prove.F11.G2.crecMakeIC (ConLecheX86.F2.Prove.F11.Blk.envTier W K I hI hN) CR nd).Meets 0
      (Kraken.Labels.label! "ib_crec_make") := by
  have h0 := ConLecheX86.F2.Prove.F11.Blk.ib_crec_make_meets0_bare_of W K I hI hN nd
    (ConLecheX86.Prove.F11.Blk.CrecAny.ib_crec_make_meetsA hk false)
  refine Contract.Meets.refine h0 ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hrdi, hrsi, hdesc, hlive, htop⟩, hrest⟩ := hargs
  have henv : ConLecheX86.F2.Prove.F7.EnvOKW y.fe y.σ.store y.x.img y.x.env := hrest.1.2.2.1
  refine ⟨y, emp, ?_, ⟨⟨h14, h15, ⟨hrdi, hrsi, hdesc, hlive⟩, hrest⟩, henv.rep.rws_len, htop⟩, hacc, ?_,
    fun _ h => h, fun _ _ h => h⟩
  · rw [sepConj_emp]; exact Entails.refl _
  · intro s
    rw [sepConj_emp]
    refine Entails.sepExists_elim fun v => Entails.sepExists_right v ?_
    refine Entails.sepExists_elim fun σ' => Entails.sepExists_right σ' ?_
    refine Entails.sepExists_elim fun x' => Entails.sepExists_right x' ?_
    refine Entails.sepExists_elim fun φ' => Entails.sepExists_right φ' ?_
    refine Entails.sepExists_elim fun rt' => Entails.sepExists_right rt' ?_
    refine Entails.pure_left fun hp => Entails.pure_right ⟨hp.1, hCR _ _ _ hp.2⟩ (Entails.refl _)

end ConLecheX86.F2.Compose.Supply.PartCrec
