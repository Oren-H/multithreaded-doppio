import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Closed.StepC3
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Prove.F11.InstPisWith
import ConLecheX86.F2.Prove.Walk.Inst1M
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.InstPisWithText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View

namespace ConLecheX86.F2.Compose.Closed.IpwM

variable [XHost]
  [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]

theorem ib_inst_pis_with_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (hM : M.Is Lb)
    {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (nd : Nat) (h32 : 32 ≤ nd)
    (h292d : ∀ i0 st0 {dm ka kl kp kb kle kpr kw k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app ka →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kl →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kp →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kb →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let kle →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kpr →
      XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kw →
      16 ≤ dm ∧ dm < 2 ^ 32 → ∀ (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat),
      (ConLecheX86.F2.Prove.Walk.Inst1M.inst1C (ConLecheX86.F2.Prove.Kept.MemoTable.imT
        (ConLecheX86.F2.Compose.Bridge.freshT
          (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0) g) dm dd).Meets dd
        (Kraken.Labels.label! "inst1_m"))
    (hL18 : ∀ {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {Lb : Nat}, M.Is Lb →
      ∀ {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2),
      (∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
          (σ : RState),
        ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
          DeclWordOK2 σ.store x.img.us) →
      ∀ {dm nd : Nat} {entry : Int64}, 32 ≤ nd → 720 + dm ≤ ConLecheX86.Prove.F7.cStackSlack →
      (∀ st0 vi0 g dd,
        (ConLecheX86.F2.Prove.Walk.Inst1M.inst1C (ConLecheX86.F2.Prove.Kept.MemoTable.imT (ConLecheX86.F2.Compose.Bridge.freshT
          (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg vi0)) st0) g) dm dd).Meets dd
          entry) →
      (ConLecheX86.F2.Prove.F7.inst1K (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 entry) :
    (ConLecheX86.F2.Prove.F11.InstPis.ipwC T nd).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with") := by
  obtain ⟨_, hka⟩ := ConLecheX86.F2.Compose.Closed.StepC3.p_st_mk_app
  obtain ⟨_, hkl⟩ := ConLecheX86.F2.Compose.Closed.StepC3.p_st_mk_lam
  obtain ⟨_, hkp⟩ := ConLecheX86.F2.Compose.Closed.StepC3.p_st_mk_pi
  obtain ⟨_, hkb⟩ := ConLecheX86.F2.Compose.Closed.StepC3.p_st_mk_bvar
  obtain ⟨_, hke⟩ := ConLecheX86.F2.Compose.Closed.StepC3.p_st_mk_let
  obtain ⟨_, hkj⟩ := ConLecheX86.F2.Compose.Closed.StepC3.p_st_mk_proj
  obtain ⟨_, hkw⟩ := ConLecheX86.F2.Compose.Closed.StepC3.p_walk_wrap
  obtain ⟨_, hkm⟩ := ConLecheX86.F2.Compose.Closed.StepC3.p_inst_rev_m
  obtain ⟨_, hk⟩ := (ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    (ConLecheX86.F2.Compose.CutTieC3.F11Crest1_ib_inst_pis_with_c3 ▸
      ConLecheX86.F2.Compose.Placed3.inf3_ib_inst_pis_with) :
    ConLecheX86.Compose.Supply.Part227.PlacedH ConLecheX86.Text.F2.fn.ib_inst_pis_with)
  have hin : (ConLecheX86.F2.Prove.F7.inst1K (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0
      (Kraken.Labels.label! "inst1_m") :=
    hL18 hM L
      (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M L) (dm := 16) h32
      (by simp only [ConLecheX86.Prove.F7.cStackSlack]; lia)
      (fun st0 vi0 g dd => h292d vi0 st0 hkm hka hkl hkp hkb hke hkj hkw (by decide) g dd)
  exact ConLecheX86.F2.Prove.F11.InstPis.ib_inst_pis_with_meets T nd hk (by rw [hV]; exact hin)

end ConLecheX86.F2.Compose.Closed.IpwM
