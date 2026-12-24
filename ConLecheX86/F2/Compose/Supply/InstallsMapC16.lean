import ConLecheX86Text.Version29
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Prove.Env.InstallVW
import ConLecheX86.F2.Prove.Env.InstallCv
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Compose.ValueViewsM
import ConLecheX86.F2.Compose.OuterKeep
import ConLecheX86.F2.Compose.OuterCap
import ConLecheX86.F2.Compose.OuterF11M
import ConLecheX86.F2.Compose.OuterFront
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.F2.Prove.Env.InstallVWText
import ConLecheX86.F2.Prove.Env.InstallCvText
import ConLecheX86.F2.Compose.ValueViewsMText

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.ValueM (MapAt viewsAt)

namespace ConLecheX86.F2.Compose.Supply.InstallsMapC16

variable [XHost]

theorem install_at
    (theOuterCM_keep : ∀ (L2 : ConLecheX86.Model.Lim2) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (Lw : Nat),
      ConLecheX86.F2.Compose.OuterAll.KeepAcross
        (ConLecheX86.F2.Compose.OuterCap.theOuterCM (L2 := L2) (ConLecheX86.F2.Compose.OuterF11M.outer M)
          ConLecheX86.F2.Compose.OuterFront.outer M Lw)
        ConLecheX86.F2.Compose.OuterAll.PinsSame)
    (install_edge : ∀ {L2 : ConLecheX86.Model.Lim2} (O : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer L2)
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {rd : ConLecheX86.Model.Parse.LineReader}
      {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}
      (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB)
      (K : ConLecheX86.Prove.Env.InstallW.Kind) (tag : Nat), (tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4) →
      ConLecheX86.F2.Compose.OuterAll.KeepAcross O ConLecheX86.F2.Compose.OuterAll.PinsSame →
      ∀ {l : Int64}, (ConLecheX86.F2.Prove.Env.InstallV.installVC K tag).Meets 0 l →
        (ConLecheX86.F2.Prove.F9.Arms.installCR
          (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) tag).Meets 0 l)
    (P : MapAt) (n : Nat) (K : ConLecheX86.Prove.Env.InstallW.Kind) (tag : Nat)
    (htag4 : tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4) {l : Int64}
    (h : (ConLecheX86.F2.Prove.Env.InstallV.installVC K tag).Meets 0 l) :
    (ConLecheX86.F2.Prove.F9.Arms.installCR
      (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole P.M (viewsAt P.M P.Lw P.is n).O
        (viewsAt P.M P.Lw P.is n).LR) tag).Meets 0 l :=
  install_edge (viewsAt P.M P.Lw P.is n).O P.M (viewsAt P.M P.Lw P.is n).LR K tag htag4
    (theOuterCM_keep (P.M.lim2 n) P.M P.Lw) h

variable {ro : Program} [HostOf ConLecheX86.Text.Version29.code ro]

include ro

theorem envCv_f2 :
    ConLecheX86.F2.Prove.Env.InstallCv.envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_env_install_cv
  obtain ⟨_, hk'⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_env_lit_res
  exact ConLecheX86.F2.Prove.Env.InstallCv.env_install_cv_meets_text hk hk'

/-! ## The four fields at every map and input length -/

theorem installAx_at
    (theOuterCM_keep : ∀ (L2 : ConLecheX86.Model.Lim2) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (Lw : Nat),
      ConLecheX86.F2.Compose.OuterAll.KeepAcross
        (ConLecheX86.F2.Compose.OuterCap.theOuterCM (L2 := L2) (ConLecheX86.F2.Compose.OuterF11M.outer M)
          ConLecheX86.F2.Compose.OuterFront.outer M Lw)
        ConLecheX86.F2.Compose.OuterAll.PinsSame)
    (install_edge : ∀ {L2 : ConLecheX86.Model.Lim2} (O : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer L2)
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {rd : ConLecheX86.Model.Parse.LineReader}
      {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}
      (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB)
      (K : ConLecheX86.Prove.Env.InstallW.Kind) (tag : Nat), (tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4) →
      ConLecheX86.F2.Compose.OuterAll.KeepAcross O ConLecheX86.F2.Compose.OuterAll.PinsSame →
      ∀ {l : Int64}, (ConLecheX86.F2.Prove.Env.InstallV.installVC K tag).Meets 0 l →
        (ConLecheX86.F2.Prove.F9.Arms.installCR
          (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) tag).Meets 0 l)
    (P : MapAt) (n : Nat) :
    (ConLecheX86.F2.Prove.F9.Arms.installCR
      (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole P.M (viewsAt P.M P.Lw P.is n).O
        (viewsAt P.M P.Lw P.is n).LR) 1).Meets 0 (Kraken.Labels.label! "env_install_axiom") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_env_install_axiom
  exact install_at theOuterCM_keep install_edge P n _ 1 (by decide)
    (ConLecheX86.F2.Prove.Env.InstallV.env_install_axiom_meets_view hk (envCv_f2 (ro := ro)))

theorem installDefn_at
    (theOuterCM_keep : ∀ (L2 : ConLecheX86.Model.Lim2) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (Lw : Nat),
      ConLecheX86.F2.Compose.OuterAll.KeepAcross
        (ConLecheX86.F2.Compose.OuterCap.theOuterCM (L2 := L2) (ConLecheX86.F2.Compose.OuterF11M.outer M)
          ConLecheX86.F2.Compose.OuterFront.outer M Lw)
        ConLecheX86.F2.Compose.OuterAll.PinsSame)
    (install_edge : ∀ {L2 : ConLecheX86.Model.Lim2} (O : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer L2)
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {rd : ConLecheX86.Model.Parse.LineReader}
      {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}
      (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB)
      (K : ConLecheX86.Prove.Env.InstallW.Kind) (tag : Nat), (tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4) →
      ConLecheX86.F2.Compose.OuterAll.KeepAcross O ConLecheX86.F2.Compose.OuterAll.PinsSame →
      ∀ {l : Int64}, (ConLecheX86.F2.Prove.Env.InstallV.installVC K tag).Meets 0 l →
        (ConLecheX86.F2.Prove.F9.Arms.installCR
          (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) tag).Meets 0 l)
    (P : MapAt) (n : Nat) :
    (ConLecheX86.F2.Prove.F9.Arms.installCR
      (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole P.M (viewsAt P.M P.Lw P.is n).O
        (viewsAt P.M P.Lw P.is n).LR) 2).Meets 0 (Kraken.Labels.label! "env_install_defn") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_env_install_defn
  exact install_at theOuterCM_keep install_edge P n _ 2 (by decide)
    (ConLecheX86.F2.Prove.Env.InstallV.env_install_defn_meets_view hk (envCv_f2 (ro := ro)))

theorem installThm_at
    (theOuterCM_keep : ∀ (L2 : ConLecheX86.Model.Lim2) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (Lw : Nat),
      ConLecheX86.F2.Compose.OuterAll.KeepAcross
        (ConLecheX86.F2.Compose.OuterCap.theOuterCM (L2 := L2) (ConLecheX86.F2.Compose.OuterF11M.outer M)
          ConLecheX86.F2.Compose.OuterFront.outer M Lw)
        ConLecheX86.F2.Compose.OuterAll.PinsSame)
    (install_edge : ∀ {L2 : ConLecheX86.Model.Lim2} (O : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer L2)
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {rd : ConLecheX86.Model.Parse.LineReader}
      {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}
      (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB)
      (K : ConLecheX86.Prove.Env.InstallW.Kind) (tag : Nat), (tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4) →
      ConLecheX86.F2.Compose.OuterAll.KeepAcross O ConLecheX86.F2.Compose.OuterAll.PinsSame →
      ∀ {l : Int64}, (ConLecheX86.F2.Prove.Env.InstallV.installVC K tag).Meets 0 l →
        (ConLecheX86.F2.Prove.F9.Arms.installCR
          (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) tag).Meets 0 l)
    (P : MapAt) (n : Nat) :
    (ConLecheX86.F2.Prove.F9.Arms.installCR
      (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole P.M (viewsAt P.M P.Lw P.is n).O
        (viewsAt P.M P.Lw P.is n).LR) 3).Meets 0 (Kraken.Labels.label! "env_install_thm") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_env_install_thm
  exact install_at theOuterCM_keep install_edge P n _ 3 (by decide)
    (ConLecheX86.F2.Prove.Env.InstallV.env_install_thm_meets_view hk (envCv_f2 (ro := ro)))

theorem installOpaque_at
    (theOuterCM_keep : ∀ (L2 : ConLecheX86.Model.Lim2) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (Lw : Nat),
      ConLecheX86.F2.Compose.OuterAll.KeepAcross
        (ConLecheX86.F2.Compose.OuterCap.theOuterCM (L2 := L2) (ConLecheX86.F2.Compose.OuterF11M.outer M)
          ConLecheX86.F2.Compose.OuterFront.outer M Lw)
        ConLecheX86.F2.Compose.OuterAll.PinsSame)
    (install_edge : ∀ {L2 : ConLecheX86.Model.Lim2} (O : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer L2)
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {rd : ConLecheX86.Model.Parse.LineReader}
      {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}
      (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB)
      (K : ConLecheX86.Prove.Env.InstallW.Kind) (tag : Nat), (tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4) →
      ConLecheX86.F2.Compose.OuterAll.KeepAcross O ConLecheX86.F2.Compose.OuterAll.PinsSame →
      ∀ {l : Int64}, (ConLecheX86.F2.Prove.Env.InstallV.installVC K tag).Meets 0 l →
        (ConLecheX86.F2.Prove.F9.Arms.installCR
          (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) tag).Meets 0 l)
    (P : MapAt) (n : Nat) :
    (ConLecheX86.F2.Prove.F9.Arms.installCR
      (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole P.M (viewsAt P.M P.Lw P.is n).O
        (viewsAt P.M P.Lw P.is n).LR) 4).Meets 0 (Kraken.Labels.label! "env_install_opaque") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_env_install_opaque
  exact install_at theOuterCM_keep install_edge P n _ 4 (by decide)
    (ConLecheX86.F2.Prove.Env.InstallV.env_install_opaque_meets_view hk (envCv_f2 (ro := ro)))

end ConLecheX86.F2.Compose.Supply.InstallsMapC16
