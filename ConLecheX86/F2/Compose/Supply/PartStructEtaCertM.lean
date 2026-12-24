import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Compose.Values.F7iCalleesC3
import ConLecheX86.F2.Compose.Values.F2C3
import ConLecheX86.F2.Compose.Bridge.MkProjKM
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.F7.G7aEtaText
import ConLecheX86.F2.Prove.F7.StructEtaExpand
import ConLecheX86.F2.Prove.F7.StructEtaCertHd
import ConLecheX86.F2.Prove.F7.Offset
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Env.EnvFindTable
import ConLecheX86.F2.Prove.F7.KnotRefl
import ConLecheX86.F2.Prove.F7.CtxK
import ConLecheX86.F2.Prove.Env.EnvFindTableText
import ConLecheX86.F2.Prove.F7.OffsetText
import ConLecheX86.F2.Prove.Env.EnvFindText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F7 (KnotMeets armC KView mkFVarK inst1K mkAppK mkLamK structEtaFullC structEtaExpandC)

namespace ConLecheX86.F2.Compose.Supply.PartStructEtaCertM

local notation "KVM" => ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV

theorem envFind_at_call [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (h : ConLecheX86.Text.F2.fn.env_find <:+: ConLecheX86.Text.Version26.code) :
    ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) h
  exact ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets hk

theorem envFindTable_at_call [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (h : ConLecheX86.Text.F2.fn.env_find_table <:+: ConLecheX86.Text.Version26.code) :
    ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) h
  exact ConLecheX86.F2.Prove.Env.FindTable.env_find_table_meets hk

theorem structEtaFull_c3M [XHost]
    [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (struct_eta_full_meets : ∀ (W : KView) (K : EnvV → Nat → Bool → KnotH) {k : Nat}
      (_ : XInfixAt ConLecheX86.F2.Prove.F7.StructEtaFull.code k) (n : Nat)
      (_ : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
      (_ : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
      (_ : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
      (_ : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
      (_ : ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
      (_ : (ConLecheX86.F2.Prove.Lvl.Equiv.equivListK (ConLecheX86.F2.Prove.F7.KView.withEnv W) n).Meets 0
        (Kraken.Labels.label! "lvl_equiv_list"))
      (_ : (ConLecheX86.F2.Prove.F7.Arm.listC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "defeq_list"))
      (nd : Nat) (_ : nd ≤ 65536)
      (_ : (ConLecheX86.F2.Prove.F7.mkProjK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "st_mk_proj")),
      (structEtaFullC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "struct_eta_full"))
    (flkl_c3M : ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] (M : LMap) (V : Views),
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.lvl_equiv_list k →
        ∀ m : Nat, (ConLecheX86.F2.Prove.Lvl.Equiv.equivListK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) m).Meets 0
          (Kraken.Labels.label! "lvl_equiv_list"))
    (M : LMap) (V : Views) (n : Nat)
    (hK : KnotMeets (KVM M V.WL) V.Knot n) :
    (structEtaFullC (KVM M V.WL) V.Knot n).Meets 0
      (Kraken.Labels.label! "struct_eta_full") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_G7a1_struct_eta_full
  obtain ⟨_, hkmp⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj
  obtain ⟨_, hkdl⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F7DefeqA2_defeq_list
  obtain ⟨_, hkll⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_equiv_list
  exact struct_eta_full_meets (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) V.Knot
    (by rw [ConLecheX86.F2.Prove.F7.StructEtaFull.code_eq_text]; exact hk) n hK
    (ConLecheX86.F2.Compose.Values.F7iCalleesC3.spineLen_c3 (ro := ConLecheX86.Text.Version26.rodata))
    (ConLecheX86.F2.Compose.Values.F7iCalleesC3.spineFill_c3 (ro := ConLecheX86.Text.Version26.rodata))
    (ConLecheX86.F2.Compose.Values.F7iCalleesC3.envFind_c3 (ro := ConLecheX86.Text.Version26.rodata) envFind_at_call)
    (ConLecheX86.F2.Compose.Values.F7iCalleesC3.envFindTable_c3 (ro := ConLecheX86.Text.Version26.rodata) envFindTable_at_call)
    (flkl_c3M M V hkll n)
    (ConLecheX86.F2.Prove.F7.Offset.defeq_list_meets (KVM M V.WL) V.Knot hkdl hK (ConLecheX86.F2.Prove.F7.KnotRefl.km_defeq_refl V.L2))
    65536 (Nat.le_refl _)
    (ConLecheX86.F2.Compose.Bridge.L10M.mkProjK_wholeM M V.WL
      (ConLecheX86.F2.Compose.Values.F2C3.st_mk_proj_c3 (ro := ConLecheX86.Text.Version26.rodata) hkmp)
      65536)

theorem structEtaExpand_c3M [XHost]
    [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (struct_eta_full_meets : ∀ (W : KView) (K : EnvV → Nat → Bool → KnotH) {k : Nat}
      (_ : XInfixAt ConLecheX86.F2.Prove.F7.StructEtaFull.code k) (n : Nat)
      (_ : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
      (_ : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
      (_ : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
      (_ : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
      (_ : ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
      (_ : (ConLecheX86.F2.Prove.Lvl.Equiv.equivListK (ConLecheX86.F2.Prove.F7.KView.withEnv W) n).Meets 0
        (Kraken.Labels.label! "lvl_equiv_list"))
      (_ : (ConLecheX86.F2.Prove.F7.Arm.listC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "defeq_list"))
      (nd : Nat) (_ : nd ≤ 65536)
      (_ : (ConLecheX86.F2.Prove.F7.mkProjK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "st_mk_proj")),
      (structEtaFullC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "struct_eta_full"))
    (flkl_c3M : ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] (M : LMap) (V : Views),
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.lvl_equiv_list k →
        ∀ m : Nat, (ConLecheX86.F2.Prove.Lvl.Equiv.equivListK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) m).Meets 0
          (Kraken.Labels.label! "lvl_equiv_list"))
    (recEtaTeleOut_c3M : ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
      (M : LMap) {Lb : Nat} (_ : M.Is Lb) (V : Views),
      ∃ nd : Nat, nd ≤ 65536 ∧
        ConLecheX86.F2.Prove.F7.CtxFree (KVM M V.WL) ∧
        (ConLecheX86.F2.Prove.F7.ctxOpenC (KVM M V.WL) nd).Meets 0 (Kraken.Labels.label! "ctx_open") ∧
        (inst1K (KVM M V.WL) nd).Meets 0 (Kraken.Labels.label! "inst1_m") ∧
        (mkAppK (KVM M V.WL) nd).Meets 0 (Kraken.Labels.label! "st_mk_app") ∧
        (ConLecheX86.F2.Prove.F7.ctxCloseC (KVM M V.WL) nd).Meets 0 (Kraken.Labels.label! "ctx_close") ∧
        (mkLamK (KVM M V.WL) nd).Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (M : LMap) {Lb : Nat} (hM : M.Is Lb) (V : Views) (n : Nat)
    (hK : KnotMeets (KVM M V.WL) V.Knot n) :
    (structEtaExpandC (KVM M V.WL) V.Knot n).Meets 0
      (Kraken.Labels.label! "struct_eta_expand") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_G7a1_struct_eta_expand
  obtain ⟨nd, hnd, hfree, hfv, hin, hap, -, -⟩ := recEtaTeleOut_c3M M hM V
  exact ConLecheX86.F2.Prove.F7.StructEtaExpand.struct_eta_expand_meets_code (KVM M V.WL) V.Knot
    (by rw [ConLecheX86.F2.Prove.F7.StructEtaExpand.code_eq_text]; exact hk) n nd hnd hfree hfv hin hap
    (structEtaFull_c3M struct_eta_full_meets flkl_c3M M V n hK)

theorem structEtaCert_c3M [XHost]
    [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (struct_eta_full_meets : ∀ (W : KView) (K : EnvV → Nat → Bool → KnotH) {k : Nat}
      (_ : XInfixAt ConLecheX86.F2.Prove.F7.StructEtaFull.code k) (n : Nat)
      (_ : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
      (_ : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
      (_ : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
      (_ : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
      (_ : ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
      (_ : (ConLecheX86.F2.Prove.Lvl.Equiv.equivListK (ConLecheX86.F2.Prove.F7.KView.withEnv W) n).Meets 0
        (Kraken.Labels.label! "lvl_equiv_list"))
      (_ : (ConLecheX86.F2.Prove.F7.Arm.listC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "defeq_list"))
      (nd : Nat) (_ : nd ≤ 65536)
      (_ : (ConLecheX86.F2.Prove.F7.mkProjK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "st_mk_proj")),
      (structEtaFullC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "struct_eta_full"))
    (flkl_c3M : ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] (M : LMap) (V : Views),
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.lvl_equiv_list k →
        ∀ m : Nat, (ConLecheX86.F2.Prove.Lvl.Equiv.equivListK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) m).Meets 0
          (Kraken.Labels.label! "lvl_equiv_list"))
    (recEtaTeleOut_c3M : ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
      (M : LMap) {Lb : Nat} (_ : M.Is Lb) (V : Views),
      ∃ nd : Nat, nd ≤ 65536 ∧
        ConLecheX86.F2.Prove.F7.CtxFree (KVM M V.WL) ∧
        (ConLecheX86.F2.Prove.F7.ctxOpenC (KVM M V.WL) nd).Meets 0 (Kraken.Labels.label! "ctx_open") ∧
        (inst1K (KVM M V.WL) nd).Meets 0 (Kraken.Labels.label! "inst1_m") ∧
        (mkAppK (KVM M V.WL) nd).Meets 0 (Kraken.Labels.label! "st_mk_app") ∧
        (ConLecheX86.F2.Prove.F7.ctxCloseC (KVM M V.WL) nd).Meets 0 (Kraken.Labels.label! "ctx_close") ∧
        (mkLamK (KVM M V.WL) nd).Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (M : LMap) {Lb : Nat} (hM : M.Is Lb) (V : Views) (n : Nat)
    (hK : KnotMeets (KVM M V.WL) V.Knot n) :
    (armC (KVM M V.WL) V.Knot M3c.structEtaCertHF2 n).Meets 0
      (Kraken.Labels.label! "struct_eta_cert") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_G7a1_struct_eta_cert
  exact ConLecheX86.F2.Prove.F7.StructEtaCert.struct_eta_cert_meets_code
    (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) V.Knot
    (by rw [ConLecheX86.F2.Prove.F7.StructEtaCert.code_eq_text]; exact hk) n hK
    (ConLecheX86.F2.Compose.Values.F7iCalleesC3.spineLen_c3 (ro := ConLecheX86.Text.Version26.rodata))
    (ConLecheX86.F2.Compose.Values.F7iCalleesC3.envFind_c3 (ro := ConLecheX86.Text.Version26.rodata) envFind_at_call)
    (ConLecheX86.F2.Compose.Values.F7iCalleesC3.envFindTable_c3 (ro := ConLecheX86.Text.Version26.rodata) envFindTable_at_call)
    (structEtaFull_c3M struct_eta_full_meets flkl_c3M M V n hK)
    (structEtaExpand_c3M struct_eta_full_meets flkl_c3M recEtaTeleOut_c3M M hM V n hK)

end ConLecheX86.F2.Compose.Supply.PartStructEtaCertM
