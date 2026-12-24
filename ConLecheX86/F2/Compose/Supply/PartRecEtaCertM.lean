import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Compose.Values.F7iCalleesC3
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.F7.RecEtaCert
import ConLecheX86.F2.Prove.F7.RecEtaTele
import ConLecheX86.F2.Prove.F7.Ira.Proof
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Compose.Closed.PartIotaRecM
import ConLecheX86.F2.Prove.F7.CtxK
import ConLecheX86.F2.Prove.F7.Ira.ProofText
import ConLecheX86.F2.Prove.F7.RecEtaTeleText
import ConLecheX86.F2.Prove.F7.RecEtaCertText
import ConLecheX86.F2.Prove.Env.EnvFindText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F7 (KnotMeets KnotBelow armC KView mkFVarK inst1K mkAppK mkLamK prepareMajorC iotaRecC)

namespace ConLecheX86.F2.Compose.Supply.PartRecEtaCertM

local notation "KVM" => ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV

theorem envFind_at_call [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (h : ConLecheX86.Text.F2.fn.env_find <:+: ConLecheX86.Text.Version26.code) :
    ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) h
  exact ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets hk

/-- `prepare_major` at the map's view at every rank, under the knot below the next rank. -/
abbrev PrepareMajorM [XHost] (M : LMap) (V : Views) : Prop :=
  ∀ f : Nat, KnotBelow (KVM M V.WL) V.Knot (f + 1) →
    (prepareMajorC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) V.Knot f).Meets 0
      (Kraken.Labels.label! "prepare_major")

/-- `iota_rec` at the map's view, in the guarded form. -/
abbrev IotaRecM [XHost] (M : LMap) (V : Views) : Prop :=
  ∀ f : Nat, KnotBelow (KVM M V.WL) V.Knot (f + 1) →
    (iotaRecC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) V.Knot f).Meets 0
      (Kraken.Labels.label! "iota_rec")

theorem iotaRec_c3M [XHost]
    [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (iotaRecM_meets : ∀ (M : LMap) (V : Views) {k : Nat}
      (_ : XInfixAt ConLecheX86.Text.Version26.fn.iota_rec k)
      (_ : ConLecheX86.F2.Compose.IotaRecOutM M V) (n : Nat)
      (_ : KnotBelow (KVM M V.WL) V.Knot (n + 1))
      (_ : (prepareMajorC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) V.Knot n).Meets 0
        (Kraken.Labels.label! "prepare_major"))
      (_ : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
      (_ : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
      (_ : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len")),
      (iotaRecC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) V.Knot n).Meets 0
        (Kraken.Labels.label! "iota_rec"))
    (M : LMap) (V : Views) (oI : ConLecheX86.F2.Compose.IotaRecOutM M V) (hpm : PrepareMajorM M V) :
    IotaRecM M V := by
  intro f hb
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_G7eIR1_iota_rec
  exact iotaRecM_meets M V hk oI f hb (hpm f hb)
    (ConLecheX86.F2.Compose.Values.F7iCalleesC3.envFind_c3 (ro := ConLecheX86.Text.Version26.rodata)
      envFind_at_call)
    (ConLecheX86.F2.Compose.Values.F7iCalleesC3.spineFill_c3 (ro := ConLecheX86.Text.Version26.rodata))
    (ConLecheX86.F2.Compose.Values.F7iCalleesC3.spineLen_c3 (ro := ConLecheX86.Text.Version26.rodata))

theorem iotaRecAt_c3M [XHost]
    [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (M : LMap) (V : Views) (hir : IotaRecM M V) (n : Nat)
    (hB : KnotBelow (KVM M V.WL) V.Knot (n + 1)) :
    (ConLecheX86.F2.Prove.F7.RecEtaTele.iotaRecAtC (KVM M V.WL) V.Knot n).Meets 0
      (Kraken.Labels.label! "iota_rec_at") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_G7e2_iota_rec_at
  exact ConLecheX86.F2.Prove.F7.Ira.Proof.iota_rec_at_meets
    (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) V.Knot hk n
    (ConLecheX86.F2.Compose.Values.F7iCalleesC3.envFind_c3 (ro := ConLecheX86.Text.Version26.rodata)
      envFind_at_call)
    (hir n hB)
    (ConLecheX86.F2.Compose.Values.F7iCalleesC3.spineFill_c3 (ro := ConLecheX86.Text.Version26.rodata))
    (ConLecheX86.F2.Compose.Values.F7iCalleesC3.spineLen_c3 (ro := ConLecheX86.Text.Version26.rodata))

theorem recEtaTele_c3M [XHost]
    [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (recEtaTeleOut_c3M : ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
      (M : LMap) {Lb : Nat} (_ : M.Is Lb) (V : Views),
      ∃ nd : Nat, nd ≤ 65536 ∧
        ConLecheX86.F2.Prove.F7.CtxFree (KVM M V.WL) ∧
        (ConLecheX86.F2.Prove.F7.ctxOpenC (KVM M V.WL) nd).Meets 0 (Kraken.Labels.label! "ctx_open") ∧
        (inst1K (KVM M V.WL) nd).Meets 0 (Kraken.Labels.label! "inst1_m") ∧
        (mkAppK (KVM M V.WL) nd).Meets 0 (Kraken.Labels.label! "st_mk_app") ∧
        (ConLecheX86.F2.Prove.F7.ctxCloseC (KVM M V.WL) nd).Meets 0 (Kraken.Labels.label! "ctx_close") ∧
        (mkLamK (KVM M V.WL) nd).Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hSt : ∀ [XHost] (V : Views) (r : Nat) (fe : EnvV) (e : Bool) (m d : Nat) (f T : Handle),
      ConLecheX86.Prove.F11.Strict.St d (M3c.recEtaTeleHF2 e (V.Knot fe r e) fe m d f T))
    (M : LMap) {Lb : Nat} (hM : M.Is Lb) (V : Views) (hir : IotaRecM M V) (n : Nat)
    (hB : KnotBelow (KVM M V.WL) V.Knot (n + 1)) :
    (ConLecheX86.F2.Prove.F7.RecEtaTele.recEtaTeleC (KVM M V.WL) V.Knot n).Meets 0
      (Kraken.Labels.label! "rec_eta_tele") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_G7c1_rec_eta_tele
  obtain ⟨nd, hnd, hfree, hfv, hin, hap, hab, hla⟩ := recEtaTeleOut_c3M M hM V
  exact ConLecheX86.F2.Prove.F7.RecEtaTele.meets_code (KVM M V.WL) V.Knot
    (by rw [ConLecheX86.F2.Prove.F7.RecEtaTele.code_eq_text]; exact hk) n (hB n (Nat.lt_succ_self n))
    nd hnd hfree (hSt V n) hfv hin hap hab hla
    (iotaRecAt_c3M M V hir n hB)

theorem recEtaCert_c3M [XHost]
    [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (recEtaTeleOut_c3M : ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
      (M : LMap) {Lb : Nat} (_ : M.Is Lb) (V : Views),
      ∃ nd : Nat, nd ≤ 65536 ∧
        ConLecheX86.F2.Prove.F7.CtxFree (KVM M V.WL) ∧
        (ConLecheX86.F2.Prove.F7.ctxOpenC (KVM M V.WL) nd).Meets 0 (Kraken.Labels.label! "ctx_open") ∧
        (inst1K (KVM M V.WL) nd).Meets 0 (Kraken.Labels.label! "inst1_m") ∧
        (mkAppK (KVM M V.WL) nd).Meets 0 (Kraken.Labels.label! "st_mk_app") ∧
        (ConLecheX86.F2.Prove.F7.ctxCloseC (KVM M V.WL) nd).Meets 0 (Kraken.Labels.label! "ctx_close") ∧
        (mkLamK (KVM M V.WL) nd).Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hSt : ∀ [XHost] (V : Views) (r : Nat) (fe : EnvV) (e : Bool) (m d : Nat) (f T : Handle),
      ConLecheX86.Prove.F11.Strict.St d (M3c.recEtaTeleHF2 e (V.Knot fe r e) fe m d f T))
    (M : LMap) {Lb : Nat} (hM : M.Is Lb) (V : Views) (hir : IotaRecM M V) (n : Nat)
    (hB : KnotBelow (KVM M V.WL) V.Knot (n + 1)) :
    (armC (KVM M V.WL) V.Knot M3c.recEtaCertHF2 n).Meets 0
      (Kraken.Labels.label! "rec_eta_cert") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_G7c1_rec_eta_cert
  exact ConLecheX86.F2.Prove.F7.RecEtaCert.meets_code
    (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) V.Knot
    (by rw [ConLecheX86.F2.Prove.F7.RecEtaCert.code_eq_text]; exact hk) n
    (ConLecheX86.F2.Compose.Values.F7iCalleesC3.spineLen_c3 (ro := ConLecheX86.Text.Version26.rodata))
    (ConLecheX86.F2.Compose.Values.F7iCalleesC3.envFind_c3 (ro := ConLecheX86.Text.Version26.rodata)
      envFind_at_call)
    (hB n (Nat.lt_succ_self n))
    (recEtaTele_c3M recEtaTeleOut_c3M hSt M hM V hir n hB)

end ConLecheX86.F2.Compose.Supply.PartRecEtaCertM
