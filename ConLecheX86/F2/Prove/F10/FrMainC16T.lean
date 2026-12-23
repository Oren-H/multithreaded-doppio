import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F10.FrMainTextC16
import ConLecheX86.F2.Prove.F10.FrMainTwinC16
import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.F2.Compose.Supply.ResetTwin
import ConLecheX86.F2.Prove.F10.FrMainRKC16T
import ConLecheX86.F2.Prove.F10.FrMainRFC16T
import ConLecheX86.F2.Prove.F10.FrMainRET
import ConLecheX86.F2.Prove.F10.FrMainRPC16T
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F1.PgView

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Builtin ConLecheX86.Model.Prep
open ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.F1.Lines
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.FrViewC16 ConLecheX86.F2.Prove.F1.PgView
open ConLecheX86.Prove.F1.PsView (nilBytes LineAt LinesAt)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs biInitC BiCells NameW2)
open ConLecheX86.Prove.F10.BiInit (HCells RoCells HRel boolW)
open ConLecheX86.F2.Prove.F10.ResetIds (frResetC)
open ConLecheX86.Prove.F10.ResetIds (IdsRoom)
open ConLecheX86.F2.Prove.F10.Prep (HoistSpec nflag KeyFlags)
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.F2.Prove.F10.PrepC16 (prPrepC)
open ConLecheX86.Prove.F1 (GiveUpAt bytesU)
open ConLecheX86.Prove.Pins.Init (initC)

namespace ConLecheX86.F2.Prove.F10.FrMainC16.Twin
open_if_ns ConLecheX86.Prove.F10.FrMainC16.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.FrMainC16
open ConLecheX86.F2.Prove.F10.FrMain (b0 b1 b1f b2 b3 code)

variable [XHost]

/-- **`fr_main` meets its twin contract** at every placement `k` of the code, given its callees' contracts:
`bi_init` with reservation 48, `fr_reset_ids` with `dr`, `fr_parse` with `dp` (in the view of every prefix of
records), `pr_prepare` with `dq`, `pn_init` with 0, each at most the grant `D`. -/
theorem frMain_meets_code' {T : BiTabs} {F : RestFam} {room : Room} {H : HoistSpec} {HK : H.Img → H.Img → Prop} {preB : List (BitVec 8)}
    {k : Nat} (hk : XInfixAt code k) {D dr dp dq : Nat} (hD : D + 16 < 2 ^ 64) (h48 : 48 ≤ D) (hdr : dr ≤ D)
    (hdp : dp ≤ D) (hdq : dq ≤ D)
    (hbi : ∀ lr, (ConLecheX86.F2.Prove.F10.BiInit.biInitLitC T lr).Meets 48 (Kraken.Labels.label! "bi_init"))
    (hrs : (ConLecheX86.F2.Compose.Supply.ResetTwin.frResetTC (frV T)).Meets dr (Kraken.Labels.label! "fr_reset_ids"))
    (hpa : ∀ pre, (ConLecheX86.F2.Prove.F1.PsLines2.withRd (ConLecheX86.F2.Prove.Twin.frParseCT (frV T) (F.view pre) room)).Meets dp (Kraken.Labels.label! "fr_parse"))
    (hrn : ∀ pre, (ConLecheX86.F2.Prove.F1.PsLines2.withRd (ConLecheX86.F2.Prove.F1.Rn.rnFrontCT (frV T) (F.view pre) room)).Meets dp (Kraken.Labels.label! "rn_front"))
    (hpp : (ConLecheX86.F2.Prove.F10.PrepTwinC16.prPrepCK H HK).Meets dq (Kraken.Labels.label! "pr_prepare"))
    (hpn : initC.Meets 0 (Kraken.Labels.label! "pn_init"))
    (hstream : StreamOK room) (hstreamI : StreamInOK room) (hrestart : FRestart F) :
    (ConLecheX86.F2.Prove.F10.FrMainC16.Twin.frMainCT T F room H preB HK).Meets (D + 16) (Kraken.Labels.label! "fr_main") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (ConLecheX86.F2.Prove.F10.FrMainC16.Twin.cutsT room preB D x R ra t).runs_label (fun
      | .entry => ConLecheX86.F2.Prove.F10.FrMainC16.Twin.r_entry' hk D dr dp hD h48 hdr hdp hbi hrs (hpa #[]) hstream x R ra t
      | .key g => r_key' hk D x R ra t g
      | .flag g => r_flag' hk D dr dp hD hdr hdp hrs hrn hstreamI hrestart x R ra t g
      | .parsed g => ConLecheX86.F2.Prove.F10.FrMainC16.Twin.r_parsed' hk D dq hdq hpp hpn x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

theorem fr_main_meets' {T : BiTabs} {F : RestFam} {room : Room} {H : HoistSpec} {HK : H.Img → H.Img → Prop} {preB : List (BitVec 8)}
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.fr_main k) {D dr dp dq : Nat} (hD : D + 16 < 2 ^ 64)
    (h48 : 48 ≤ D) (hdr : dr ≤ D) (hdp : dp ≤ D) (hdq : dq ≤ D)
    (hbi : ∀ lr, (ConLecheX86.F2.Prove.F10.BiInit.biInitLitC T lr).Meets 48 (Kraken.Labels.label! "bi_init"))
    (hrs : (ConLecheX86.F2.Compose.Supply.ResetTwin.frResetTC (frV T)).Meets dr (Kraken.Labels.label! "fr_reset_ids"))
    (hpa : ∀ pre, (ConLecheX86.F2.Prove.F1.PsLines2.withRd (ConLecheX86.F2.Prove.Twin.frParseCT (frV T) (F.view pre) room)).Meets dp (Kraken.Labels.label! "fr_parse"))
    (hrn : ∀ pre, (ConLecheX86.F2.Prove.F1.PsLines2.withRd (ConLecheX86.F2.Prove.F1.Rn.rnFrontCT (frV T) (F.view pre) room)).Meets dp (Kraken.Labels.label! "rn_front"))
    (hpp : (ConLecheX86.F2.Prove.F10.PrepTwinC16.prPrepCK H HK).Meets dq (Kraken.Labels.label! "pr_prepare"))
    (hpn : initC.Meets 0 (Kraken.Labels.label! "pn_init"))
    (hstream : StreamOK room) (hstreamI : StreamInOK room) (hrestart : FRestart F) :
    (ConLecheX86.F2.Prove.F10.FrMainC16.Twin.frMainCT T F room H preB HK).Meets (D + 16) (Kraken.Labels.label! "fr_main") :=
  frMain_meets_code' (ConLecheX86.F2.Prove.F10.FrMain.code_eq_text ▸ hk) hD h48 hdr hdp hdq hbi hrs hpa hrn hpp hpn hstream hstreamI hrestart

end ConLecheX86.F2.Prove.F10.FrMainC16.Twin
