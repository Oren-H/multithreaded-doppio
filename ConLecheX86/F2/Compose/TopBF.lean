import ConLecheX86.F2.Compose.TopBXH
import ConLecheX86.F2.Compose.FrPost.FrSideKeepVW
import ConLecheX86.F2.Compose.FrPost.FrSideKeepVWPay
import ConLecheX86.F2.Compose.PinsF2MFrPost2E
import ConLecheX86.F2.Compose.Values.HpaLine

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs Code)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.F2.Compose.B (C R)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.FrPost.FrSideKeepVW (HbiV HrsV HpaV)

namespace ConLecheX86.F2.Compose.TopBF

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

noncomputable def fRec2 (h64 : System.Platform.numBits = 64) (hbiV : HbiV) (hrsV : HrsV) (hpaV : HpaV) :
    ∀ (k0 k1 : Nat) [XHost] [HostOf C R], Code C k0 → Code R k1 →
      ConLecheX86.F2.Compose.Supply.FrSideM k0 k1 :=
  fun k0 k1 _ _ hc hr =>
    ConLecheX86.F2.Compose.FrPost.FrSideKeepVW.frSideRec2VW h64 hbiV hrsV hpaV k0 k1 hc hr

/-- The frame of this side holds the areas that are zero when the file has been read. -/
theorem frF_areas (h64 : System.Platform.numBits = 64) (hbiV : HbiV) (hrsV : HrsV) (hpaV : HpaV) (k0 k1 : Nat) [XHost] [HostOf C R] (hc : Code C k0) (hr : Code R k1)
    (a : ConLecheX86.Check.CallArgs) : (fRec2 h64 hbiV hrsV hpaV k0 k1 hc hr).side.FrF a ⊢ ConLecheX86.F2.Compose.FrPost.AreasZero.AreasZ a ∗ anyHeap := by
  have hF : (fRec2 h64 hbiV hrsV hpaV k0 k1 hc hr).side.FrF a = (ConLecheX86.F2.Compose.FrPost.FrameJ5.FrFJ5 a ∗ ConLecheX86.F2.Compose.PinsM.Keep.KeepR a) :=
    ConLecheX86.F2.Compose.FrPost.FrSideKeepVW.frSideRec2VW_FrF h64 hbiV hrsV hpaV k0 k1 hc hr a
  rw [hF]
  exact ConLecheX86.F2.Compose.FrPost.AreasZero.sep_drop_right (ConLecheX86.F2.Compose.FrPost.AreasZero.frFJ5_areas a)

/-- And the word 0 behind the place of the state block's copy. -/
theorem frF_off (h64 : System.Platform.numBits = 64) (hbiV : HbiV) (hrsV : HrsV) (hpaV : HpaV) (k0 k1 : Nat) [XHost] [HostOf C R] (hc : Code C k0) (hr : Code R k1)
    (a : ConLecheX86.Check.CallArgs) :
    (fRec2 h64 hbiV hrsV hpaV k0 k1 hc hr).side.FrF a ⊢ ((ConLecheX86.Prove.F9.ClCheck.Wof a + 57741312#64) ↦₆₄ 0#64) ∗ anyHeap := by
  have hF : (fRec2 h64 hbiV hrsV hpaV k0 k1 hc hr).side.FrF a = (ConLecheX86.F2.Compose.FrPost.FrameJ5.FrFJ5 a ∗ ConLecheX86.F2.Compose.PinsM.Keep.KeepR a) :=
    ConLecheX86.F2.Compose.FrPost.FrSideKeepVW.frSideRec2VW_FrF h64 hbiV hrsV hpaV k0 k1 hc hr a
  rw [hF]
  unfold ConLecheX86.F2.Compose.PinsM.Keep.KeepR ConLecheX86.F2.Compose.Again0
  refine ConLecheX86.F2.Compose.FrPost.AreasZero.sep_drop (ConLecheX86.F2.Compose.FrPost.AreasZero.sep_drop (ConLecheX86.F2.Compose.FrPost.AreasZero.sep_drop ?_))
  exact entails_trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right (entails_anyHeap _))

theorem hfr2_fRec2 (h64 : System.Platform.numBits = 64) (hbiV : HbiV) (hrsV : HrsV) (hpaV : HpaV) :
    ∀ (k0 k1 : Nat) [XHost] [HostOf C R] (hc : Code C k0) (hr : Code R k1),
      ConLecheX86.F2.Compose.Supply.Hfr2M k0 k1 (fRec2 h64 hbiV hrsV hpaV k0 k1 hc hr) := by
  intro k0 k1 _ _ hc hr
  unfold ConLecheX86.F2.Compose.Supply.Hfr2M
  refine ⟨?_, frF_areas h64 hbiV hrsV hpaV k0 k1 hc hr, frF_off h64 hbiV hrsV hpaV k0 k1 hc hr⟩
  intro a e e' h14 h15 hsp hok hb hi hp hw hbs hpbs hg hres hpa
  have h := ConLecheX86.F2.Compose.PinsM.FrPost2E.fr_post2_VW_E h64
    (by intro _ _ k0 k1; exact ConLecheX86.F2.Compose.FrPost.HEPay.hE_qAt h64)
    (ConLecheX86.F2.Compose.Supply.PayHcellsF2.pay_hcells_closed h64) k0 k1 hc hr
    a e e' h14 h15 hsp hok hb hi hp hw hbs hpbs hg
  have hx : (fRec2 h64 hbiV hrsV hpaV k0 k1 hc hr).side.frx = ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5M.frxM :=
    ConLecheX86.F2.Compose.FrPost.FrSideKeepVW.frSideRec2VW_frx h64 hbiV hrsV hpaV k0 k1 hc hr
  rw [hx, ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5M.frxM_ok hok] at hres ⊢
  have hF : (fRec2 h64 hbiV hrsV hpaV k0 k1 hc hr).side.FrF a =
      (ConLecheX86.F2.Compose.FrPost.FrameJ5.FrFJ5 a ∗ ConLecheX86.F2.Compose.PinsM.Keep.KeepR a) :=
    ConLecheX86.F2.Compose.FrPost.FrSideKeepVW.frSideRec2VW_FrF h64 hbiV hrsV hpaV k0 k1 hc hr a
  rw [hF]
  exact h hres hpa

noncomputable def fRec2P (h64 : System.Platform.numBits = 64) (hpaV : HpaV) :
    ∀ (k0 k1 : Nat) [XHost] [HostOf C R], Code C k0 → Code R k1 →
      ConLecheX86.F2.Compose.Supply.FrSideM k0 k1 :=
  fRec2 h64 ConLecheX86.F2.Compose.FrPost.FrSideKeepVWPay.hbiV ConLecheX86.F2.Compose.FrPost.FrSideKeepVWPay.hrsV
    hpaV

theorem hfr2_fRec2P (h64 : System.Platform.numBits = 64) (hpaV : HpaV) :
    ∀ (k0 k1 : Nat) [XHost] [HostOf C R] (hc : Code C k0) (hr : Code R k1),
      ConLecheX86.F2.Compose.Supply.Hfr2M k0 k1 (fRec2P h64 hpaV k0 k1 hc hr) :=
  hfr2_fRec2 h64 ConLecheX86.F2.Compose.FrPost.FrSideKeepVWPay.hbiV
    ConLecheX86.F2.Compose.FrPost.FrSideKeepVWPay.hrsV hpaV

end ConLecheX86.F2.Compose.TopBF
