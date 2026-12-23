import ConLecheX86.F2.Compose.TopBXH
import ConLecheX86.F2.Compose.FrPost.FrSideKeepVW
import ConLecheX86.F2.Compose.FrPost.FrSideKeepVWPay
import ConLecheX86.F2.Compose.PinsF2MFrPost2E
import ConLecheX86.F2.Compose.Values.HpaPluggedB

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs Code)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.F2.Compose.B (C R)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.FrPost.FrSideKeepVW (HbiV HrsV HpaV HrnV)

namespace ConLecheX86.F2.Compose.TopBF

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

noncomputable def fRec2 (h64 : System.Platform.numBits = 64) (hbiV : HbiV) (hrsV : HrsV) (hpaV : HpaV) (hrnV : HrnV) :
    ∀ (k0 k1 : Nat) [XHost] [HostOf C R], Code C k0 → Code R k1 →
      ConLecheX86.F2.Compose.Supply.FrSideM k0 k1 :=
  fun k0 k1 _ _ hc hr =>
    ConLecheX86.F2.Compose.FrPost.FrSideKeepVW.frSideRec2VW h64 hbiV hrsV hpaV hrnV k0 k1 hc hr

theorem hfr2_fRec2 (h64 : System.Platform.numBits = 64) (hbiV : HbiV) (hrsV : HrsV) (hpaV : HpaV) (hrnV : HrnV) :
    ∀ (k0 k1 : Nat) [XHost] [HostOf C R] (hc : Code C k0) (hr : Code R k1),
      ConLecheX86.F2.Compose.Supply.Hfr2M k0 k1 (fRec2 h64 hbiV hrsV hpaV hrnV k0 k1 hc hr) := by
  intro k0 k1 _ _ hc hr
  unfold ConLecheX86.F2.Compose.Supply.Hfr2M
  intro a e e' h14 h15 hsp hok hb hi hp hw hbs hpbs hg hres hpa
  have h := ConLecheX86.F2.Compose.PinsM.FrPost2E.fr_post2_VW_E h64
    (by intro _ _ k0 k1; exact ConLecheX86.F2.Compose.FrPost.HEPay.hE_qAt h64)
    (ConLecheX86.F2.Compose.Supply.PayHcellsF2.pay_hcells_closed h64) k0 k1 hc hr
    a e e' h14 h15 hsp hok hb hi hp hw hbs hpbs hg
  have hx : (fRec2 h64 hbiV hrsV hpaV hrnV k0 k1 hc hr).side.frx = ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5M.frxM :=
    ConLecheX86.F2.Compose.FrPost.FrSideKeepVW.frSideRec2VW_frx h64 hbiV hrsV hpaV hrnV k0 k1 hc hr
  rw [hx, ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5M.frxM_ok hok] at hres ⊢
  have hF : (fRec2 h64 hbiV hrsV hpaV hrnV k0 k1 hc hr).side.FrF a =
      (ConLecheX86.F2.Compose.FrPost.FrameJ5.FrFJ5 a ∗ ConLecheX86.F2.Compose.PinsM.Keep.KeepR a) :=
    ConLecheX86.F2.Compose.FrPost.FrSideKeepVW.frSideRec2VW_FrF h64 hbiV hrsV hpaV hrnV k0 k1 hc hr a
  rw [hF]
  exact h hres hpa

noncomputable def fRec2P (h64 : System.Platform.numBits = 64) (hpaV : HpaV) (hrnV : HrnV) :
    ∀ (k0 k1 : Nat) [XHost] [HostOf C R], Code C k0 → Code R k1 →
      ConLecheX86.F2.Compose.Supply.FrSideM k0 k1 :=
  fRec2 h64 ConLecheX86.F2.Compose.FrPost.FrSideKeepVWPay.hbiV ConLecheX86.F2.Compose.FrPost.FrSideKeepVWPay.hrsV
    hpaV hrnV

theorem hfr2_fRec2P (h64 : System.Platform.numBits = 64) (hpaV : HpaV) (hrnV : HrnV) :
    ∀ (k0 k1 : Nat) [XHost] [HostOf C R] (hc : Code C k0) (hr : Code R k1),
      ConLecheX86.F2.Compose.Supply.Hfr2M k0 k1 (fRec2P h64 hpaV hrnV k0 k1 hc hr) :=
  hfr2_fRec2 h64 ConLecheX86.F2.Compose.FrPost.FrSideKeepVWPay.hbiV
    ConLecheX86.F2.Compose.FrPost.FrSideKeepVWPay.hrsV hpaV hrnV

end ConLecheX86.F2.Compose.TopBF
