import ConLecheX86.F2.Compose.Closed.GenRecM
import ConLecheX86.F2.Compose.Closed.ib_gen_rec_checkDisM
import ConLecheX86.F2.Compose.F11Edges.Part277
import ConLecheX86.F2.Prove.F11.G4.P5Stated

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.F2.Compose.Closed.GenRecGrcPay

open X86WP (XHost XInfixAt)

theorem h_grc_paid :
    ConLecheX86.F2.Compose.Closed.GenRecM.grc_S @ConLecheX86.F2.Prove.F11.G4.P7.mentionsAnyHIC
      @ConLecheX86.F2.Prove.F11.Pins.EC.pinsEC @ConLecheX86.F2.Prove.F11.G4.P7.rulesOfC := by
  intro _ code ro _ P_pb P_rt P_ru T L k hk hT nd nPi nSr nNf nCc nB nF nI nLp nLz nFe ndPb ndRt ndRu ncRt hnc hn
    hpins hsr hle hal hnfs hct hft hlp hlz hfe hmot hmt hgrt hef hls hnn hlb hlpd hcr hMH hin hes hdq hO
    nPop hnPop hpopICN hPL
  exact ConLecheX86.F2.Compose.Closed.ib_gen_rec_checkDisM.ib_gen_rec_check_closed (code := code) (ro := ro)
    (fun T' nd' nc' hnc' =>
      ConLecheX86.F2.Compose.F11Edges.Part277.edge_ib_gen_rec_check__ib_class_rec_tys_ok
        (fun T'' => ConLecheX86.F2.Prove.F11.G4.P5.Stated.ib_class_rec_tys_ok_meets T'') T' nd' nc' hnc')
    P_pb P_rt P_ru T L hk hT nd nPi nSr nNf nCc nB nF nI nLp nLz nFe ndPb ndRt ndRu ncRt hnc hn
    hpins hsr hle hal hnfs hct hft hlp hlz hfe hmot hmt hgrt hef hls hnn hlb hlpd hcr hMH hin hes hdq hO
    nPop hnPop hpopICN hPL

end ConLecheX86.F2.Compose.Closed.GenRecGrcPay
