import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Closed.BrdTopM
import ConLecheX86.F2.Prove.F11.Iota.AnnEq
import ConLecheX86.F2.Compose.Bridge.LiftX
import ConLecheX86.F2.Prove.F11.Iota.PartsStated
import ConLecheX86.F2.Compose.Bridge.MakerLListXM
import ConLecheX86.F2.Compose.AllF5Of
import ConLecheX86.F2.Prove.F5c.ILPGoMeets
import ConLecheX86.F2.Prove.F5c.CtFacts
import ConLecheX86.F2.Compose.Closed.PartLiftGo
import ConLecheX86.F2.Compose.Closed.C3ClosedDis
import ConLecheX86.F2.Compose.Closed.BlockReadsC3MDis
import ConLecheX86.F2.Prove.F11.Iota.RecOf
import ConLecheX86.F2.Prove.F11.Iota.MinorsFromLoop
import ConLecheX86.F2.Prove.F11.Iota.RecOfTele
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.F11.Iota.MinorsFromLoopText
import ConLecheX86.F2.Prove.F11.Iota.RecOfText
import ConLecheX86.F2.Prove.F11.Iota.AnnEqText
import ConLecheX86.F2.Compose.F5WalkText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed.RrClosed

theorem partsAtCallees : ConLecheX86.F2.Compose.Closed.PartsAtM.Callees where
  instLiftXK_meets_of := fun T L nd _ hown henv =>
    ConLecheX86.F2.Compose.Bridge.LiftX.instLiftXK_meets_of T L nd hown henv
  instLiftXK_env_of_native_dw := fun T L IV _ _ _ hD hnd hmk h =>
    ConLecheX86.F2.Compose.Bridge.LiftX.instLiftXK_env_of_native_dw T L IV hD hnd hmk h
  ib_iota_parts_at_meets := fun T L _ hk n0 n1 n2 n3 n4 n5 n6 n7 n8 hn1 hn2 hn3 hn4 hn6 hn7 hn8
      hal hll hlp hbv hilp hsp hil hsl hsf =>
    ConLecheX86.F2.Prove.F11.Iota.PA.ib_iota_parts_at_meets T L hk n0 n1 n2 n3 n4 n5 n6 n7 n8
      hn1 hn2 hn3 hn4 hn6 hn7 hn8 hal hll hlp hbv hilp hsp hil hsl hsf
  mkLListXK_of_mkLListCM := fun M _ LW T hV L _ h nd =>
    ConLecheX86.F2.Compose.Bridge.MakerLListXM.mkLListXK_of_mkLListCM M LW T hV L h nd

theorem partsAtClosedCallees : ConLecheX86.F2.Compose.Closed.PartsAtM.ClosedCallees where
  allF5_of_c3 := fun ro V =>
    ConLecheX86.F2.Compose.allF5_of_c3 ro V
      (fun hk cal => ConLecheX86.F2.Prove.F5c.ILPGo.inst_lparams_meets hk cal)
      ConLecheX86.F2.Prove.F5c.CtAt.Facts.ilp_res
  inst_lift_tab := fun hk hkl cal h32 dd =>
    ConLecheX86.F2.Compose.F5Walk.instLift_of_callees cal hk hkl h32 dd
  walkCallees_c3 := @fun ro _ _ i0 st0 _ hdm =>
    ConLecheX86.F2.Compose.Closed.PartLiftGo.walkCallees_c3 (ro := ro) i0 st0 hdm

theorem hBR_closed : ConLecheX86.F2.Compose.Closed.BrdTopM.HBlockReads ConLecheX86.Text.Version37.rodata :=
  ConLecheX86.F2.Compose.Closed.BlockReadsC3MDis.ib_block_reads_c3m_dis2 (ro := ConLecheX86.Text.Version37.rodata)
    (fun T L _ hk nd nd1 nd2 h64 hnd1 hnd2 hal hsl hsf hmf hsp hdv =>
      ConLecheX86.F2.Prove.F11.Iota.RecOf.ib_iota_rec_of_meets T L hk nd nd1 nd2 h64 hnd1 hnd2
        hal hsl hsf hmf hsp hdv)
    (fun T _ hk hal hsl hpt =>
      ConLecheX86.F2.Prove.F11.Iota.MinorsFrom.ib_minors_from_meetsC T hk 0 hal hsl hpt)
    (fun T _ hk => ConLecheX86.F2.Prove.F11.Iota.RecOf.Tele.ib_pi_tele_meets T hk)

variable [XHost]

/-- **`RrCallees` relative to `HAnnIdent` alone.** -/
theorem rr_of (ann_ident : ConLecheX86.F2.Compose.Closed.BrdTopM.HAnnIdent) :
    ConLecheX86.F2.Compose.Closed.BrdTopM.RrCallees where
  hAe := fun W I hI _ hk nd n hH hlv hai =>
    ConLecheX86.F2.Prove.F11.Iota.AnnEq.ib_ann_eq_meets W (I := I) hI hk nd n hH hlv hai
  parts_at := partsAtCallees
  parts_at_closed := partsAtClosedCallees
  w108 := ConLecheX86.F2.Compose.Closed.C3ClosedDis.part108Callees_closed
  ann_ident := ann_ident

section Consumer

variable [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]

end Consumer

end ConLecheX86.F2.Compose.Closed.RrClosed
