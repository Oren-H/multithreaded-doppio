import ConLecheX86.F2.Compose.Supply.CtxCloseSupply
import ConLecheX86.F2.Compose.Supply.LrSupplyWalk
import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Prove.Walk.CtxGnMeets
import ConLecheX86.F2.Prove.Walk.CtxGnOld
import ConLecheX86.F2.Prove.Walk.CtxGnRun
import ConLecheX86.F2.Prove.Walk.CtxGnText
import ConLecheX86.F2.Prove.Walk.CtxGnEach
import ConLecheX86.F2.Prove.Walk.ClBackText
import ConLecheX86.F2.Prove.Walk.CtxCodeText
import ConLecheX86.F2.Prove.Ctx.PlaceMeets
import ConLecheX86.Hand.Memo.WkLook

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.CtxGnSupply

open ConLecheX86.F2.Compose.Supply.CtxCloseSupply (C3 RO GnCal)

theorem look_c3 [XHost] [HostOf C3 RO] : ConLecheX86.F2.Prove.Walk.Wn.Key.KLookRuns := by
  obtain ⟨_, hw⟩ := ConLecheX86.F2.Compose.Supply.ZeroWords.walk_keep_placed (ro := RO)
  obtain ⟨_, _, _, _, _, _, q⟩ := ConLecheX86.F2.Prove.Walk.WkCode.placed hw
  exact ⟨ConLecheX86.F2.Prove.Walk.Wn.Look.look_runsK q.look, let ⟨_, hf⟩ := q.full; ⟨_, hf.append_left⟩⟩

theorem place_c3 [XHost] [HostOf C3 RO] : ConLecheX86.F2.Prove.Ctx.ctxPlaceP.Meets (Kraken.Labels.label! "ctx_place") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_ctx
  obtain ⟨_, hck⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_close_keep
  rw [← ConLecheX86.F2.Prove.Walk.CtxCode.code_eq_text] at hk
  exact ConLecheX86.F2.Prove.Ctx.ctx_place_meets hk.append_right (ConLecheX86.F2.Prove.Walk.CtxGnCode.placed hck).2.2 look_c3

theorem gnCal_c3 [XHost] [HostOf C3 RO] : GnCal := by
  obtain ⟨_, hir⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  obtain ⟨_, hck⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_close_keep
  obtain ⟨_, _, _, _, _, _, hp⟩ := ConLecheX86.F2.Prove.Walk.walks_placed hir
  obtain ⟨hgn, hold, -⟩ := ConLecheX86.F2.Prove.Walk.CtxGnCode.placed hck
  obtain ⟨_, hwas⟩ := ConLecheX86.F2.Compose.Supply.ZeroWords.walk_was_placed (ro := RO)
  obtain ⟨_, _, _, _, _, _, hw⟩ := ConLecheX86.F2.Prove.Walk.WasCode.placed hwas
  obtain ⟨_, hbk⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_walk_back2
  rw [ConLecheX86.F2.Prove.Walk.walk_back2_text] at hbk
  have clear := (ConLecheX86.F2.Compose.Supply.LrSupply.walks_of_place hir).clear (ConLecheX86.F2.Compose.Supply.ZeroWords.zero_words (ro := RO))
    (ConLecheX86.F2.Compose.Supply.ZeroWords.walk_keep_placed (ro := RO))
  exact
    { clear := clear
      place := place_c3
      gn := fun _ _ cal hgo dd =>
        have old := ConLecheX86.F2.Prove.Walk.CtxGn.ctxGnOld_meets hold hp.old cal.wrap hgo
        ConLecheX86.F2.Prove.Walk.gnRunC_each fun e => ConLecheX86.F2.Prove.Walk.CtxDoor.ctxGnRun_meets hw.ctxRun hbk clear
          (ConLecheX86.F2.Prove.Walk.CtxGn.ctxGn_meets hgn _ 32 (by decide) cal.keep cal.decl cal.app cal.lam cal.pi cal.bvar cal.letE cal.proj place_c3 look_c3 old dd) (old dd) e }

end ConLecheX86.F2.Compose.Supply.CtxGnSupply
