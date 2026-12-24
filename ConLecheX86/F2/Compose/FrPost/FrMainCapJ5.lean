import ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Compose.FrPost.PostJ
import ConLecheX86.F2.Compose.FrPost.FrontGrows
import ConLecheX86.F2.Compose.FrPost.Assemble

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.F2.Prove.F10.HoistRoom (hoistV)
open ConLecheX86.F2.Prove.F1.PgView (lineFc)
open ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5 (xgJ5)

namespace ConLecheX86.F2.Compose.FrPost.FrMainCapJ5

/-- **The pinned table run over `runStepsF2` grows the store**: its store is well formed and `Kept.Grows` the
entry's. -/
theorem run_grows {st : ConLecheX86.Model.Store} {r : ConLecheX86.Model.Builtin.BiSt} (hctx : st.ctx = []) (hwf : st.WF)
    (hr : ConLecheX86.Model.Builtin.runStepsF2 ConLecheX86.Model.Builtin.biStrs ConLecheX86.Model.Builtin.biSteps
      ⟨st, ConLecheX86.Model.Builtin.emptyH, []⟩ = some r) :
    r.st.WF ∧ ConLecheX86.Link.Kept.Grows st r.st := by
  have hT := ConLecheX86.Link.biTable_ok
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hT
  obtain ⟨g, hg, -⟩ := hT
  have h := ConLecheX86.Link.runSteps_specF2 (r := ⟨st, ConLecheX86.Model.Builtin.emptyH, []⟩)
    (g := ⟨ConLecheX86.Link.emptyG, []⟩) hctx hwf
    (ConLecheX86.Link.rel_empty st) (by simp [ConLecheX86.Link.FRel]) hr hg
  exact ⟨h.1, h.2.1⟩

variable [XHost]

/-- **The return store's cap from the front's growth**: the table run's equation of the post, from the block's
foot `Store.empty2 (mapOf a).arenaLimit`, grows the store to `g.rN.st`; given that the front grows `g.rN.st`
to `g.p3.st`, `Grows.ext.cap` keeps the cap. -/
theorem cap_of_frontG {room : ConLecheX86.Model.Parse.Room} {preB : List (BitVec 8)} (a : CallArgs)
    (hok : ElOK a)
    (g : ConLecheX86.F2.Prove.F10.FrMainC16.Out (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a))
      (lineFc (mapOf a).cStrbuf) hoistV) (S B : BitVec 64)
    (h : ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ room preB (xgJ5 a) g S B)
    (hG : g.rN.st.WF → ConLecheX86.Link.Kept.Grows g.rN.st g.p3.st) :
    g.p3.st.cap = (mapOf a).arenaLimit := by
  obtain ⟨hrun, -⟩ := h
  have hc := (mapOf_is hok).limit_range2
  have hwf0 : (ConLecheX86.Model.Store.empty2 (mapOf a).arenaLimit).WF := ConLecheX86.Link.empty2_WF hc.1 hc.2
  have hm : (xgJ5 a).bi.mws = ConLecheX86.Model.Builtin.biSteps :=
    ConLecheX86.F2.Compose.Bridge.FrPreGhost.biG_mws _
      (ConLecheX86.F2.Compose.Bridge.FrPreSplit12J.viOfLM (mapOf a) (Wof a) a.b.size) a
  have hrun' : ConLecheX86.Model.Builtin.runStepsF2 ConLecheX86.Model.Builtin.biStrs
      ConLecheX86.Model.Builtin.biSteps
      ⟨ConLecheX86.Model.Store.empty2 (mapOf a).arenaLimit, ConLecheX86.Model.Builtin.emptyH, []⟩ = some g.rN := by
    rw [hm] at hrun
    exact hrun
  have g1 := run_grows rfl hwf0 hrun'
  exact (g1.2.trans (hG g1.1)).ext.cap

/-- **The return store's cap at the block's ghost** is the map's arena limit. -/
theorem cap_of_postJ5 {room : ConLecheX86.Model.Parse.Room} {preB : List (BitVec 8)} (a : CallArgs)
    (hok : ElOK a)
    (g : ConLecheX86.F2.Prove.F10.FrMainC16.Out (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a))
      (lineFc (mapOf a).cStrbuf) hoistV) (S B : BitVec 64)
    (h : ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ room preB (xgJ5 a) g S B) :
    g.p3.st.cap = (mapOf a).arenaLimit := by
  refine cap_of_frontG a hok g S B h ?_
  obtain ⟨-, h0, h1, h2, h3, -⟩ := h
  exact fun hwf => (ConLecheX86.F2.Compose.FrPost.Grows.frontGrows hwf h0 h1 h2 h3).2

end ConLecheX86.F2.Compose.FrPost.FrMainCapJ5
