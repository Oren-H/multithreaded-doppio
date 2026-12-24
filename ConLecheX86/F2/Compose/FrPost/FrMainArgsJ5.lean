import ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Compose.Values.FrArgsFc
import ConLecheX86.F2.Compose.Values.FrArgsM
import ConLecheX86.F2.Compose.Supply.PartFlags
import ConLecheX86.F2.Compose.FrPost.FrontModel
import ConLecheX86.F2.Compose.Bridge.FrPreHcellsC16
import ConLecheX86.F2.Compose.Bridge.FrPreIdsM
import ConLecheX86.F2.Compose.Bridge.FrPreViM
import ConLecheX86.F2.Compose.Bridge.FrPreGhostM
import ConLecheX86.F2.Compose.Values.FrPreDeclM
import ConLecheX86.F2.Compose.Values.PartFrSideM
import ConLecheX86.F2.Compose.ValuePrelude
import ConLecheX86.F2.Prove.F9.FrPreLCellsM
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Store.Link2
import ConLecheX86.Prove.F10.BiInit.RoKeep249
import ConLecheX86.Compose.Bridge.FrAccBiRo
import ConLecheX86.Prove.View.HSlots
import ConLecheX86.F2.Compose.ValuePreludeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Builtin
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.F2.Prove.F10.HoistRoom (hoistV)
open ConLecheX86.F2.Prove.F10.FrMainC16 (frMainC)
open ConLecheX86.F2.Prove.F1.PgView (lineFc)
open ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5 (xgJ5)
open ConLecheX86.F2.Compose.Values.FrPreDeclM (declImg0)

namespace ConLecheX86.F2.Compose.FrPost.FrMainArgsJ5

variable [XHost]

theorem argsOK_xgJ5 (a : CallArgs) (hb : BootOK a) (hok : ElOK a) (hs : SliceOk a.work a.wlen) :
    ConLecheX86.F2.Prove.F10.BiInit.ArgsOK (xgJ5 a).bi := by
  have hM := mapOf_is hok
  have hT := hM.tabLogs
  have hc := hM.limit_range2
  have hW := ConLecheX86.F2.Compose.ValuesM.wEnd_of_call hb hok hs
  have hal := ConLecheX86.Prove.F9.FrPreLCells.wal_of_call a hs hb
  have hg := hM.tgen_geom
  have hH0 : (xgJ5 a).bi.H0 = emptyH := rfl
  refine ConLecheX86.F2.Compose.Supply.PartFlags.argsOK_of_entry (xgJ5 a).bi (cap := (mapOf a).arenaLimit)
    rfl rfl rfl rfl rfl
    (ConLecheX86.F2.Compose.Bridge.FrPreGhostM.biGM_mws (mapOf a) _
      (ConLecheX86.F2.Compose.Bridge.FrPreSplit12J.viOfLM (mapOf a) (Wof a) a.b.size) a)
    (ConLecheX86.F2.Prove.F0.LayoutM.empty_okM (mapOf a) hT hc (Wof a) a.b.size hW hal hg).1 rfl
    ⟨ConLecheX86.F2.Compose.Bridge.FrPreViM.viOf_ok (mapOf a) hT hc (Wof a) a.b.size hW hal hg,
      List.length_replicate⟩
    ⟨?_, ?_⟩ ?_ ?_
  · show (List.replicate ConLecheX86.F2.Model.Layout.C_BIH (0 : BitVec 32)).length = _
    rw [List.length_replicate]
    rfl
  · intro i h hh
    rw [hH0] at hh
    exact absurd hh (by simp [emptyH])
  · show (biSteps.map (BitVec.ofNat 64)).length < 2 ^ 60
    rw [List.length_map, ConLecheX86.Compose.Bridge.FrAccBiRo.biSteps_length]
    decide
  · show biStrs.length < 2 ^ 60
    rw [ConLecheX86.Compose.Bridge.FrAccBiRo.biStrs_length]
    decide

theorem biFlags_xgJ5 (a : CallArgs) (hok : ElOK a) :
    ConLecheX86.F2.Prove.F10.FrMainC16.BiFlags (xgJ5 a).bi := by
  have hc := (mapOf_is hok).limit_range2
  have hwf : (Store.empty2 (mapOf a).arenaLimit).WF := ConLecheX86.Link.empty2_WF hc.1 hc.2
  have hm : (xgJ5 a).bi.mws = biSteps :=
    ConLecheX86.F2.Compose.Bridge.FrPreGhostM.biGM_mws (mapOf a) _
      (ConLecheX86.F2.Compose.Bridge.FrPreSplit12J.viOfLM (mapOf a) (Wof a) a.b.size) a
  intro rN hr
  have hr' : runStepsF2 biStrs biSteps ⟨Store.empty2 (mapOf a).arenaLimit, emptyH, []⟩ = some rN := by
    rw [hm] at hr; exact hr
  obtain ⟨o, ho, -, -⟩ := ConLecheX86.F2.Compose.FrPost.biInitT_of_run rfl hwf hr'
  exact ConLecheX86.F2.Compose.Supply.PartFlags.biFlags_of_biInitT (xgJ5 a).bi rfl hwf rfl hm rfl rfl ho rN hr

theorem fok_xgJ5 (a : CallArgs) (hb : BootOK a) (hok : ElOK a) (hs : SliceOk a.work a.wlen) :
    ConLecheX86.Prove.Store.LitResOK (xgJ5 a).bi.st ((lineFc (mapOf a).cStrbuf).lit (xgJ5 a).wi) ∧
      ∀ rN p, runStepsF2 (xgJ5 a).bi.bs (xgJ5 a).bi.mws (xgJ5 a).bi.r0 = some rN → startMF2 rN.st = .ok p →
        (lineFc (mapOf a).cStrbuf).ok #[] p (xgJ5 a).wi := by
  have hM := mapOf_is hok
  have hW := ConLecheX86.F2.Prove.F9.FrPreLCellsM.noWrap_of_call a hs hb hok
  refine ⟨ConLecheX86.Prove.F9.FrPreLitFlags.litResOK_zero rfl rfl, ?_⟩
  exact ConLecheX86.F2.Compose.Values.FrArgsM.lineFc_ok_of_run hM (Wof a) (declImg0 (mapOf a) (Wof a)) hW
    (ConLecheX86.F2.Compose.Values.FrPreDeclM.declImg0_bb64 hM (Wof a) hW)
    (ConLecheX86.F2.Compose.Values.FrPreDeclM.declImg0_db64 hM (Wof a) hW)
    (ConLecheX86.F2.Compose.Values.FrPreDeclM.declImg0_cap32 hM (Wof a)) _ _ _ rfl rfl

theorem hargs_xgJ5 {room : Room} (a : CallArgs) (e : MachineData)
    (hb : BootOK a) (hok : ElOK a) (hs : SliceOk a.work a.wlen) (hbsz : a.b.size < 2 ^ 64) :
    (frMainC (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) room hoistV
      ConLecheX86.F2.Compose.Value.prelude3).args (xgJ5 a) e :=
  ConLecheX86.F2.Compose.Values.FrArgsFc.fr_args_c16_wiOf (mapOf_is hok) (Wof a) e (xgJ5 a) rfl rfl
    (argsOK_xgJ5 a hb hok hs) (biFlags_xgJ5 a hok)
    (ConLecheX86.F2.Compose.Bridge.FrPreIdsM.idsReset0 (mapOf_is hok) (Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.xlimM_ok _ _))
    (ConLecheX86.F2.Compose.Values.FrPreDeclM.declsOK_init (mapOf_is hok) (Wof a))
    (fok_xgJ5 a hb hok hs) ConLecheX86.F2.Compose.Value.prelude3_lt
    (by
      rw [show (xgJ5 a).inB.length = a.b.size from ConLecheX86.Prove.F9.ClCheck.Fix.bytesOf_length a.b]
      exact hbsz)
    (fun st img all d hn hc hbc => ConLecheX86.F2.Compose.Bridge.FrPreHcellsC16.hneeds_of a hok st img all d hn hc hbc)

end ConLecheX86.F2.Compose.FrPost.FrMainArgsJ5

/-! ## The axioms of what this file adds -/
