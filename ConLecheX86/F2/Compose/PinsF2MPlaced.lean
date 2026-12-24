import ConLecheX86.F2.Compose.Placed
import ConLecheX86.F2.Again.AtEntryText
import ConLecheX86.F2.Again.AtReadingText
import ConLecheX86.F2.Compose.FrPost.PartObJS
import ConLecheX86.F2.Compose.FrPost.HqMM
import ConLecheX86.F2.Compose.FrPost.HpostTAtQ
import ConLecheX86.F2.Prove.F10.FrMainKeepVW

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof)

namespace ConLecheX86.F2.Compose.PinsM

theorem placed_qAt [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] (k0 k1 : Nat) (a : CallArgs)
    (g : ConLecheX86.F2.Prove.F10.FrMainC16.Out
      (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a))
      (ConLecheX86.F2.Prove.F1.PgView.lineFc (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cStrbuf) ConLecheX86.F2.Prove.F10.HoistRoom.hoistV)
    (hc : ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a)
    (hf : ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a))
    (hb : ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).bi.vi g.vi ∧
      ConLecheX86.F2.Prove.F10.FrMainC16.TwinB.BaseKeep (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).wi g.wi) :
    PlacedQ a (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g) := by
  have hent := ConLecheX86.F2.Again.atEntry_front a g hc hf hb
  have hread := ConLecheX86.F2.Again.atReading_front a hc.1 g hf
  have hbase := (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.keepsVW_parts ⟨hf, hb⟩).2
  have hlen : g.ord.length ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cDecl :=
    ConLecheX86.F2.Compose.FrPost.PartObJS.ord_length_le_cDecl (ConLecheX86.F2.Compose.FrPost.HqMM.xgJ5_XgJS a)
      (ConLecheX86.F2.Compose.Supply.PostFactsT.facts_landed hf)
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨⟨hdo, -⟩, -⟩, -, -, -, -, hH, -, hkeep, -, hgeo, -, -⟩ := hf
  have hdl : (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.dw.length = 4 * (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cDecl := by
    have h1 : (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.dw.length = 4 * (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.cap := hdo.dlen
    have h2 : (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.cap = ((ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).wi : ConLecheX86.Prove.F1.PgView.LImg).d.cap := hkeep.2.1
    rw [h1, h2]; rfl
  have hbl : (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.bw.length = (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cBlock := by
    have h1 : (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.bw.length = (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.bcap := hdo.blen
    have h2 : (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.bcap = ((ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).wi : ConLecheX86.Prove.F1.PgView.LImg).d.bcap := hkeep.2.2.1
    rw [h1, h2]; rfl
  have hus : g.img.us.length = (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).arenaLimit := by
    rw [hgeo.len]
    show (List.replicate (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).arenaLimit (0 : BitVec 32)).length = _
    simp
  have hl : g.hs.length = 4096 := hH.1
  have hol : (g.ord.map (BitVec.ofNat 32)).length = g.ord.length := List.length_map _
  refine ⟨⟨hbase.1, ?_, hbase.2.1, ?_, rfl, ?_, ?_, ?_⟩, hent, hread⟩
  · show 8 * (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.dw.length ≤ _
    rw [hdl]; omega
  · show 8 * (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.bw.length ≤ _
    rw [hbl]; exact Nat.le_refl _
  · show 4 * (g.ord.map (BitVec.ofNat 32)).length ≤ _
    rw [hol]; omega
  · show 4 * g.img.us.length ≤ _
    rw [hus]; exact Nat.le_refl _
  · show 8192 + 4 * g.hs.length ≤ _
    rw [hl]; decide

end ConLecheX86.F2.Compose.PinsM
