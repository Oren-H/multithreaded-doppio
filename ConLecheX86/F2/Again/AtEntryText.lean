import ConLecheX86.F2.Again.AtEntry
import ConLecheX86.F2.Compose.PinsF2MHsuppWT
import ConLecheX86.F2.Compose.PinsF2MHsuppAsm
import ConLecheX86.F2.Compose.HostT
import ConLecheX86.F2.Compose.PinsF2M

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.F2.Compose.ValueM (mapAtOf mapAtOf_M)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (mapOf mapOf_is)

namespace ConLecheX86.F2.Again

/-- **The front's exit is at the entry's layout.** -/
theorem atEntry_front [XHost] {code ro : Program} {k0 k1 : Nat} (a : CallArgs) (g : ConLecheX86.F2.Compose.FrPost.GhostAt.OutJ a)
    (hc : ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ code ro k0 k1 a)
    (hf : ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a))
    (hk : ConLecheX86.F2.Compose.PinsM.HsuppAsm.BK a g) : AtEntry a (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0 := by
  have hok := hc.1
  have hM : (mapAtOf a).M = mapOf a := mapAtOf_M hok
  have hk' := ConLecheX86.F2.Prove.F10.FrMainC16.Keep.keepsVW_parts ⟨hf, hk⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hgeo, -, -⟩ := hf
  obtain ⟨hb1, hl1, hb2, hl2, hb3, hl3⟩ := hgeo.tabs
  refine ⟨⟨g.p3.st, g.img, g.vi.1, g.vi.2, List.replicate ConLecheX86.Hand.Kept.FrLater.CAP 0#32, g.hs, g.wi, _, rfl⟩, ?_⟩
  show StorePlaces (mapAtOf a).M (Wof a) g.img g.vi.1
  rw [hM]
  refine ⟨?_, hb1, by rw [hl1]; exact Nat.min_le_right _ _, hb2, by rw [hl2]; exact Nat.min_le_right _ _, hb3, by rw [hl3]; exact Nat.min_le_right _ _, ?_, ?_, ?_⟩
  · rw [hgeo.len]
    show (List.replicate (mapOf a).arenaLimit (0 : BitVec 32)).length = _
    simp
  · rw [hk'.1.2.1, ConLecheX86.F2.Compose.PinsM.HsuppWT.xgJ5_gen_base]
  · rw [hk'.1.2.2, ConLecheX86.F2.Compose.PinsM.HsuppWT.xgJ5_gen_lg]
    exact (ConLecheX86.Prove.F0.LayoutM.lgGenM_range (mapOf a).toLMap (mapOf_is hok).tabLogs.gen.1 a.b.size).2
  · rw [hk'.1.1, ConLecheX86.F2.Compose.PinsM.HsuppWT.xgJ5_bv_base]; rfl

end ConLecheX86.F2.Again
