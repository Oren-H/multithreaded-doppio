import ConLecheX86.F2.Compose.HostT2
import ConLecheX86.F2.Compose.HostT
import ConLecheX86.F2.Compose.PinsF2M
import ConLecheX86.F2.Compose.SketchCText

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Check.V2 (InBlock ImageSet)
open ConLecheX86.F2.Entries
open ConLecheX86.Prove.F9.ClCheck (Wof Lof padOf)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)
open ConLecheX86.F2.Compose.HostT
open ConLecheX86.F2.Compose.PinsM

namespace ConLecheX86.F2.Compose.HostT2

noncomputable def rmap (X1 X2 : XHost) (a : CallArgs) (g : (@MMi X1 a).I.G) (fl : Nat) (old : ConLecheX86.Model.Store) : (@MMi X2 a).I.G :=
  @ConLecheX86.F2.Prove.F9.IfaceWhole.DG.mk X2 _ (@OutAt X2 a)
    (reImg (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.w X1 _ (@OutAt X1 a) g) fl old)
    (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.lim X1 _ (@OutAt X1 a) g)
    (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.phi X1 _ (@OutAt X1 a) g)
    (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.o X1 _ (@OutAt X1 a) g)

section Items

variable [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs}

theorem acc_part {Q : Nat → Prop} (X1 X2 : XHost) (hX2 : FoldHostQ X2 Q code ro k0 k1 a) (hfr : FreeQ a Q) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) {B : BitVec 64}
    (h1 : (@MMi X1 a).I.Acc (Wof a) B) : (@MMi X2 a).I.Acc (Wof a) B := by
  have h1' : @ConLecheX86.Prove.F9.IfaceWholeM.AccW X1 (mapAtOf a).M.toLMap (Wof a) B := h1
  show @ConLecheX86.Prove.F9.IfaceWholeM.AccW X2 (mapAtOf a).M.toLMap (Wof a) B
  have hL : ConLecheX86.F2.Model.Layout.W_SMALL_MIN ≤ Lof a := hok
  have hle : (mapAtOf a).M.endB ≤ Lof a := by
    rw [ConLecheX86.F2.Compose.ValueM.mapAtOf_M hok]; exact (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hok).ok.endB_le
  have z : Wof a + BitVec.ofNat 64 0 = Wof a := by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, h1'.2⟩
  · have := rdOK_wof_offQ hX2 (off := 0) (n := (mapAtOf a).M.endB) (by omega)
    rwa [z] at this
  · have := wrOK_wof_offQ hX2 (off := 0) (n := 4096) (Nat.le_trans (by decide) hL) (hfr (0, 4096) (by simp [freeRanges]))
    rwa [z] at this
  · exact wrOK_wof_offQ hX2 (off := (mapAtOf a).M.ib) (n := (mapAtOf a).M.cIb) (ib_bound hok) (hfr ((mapAtOf a).M.ib, (mapAtOf a).M.cIb) (by simp [freeRanges]))
  · exact wrOK_wof_offQ hX2 (off := 56623104) (n := 8 * 135168) (Nat.le_trans (by decide) hL) (hfr (56623104, 8 * 135168) (by simp [freeRanges]))
  · exact wrOK_wof_offQ hX2 (off := 58265664) (n := 16) (Nat.le_trans (by decide) hL) (fun j hj => hfr (58265664, 24) (by simp [freeRanges]) j (Nat.lt_trans hj (by decide)))
  · exact wrOK_wof_offQ hX2 (off := (mapAtOf a).M.arena + 4 * (mapAtOf a).M.arenaLimit) (n := 4 * ((mapAtOf a).M.arenaWords - (mapAtOf a).M.arenaLimit)) (room_bound hok)
      (hfr (_, _) (by simp [freeRanges]))

end Items

end ConLecheX86.F2.Compose.HostT2
