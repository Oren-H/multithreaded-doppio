import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Compose.Supply.FrAccGhostC16
import ConLecheX86.F2.Compose.Supply.FrontTAccM
import ConLecheX86.F2.Compose.FrPost.FrMainBlockJ
import ConLecheX86.F2.Compose.Bridge.FrontTM
import ConLecheX86.F2.Compose.Bridge.FrPreHcellsC16
import ConLecheX86.F2.Compose.Bridge.FrPreGhostM
import ConLecheX86.F2.Prove.F9.FrPreLokM
import ConLecheX86.F2.Prove.F1.PgViewC
import ConLecheX86.Prove.F1.PgViewC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs wholeT ArgsAcc)
open ConLecheX86.F2.Prove.F1.PgView (lineFc)
open ConLecheX86.Check (CallArgs SliceOk Code isInstrDir)
open ConLecheX86.Engine (xhostOf)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK GrantAcc)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (mapOf ElOK)

namespace ConLecheX86.F2.Compose.Supply.FrAccSocketJ

variable {room : Room} {preB : List (BitVec 8)}

def xviFM [XHost] (M : LMap) (a : CallArgs) : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.Img :=
  (ConLecheX86.F2.Compose.Bridge.FrPreViM.xviM M a,
    List.replicate (ConLecheX86.F2.Compose.Bridge.FrontTM.frontNL M) 0)

set_option maxRecDepth 4096 in
theorem argsAcc_front_of_whole [XHost] {a : CallArgs} {e : MachineData}
    (h14 : e.regs.r14.toBitVec = Wof a) (hb : BootOK a) (hel : ElOK a) (hw : WrOK a.work a.wlen)
    (hC : ArgsAcc (ConLecheX86.F2.Compose.Bridge.FrPreGhostM.biGM (mapOf a) wholeT
      (ConLecheX86.F2.Compose.Bridge.FrPreViM.xviM (mapOf a) a) a) e) :
    ArgsAcc (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ.biJ
      (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (xviFM (mapOf a) a) a) e := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hC
  refine ⟨h1, ⟨h2, ?_⟩, h3, h4, h5, h6, h7⟩
  show WrOK (ConLecheX86.Prove.View.WholeM.limbW (mapOf a).toLMap e.regs.r14.toBitVec)
    (8 * (List.replicate ((mapOf a).cLimb / 8) (0 : BitVec 64)).length)
  rw [h14]
  exact ConLecheX86.F2.Compose.Supply.FrontTAccM.limb_wr_full hb hel hw

theorem hacc_xgJ [Host] {code : Program} {k0 k1 : Nat} {a₀ : CallArgs} {t₀ : MachineData}
    (hro : Code ConLecheX86.Text.Version30.rodata k1)
    (hdata : ∀ d ∈ ConLecheX86.Text.Version30.rodata, isInstrDir d = false)
    [inst : XHost] {Q : Nat → Prop} (hX : inst = (xhostOf code ConLecheX86.Text.Version30.rodata k0 k1 a₀ t₀).narrow Q)
    {code' ro' : Program} {k0' k1' : Nat}
    (htab : ConLecheX86.Prove.F1.PgTables.TabAcc)
    (hdesc : ConLecheX86.Prove.F1.Desc.DescAcc)
    (hcls : RdOK ConLecheX86.Prove.F1.PsStr.clsAddr 512)
    (h_nil : ∀ j, j < 16 → @ConLecheX86.Check.V2.ImageSet inst.toHost code' ro' k0' k1'
      ((ConLecheX86.Prove.F1.PfNat.nilAddr.toNat + j) % 2 ^ 64))
    (h_pre : ∀ j, j < preB.length → @ConLecheX86.Check.V2.ImageSet inst.toHost code' ro' k0' k1'
      ((ConLecheX86.Prove.F10.FrMainC16.preA.toNat + j) % 2 ^ 64))
    (h_preLen : ∀ j, j < 8 → @ConLecheX86.Check.V2.ImageSet inst.toHost code' ro' k0' k1'
      ((ConLecheX86.Prove.F10.FrMainC16.preLenA.toNat + j) % 2 ^ 64)) :
    ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ElOK a → BootOK a → SliceOk a.work a.wlen →
      GrantAcc code' ro' k0' k1' a →
      (ConLecheX86.F2.Prove.F10.FrMainC16.frMainC (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a))
        (lineFc (mapOf a).cStrbuf) room ConLecheX86.F2.Prove.F10.HoistRoom.hoistV preB).acc
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ.xgJ ConLecheX86.F2.Compose.Bridge.FrontTM.frontT
          (fun a => xviFM (mapOf a) a) a) e := by
  intro a e h14 h15 hrsp hel hb hs hg
  obtain ⟨hbi, hid, hdecl, hF, htbr, htbw, hnil, hpre, hpreLen, hin, hord, hH, hpn⟩ :=
    ConLecheX86.F2.Compose.Supply.FrAccGhostC16.hacc_xgC (room := room) (preB := preB) hro hdata hX
      htab hdesc hcls h_nil h_pre h_preLen a e h14 h15 hrsp hel hb hs hg
  refine ⟨argsAcc_front_of_whole h14 hb hel hg.2.2.2.1 hbi, hid, hdecl,
    ConLecheX86.Prove.F1.PgView.LAcc.toC hF
      (ConLecheX86.F2.Prove.F9.FrPreLokM.c_str_le (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hel)),
    htbr, htbw, hnil, hpre, hpreLen, hin, hord, ?_, hpn⟩
  rw [h14]
  exact ConLecheX86.F2.Compose.Bridge.FrPreHcellsC16.hacc_of_grant a hb hel hg hH.2

end ConLecheX86.F2.Compose.Supply.FrAccSocketJ

/-! Axiom prints, guarded. -/
