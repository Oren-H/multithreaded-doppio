import ConLecheX86Text.Version29
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5
import ConLecheX86.F2.Compose.Supply.FrAccSocketJ
import ConLecheX86.F2.Compose.Supply.FrAccGhostC16

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse
open ConLecheX86.F2.Prove.F1.PgView (lineFc)
open ConLecheX86.Check (CallArgs SliceOk Code isInstrDir)
open ConLecheX86.Engine (xhostOf)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK GrantAcc)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (mapOf ElOK)

namespace ConLecheX86.F2.Compose.FrPost.HaccJ5M

variable {room : Room} {preB : List (BitVec 8)}

/-- The stage-5 view image is the socket's `xviFM`, by unfolding. -/
theorem viOfLM_eq_xviFM [XHost] (a : CallArgs) :
    ConLecheX86.F2.Compose.Bridge.FrPreSplit12J.viOfLM (mapOf a) (Wof a) a.b.size =
      ConLecheX86.F2.Compose.Supply.FrAccSocketJ.xviFM (mapOf a) a := rfl

/-- **The stage-5 ghost is `hacc_xgJ`'s ghost**: a congruence on `xgJ`'s `vi` argument. -/
theorem xgJ5_eq_xgJ [XHost] (a : CallArgs) :
    ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a =
      ConLecheX86.F2.Compose.FrPost.FrMainBlockJ.xgJ ConLecheX86.F2.Compose.Bridge.FrontTM.frontT
        (fun a => ConLecheX86.F2.Compose.Supply.FrAccSocketJ.xviFM (mapOf a) a) a :=
  congrArg (fun vi => ConLecheX86.F2.Compose.FrPost.FrMainBlockJ.xgJ ConLecheX86.F2.Compose.Bridge.FrontTM.frontT
    vi a) (funext viOfLM_eq_xviFM)

theorem hacc_xgJ5M [Host] {code : Program} {k0 k1 : Nat} {a₀ : CallArgs} {t₀ : MachineData}
    (hro : Code ConLecheX86.Text.Version29.rodata k1)
    (hdata : ∀ d ∈ ConLecheX86.Text.Version29.rodata, isInstrDir d = false)
    [inst : XHost] {Q : Nat → Prop} (hX : inst = (xhostOf code ConLecheX86.Text.Version29.rodata k0 k1 a₀ t₀).narrow Q)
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
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) e := by
  intro a e h14 h15 hrsp hel hb hs hg
  rw [xgJ5_eq_xgJ a]
  exact ConLecheX86.F2.Compose.Supply.FrAccSocketJ.hacc_xgJ (room := room) (preB := preB) hro hdata hX
    htab hdesc hcls h_nil h_pre h_preLen a e h14 h15 hrsp hel hb hs hg

end ConLecheX86.F2.Compose.FrPost.HaccJ5M

/-! ## The axioms of what this file adds -/
