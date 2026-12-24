import ConLecheX86.F2.Compose.FrPost.HEPay
import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Compose.SketchC
import ConLecheX86.F2.Compose.PinsF2MPay

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F9.Top (FrontOutE FrontGhost)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)

namespace ConLecheX86.F2.Compose.PinsM

section Main

variable [XHost]

/-! ## 2. The producer's two added conjuncts and the consumers -/

theorem qOf154_pinAreaM (a : CallArgs) g :
    pinArea a (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0 =
      Wof a + BitVec.ofNat 64 ConLecheX86.F2.Model.Layout.W_PN := rfl

end Main

theorem pay_hpostT_rec2M (h64 : System.Platform.numBits = 64)
    (hE : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
      (k0 k1 : Nat), ∀ (a : CallArgs) g,
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata
        k0 k1 a →
      ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      ConLecheX86.F2.Compose.FrPost.HpostTAtE.Etwin a
        (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0)
    (hcells : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
      (k0 k1 : Nat), ∀ (a : CallArgs) g,
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata
        k0 k1 a →
      ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      ConLecheX86.F2.Compose.FrPost.PostJ.postCellsN ConLecheX86.F2.Compose.Value.prelude3
          (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
          (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗
          ConLecheX86.F2.Compose.FrPost.FrameJ5.FrFJ5 a ⊢
        ((ConLecheX86.Prove.F9.Decl.Cells (MMi a).I (Wof a)
                (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).d
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).σ0
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0 ∗
              ConLecheX86.Prove.F9.Decl.OrderCells (Wof a)
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).ob
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).os) ∗
            ConLecheX86.F2.Compose.FrPostM.HalfMT.XT ConLecheX86.F2.Prove.F10.HoistRoom.hoistV (Wof a)
              g.ids g.hi) ∗
          anyHeap) :
    ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
      (k0 k1 : Nat),
      ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
        e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
        e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
        ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → ConLecheX86.Prove.F9.ClCheck.BootOK a →
        ConLecheX86.Check.SliceOk a.inp a.b.size →
        a.pb.size < 2 ^ 64 → ConLecheX86.Check.SliceOk a.work a.wlen →
        a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
        ConLecheX86.Prove.F9.ClCheck.GrantAcc ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata
          k0 k1 a →
        (ConLecheX86.Compose.Bridge.withArea (ConLecheX86.F2.Prove.F10.FrMainC16.Twin.frMainCT
          (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a))
          (ConLecheX86.F2.Prove.F1.PgView.lineFc (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cStrbuf)
          (fun _ _ => true) ConLecheX86.F2.Prove.F10.HoistRoom.hoistV ConLecheX86.F2.Compose.Value.prelude3
          ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16) (712 + 16)).res
            (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a)
            e e' →
        ConLecheX86.Hand.Own.PinCells.PinsAt a →
        (ConLecheX86.Compose.Bridge.withArea (ConLecheX86.F2.Prove.F10.FrMainC16.Twin.frMainCT
          (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a))
          (ConLecheX86.F2.Prove.F1.PgView.lineFc (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cStrbuf)
          (fun _ _ => true) ConLecheX86.F2.Prove.F10.HoistRoom.hoistV ConLecheX86.F2.Compose.Value.prelude3
          ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16) (712 + 16)).post
            (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a)
            e e' ∗
            ConLecheX86.F2.Compose.FrPost.FrameJ5.FrFJ5 a ⊢
          (FrontOutE (MMi a).I (ERec2 a)
            a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
            (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e ∗
            ConLecheX86.F2.Compose.FrPost.FrSideTJ5MImc.TIimc a) ∗ anyHeap := by
  intro inst hh k0 k1
  exact ConLecheX86.F2.Compose.FrPost.HpostTAt.hpostT_at (k0 := k0) (k1 := k1) (D := 712) h64
    (PinE2 ConLecheX86.F2.Compose.FrPost.HpostTAtE.Etwin)
    ConLecheX86.F2.Compose.FrPost.PureM.front_pureMS
    (ConLecheX86.F2.Compose.FrPost.HqClosed.accWJS _ _ _ _)
    (ConLecheX86.F2.Compose.FrPost.LoJ.loJ _ _ _ _)
    (ConLecheX86.F2.Compose.FrPost.PartObJS.obJS _ _ _ _)
    ConLecheX86.F2.Compose.FrPost.HdbJ.hdb_JS
    ConLecheX86.F2.Compose.FrPost.Hord32J.hord32JS
    ConLecheX86.F2.Compose.FrPost.PartHlen32JS.hlen32JS
    ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154
    ConLecheX86.F2.Compose.FrPost.HpostTAtQ.hQ154
    (ConLecheX86.F2.Compose.FrPost.HEPay.laid_qAt h64)
    (fun a g hc hf => ⟨⟨@hE inst hh k0 k1 a g hc hf, ConLecheX86.F2.Compose.Pins.qOf154_pinM a g⟩,
      qOf154_pinAreaM a g⟩)
    (@hcells inst hh k0 k1)

end ConLecheX86.F2.Compose.PinsM
