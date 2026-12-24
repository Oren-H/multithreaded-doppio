import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Compose.PinsF2MChainK
import ConLecheX86.F2.Compose.PinsF2MHsuppAsm2

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F9.Top (FrontOutE FrontGhost)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.PinsM (ERec2 PinE2 qOf154_pinAreaM)
open ConLecheX86.F2.Entries (RegionCell SupportedIn)
open ConLecheX86.F2.Walk.Support (Supp)
open ConLecheX86.F2.Compose.PinsM.Keep (RgKw KeepR)
open ConLecheX86.F2.Prove.F0.LayoutMap (areas topAreas)
open ConLecheX86.Check (Code)
open ConLecheX86.F2.Compose.PinsM.HsuppAsm (BK OA MA)

namespace ConLecheX86.F2.Compose.PinsM.FrPost2D

theorem fr_post2_VW_D (h64 : System.Platform.numBits = 64)
    (hE : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
      (k0 k1 : Nat), ∀ (a : CallArgs) g,
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata
        k0 k1 a →
      ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      ConLecheX86.F2.Compose.FrPost.HpostTAtE.Etwin a
        (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0)
    (hcells : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
      (k0 k1 : Nat), ∀ (a : CallArgs) g,
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata
        k0 k1 a →
      ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      ConLecheX86.F2.Compose.FrPost.PostJ.postCellsN ConLecheX86.F2.Compose.Value.prelude3
          (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
          (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗
          ConLecheX86.F2.Compose.FrPost.FrameJ5.FrFJ5 a ⊢
        (((ConLecheX86.Prove.F9.Decl.Cells (MMi a).I (Wof a)
                (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).d
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).σ0
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0 ∗
              ConLecheX86.Prove.F9.Decl.OrderCells (Wof a)
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).ob
                (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).os)) ∗
            ConLecheX86.F2.Compose.FrPostM.HalfMT.XT ConLecheX86.F2.Prove.F10.HoistRoom.hoistV (Wof a)
              g.ids g.hi) ∗
          anyHeap)
    (h7 : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
      (k0 k1 : Nat), Code ConLecheX86.Text.Version30.code k0 → Code ConLecheX86.Text.Version30.rodata k1 →
      ∀ (a : CallArgs) (g : ConLecheX86.F2.Compose.FrPost.GhostAt.OutJ a),
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata k0 k1 a →
      ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
        ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      BK a g →
      Supp (RgKw ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata k0 k1 a)
        (ConLecheX86.Prove.F7.KnotWords (Wof a) (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0.lim
          (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0.phi false))
    (h8 : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
      (k0 k1 : Nat), Code ConLecheX86.Text.Version30.code k0 → Code ConLecheX86.Text.Version30.rodata k1 →
      ∀ (a : CallArgs) (g : ConLecheX86.F2.Compose.FrPost.GhostAt.OutJ a),
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata k0 k1 a →
      ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
        ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      BK a g →
      Supp (RgKw ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata k0 k1 a)
        ((OA a).cells (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
          (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).σ0
          (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0.o))
 :
    ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
      (k0 k1 : Nat), ConLecheX86.Check.Code ConLecheX86.Text.Version30.code k0 → ConLecheX86.Check.Code ConLecheX86.Text.Version30.rodata k1 →
      ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
        e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
        e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
        ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → ConLecheX86.Prove.F9.ClCheck.BootOK a →
        ConLecheX86.Check.SliceOk a.inp a.b.size →
        a.pb.size < 2 ^ 64 → ConLecheX86.Check.SliceOk a.work a.wlen →
        a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
        ConLecheX86.Prove.F9.ClCheck.GrantAcc ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata
          k0 k1 a →
        (ConLecheX86.Compose.Bridge.withArea (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.frMainCTVW (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cStrbuf
            (fun _ _ => true) ConLecheX86.F2.Prove.F10.HoistRoom.hoistV ConLecheX86.F2.Compose.Value.prelude3
            ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16) (712 + 16)).res
            (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a)
            e e' →
        ConLecheX86.Hand.Own.PinCells.PinsAt a →
        (ConLecheX86.Compose.Bridge.withArea (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.frMainCTVW (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cStrbuf
            (fun _ _ => true) ConLecheX86.F2.Prove.F10.HoistRoom.hoistV ConLecheX86.F2.Compose.Value.prelude3
            ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16) (712 + 16)).post
            (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a, ConLecheX86.F2.Compose.Bridge.StackMasks.loR a)
            e e' ∗
            (ConLecheX86.F2.Compose.FrPost.FrameJ5.FrFJ5 a ∗ KeepR a) ⊢
          SupportedIn (RegionCell ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata k0 k1 a)
            (ConLecheX86.F2.Entries.FrontOutQ (MMi a).I (ERec2Q a)
              a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
              (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e ∗
              ConLecheX86.F2.Compose.FrPost.FrSideTJ5MImc.TIimc a) ∗
            ConLecheX86.F2.Compose.C.KeepCells a (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a)
              (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗ anyHeap :=
  ConLecheX86.F2.Compose.PinsM.ChainK.fr_post2_rec2M_VW h64 hE hcells
    (ConLecheX86.F2.Compose.PinsM.HsuppAsm2.hsupp_K2 h7 h8)

end ConLecheX86.F2.Compose.PinsM.FrPost2D
