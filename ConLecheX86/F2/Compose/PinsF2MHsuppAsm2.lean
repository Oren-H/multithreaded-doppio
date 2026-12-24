import ConLecheX86Text.Version30
import ConLecheX86.F2.Compose.PinsF2MHsuppAsm
import ConLecheX86.F2.Compose.PinsF2MHsuppPE
import ConLecheX86.F2.Compose.PinsF2MHsuppPEText

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs Code)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.F2.Walk.Support (Supp)
open ConLecheX86.F2.Compose.PinsM.Keep (RgKw)
open ConLecheX86.F2.Compose.PinsM.HsuppAsm (BK OA MA)

namespace ConLecheX86.F2.Compose.PinsM.HsuppAsm2

theorem hsupp_K2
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
          (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0.o)) :
    ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
      (k0 k1 : Nat), Code ConLecheX86.Text.Version30.code k0 → Code ConLecheX86.Text.Version30.rodata k1 →
      ∀ (a : CallArgs) (g : ConLecheX86.F2.Compose.FrPost.GhostAt.OutJ a),
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata k0 k1 a →
      ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
        ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      BK a g →
      Supp (RgKw ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata k0 k1 a)
        (ConLecheX86.Prove.F9.Decl.Cells (ConLecheX86.F2.Compose.Supply.HclImcMAt.MMi a).I (Wof a)
            (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
            (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).d
            (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).σ0
            (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0 ∗
          ConLecheX86.Prove.F9.Decl.OrderCells (Wof a)
            (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).ob
            (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).os) :=
  ConLecheX86.F2.Compose.PinsM.HsuppAsm.hsupp_K
    (fun k0 k1 _ _ a g hc hf _ => ConLecheX86.F2.Compose.PinsM.HsuppPE.part_h4q k0 k1 a g hc hf)
    (fun k0 k1 _ _ a g hc hf _ => ConLecheX86.F2.Compose.PinsM.HsuppPE.part_h6q k0 k1 a g hc hf) h7 h8

end ConLecheX86.F2.Compose.PinsM.HsuppAsm2
