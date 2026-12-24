import ConLecheX86Text.Version30
import ConLecheX86.F2.Compose.PinsF2MHsuppPS
import ConLecheX86.F2.Compose.PinsF2MHsuppWT
import ConLecheX86.F2.Compose.PinsF2MHsuppD
import ConLecheX86.F2.Prove.F10.FrMainKeepVW
import ConLecheX86.F2.Compose.PinsF2MHsuppPSText

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs Code)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.F2.Walk.Support (Supp)
open ConLecheX86.F2.Compose.PinsM.Keep (RgKw)

namespace ConLecheX86.F2.Compose.PinsM.HsuppAsm

/-- The call's map, as the twin interface reads it. -/
abbrev MA (a : CallArgs) : ConLecheX86.F2.Prove.F0.LayoutMap.LMap :=
  (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M

/-- The twin interface's outer part at the call. -/
abbrev OA [XHost] (a : CallArgs) :
    ConLecheX86.F2.Prove.F9.IfaceWhole.Outer ((ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.lim2 a.b.size) :=
  ConLecheX86.F2.Compose.ValueM.outerAt ((ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.lim2 a.b.size)
    (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M (ConLecheX86.F2.Compose.ValueM.mapAtOf a).Lw

/-- **The post's keeps the parts read** (`Keep.frMainCTVW`'s): the places of the store's other tables (`geoP`) and
the line family's three bases (`TwinB.BaseKeep`), call first. -/
abbrev BK [XHost] (a : CallArgs) (g : ConLecheX86.F2.Compose.FrPost.GhostAt.OutJ a) : Prop :=
  ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a)
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).bi.vi g.vi ∧
    ConLecheX86.F2.Prove.F10.FrMainC16.TwinB.BaseKeep (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).wi g.wi

theorem hV_of
    (h4 : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
      (k0 k1 : Nat), Code ConLecheX86.Text.Version30.code k0 → Code ConLecheX86.Text.Version30.rodata k1 →
      ∀ (a : CallArgs) (g : ConLecheX86.F2.Compose.FrPost.GhostAt.OutJ a),
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata k0 k1 a →
      ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
        ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      BK a g →
      Supp (RgKw ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata k0 k1 a)
        (ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR (Wof a) (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0.w.env))
    (h6 : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
      (k0 k1 : Nat), Code ConLecheX86.Text.Version30.code k0 → Code ConLecheX86.Text.Version30.rodata k1 →
      ∀ (a : CallArgs) (g : ConLecheX86.F2.Compose.FrPost.GhostAt.OutJ a),
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata k0 k1 a →
      ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
        ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      BK a g →
      Supp (RgKw ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata k0 k1 a)
        (ConLecheX86.F2.Prove.View.WholeM.keptCellsW (MA a) (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
          (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0.w.kept))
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
        ((ConLecheX86.F2.Compose.Supply.HclImcMAt.MMi a).I.V (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
          (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).σ0
          (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0) := by
  intro _ _ k0 k1 hc0 hr a g hc hf hbk
  have hk := ConLecheX86.F2.Prove.F10.FrMainC16.Keep.keepsVW_parts ⟨hf, hbk⟩
  exact ConLecheX86.F2.Compose.PinsM.HsuppSplit.supp_VW
    (ConLecheX86.F2.Compose.PinsM.HsuppPS.part_h1q k0 k1 a g hc hf)
    (ConLecheX86.F2.Compose.PinsM.HsuppPS.part_h2q k0 k1 a g hc hf)
    (ConLecheX86.F2.Compose.PinsM.HsuppWT.supp_wT_q k0 k1 a g hc hf hk.1.1 hk.1.2.1 hk.1.2.2)
    (h4 k0 k1 hc0 hr a g hc hf hbk)
    (ConLecheX86.F2.Compose.PinsM.HsuppPS.part_h5q k0 k1 a g hc hf)
    (h6 k0 k1 hc0 hr a g hc hf hbk)
    (h7 k0 k1 hc0 hr a g hc hf hbk)
    (h8 k0 k1 hc0 hr a g hc hf hbk)

theorem hsupp_K
    (h4 : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
      (k0 k1 : Nat), Code ConLecheX86.Text.Version30.code k0 → Code ConLecheX86.Text.Version30.rodata k1 →
      ∀ (a : CallArgs) (g : ConLecheX86.F2.Compose.FrPost.GhostAt.OutJ a),
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata k0 k1 a →
      ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
        ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      BK a g →
      Supp (RgKw ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata k0 k1 a)
        (ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR (Wof a) (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0.w.env))
    (h6 : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
      (k0 k1 : Nat), Code ConLecheX86.Text.Version30.code k0 → Code ConLecheX86.Text.Version30.rodata k1 →
      ∀ (a : CallArgs) (g : ConLecheX86.F2.Compose.FrPost.GhostAt.OutJ a),
      ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata k0 k1 a →
      ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
        ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      BK a g →
      Supp (RgKw ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata k0 k1 a)
        (ConLecheX86.F2.Prove.View.WholeM.keptCellsW (MA a) (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
          (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0.w.kept))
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
            (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).os) := by
  intro _ _ k0 k1 hc0 hr a g hc hf hbk
  have hk := ConLecheX86.F2.Prove.F10.FrMainC16.Keep.keepsVW_parts ⟨hf, hbk⟩
  exact ConLecheX86.F2.Compose.PinsM.HsuppSplit.supp_cells_order _
    (ConLecheX86.F2.Compose.PinsM.HsuppD.decl_supp k0 k1 a hc g hf ⟨hk.2.1, hk.2.2.1⟩)
    (hV_of h4 h6 h7 h8 k0 k1 hc0 hr a g hc hf hbk)
    (ConLecheX86.F2.Compose.PinsM.HsuppD.order_supp k0 k1 a hc g hf)

end ConLecheX86.F2.Compose.PinsM.HsuppAsm
