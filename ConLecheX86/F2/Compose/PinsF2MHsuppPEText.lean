import ConLecheX86.F2.Compose.PinsF2MHsuppPE
import ConLecheX86.F2.Compose.FrPost.HpostTAtQ

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Check.V2 (InBlock)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK)
open ConLecheX86.F2.Walk.Support (Supp supp_sepConj supp_memRegion toNat_eq_add_sub)
open ConLecheX86.F2.Compose.PinsM.Keep (RgKw)
open ConLecheX86.F2.Compose.PinsM.Hsx (supp_bytes)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap areas fixedAreas)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.F2.Model.Layout

namespace ConLecheX86.F2.Compose.PinsM.HsuppPE

open ConLecheX86.F2.Compose.FrPost.FrameM (envEntryM)

theorem h4_env [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
    (k0 k1 : Nat) (a : CallArgs) (g : ConLecheX86.F2.Compose.FrPost.GhostAt.OutJ a)
    (hc : ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata
      k0 k1 a)
    (_hf : ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
      ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)) :
    Supp (RgKw ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata k0 k1 a)
      (ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR (Wof a)
        (ConLecheX86.F2.Prove.F9.IfaceWhole.DG.w
          (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0).env) := by
  obtain ⟨hok, hB, -, -, hS, -⟩ := hc
  exact env_supp_at hok hB hS

open ConLecheX86.F2.Prove.View.EntryCellsM (keptEntry)
open ConLecheX86.F2.Compose.FrPost.CellsHalfJ5 (lZ liZ)

theorem h6_kept [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
    (k0 k1 : Nat) (a : CallArgs) (g : ConLecheX86.F2.Compose.FrPost.GhostAt.OutJ a)
    (hc : ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata
      k0 k1 a)
    (hf : ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
      ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)) :
    Supp (RgKw ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata k0 k1 a)
      (ConLecheX86.F2.Prove.View.WholeM.keptCellsW (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
        (ConLecheX86.F2.Prove.F9.IfaceWhole.DG.w
          (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0).kept) := by
  obtain ⟨hok, hB, -, -, hS, -⟩ := hc
  obtain ⟨-, -, -, -, -, -, -, -, hfv, -⟩ := hf
  exact kept_supp_at hok hB hS _ g.p3.st a.b.size _ _ g.vi.2 hfv.1.2

/-- **h4 at `(qOf154 a g).g0.w.env`**. -/
theorem part_h4q : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
    (k0 k1 : Nat), ∀ (a : CallArgs) g,
    ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata k0 k1 a →
    ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
      ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
    Supp (RgKw ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata k0 k1 a)
      (ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR (Wof a)
        (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0.w.env) := by
  intro _ _ k0 k1 a g hc hf
  exact h4_env k0 k1 a g hc hf

/-- **h6 at `(qOf154 a g).g0.w.kept`, at the interface's map `(mapAtOf a).M`**. -/
theorem part_h6q : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
    (k0 k1 : Nat), ∀ (a : CallArgs) g,
    ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata k0 k1 a →
    ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
      ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
    Supp (RgKw ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata k0 k1 a)
      (ConLecheX86.F2.Prove.View.WholeM.keptCellsW (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
        (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0.w.kept) := by
  intro _ _ k0 k1 a g hc hf
  exact h6_kept k0 k1 a g hc hf

/-- The fit: `supp_VW` at the ghost and at the interface's map takes `h4_env` and `h6_kept` as its `h4`, `h6`. -/
example [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
    (k0 k1 : Nat) (a : CallArgs) (g : ConLecheX86.F2.Compose.FrPost.GhostAt.OutJ a)
    (hc : ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata
      k0 k1 a)
    (hf : ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
      ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)) :
    True := by
  have _h := ConLecheX86.F2.Compose.PinsM.HsuppSplit.supp_VW
    (Q := RgKw ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata k0 k1 a)
    (M := (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M) (S := Wof a) (B := ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
    (σ := (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).σ0)
    (g := (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0)
    (h4 := h4_env k0 k1 a g hc hf) (h6 := h6_kept k0 k1 a g hc hf)
  trivial

end ConLecheX86.F2.Compose.PinsM.HsuppPE
