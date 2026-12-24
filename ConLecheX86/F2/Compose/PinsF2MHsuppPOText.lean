import ConLecheX86.F2.Compose.PinsF2MHsuppPO
import ConLecheX86.F2.Compose.PinsF2MHostTieText
import ConLecheX86.F2.Compose.FrPost.HpostTAtQ

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs SliceOk Code)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK Lof)
open ConLecheX86.F2.Walk.Support (Supp supp_sepConj supp_pure supp_pt64 supp_memRegion toNat_eq_add_sub inBlock_S)
open ConLecheX86.F2.Compose.PinsM.Keep (RgKw)
open ConLecheX86.F2.Compose.PinsM.Hsx (supp_bytes supp_bytesRO supp_words32)
open ConLecheX86.F2.Compose.PinsM.Areas (area_rgKw)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.F2.Prove.F0.LayoutMap (areas fixedAreas)

namespace ConLecheX86.F2.Compose.PinsM.HsuppPO

theorem supp_outer_at [XHost] (k0 k1 : Nat) (hr : Code ConLecheX86.Text.Version26.rodata k1) (a : CallArgs)
    (g : ConLecheX86.F2.Compose.FrPost.GhostAt.OutJ a)
    (hc : ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a)
    (hsb : (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbase =
      ((ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).wi : ConLecheX86.Prove.F1.PgView.LImg).sbase) :
    Supp (RgKw ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a)
      ((OA a).cells (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
        (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).σ0
        (ConLecheX86.F2.Prove.F9.IfaceWhole.DG.o (O := OA a)
          (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0)) := by
  have hok : ElOK a := hc.1
  have hB : BootOK a := hc.2.1
  have hS : SliceOk a.work a.wlen := hc.2.2.2.2.1
  have hpb : a.pb.size < 2 ^ 64 := hc.2.2.2.2.2.2.1
  have hMa : (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M = mapOf a := ConLecheX86.F2.Compose.ValueM.mapAtOf_M hok
  have hSB := area_rgKw (code := ConLecheX86.Text.Version26.code) (ro := ConLecheX86.Text.Version26.rodata) (k0 := k0) (k1 := k1)
    hok hB hS (mapOf a).strbuf (mapOf a).cStrbuf (map_facts hok).1
    (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have hstr : ∀ x b, (x - (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbase).toNat <
      (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.cStrbuf →
      RgKw ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a x (.rw b) := by
    intro x b hx
    rw [hsb, hMa] at hx
    exact hSB x b hx
  show Supp _ ((ConLecheX86.F2.Compose.OuterCap.theOuterCM _ _ _ _).cells _ _ _ _)
  refine supp_sepConj (supp_sepConj ?_ (supp_sepConj ?_ supp_emp)) (supp_pure_sep fun _ => ?_)
  · have h1 := supp_pins (L2 := (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.lim2 a.b.size) hok hB hS hpb
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).σ0 rfl
      (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbase (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbuf
      (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.cStrbuf hstr (ConLecheX86.F2.Compose.PinsM.HostTie.supp_cls hr)
      (ConLecheX86.F2.Compose.PinsM.HostTie.supp_pinTabsC16 hr)
    show Supp _ (ConLecheX86.F2.Compose.OuterPins.C16.cells (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) _ _)
    show Supp _ (ConLecheX86.F2.Compose.OuterPins.C16.cells (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).σ0 _)
    show Supp _ (ConLecheX86.F2.Compose.OuterPins.C16.cells (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) _ (ConLecheX86.Compose.FrPost.C16.pinsEntry _ _ _ _ _))
    show Supp _ (ConLecheX86.F2.Compose.OuterPins.C16.cells (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) _ (ConLecheX86.Compose.FrPost.C16.pinsEntry (Wof a) a.pins (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbase (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbuf (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.cStrbuf))
    exact h1
  · exact supp_f11 (L2 := (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.lim2 a.b.size) hok hB hS _ hMa
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).σ0
  · exact supp_cap hB _ a.b.size (Lof a)

/-- **h7 in `hsupp`'s form**. -/
theorem h7 : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (k0 k1 : Nat), ∀ (a : CallArgs) g,
    ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a →
    ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3
      ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
    Supp (RgKw ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a)
      (ConLecheX86.Prove.F7.KnotWords (Wof a)
        (ConLecheX86.F2.Prove.F9.IfaceWhole.DG.lim (O := OA a)
          (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0)
        (ConLecheX86.F2.Prove.F9.IfaceWhole.DG.phi (O := OA a)
          (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0) false) :=
  fun _ _ _ _ hc _ => supp_knot hc.2.1 _ _ _

theorem h8 : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (k0 k1 : Nat), Code ConLecheX86.Text.Version26.code k0 → Code ConLecheX86.Text.Version26.rodata k1 →
    ∀ (a : CallArgs) g,
    ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a →
    ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true) ConLecheX86.F2.Compose.Value.prelude3
      ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
    (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbase =
      ((ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).wi : ConLecheX86.Prove.F1.PgView.LImg).sbase →
    Supp (RgKw ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a)
      ((OA a).cells (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
        (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).σ0
        (ConLecheX86.F2.Prove.F9.IfaceWhole.DG.o (O := OA a)
          (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0)) :=
  fun k0 k1 _ hr a g hc _ hsb => supp_outer_at k0 k1 hr a g hc hsb

end ConLecheX86.F2.Compose.PinsM.HsuppPO
