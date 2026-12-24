import ConLecheX86.F2.Compose.PinsF2MHsuppPS
import ConLecheX86.F2.Compose.FrPost.HpostTAtQ

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Check.V2 (InBlock)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK)
open ConLecheX86.F2.Walk.Support (Supp supp_sepConj supp_pt64 inBlock_S toNat_eq_add_sub)
open ConLecheX86.F2.Compose.PinsM.Keep (RgKw RwApart)
open ConLecheX86.F2.Model.Layout
open ConLecheX86.F2.Prove.F0.LayoutMap

namespace ConLecheX86.F2.Compose.PinsM.HsuppPS

/-- **h1: the ENV_TOP word**. Any value: `supp_VW`'s `h1` takes it at `topW O S B g0`. -/
theorem part_h1 : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (k0 k1 : Nat) (a : CallArgs),
    ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a →
    ∀ v : BitVec 64,
      Supp (RgKw ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a) ((Wof a + 1256#64) ↦₆₄ v) := by
  intro _ _ k0 k1 a hc v
  exact supp_s64 hc.2.1 1256 (by decide) (by decide) (by decide) v

/-- **h2: the store's cells** at the twin post's image. -/
theorem part_h2 : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (k0 k1 : Nat), ∀ (a : CallArgs) g,
    ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a →
    ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
      ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
    Supp (RgKw ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a)
      (ConLecheX86.Prove.Store.StoreCells2 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (Wof a) g.img) := by
  intro _ _ k0 k1 a g hc hf
  obtain ⟨-, -, -, -, -, -, -, ⟨_, himg⟩, -, -, -, -, -, -, -, -, -, -, hgeo, -, -⟩ := hf
  have hok := hc.1
  have hB := hc.2.1
  have hS := hc.2.2.2.2.1
  have hoff := off_ge_st hok
  have hus : g.img.us.length = (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).arenaLimit := by
    rw [hgeo.len]
    show (List.replicate (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).arenaLimit (0 : BitVec 32)).length = _
    simp
  have hmA : ((ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).arena,
      2 ^ EL_UNIT_SHIFT * (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).arenaLimit) ∈
      areas (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) := by
    simp only [areas, topAreas, List.mem_append, List.mem_cons, true_or, or_true]
  have hfA := area_fits hok hS _ _ hmA
  have hEL : (2 : Nat) ^ EL_UNIT_SHIFT = 4 := rfl
  obtain ⟨hb1, hl1, hb2, hl2, hb3, hl3⟩ := hgeo.tabs
  have hst := himg.st
  have hmT1 : ((ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tapp,
      4 * 2 ^ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tappMaxLog) ∈
      areas (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) := by
    simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true]
  have hmT2 : ((ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tlam,
      4 * 2 ^ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tlamMaxLog) ∈
      areas (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) := by
    simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true]
  have hmT3 : ((ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tpi,
      4 * 2 ^ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tpiMaxLog) ∈
      areas (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) := by
    simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true]
  have hT1 := supp_hot (code := ConLecheX86.Text.Version26.code) (ro := ConLecheX86.Text.Version26.rodata) (k0 := k0) (k1 := k1)
    hok hB hS 128 (by decide) (by decide) (by decide) g.img.tapp _ _ hoff.2.1 hmT1 hb1
    (by rw [hl1]; exact Nat.min_le_right _ _) hst.tapp.len
  have hT2 := supp_hot (code := ConLecheX86.Text.Version26.code) (ro := ConLecheX86.Text.Version26.rodata) (k0 := k0) (k1 := k1)
    hok hB hS 192 (by decide) (by decide) (by decide) g.img.tlam _ _ hoff.2.2.1 hmT2 hb2
    (by rw [hl2]; exact Nat.min_le_right _ _) hst.tlam.len
  have hT3 := supp_hot (code := ConLecheX86.Text.Version26.code) (ro := ConLecheX86.Text.Version26.rodata) (k0 := k0) (k1 := k1)
    hok hB hS 256 (by decide) (by decide) (by decide) g.img.tpi _ _ hoff.2.2.2 hmT3 hb3
    (by rw [hl3]; exact Nat.min_le_right _ _) hst.tpi.len
  unfold ConLecheX86.Prove.Store.StoreCells2 ConLecheX86.Prove.Store.HotCellsApp2
    ConLecheX86.Prove.Store.HotCellsLam2 ConLecheX86.Prove.Store.HotCellsPi2
  refine supp_sepConj (supp_words32X _ _ (by rw [hus]; rw [hEL] at hfA; omega) fun x b hx =>
      area_rgKw_le hok hB hS _ _ _ hoff.1 hmA (Nat.le_of_eq (by rw [hEL, hus])) x b hx) <|
    supp_sepConj (supp_s64 hB 72 (by decide) (by decide) (by decide) _) <|
    supp_sepConj (supp_s64 hB 80 (by decide) (by decide) (by decide) _) <|
    supp_sepConj (supp_s64 hB 88 (by decide) (by decide) (by decide) _) <|
    supp_sepConj (supp_sepConj (hT1 _ _ _ _) <|
      supp_sepConj (supp_s64 hB 2304 (by decide) (by decide) (by decide) _) <|
      supp_sepConj (supp_s64 hB 2320 (by decide) (by decide) (by decide) _)
        (supp_s32 hB 2360 (by decide) (by decide) (by decide) _)) <|
    supp_sepConj (supp_sepConj (hT2 _ _ _ _) <|
      supp_sepConj (supp_s64 hB 2328 (by decide) (by decide) (by decide) _)
        (supp_s64 hB 2336 (by decide) (by decide) (by decide) _)) <|
    supp_sepConj (hT3 _ _ _ _) <|
      supp_sepConj (supp_s64 hB 2344 (by decide) (by decide) (by decide) _)
        (supp_s64 hB 2352 (by decide) (by decide) (by decide) _)

/-- **h5: the hash words** at the twin post's list. -/
theorem part_h5 : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (k0 k1 : Nat), ∀ (a : CallArgs) g,
    ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a →
    ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
      ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
    Supp (RgKw ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a)
      (ConLecheX86.Prove.Store.pointsToWords32 (Wof a + 8192#64) g.hs) := by
  intro _ _ k0 k1 a g hc hf
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -, -, -, -, -, -⟩ := hf
  have hB := hc.2.1
  have hS := hc.2.2.2.2.1
  have hB' : (ConLecheX86.Prove.F9.ClCheck.padOf a.work).toNat + 2097152 ≤ a.wlen := hB
  have hl : g.hs.length = 4096 := hH.1
  refine ConLecheX86.F2.Compose.PinsM.Hsx.supp_words32 _ _ (by rw [hl]; decide) fun x b hx => ?_
  rw [hl] at hx
  have h := ConLecheX86.F2.Compose.PinsM.Areas.area_in a.work (ConLecheX86.Prove.F9.ClCheck.padOf a.work) x
    a.wlen 8192 (4 * 4096) (ConLecheX86.Prove.F9.ClCheck.padOf_lt a.work) hB hS (by decide) (by omega) hx
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- **h1 at `topW`**: `supp_VW`'s `h1` at `(MMi a).I`'s view and `qOf154 a g`. -/
theorem part_h1q : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (k0 k1 : Nat), ∀ (a : CallArgs) g,
    ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a →
    ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
      ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
    Supp (RgKw ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a)
      ((Wof a + 1256#64) ↦₆₄ ConLecheX86.F2.Prove.F9.IfaceWhole.topW _ (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
        (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0) := by
  intro _ _ k0 k1 a g hc _
  exact part_h1 k0 k1 a hc _

/-- **h2 at `(qOf154 a g).g0.w.img`**. -/
theorem part_h2q : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (k0 k1 : Nat), ∀ (a : CallArgs) g,
    ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a →
    ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
      ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
    Supp (RgKw ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a)
      (ConLecheX86.Prove.Store.StoreCells2 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (Wof a)
        (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0.w.img) := by
  intro _ _ k0 k1 a g hc hf
  exact part_h2 k0 k1 a g hc hf

/-- **h5 at `(qOf154 a g).g0.w.hs`**. -/
theorem part_h5q : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (k0 k1 : Nat), ∀ (a : CallArgs) g,
    ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a →
    ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
      ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
    Supp (RgKw ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata k0 k1 a)
      (ConLecheX86.Prove.Store.pointsToWords32 (Wof a + 8192#64)
        (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0.w.hs) := by
  intro _ _ k0 k1 a g hc hf
  exact part_h5 k0 k1 a g hc hf

end ConLecheX86.F2.Compose.PinsM.HsuppPS
