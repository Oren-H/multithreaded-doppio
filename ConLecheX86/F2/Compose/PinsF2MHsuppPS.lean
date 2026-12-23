import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.PinsF2MHsuppSplit
import ConLecheX86.F2.Compose.PinsF2MHsx
import ConLecheX86.F2.Compose.PinsF2MAreas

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

/-! ## Tools -/

/-- An address inside `[S + o, S + o + n)` of the state block with that range apart from the two `Fixed` words is
apart from them. -/
theorem apart_area (S x : BitVec 64) (o n : Nat) (ho : o + n ≤ 4096)
    (hx : (x - (S + BitVec.ofNat 64 o)).toNat < n)
    (h1 : o + n ≤ 1408 ∨ 1416 ≤ o) (h2 : o + n ≤ 520 ∨ 528 ≤ o) :
    8 ≤ (x - (S + 1408#64)).toNat ∧ 8 ≤ (x - (S + 520#64)).toNat := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> constructor <;> bv_omega

/-- A range of the state block apart from the two `Fixed` words is in `RgKw`. -/
theorem sarea_rgKw [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hB : BootOK a) (o n : Nat)
    (ho : o + n ≤ 4096) (h1 : o + n ≤ 1408 ∨ 1416 ≤ o) (h2 : o + n ≤ 520 ∨ 528 ≤ o) :
    ∀ x b, (x - (Wof a + BitVec.ofNat 64 o)).toNat < n → RgKw code ro k0 k1 a x (.rw b) := by
  intro x b hx
  refine ⟨?_, apart_area (Wof a) x o n ho hx h1 h2⟩
  show InBlock a.work a.wlen x.toNat
  refine inBlock_S hB x (o + (x - (Wof a + BitVec.ofNat 64 o)).toNat) (by omega) ?_
  rw [toNat_eq_add_sub x (Wof a + BitVec.ofNat 64 o), BitVec.toNat_add, BitVec.toNat_ofNat]
  have ho64 : o < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt ho64, Nat.mod_add_mod, Nat.add_assoc]

/-- The step from a word's byte `p + j` to its distance from `p`. -/
theorem off_j (p : BitVec 64) (j : Nat) (hj : j < 8) : (p + BitVec.ofNat 64 j - p).toNat < 8 := by
  bv_omega

/-- **A 64-bit word of the state block** apart from the `Fixed` words is supported. -/
theorem supp_s64 [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hB : BootOK a) (o : Nat)
    (ho : o + 8 ≤ 4096) (h1 : o + 8 ≤ 1408 ∨ 1416 ≤ o) (h2 : o + 8 ≤ 520 ∨ 528 ≤ o) (v : BitVec 64) :
    Supp (RgKw code ro k0 k1 a) ((Wof a + BitVec.ofNat 64 o) ↦₆₄ v) :=
  supp_pt64 _ _ fun j hj b => sarea_rgKw hB o 8 ho h1 h2 _ b (off_j _ j hj)

/-- **A 32-bit word of the state block** apart from the `Fixed` words is supported. -/
theorem supp_s32 [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hB : BootOK a) (o : Nat)
    (ho : o + 4 ≤ 4096) (h1 : o + 4 ≤ 1408 ∨ 1416 ≤ o) (h2 : o + 4 ≤ 520 ∨ 528 ≤ o) (v : BitVec 32) :
    Supp (RgKw code ro k0 k1 a) ((Wof a + BitVec.ofNat 64 o) ↦₃₂ v) := by
  rw [pointsTo32_eq]
  exact ConLecheX86.F2.Compose.PinsM.Hsx.supp_bytes _ _ fun x b hx =>
    sarea_rgKw hB o 4 ho h1 h2 x b (by simpa using hx)

theorem supp_words32X {Q : BitVec 64 → HeapCell → Prop} :
    ∀ (vs : List (BitVec 32)) (p : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
      (∀ x b, (x - p).toNat < 4 * vs.length → Q x (.rw b)) →
      Supp Q (X86WP.Heap.pointsToWords32 p vs)
  | [], p, _, _ => by
    show Supp Q (p ↦ₛ [])
    exact ConLecheX86.F2.Compose.PinsM.Hsx.supp_bytes p [] (fun _ _ hx => absurd hx (Nat.not_lt_zero _))
  | v :: vs, p, hl, hq => by
    show Supp Q ((p ↦₃₂ v) ∗ X86WP.Heap.pointsToWords32 (p + 4#64) vs)
    refine supp_sepConj ?_ (supp_words32X vs (p + 4#64) (by simp at hl; omega) fun x b hx =>
      hq x b (ConLecheX86.F2.Compose.PinsM.Hsx.words32_step x p vs.length (by simpa using hl) hx))
    rw [pointsTo32_eq]
    exact ConLecheX86.F2.Compose.PinsM.Hsx.supp_bytes p _ fun x b hx =>
      hq x b (by simpa using ConLecheX86.F2.Compose.PinsM.Hsx.words32_head x p vs.length (by simpa using hx))

/-- The arena and the three hot tables start above the state block. -/
theorem off_ge_st {a : CallArgs} (h : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) :
    4096 ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).arena ∧
      4096 ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tapp ∧
      4096 ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tlam ∧
      4096 ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tpi := by
  rcases ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is h with ⟨hf, -⟩ | ⟨hs, -, -⟩
  · rw [hf]; decide
  · rw [hs]
    simp only [small]
    have e1 : W_ARENA_SM = 10267656192 := rfl
    have e2 : W_TAPP_SM = 4294967296 := rfl
    have e3 : W_TLAM_SM = 3221225472 := rfl
    have e4 : W_TPI_SM = 3489660928 := rfl
    omega

/-- A top or fixed area `(o, n)` of `mapOf a` and every shorter prefix of it lies in `RgKw`. -/
theorem area_rgKw_le [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs}
    (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) (hB : BootOK a) (hS : SliceOk a.work a.wlen)
    (o n m : Nat) (ho : 4096 ≤ o) (hmem : (o, n) ∈ areas (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a))
    (hm : m ≤ n) :
    ∀ x b, (x - (Wof a + BitVec.ofNat 64 o)).toNat < m →
      RgKw code ro k0 k1 a x (.rw b) :=
  fun x b hx => ConLecheX86.F2.Compose.PinsM.Areas.area_rgKw hok hB hS o n ho hmem x b (by omega)

/-- An area of `mapOf a` fits in the address space. -/
theorem area_fits {a : CallArgs} (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a)
    (hS : SliceOk a.work a.wlen) (o n : Nat)
    (hmem : (o, n) ∈ areas (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a)) : n ≤ 2 ^ 64 := by
  have hM := (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hok).ok
  have hin := hM.inside (o, n) hmem
  have hle := hM.endB_le
  have hS' : a.work.toNat + a.wlen ≤ 2 ^ 64 := hS
  have hL : ConLecheX86.Prove.F9.ClCheck.Lof a ≤ a.wlen := by
    show a.wlen - _ ≤ a.wlen; omega
  simp only at hin
  omega

/-- **A hot table at the entry image's base and log**, with its five words of the state block. -/
theorem supp_hot [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs}
    (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) (hB : BootOK a) (hS : SliceOk a.work a.wlen)
    (o0 : Nat) (ho0 : o0 + 40 ≤ 4096) (h1 : o0 + 40 ≤ 1408 ∨ 1416 ≤ o0) (h2 : o0 + 40 ≤ 520 ∨ 528 ≤ o0)
    (t : ConLecheX86.Prove.Store.HotImg) (ot mx : Nat) (hot : 4096 ≤ ot)
    (hmem : (ot, 4 * 2 ^ mx) ∈ areas (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a))
    (hbase : t.base = Wof a + BitVec.ofNat 64 ot) (hlg : t.lg ≤ mx) (hlen : t.slots.length = 2 ^ t.lg) :
    Supp (RgKw code ro k0 k1 a)
      (ConLecheX86.Prove.Store.HotCells (Wof a) (BitVec.ofNat 64 o0) (BitVec.ofNat 64 (o0 + 8))
        (BitVec.ofNat 64 (o0 + 16)) (BitVec.ofNat 64 (o0 + 24)) (BitVec.ofNat 64 (o0 + 32)) t) := by
  have hpow : 2 ^ t.lg ≤ 2 ^ mx := Nat.pow_le_pow_right (by decide) hlg
  have hfit := area_fits hok hS ot _ hmem
  have hq : ∀ x b, (x - t.base).toNat < 4 * t.slots.length → RgKw code ro k0 k1 a x (.rw b) := by
    intro x b hx
    rw [hbase] at hx
    exact area_rgKw_le hok hB hS ot (4 * 2 ^ mx) (4 * t.slots.length) hot hmem (by omega) x b hx
  unfold ConLecheX86.Prove.Store.HotCells
  refine supp_sepConj (supp_s64 hB o0 (by omega) (by omega) (by omega) _) <|
    supp_sepConj (supp_s64 hB (o0 + 8) (by omega) (by omega) (by omega) _) <|
    supp_sepConj (supp_s64 hB (o0 + 16) (by omega) (by omega) (by omega) _) <|
    supp_sepConj (supp_s64 hB (o0 + 24) (by omega) (by omega) (by omega) _) <|
    supp_sepConj (supp_s64 hB (o0 + 32) (by omega) (by omega) (by omega) _) ?_
  first
    | exact ConLecheX86.F2.Compose.PinsM.Hsx.supp_words32 _ _ (by omega) hq
    | exact supp_words32X _ _ (by omega) hq

/-! ## The three parts, at the ghost's own fields -/

/-- **h1: the ENV_TOP word**. Any value: `supp_VW`'s `h1` takes it at `topW O S B g0`. -/
theorem part_h1 : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (k0 k1 : Nat) (a : CallArgs),
    ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a →
    ∀ v : BitVec 64,
      Supp (RgKw ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a) ((Wof a + 1256#64) ↦₆₄ v) := by
  intro _ _ k0 k1 a hc v
  exact supp_s64 hc.2.1 1256 (by decide) (by decide) (by decide) v

/-- **h2: the store's cells** at the twin post's image. -/
theorem part_h2 : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (k0 k1 : Nat), ∀ (a : CallArgs) g,
    ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a →
    ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
      ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
    Supp (RgKw ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a)
      (ConLecheX86.Prove.Store.StoreCells2 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (Wof a) g.img) := by
  intro _ _ k0 k1 a g hc hf
  obtain ⟨-, -, -, -, -, -, -, himg, -, -, -, -, -, -, -, -, -, -, hgeo, -, -⟩ := hf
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
  have hT1 := supp_hot (code := ConLecheX86.Text.Version14.code) (ro := ConLecheX86.Text.Version14.rodata) (k0 := k0) (k1 := k1)
    hok hB hS 128 (by decide) (by decide) (by decide) { g.img.tapp with count := g.img.tapp.limit - g.img.tapp.count } _ _ hoff.2.1 hmT1 hb1
    (by rw [hl1]; exact Nat.min_le_right _ _) hst.tapp.len
  have hT2 := supp_hot (code := ConLecheX86.Text.Version14.code) (ro := ConLecheX86.Text.Version14.rodata) (k0 := k0) (k1 := k1)
    hok hB hS 192 (by decide) (by decide) (by decide) { g.img.tlam with count := g.img.tlam.limit - g.img.tlam.count } _ _ hoff.2.2.1 hmT2 hb2
    (by rw [hl2]; exact Nat.min_le_right _ _) hst.tlam.len
  have hT3 := supp_hot (code := ConLecheX86.Text.Version14.code) (ro := ConLecheX86.Text.Version14.rodata) (k0 := k0) (k1 := k1)
    hok hB hS 256 (by decide) (by decide) (by decide) { g.img.tpi with count := g.img.tpi.limit - g.img.tpi.count } _ _ hoff.2.2.2 hmT3 hb3
    (by rw [hl3]; exact Nat.min_le_right _ _) hst.tpi.len
  unfold ConLecheX86.Prove.Store.StoreCells2 ConLecheX86.Prove.Store.HotCellsApp2
    ConLecheX86.Prove.Store.HotCellsLam2 ConLecheX86.Prove.Store.HotCellsPi2
  refine supp_sepConj (supp_words32X _ _ (by rw [hus]; rw [hEL] at hfA; omega) fun x b hx =>
      area_rgKw_le hok hB hS _ _ _ hoff.1 hmA (Nat.le_of_eq (by rw [hEL, hus])) x b hx) <|
    supp_sepConj (supp_s64 hB 72 (by decide) (by decide) (by decide) _) <|
    supp_sepConj (supp_s64 hB 80 (by decide) (by decide) (by decide) _) <|
    supp_sepConj (supp_s64 hB 88 (by decide) (by decide) (by decide) _) <|
    supp_sepConj (supp_sepConj hT1 <|
      supp_sepConj (supp_s64 hB 2304 (by decide) (by decide) (by decide) _) <|
      supp_sepConj (supp_s64 hB 2320 (by decide) (by decide) (by decide) _)
        (supp_s32 hB 2360 (by decide) (by decide) (by decide) _)) <|
    supp_sepConj (supp_sepConj hT2 <|
      supp_sepConj (supp_s64 hB 2328 (by decide) (by decide) (by decide) _)
        (supp_s64 hB 2336 (by decide) (by decide) (by decide) _)) <|
    supp_sepConj hT3 <|
      supp_sepConj (supp_s64 hB 2344 (by decide) (by decide) (by decide) _)
        (supp_s64 hB 2352 (by decide) (by decide) (by decide) _)

/-- **h5: the hash words** at the twin post's list. -/
theorem part_h5 : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (k0 k1 : Nat), ∀ (a : CallArgs) g,
    ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a →
    ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
      ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
    Supp (RgKw ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a)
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

/-! ## The three parts, at the fields `supp_VW` names (`(qOf154 a g).g0`) -/

/-- **h1 at `topW`**: `supp_VW`'s `h1` at `(MMi a).I`'s view and `qOf154 a g`. -/
theorem part_h1q : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (k0 k1 : Nat), ∀ (a : CallArgs) g,
    ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a →
    ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
      ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
    Supp (RgKw ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a)
      ((Wof a + 1256#64) ↦₆₄ ConLecheX86.F2.Prove.F9.IfaceWhole.topW _ (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
        (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0) := by
  intro _ _ k0 k1 a g hc _
  exact part_h1 k0 k1 a hc _

/-- **h2 at `(qOf154 a g).g0.w.img`**. -/
theorem part_h2q : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (k0 k1 : Nat), ∀ (a : CallArgs) g,
    ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a →
    ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
      ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
    Supp (RgKw ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a)
      (ConLecheX86.Prove.Store.StoreCells2 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (Wof a)
        (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0.w.img) := by
  intro _ _ k0 k1 a g hc hf
  exact part_h2 k0 k1 a g hc hf

/-- **h5 at `(qOf154 a g).g0.w.hs`**. -/
theorem part_h5q : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (k0 k1 : Nat), ∀ (a : CallArgs) g,
    ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a →
    ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
      ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
    Supp (RgKw ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a)
      (ConLecheX86.Prove.Store.pointsToWords32 (Wof a + 8192#64)
        (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0.w.hs) := by
  intro _ _ k0 k1 a g hc hf
  exact part_h5 k0 k1 a g hc hf

end ConLecheX86.F2.Compose.PinsM.HsuppPS
