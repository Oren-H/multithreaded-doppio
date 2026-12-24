import ConLecheX86Text.Version29
import ConLecheX86.F2.Compose.PinsF2MHsuppSplit
import ConLecheX86.F2.Compose.FrPost.HpostTAtQ

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK)
open ConLecheX86.F2.Entries (RegionCell)
open ConLecheX86.F2.Walk.Support (Supp supp_sepConj supp_pt64 word_in)
open ConLecheX86.F2.Compose.PinsM.Keep (RgKw RwApart)
open ConLecheX86.F2.Compose.PinsM.Hsx (supp_bytes supp_words32)
open ConLecheX86.F2.Compose.PinsM.Areas (area_in area_rgKw)
open ConLecheX86.F2.Prove.F0.LayoutMap (areas fixedAreas)

namespace ConLecheX86.F2.Compose.PinsM.HsuppWT

/-! ## Tools over atoms -/

/-- The step of `supp_words64`'s induction, over atoms. -/
theorem words64_step (x p : BitVec 64) (n : Nat) (_hn : 8 * (n + 1) ≤ 2 ^ 64)
    (hx : (x - (p + 8#64)).toNat < 8 * n) : (x - p).toNat < 8 * (n + 1) := by
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The head of `supp_words64`'s induction, over atoms. -/
theorem words64_head (p : BitVec 64) (j n : Nat) (hj : j < 8) :
    (p + BitVec.ofNat 64 j - p).toNat < 8 * (n + 1) := by
  have h : p + BitVec.ofNat 64 j - p = BitVec.ofNat 64 j := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [h, BitVec.toNat_ofNat]
  lia

/-- **A u64 array's support**. -/
theorem supp_words64 {Q : BitVec 64 → HeapCell → Prop} :
    ∀ (vs : List (BitVec 64)) (p : BitVec 64), 8 * vs.length ≤ 2 ^ 64 →
      (∀ x b, (x - p).toNat < 8 * vs.length → Q x (.rw b)) → Supp Q (X86WP.Heap.pointsToWords64 p vs)
  | [], p, _, _ => by
    show Supp Q (p ↦ₛ [])
    exact supp_bytes p [] (fun _ _ hx => absurd hx (Nat.not_lt_zero _))
  | v :: vs, p, hl, hq => by
    show Supp Q ((p ↦₆₄ v) ∗ X86WP.Heap.pointsToWords64 (p + 8#64) vs)
    refine supp_sepConj ?_ (supp_words64 vs (p + 8#64) (by simp at hl; lia) fun x b hx =>
      hq x b (words64_step x p vs.length (by simpa using hl) hx))
    exact supp_pt64 p v fun j hj b => hq _ b (by simpa using words64_head p j vs.length hj)

/-- A byte of a state-block word below `S + 520` is apart from the two `Fixed` words. -/
theorem apart_lo (S : BitVec 64) (o j : Nat) (ho : o + 8 ≤ 520) (hj : j < 8) :
    8 ≤ (S + BitVec.ofNat 64 o + BitVec.ofNat 64 j - (S + 1408#64)).toNat ∧
      8 ≤ (S + BitVec.ofNat 64 o + BitVec.ofNat 64 j - (S + 520#64)).toNat := by
  constructor <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- A word of the state block at `o + 8 ≤ 520` is in `RgKw`. -/
theorem word_rgKw_lo [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hB : BootOK a) (o : Nat)
    (ho : o + 8 ≤ 520) :
    ∀ j, j < 8 → ∀ b, RgKw code ro k0 k1 a (Wof a + BitVec.ofNat 64 o + BitVec.ofNat 64 j) (.rw b) :=
  fun j hj b => ⟨word_in hB o (by lia) j hj b, apart_lo (Wof a) o j ho hj⟩

/-! ## Where the call's two tables lie -/

/-- The bvar table's area at the call, `[Wof a + W_BVAR, + 4 * 65536)`, is in `RgKw`. -/
theorem bvar_rgKw [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs}
    (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) (hB : BootOK a) (hS : SliceOk a.work a.wlen) :
    ∀ x b, (x - (Wof a + BitVec.ofNat 64 ConLecheX86.F2.Model.Layout.W_BVAR)).toNat < 4 * 65536 →
      RgKw code ro k0 k1 a x (.rw b) := by
  intro x b hx
  have c1 : ConLecheX86.F2.Model.Layout.W_BVAR + 4 * 65536 ≤ ConLecheX86.F2.Model.Layout.W_SMALL_MIN := by
    decide
  have hL : ConLecheX86.F2.Model.Layout.W_SMALL_MIN ≤ ConLecheX86.Prove.F9.ClCheck.Lof a := hok
  have hLof : ConLecheX86.Prove.F9.ClCheck.Lof a = a.wlen - (ConLecheX86.Prove.F9.ClCheck.padOf a.work).toNat :=
    rfl
  have h := area_in a.work (ConLecheX86.Prove.F9.ClCheck.padOf a.work) x a.wlen
    ConLecheX86.F2.Model.Layout.W_BVAR (4 * 65536)
    (ConLecheX86.Prove.F9.ClCheck.padOf_lt a.work) hB hS (by decide) (by rw [← hLof]; exact Nat.le_trans c1 hL) hx
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- T_GEN's place at the call starts above the state block, in both maps. -/
theorem tgen_ge {a : CallArgs} (h : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) :
    4096 ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tgen := by
  rcases ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is h with ⟨hf, -⟩ | ⟨hs, -, -⟩
  · rw [hf]; decide
  · rw [hs]
    simp only [ConLecheX86.F2.Prove.F0.LayoutMap.small]
    decide

/-- T_GEN's area at the call, `[Wof a + M.tgen, + 8 * 2 ^ lg)` with `lg = lgGenM M a.b.size`, is in `RgKw`. -/
theorem tgen_rgKw [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs}
    (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) (hB : BootOK a) (hS : SliceOk a.work a.wlen) :
    ∀ x b, (x - (Wof a + BitVec.ofNat 64 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tgen)).toNat <
        8 * 2 ^ ConLecheX86.Prove.F0.LayoutM.lgGenM (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap a.b.size →
      RgKw code ro k0 k1 a x (.rw b) := by
  intro x b hx
  have hM := ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hok
  have hT := hM.tabLogs
  have hlg := (ConLecheX86.Prove.F0.LayoutM.lgGenM_range
    (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap hT.gen.1 a.b.size).2
  have h2 : (2 : Nat) ^ ConLecheX86.Prove.F0.LayoutM.lgGenM (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap
      a.b.size ≤ 2 ^ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tgenMaxLog :=
    Nat.pow_le_pow_right (by decide) hlg
  exact area_rgKw hok hB hS (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tgen
    (8 * 2 ^ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tgenMaxLog) (tgen_ge hok)
    (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true]) x b (by lia)

/-! ## The call's ghost: its two tables' places and size (`viOfLM`, `bv0`, `gen0M`; each `rfl`) -/

variable [XHost]

theorem xgJ5_bv_base (a : CallArgs) :
    (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).bi.vi.1.bv.base =
      Wof a + BitVec.ofNat 64 ConLecheX86.F2.Model.Layout.W_BVAR := rfl

theorem xgJ5_gen_base (a : CallArgs) :
    (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).bi.vi.1.gen.base =
      Wof a + BitVec.ofNat 64 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tgen := rfl

theorem xgJ5_gen_lg (a : CallArgs) :
    (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).bi.vi.1.gen.lg =
      ConLecheX86.Prove.F0.LayoutM.lgGenM (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap a.b.size := rfl

/-! ## Part h3 -/

theorem supp_wT_vi [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
    (k0 k1 : Nat) (a : CallArgs) (g : ConLecheX86.F2.Compose.FrPost.GhostAt.OutJ a)
    (hc : ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata
      k0 k1 a)
    (hf : ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
      ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a))
    (hbv : g.vi.1.bv.base = (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).bi.vi.1.bv.base)
    (hgb : g.vi.1.gen.base = (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).bi.vi.1.gen.base)
    (hgl : g.vi.1.gen.lg = (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).bi.vi.1.gen.lg) :
    Supp (RgKw ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata k0 k1 a)
      (ConLecheX86.F2.Prove.View.wT.cells (Wof a) g.vi.1) := by
  obtain ⟨hok, hB, -, -, hS, -⟩ := hc
  obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := hf
  have hbo : ConLecheX86.Prove.Store.BvarOK g.p3.st g.vi.1.bv := h9.1.1.1
  have hgo : ConLecheX86.Prove.Store.GenOKx g.p3.st g.vi.1.gen := h9.1.1.2.1
  have hbl : g.vi.1.bv.slots.length = 65536 := hbo.len
  have hgL : g.vi.1.gen.slots.length = 2 ^ g.vi.1.gen.lg := hgo.len
  rw [xgJ5_bv_base] at hbv
  rw [xgJ5_gen_base] at hgb
  rw [xgJ5_gen_lg] at hgl
  show Supp _ (ConLecheX86.Prove.Store.BvarCells (Wof a) g.vi.1.bv ∗
    ConLecheX86.Prove.Store.GenCells (Wof a) g.vi.1.gen)
  unfold ConLecheX86.Prove.Store.BvarCells ConLecheX86.Prove.Store.GenCells
  refine supp_sepConj (supp_sepConj (supp_pt64 _ _ (word_rgKw_lo hB 384 (by lia)))
    (supp_words32 _ _ (by rw [hbl]; decide) fun x b hx => bvar_rgKw hok hB hS x b ?_)) ?_
  · rw [hbl, hbv] at hx; exact hx
  refine supp_sepConj (supp_pt64 _ _ (word_rgKw_lo hB 320 (by lia))) <|
    supp_sepConj (supp_pt64 _ _ (word_rgKw_lo hB 328 (by lia))) <|
    supp_sepConj (supp_pt64 _ _ (word_rgKw_lo hB 336 (by lia))) <|
    supp_sepConj (supp_pt64 _ _ (word_rgKw_lo hB 344 (by lia))) <|
    supp_sepConj (supp_pt64 _ _ (word_rgKw_lo hB 352 (by lia))) <|
    supp_sepConj (supp_pt64 _ _ (ConLecheX86.F2.Compose.PinsM.Hsx.word_rgKw hB 3704 (by lia) (by lia))) ?_
  have hlg := (ConLecheX86.Prove.F0.LayoutM.lgGenM_range
    (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap
    (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hok).tabLogs.gen.1 a.b.size).2
  have hle : 8 * 2 ^ g.vi.1.gen.lg ≤ 2 ^ 64 := by
    rw [hgl]
    have h56 : (2 : Nat) ^ ConLecheX86.Prove.F0.LayoutM.lgGenM
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap a.b.size ≤ 2 ^ 60 :=
      Nat.pow_le_pow_right (by decide) (Nat.le_trans hlg (by
        rcases ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hok with ⟨hf, -⟩ | ⟨hs, -, -⟩
        · rw [hf]; decide
        · rw [hs]; simp only [ConLecheX86.F2.Prove.F0.LayoutMap.small]; decide))
    lia
  exact supp_words64 _ _ (by rw [hgL]; exact hle) fun x b hx => tgen_rgKw hok hB hS x b (by
    rw [hgL, hgl, hgb] at hx; exact hx)

theorem supp_wT_q [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
    (k0 k1 : Nat) (a : CallArgs) (g : ConLecheX86.F2.Compose.FrPost.GhostAt.OutJ a)
    (hc : ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata
      k0 k1 a)
    (hf : ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
      ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a))
    (hbv : g.vi.1.bv.base = (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).bi.vi.1.bv.base)
    (hgb : g.vi.1.gen.base = (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).bi.vi.1.gen.base)
    (hgl : g.vi.1.gen.lg = (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).bi.vi.1.gen.lg) :
    Supp (RgKw ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata k0 k1 a)
      (ConLecheX86.F2.Prove.View.wT.cells (Wof a)
        (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).g0.w.tv) :=
  supp_wT_vi k0 k1 a g hc hf hbv hgb hgl

end ConLecheX86.F2.Compose.PinsM.HsuppWT
