import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Compose.PinsF2MHsuppSplit
import ConLecheX86.F2.Compose.PinsF2MAreas
import ConLecheX86.F2.Compose.FrPost.PartObJS
import ConLecheX86.F2.Compose.FrPost.HqMM
import ConLecheX86.F2.Compose.FrPost.HpostTAtQ

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK)
open ConLecheX86.F2.Entries (RegionCell)
open ConLecheX86.F2.Walk.Support (Supp supp_sepConj supp_pt64 word_in)
open ConLecheX86.F2.Compose.PinsM.Keep (RgKw)
open ConLecheX86.F2.Prove.F0.LayoutMap (areas fixedAreas topAreas small full)

namespace ConLecheX86.F2.Compose.PinsM.HsuppD

/-- A state word below S+1408 and above S+528 is apart from the two `Fixed` words. -/
theorem apart_low (S : BitVec 64) (o j : Nat) (h528 : 528 ≤ o) (h1408 : o + 8 ≤ 1408) (hj : j < 8) :
    8 ≤ (S + BitVec.ofNat 64 o + BitVec.ofNat 64 j - (S + 1408#64)).toNat ∧
      8 ≤ (S + BitVec.ofNat 64 o + BitVec.ofNat 64 j - (S + 520#64)).toNat := by
  constructor <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- Such a word is in `RgKw`. -/
theorem word_low [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hB : BootOK a) (o : Nat)
    (h528 : 528 ≤ o) (h1408 : o + 8 ≤ 1408) :
    ∀ j, j < 8 → ∀ b, RgKw code ro k0 k1 a (Wof a + BitVec.ofNat 64 o + BitVec.ofNat 64 j) (.rw b) :=
  fun j hj b => ⟨word_in hB o (by lia) j hj b, apart_low (Wof a) o j h528 h1408 hj⟩

/-- The step of `supp_words64`'s induction, over atoms. -/
theorem words64_step (x p : BitVec 64) (n : Nat) (hn : 8 * (n + 1) ≤ 2 ^ 64)
    (hx : (x - (p + 8#64)).toNat < 8 * n) : (x - p).toNat < 8 * (n + 1) := by
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- **A u64 array's support**. -/
theorem supp_words64 {Q : BitVec 64 → HeapCell → Prop} :
    ∀ (vs : List (BitVec 64)) (p : BitVec 64), 8 * vs.length ≤ 2 ^ 64 →
      (∀ x b, (x - p).toNat < 8 * vs.length → Q x (.rw b)) → Supp Q (p ↦₆₄* vs)
  | [], p, _, _ => by
    show Supp Q (p ↦ₛ [])
    exact ConLecheX86.F2.Compose.PinsM.Hsx.supp_bytes p [] (fun _ _ hx => absurd hx (Nat.not_lt_zero _))
  | v :: vs, p, hl, hq => by
    show Supp Q ((p ↦₆₄ v) ∗ (p + 8#64) ↦₆₄* vs)
    refine supp_sepConj ?_ (supp_words64 vs (p + 8#64) (by simp at hl; lia) fun x b hx =>
      hq x b (words64_step x p vs.length (by simpa using hl) hx))
    exact supp_pt64 p v fun j hj b => hq _ b (by simp only [List.length_cons]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))

/-- **A u32 array's support**, for X86WP's `↦₃₂*`. -/
theorem supp_words32H {Q : BitVec 64 → HeapCell → Prop} :
    ∀ (vs : List (BitVec 32)) (p : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
      (∀ x b, (x - p).toNat < 4 * vs.length → Q x (.rw b)) → Supp Q (X86WP.Heap.pointsToWords32 p vs)
  | [], p, _, _ => by
    show Supp Q (p ↦ₛ [])
    exact ConLecheX86.F2.Compose.PinsM.Hsx.supp_bytes p [] (fun _ _ hx => absurd hx (Nat.not_lt_zero _))
  | v :: vs, p, hl, hq => by
    show Supp Q ((p ↦₃₂ v) ∗ X86WP.Heap.pointsToWords32 (p + 4#64) vs)
    refine supp_sepConj ?_ (supp_words32H vs (p + 4#64) (by simp at hl; lia) fun x b hx =>
      hq x b (ConLecheX86.F2.Compose.PinsM.Hsx.words32_step x p vs.length (by simpa using hl) hx))
    rw [pointsTo32_eq]
    exact ConLecheX86.F2.Compose.PinsM.Hsx.supp_bytes p _ fun x b hx =>
      hq x b (by simpa using ConLecheX86.F2.Compose.PinsM.Hsx.words32_head x p vs.length (by simpa using hx))

/-- DECL, BLOCK and ORDER start above the state block. -/
theorem off_ge_d {a : CallArgs} (h : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) :
    4096 ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).decl ∧
      4096 ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).block ∧
      4096 ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).order := by
  rcases ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is h with ⟨hf, -⟩ | ⟨hs, -, -⟩
  · rw [hf]; decide
  · rw [hs]; simp only [small]; decide

theorem decl_supp [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (k0 k1 : Nat) (a : CallArgs)
    (hc : ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata k0 k1 a)
    (g : ConLecheX86.F2.Prove.F10.FrMainC16.Out
      (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a))
      (ConLecheX86.F2.Prove.F1.PgView.lineFc (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cStrbuf)
      ConLecheX86.F2.Prove.F10.HoistRoom.hoistV)
    (hf : ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
        ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a))
    (hkd : (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.db =
        ((ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).wi : ConLecheX86.Prove.F1.PgView.LImg).d.db ∧
      (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.bb =
        ((ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).wi : ConLecheX86.Prove.F1.PgView.LImg).d.bb) :
    Supp (RgKw ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata k0 k1 a)
      (ConLecheX86.Prove.F1.Decl.DeclCells (Wof a) (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d) := by
  obtain ⟨hok, hB, -, -, hS, -⟩ := hc
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨⟨hdo, -⟩, -⟩, -, -, -, -, -, -, hkeep, -, -, -, -⟩ := hf
  have hdl : (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.dw.length =
      4 * (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cDecl := by
    have h1 : (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.dw.length = 4 * (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.cap := hdo.dlen
    have h2 : (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.cap = ((ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).wi : ConLecheX86.Prove.F1.PgView.LImg).d.cap := hkeep.2.1
    rw [h1, h2]; rfl
  have hbl : (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.bw.length =
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cBlock := by
    have h1 : (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.bw.length = (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.bcap := hdo.blen
    have h2 : (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.bcap = ((ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).wi : ConLecheX86.Prove.F1.PgView.LImg).d.bcap := hkeep.2.2.1
    rw [h1, h2]; rfl
  have hdb : (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.db =
      Wof a + BitVec.ofNat 64 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).decl := hkd.1
  have hbb : (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d.bb =
      Wof a + BitVec.ofNat 64 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).block := hkd.2
  have hoff := off_ge_d hok
  have hM := (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hok).ok
  have hcap := hM.inside _ (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true] :
    ((ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).decl,
      32 * (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cDecl) ∈
        areas (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a))
  have hbcap := hM.inside _ (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true] :
    ((ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).block,
      8 * (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cBlock) ∈
        areas (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a))
  have hle := hM.endB_le
  have hL : ConLecheX86.Prove.F9.ClCheck.Lof a ≤ 2 ^ 64 := by
    have := ConLecheX86.Prove.F9.ClCheck.padOf_lt a.work
    show a.wlen - (ConLecheX86.Prove.F9.ClCheck.padOf a.work).toNat ≤ 2 ^ 64
    have hS' : a.work.toNat + a.wlen ≤ 2 ^ 64 := hS
    lia
  unfold ConLecheX86.Prove.F1.Decl.DeclCells
  refine supp_sepConj (supp_pt64 _ _ (word_low hB 1080 (by lia) (by lia)))
    (supp_sepConj (supp_pt64 _ _ (word_low hB 1088 (by lia) (by lia)))
    (supp_sepConj (supp_pt64 _ _ (word_low hB 1096 (by lia) (by lia)))
    (supp_sepConj (supp_pt64 _ _ (word_low hB 1112 (by lia) (by lia)))
    (supp_sepConj (supp_pt64 _ _ (word_low hB 1120 (by lia) (by lia)))
    (supp_sepConj (supp_pt64 _ _ (word_low hB 1128 (by lia) (by lia)))
    (supp_sepConj (supp_words64 _ _ (by rw [hdl]; lia) fun x b hx => ?_)
      (supp_words64 _ _ (by rw [hbl]; lia) fun x b hx => ?_)))))))
  · rw [hdb, hdl] at hx
    exact ConLecheX86.F2.Compose.PinsM.Areas.area_rgKw hok hB hS (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).decl (32 * (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cDecl) hoff.1 (by
      simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true]) x b (by lia)
  · rw [hbb, hbl] at hx
    exact ConLecheX86.F2.Compose.PinsM.Areas.area_rgKw hok hB hS (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).block (8 * (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cBlock) hoff.2.1 (by
      simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true]) x b (by lia)

/-- **ORDER's cells are in `RgKw`**: the two words, and at most `cDecl` u32 entries at the call's ORDER. -/
theorem order_supp [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (k0 k1 : Nat) (a : CallArgs) (hc : ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata k0 k1 a)
    (g : ConLecheX86.F2.Prove.F10.FrMainC16.Out
      (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a))
      (ConLecheX86.F2.Prove.F1.PgView.lineFc (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cStrbuf)
      ConLecheX86.F2.Prove.F10.HoistRoom.hoistV)
    (hf : ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
        ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)) :
    Supp (RgKw ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata k0 k1 a)
      (ConLecheX86.Prove.F9.Decl.OrderCells (Wof a) (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).ob (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).os) := by
  have hlen : g.ord.length ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cDecl :=
    ConLecheX86.F2.Compose.FrPost.PartObJS.ord_length_le_cDecl
      (ConLecheX86.F2.Compose.FrPost.HqMM.xgJ5_XgJS a)
      (ConLecheX86.F2.Compose.Supply.PostFactsT.facts_landed hf)
  obtain ⟨hok, hB, -, -, hS, -⟩ := hc
  have hoff := off_ge_d hok
  have hM := (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hok).ok
  have hcap := hM.inside _ (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true] :
    ((ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).order, 4 * (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cDecl) ∈ areas (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a))
  have hle := hM.endB_le
  have hL : ConLecheX86.Prove.F9.ClCheck.Lof a ≤ 2 ^ 64 := by
    have := ConLecheX86.Prove.F9.ClCheck.padOf_lt a.work
    show a.wlen - (ConLecheX86.Prove.F9.ClCheck.padOf a.work).toNat ≤ 2 ^ 64
    have hS' : a.work.toNat + a.wlen ≤ 2 ^ 64 := hS
    lia
  have hol : (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).os.length = g.ord.length := by
    show (g.ord.map (BitVec.ofNat 32)).length = _
    exact List.length_map _
  have hob : (ConLecheX86.F2.Compose.FrPost.HpostTAtQ.qOf154 a g).ob = Wof a + BitVec.ofNat 64 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).order := rfl
  unfold ConLecheX86.Prove.F9.Decl.OrderCells
  refine supp_sepConj (supp_pt64 _ _ (word_low hB 1192 (by lia) (by lia)))
    (supp_sepConj (supp_pt64 _ _ (word_low hB 1200 (by lia) (by lia)))
      (supp_words32H _ _ (by rw [hol]; lia) fun x b hx => ?_))
  rw [hob, hol] at hx
  exact ConLecheX86.F2.Compose.PinsM.Areas.area_rgKw hok hB hS (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).order (4 * (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cDecl) hoff.2.2 (by
    simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true]) x b (by lia)

end ConLecheX86.F2.Compose.PinsM.HsuppD
