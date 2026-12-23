import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Compose.PinsF2MFrPost2

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK)
open ConLecheX86.F2.Entries (RegionCell SupportedIn)
open ConLecheX86.F2.Walk.Support (Supp supp_sepConj supp_pt64 word_in)
open ConLecheX86.F2.Compose.PinsM.Keep (RgKw RwApart)

namespace ConLecheX86.F2.Compose.PinsM.Hsx

/-- **A byte list's support**. -/
theorem supp_bytes {Q : BitVec 64 → HeapCell → Prop} (p : BitVec 64) (bs : List (BitVec 8))
    (hq : ∀ x b, (x - p).toNat < bs.length → Q x (.rw b)) : Supp Q (p ↦ₛ bs) := by
  intro h hh
  obtain ⟨-, rfl⟩ := pointsToBytes_holds.1 hh
  refine ⟨fun x c hc => ?_, fun x => rfl⟩
  simp only [Heap.bytesK] at hc
  split at hc
  · rename_i hx
    cases hc
    exact hq x _ hx
  · cases hc

/-- **A read-only byte list's support**. -/
theorem supp_bytesRO {Q : BitVec 64 → HeapCell → Prop} (p : BitVec 64) (bs : List (BitVec 8))
    (hl : bs.length ≤ 2 ^ 64) (hq : ∀ x b, (x - p).toNat < bs.length → Q x (.ro b)) : Supp Q (p ↦ᵣ bs) := by
  intro h hh
  have hh' := (pointsToBytesRO_holds hl).1 hh
  subst hh'
  refine ⟨fun x c hc => ?_, fun x => rfl⟩
  simp only [Heap.bytesK] at hc
  split at hc
  · rename_i hx
    cases hc
    exact hq x _ hx
  · cases hc

/-- The step of `supp_words32`'s induction, over atoms. -/
theorem words32_step (x p : BitVec 64) (n : Nat) (hn : 4 * (n + 1) ≤ 2 ^ 64)
    (hx : (x - (p + 4#64)).toNat < 4 * n) : (x - p).toNat < 4 * (n + 1) := by
  bv_omega

/-- The head of `supp_words32`'s induction, over atoms. -/
theorem words32_head (x p : BitVec 64) (n : Nat) (hx : (x - p).toNat < 4) : (x - p).toNat < 4 * (n + 1) := by
  omega

/-- **A u32 array's support**. -/
theorem supp_words32 {Q : BitVec 64 → HeapCell → Prop} :
    ∀ (vs : List (BitVec 32)) (p : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
      (∀ x b, (x - p).toNat < 4 * vs.length → Q x (.rw b)) →
      Supp Q (ConLecheX86.Prove.Store.pointsToWords32 p vs)
  | [], p, _, _ => by
    show Supp Q (p ↦ₛ [])
    exact supp_bytes p [] (fun _ _ hx => absurd hx (Nat.not_lt_zero _))
  | v :: vs, p, hl, hq => by
    show Supp Q ((p ↦₃₂ v) ∗ ConLecheX86.Prove.Store.pointsToWords32 (p + 4#64) vs)
    refine supp_sepConj ?_ (supp_words32 vs (p + 4#64) (by simp at hl; omega) fun x b hx =>
      hq x b (words32_step x p vs.length (by simpa using hl) hx))
    rw [pointsTo32_eq]
    exact supp_bytes p _ fun x b hx => hq x b (by simpa using words32_head x p vs.length (by simpa using hx))

/-- The two hoist words of the state block are apart from the two `Fixed` words. -/
theorem apart_word (S : BitVec 64) (o j : Nat) (ho : 1416 ≤ o) (ho2 : o + 8 ≤ 4096) (hj : j < 8) :
    8 ≤ (S + BitVec.ofNat 64 o + BitVec.ofNat 64 j - (S + 1408#64)).toNat ∧
      8 ≤ (S + BitVec.ofNat 64 o + BitVec.ofNat 64 j - (S + 520#64)).toNat := by
  constructor <;> bv_omega

/-- A word of the state block at `o ≥ 1416` is in `RgKw`. -/
theorem word_rgKw [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hB : BootOK a) (o : Nat)
    (ho : 1416 ≤ o) (ho2 : o + 8 ≤ 4096) :
    ∀ j, j < 8 → ∀ b, RgKw code ro k0 k1 a (Wof a + BitVec.ofNat 64 o + BitVec.ofNat 64 j) (.rw b) :=
  fun j hj b => ⟨word_in hB o ho2 j hj b, apart_word (Wof a) o j ho ho2 hj⟩

/-- The deps table's length. -/
theorem depsBytes_length16 : ConLecheX86.Prove.F10.HoistC16.depsBytes.length = 120 := by
  decide

theorem hsx_of [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (k0 k1 : Nat) (a : CallArgs) (hB : BootOK a)
    (hnm : ∀ x b, (x - (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).ids.nm.base).toNat <
      4 * (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).ids.cap →
      RgKw ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a x (.rw b))
    (hlv : ∀ x b, (x - (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).ids.lv.base).toNat <
      4 * (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).ids.cap →
      RgKw ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a x (.rw b))
    (hex : ∀ x b, (x - (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).ids.ex.base).toNat <
      4 * (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).ids.cap →
      RgKw ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a x (.rw b))
    (hhb : ∀ x b, (x - (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).hi.hb).toNat <
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).hi.area.length →
      RgKw ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a x (.rw b))
    (hdeps : ∀ x b, (x - ConLecheX86.Prove.F10.HoistC16.depsA).toNat < 120 →
      RgKw ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a x (.ro b)) :
    ∀ g, ConLecheX86.F2.Compose.Supply.PostFactsT.postFactsJT (fun _ _ => true)
        ConLecheX86.F2.Compose.Value.prelude3 ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16
        (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g (Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) →
      Supp (RgKw ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata k0 k1 a)
        (ConLecheX86.F2.Compose.FrPostM.HalfMT.XT ConLecheX86.F2.Prove.F10.HoistRoom.hoistV (Wof a)
          g.ids g.hi) := by
  intro g hf
  obtain ⟨-, -, -, -, -, -, -, himg, -, -, -, -, -, -, -, -, -, -, -, hik, hk⟩ := hf
  have hcap : g.ids.cap ≤ 2 ^ 32 := himg.cap
  have hnmL : g.ids.nm.cells.length = g.ids.cap := himg.nm.len
  have hlvL : g.ids.lv.cells.length = g.ids.cap := himg.lv.len
  have hexL : g.ids.ex.cells.length = g.ids.cap := himg.ex.len
  have hc := hik.cap
  unfold ConLecheX86.F2.Compose.FrPostM.HalfMT.XT
  refine supp_sepConj (supp_words32 _ _ (by omega) fun x b hx => hnm x b ?_)
    (supp_sepConj (supp_words32 _ _ (by omega) fun x b hx => hlv x b ?_)
      (supp_sepConj (supp_words32 _ _ (by omega) fun x b hx => hex x b ?_) ?_))
  · rw [hnmL, hc, hik.nm] at hx; exact hx
  · rw [hlvL, hc, hik.lv] at hx; exact hx
  · rw [hexL, hc, hik.ex] at hx; exact hx
  show Supp _ (ConLecheX86.Prove.F10.HoistC16.HCells (Wof a) g.hi)
  unfold ConLecheX86.Prove.F10.HoistC16.HCells
  refine supp_sepConj (supp_pt64 _ _ (word_rgKw hB 1608 (by omega) (by omega)))
    (supp_sepConj (supp_pt64 _ _ (word_rgKw hB 2160 (by omega) (by omega)))
      (supp_sepConj (supp_bytes _ _ fun x b hx => hhb x b ?_)
        (supp_bytesRO _ _ (by rw [depsBytes_length16]; omega) fun x b hx => hdeps x b ?_)))
  · rw [hk.1, hk.2.1] at hx; exact hx
  · rw [depsBytes_length16] at hx; exact hx

end ConLecheX86.F2.Compose.PinsM.Hsx
