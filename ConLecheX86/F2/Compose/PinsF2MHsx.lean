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
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The head of `supp_words32`'s induction, over atoms. -/
theorem words32_head (x p : BitVec 64) (n : Nat) (hx : (x - p).toNat < 4) : (x - p).toNat < 4 * (n + 1) := by
  lia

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
    refine supp_sepConj ?_ (supp_words32 vs (p + 4#64) (by simp at hl; lia) fun x b hx =>
      hq x b (words32_step x p vs.length (by simpa using hl) hx))
    rw [pointsTo32_eq]
    exact supp_bytes p _ fun x b hx => hq x b (by simpa using words32_head x p vs.length (by simpa using hx))

/-- The two hoist words of the state block are apart from the two `Fixed` words. -/
theorem apart_word (S : BitVec 64) (o j : Nat) (ho : 1416 ≤ o) (ho2 : o + 8 ≤ 4096) (hj : j < 8) :
    8 ≤ (S + BitVec.ofNat 64 o + BitVec.ofNat 64 j - (S + 1408#64)).toNat ∧
      8 ≤ (S + BitVec.ofNat 64 o + BitVec.ofNat 64 j - (S + 520#64)).toNat := by
  constructor <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- A word of the state block at `o ≥ 1416` is in `RgKw`. -/
theorem word_rgKw [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hB : BootOK a) (o : Nat)
    (ho : 1416 ≤ o) (ho2 : o + 8 ≤ 4096) :
    ∀ j, j < 8 → ∀ b, RgKw code ro k0 k1 a (Wof a + BitVec.ofNat 64 o + BitVec.ofNat 64 j) (.rw b) :=
  fun j hj b => ⟨word_in hB o ho2 j hj b, apart_word (Wof a) o j ho ho2 hj⟩

/-- The deps table's length. -/
theorem depsBytes_length16 : ConLecheX86.Prove.F10.HoistC16.depsBytes.length = 120 := by
  decide

end ConLecheX86.F2.Compose.PinsM.Hsx
