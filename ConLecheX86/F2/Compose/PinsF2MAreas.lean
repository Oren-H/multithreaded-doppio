import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.PinsF2MHsx
import ConLecheX86.F2.Compose.PinsF2MStackK

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Check.V2 (InBlock)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK)
open ConLecheX86.F2.Walk.Support (toNat_eq_add_sub)
open ConLecheX86.F2.Model.Layout
open ConLecheX86.F2.Prove.F0.LayoutMap

namespace ConLecheX86.F2.Compose.PinsM.Areas

/-- **The arithmetic, over plain atoms**: an area `[w + P + o, w + P + o + n)` with `4096 ≤ o` and
`o + n ≤ wlen - P` lies in the work block and apart from the words at `w + P + 1408` and `w + P + 520`. -/
theorem area_in (w P x : BitVec 64) (wlen o n : Nat)
    (hp : P.toNat < 2 ^ 21) (hB : P.toNat + 2097152 ≤ wlen) (hS : w.toNat + wlen ≤ 2 ^ 64)
    (ho : 4096 ≤ o) (hin : o + n ≤ wlen - P.toNat)
    (hx : (x - (w + P + BitVec.ofNat 64 o)).toNat < n) :
    InBlock w wlen x.toNat ∧ 8 ≤ (x - (w + P + 1408#64)).toNat ∧ 8 ≤ (x - (w + P + 520#64)).toNat := by
  have hw := w.isLt
  have hwP : (w + P).toNat = w.toNat + P.toNat := by
    rw [BitVec.toNat_add]; omega
  have hlo : (w + P + BitVec.ofNat 64 o).toNat = w.toNat + P.toNat + o := by
    rw [BitVec.toNat_add, hwP, BitVec.toNat_ofNat]
    have ho64 : o < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt ho64]; omega
  have h1408 : (w + P + 1408#64).toNat = w.toNat + P.toNat + 1408 := by
    rw [BitVec.toNat_add, hwP]
    have : (1408#64 : BitVec 64).toNat = 1408 := rfl
    rw [this]; omega
  have h520 : (w + P + 520#64).toNat = w.toNat + P.toNat + 520 := by
    rw [BitVec.toNat_add, hwP]
    have : (520#64 : BitVec 64).toNat = 520 := rfl
    rw [this]; omega
  have hx2 := toNat_eq_add_sub x (w + P + BitVec.ofNat 64 o)
  rw [hlo] at hx2
  have hxv : x.toNat = w.toNat + P.toNat + o + (x - (w + P + BitVec.ofNat 64 o)).toNat := by
    rw [hx2]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨P.toNat + o + (x - (w + P + BitVec.ofNat 64 o)).toNat, by omega, by omega⟩, ?_, ?_⟩
  · rw [BitVec.toNat_sub, h1408, hxv]; omega
  · rw [BitVec.toNat_sub, h520, hxv]; omega

/-- The four top areas start above the state block. -/
theorem off_ge {a : CallArgs} (h : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) :
    4096 ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).nmap ∧
      4096 ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).lmap ∧
      4096 ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).emap ∧
      4096 ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).hoistix := by
  rcases ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is h with ⟨hf, -⟩ | ⟨hs, -, -⟩
  · rw [hf]; decide
  · rw [hs]
    simp only [small]
    have : W_ARENA_SM = 10267656192 := rfl
    omega

/-- A range `[o, o + n)` of the work region above its first page and below the map's end gives `RgKw` for its bytes. -/
theorem range_rgKw [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs}
    (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) (hB : BootOK a) (hS : SliceOk a.work a.wlen)
    (o n : Nat) (ho : 4096 ≤ o) (hin : o + n ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).endB) :
    ∀ x b, (x - (Wof a + BitVec.ofNat 64 o)).toNat < n →
      ConLecheX86.F2.Compose.PinsM.Keep.RgKw code ro k0 k1 a x (.rw b) := by
  intro x b hx
  have hle := (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hok).ok.endB_le
  have h := area_in a.work (ConLecheX86.Prove.F9.ClCheck.padOf a.work) x a.wlen o n
    (ConLecheX86.Prove.F9.ClCheck.padOf_lt a.work) hB hS ho
    (by have : ConLecheX86.Prove.F9.ClCheck.Lof a = a.wlen - (ConLecheX86.Prove.F9.ClCheck.padOf a.work).toNat := rfl
        omega) hx
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- A top area `(o, n)` of `mapOf a` gives `RgKw` for its bytes. -/
theorem area_rgKw [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs}
    (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) (hB : BootOK a) (hS : SliceOk a.work a.wlen)
    (o n : Nat) (ho : 4096 ≤ o) (hmem : (o, n) ∈ areas (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a)) :
    ∀ x b, (x - (Wof a + BitVec.ofNat 64 o)).toNat < n →
      ConLecheX86.F2.Compose.PinsM.Keep.RgKw code ro k0 k1 a x (.rw b) := by
  intro x b hx
  have hM := (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hok).ok
  have hin := hM.inside (o, n) hmem
  have hle := hM.endB_le
  have h := area_in a.work (ConLecheX86.Prove.F9.ClCheck.padOf a.work) x a.wlen o n
    (ConLecheX86.Prove.F9.ClCheck.padOf_lt a.work) hB hS ho
    (by have : ConLecheX86.Prove.F9.ClCheck.Lof a = a.wlen - (ConLecheX86.Prove.F9.ClCheck.padOf a.work).toNat := rfl
        simp only at hin; omega) hx
  exact ⟨h.1, h.2.1, h.2.2⟩

end ConLecheX86.F2.Compose.PinsM.Areas
