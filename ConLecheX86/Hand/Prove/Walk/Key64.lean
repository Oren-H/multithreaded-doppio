import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Store.MkApp2C

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Hand.Prove.Walk.Key64

/-- Units `h+1`, `h+2` read as ONE 64-bit word are the key `pack f a` exactly when they are `f` and `a`
(`f < 2 ^ 32`). -/
theorem u64At_key_iff {us : List (BitVec 32)} {h f a : Nat} (hf : f < 2 ^ 32) :
    u64At us (h + 1) = pack f a ↔
      (us.getD (h + 1) 0#32 = BitVec.ofNat 32 f ∧ us.getD (h + 2) 0#32 = BitVec.ofNat 32 a) := by
  constructor
  · intro he
    refine ⟨?_, ?_⟩
    · rw [← WordsU.u64At_lo us (h + 1), he, pack_loU]
    · rw [show h + 2 = h + 1 + 1 by omega, ← WordsU.u64At_hi us (h + 1), he, pack_hiU hf]
  · rintro ⟨h1, h2⟩
    exact u64At_eq_packU h1 h2 hf

/-- The 64-bit compare of the probe with the key `r = pack f a` failed: the node at `h` is not `app f a`. -/
theorem notApp_of_ne64 {us : List (BitVec 32)} {h f a : Nat} {r : BitVec 64} (hr : r = pack f a)
    (hf : f < 2 ^ 32) (hne : (u64At us (h + 1) == r) = false) :
    ConLecheX86.F2.Prove.Store.MkApp.NotApp us h f a := by
  rintro ⟨h1, h2⟩
  rw [(u64At_key_iff (us := us) (h := h) (a := a) hf).2 ⟨h1, h2⟩, hr] at hne
  simp at hne

end ConLecheX86.Hand.Prove.Walk.Key64
