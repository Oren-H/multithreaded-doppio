import ConLecheX86.Prove.F11.DreadSlotsCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s ihWords SlotFits)

namespace ConLecheX86.Prove.F11.Dread.SlotsProof

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread ConLecheX86.Prove.F11.Dread.SlotsModel
open ConLecheX86.Prove.F11.Code.IbClassReadSlots (code)

set_option linter.unusedVariables false

/-- A bound in `Nat` (a `Handle`-typed one is invisible to `omega`). -/
theorem ms_lt32 {a b : Nat} (h : a + 3 ≤ b) (hb : b < 2 ^ 32) : a < 2 ^ 32 := by omega

/-- The low half of a packed word, as `movl` leaves it, read as a number. -/
theorem ms_pack_lo_toNat {p q : Nat} (hp : p < 2 ^ 32) (hq : q < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ConLecheX86.Prove.Store.pack p q))).toNat = p := by
  simp only [ConLecheX86.Prove.Store.pack, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem ms_byte {w : BitVec 64} {k : Nat} (h : ConLecheX86.Prove.Store.fld w 0 8 = k) :
    BitVec.setWidth 32 (BitVec.setWidth 8 w) = BitVec.ofNat 32 k := by
  unfold ConLecheX86.Prove.Store.fld at h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem ms_fld_of_byte {w : BitVec 64} {k : Nat} (hk : k < 256)
    (h : BitVec.setWidth 32 (BitVec.setWidth 8 w) = BitVec.ofNat 32 k) : ConLecheX86.Prove.Store.fld w 0 8 = k := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  unfold ConLecheX86.Prove.Store.fld
  omega

theorem ms_lo32_fld (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = ConLecheX86.Prove.Store.fld w 0 32 := by
  unfold ConLecheX86.Prove.Store.fld
  simp only [BitVec.toNat_setWidth]
  omega

/-- A record whose kind byte is 4 is an inductive's. -/
theorem ms_kind4 {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : ConLecheX86.Prove.Env.CRecOK ws lim o c)
    (h4 : ConLecheX86.Prove.Store.fld (ws.getD o 0#64) 0 8 = 4) : ∃ v caps, c = .indInfo v caps := by
  obtain ⟨-, -, -, -, hk⟩ := hc
  cases c with
  | indInfo v caps => exact ⟨v, caps, rfl⟩
  | _ =>
    exfalso
    simp only [ConLecheX86.Prove.Env.KindAt] at hk
    first
      | (have hk' : ConLecheX86.Prove.Store.fld (ws.getD o 0#64) 0 8 = _ := hk
         rw [hk'] at h4; exact absurd h4 (by decide))
      | (have hk' : ConLecheX86.Prove.Store.fld (ws.getD o 0#64) 0 8 = _ := hk.1
         rw [hk'] at h4; exact absurd h4 (by decide))

/-- A record whose kind byte is not 4 gives no parameter count. -/
theorem ms_npc0 {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : ConLecheX86.Prove.Env.CRecOK ws lim o c)
    (h4 : ConLecheX86.Prove.Store.fld (ws.getD o 0#64) 0 8 ≠ 4) : npcOf (some c) = 0 := by
  obtain ⟨-, -, -, -, hk⟩ := hc
  cases c with
  | indInfo v caps => simp only [ConLecheX86.Prove.Env.KindAt] at hk; exact absurd hk.1 h4
  | _ => rfl

theorem ms_toNat32 {p : Nat} (hp : p < 2 ^ 32) : (BitVec.ofNat 64 p).toNat = p := by
  rw [BitVec.toNat_ofNat]; omega

variable (T : TierI) [XHost]

end ConLecheX86.Prove.F11.Dread.SlotsProof
