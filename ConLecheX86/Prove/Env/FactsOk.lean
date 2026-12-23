import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import X86WP.Heap.FldSimp
import ConLecheX86Text.G6b1
import ConLecheX86.Prove.Env.FactsBits
import ConLecheX86.Prove.Env.FactsTopBV

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLecheX86.Model ConLecheX86.Model.Kept ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.Prove.Env.FactsOk

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

/-! ## The contract -/

variable [XHost]

/-! ## The text's tests, read -/

theorem lo32_64_shr0 (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 0))).toNat = fld w 0 32 := by
  have h := lo32_shr0 w
  have h2 := fld_lt w 0 32
  rw [BitVec.toNat_setWidth, h]; omega

theorem byte8 (w : BitVec 64) : (BitVec.setWidth 8 w).toNat = fld w 0 8 := by
  show _ = w.toNat / 2 ^ 0 % 2 ^ 8
  simp [BitVec.toNat_setWidth]

theorem byte8_eq {w : BitVec 64} {c : Nat} (hc : c < 256) (h : BitVec.setWidth 8 w = BitVec.ofNat 8 c) :
    fld w 0 8 = c := by
  have := congrArg BitVec.toNat h; rw [byte8, BitVec.toNat_ofNat] at this; omega

theorem byte8_ne {w : BitVec 64} {c : Nat} (hc : c < 256)
    (h : (BitVec.setWidth 8 w == BitVec.ofNat 8 c) = false) : fld w 0 8 ≠ c := by
  intro he
  have : BitVec.setWidth 8 w = BitVec.ofNat 8 c :=
    BitVec.eq_of_toNat_eq (by rw [byte8, BitVec.toNat_ofNat]; omega)
  rw [this] at h; simp at h

/-! ## The walk's positions -/

/-- A failed 64-bit comparison as an inequality of words (`toNat_ne_of_beq` for the BitVec positions). -/
theorem addr_ne_of_beq {a b : BitVec 64} (h : (a == b) = false) : a ≠ b := by
  intro he; rw [he] at h; simp at h

/-! ## The memory at the cuts -/

/-! ## The cut table -/

inductive Cut | entry | bool | slice | walk (i : Nat) | rule (i j : Nat)

/-! ## The regions -/

/-! ## The contract -/

end ConLecheX86.Prove.Env.FactsOk
