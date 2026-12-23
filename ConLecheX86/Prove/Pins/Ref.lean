import ConLecheX86.Prove.Pins.RefSpec
import ConLecheX86.Prove.Pins.NatLemmas
import ConLecheX86.Prove.F1.PsNat
import ConLecheX86.Prove.F10.Mk0
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86Text.Pins1b
import X86WP.Rules.Window
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.F1 ConLecheX86.Prove.Pins ConLecheX86.Model.Pins
open ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Pins.Ref

open ConLecheX86.Prove.F1.PsNat (psNatC NatRes)
open ConLecheX86.Prove.F10.Mk0 (mk0C)

/-! ## The bytes of a REF -/

theorem lit_anon : lit "\"anon\"" = [34, 97, 110, 111, 110, 34] := by unfold lit; decide +kernel
theorem lit_lzero : lit "\"lzero\"" = [34, 108, 122, 101, 114, 111, 34] := by unfold lit; decide +kernel

theorem strip_app (p r : List UInt8) : strip p (p ++ r) = some r := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [strip, ih]

theorem strip_none {p l : List UInt8} (hp : p.head? = some 34) (hl : l.head? ≠ some 34) : strip p l = none := by
  match p, l with
  | [], _ => simp at hp
  | a :: p, [] => rfl
  | a :: p, b :: l =>
    simp only [List.head?_cons, Option.some.injEq] at hp hl
    subst hp
    have : ((34 : UInt8) == b) = false := by
      cases h : ((34 : UInt8) == b) with
      | false => rfl
      | true => exact absurd (congrArg some (by simpa using h : (34 : UInt8) = b).symm) hl
    show (if (34 : UInt8) == b then strip p l else none) = none
    rw [this]; rfl

/-! ## The entry slots -/

theorem sortOf_le (v : HVal) : sortOf v ≤ 3 := by cases v <;> simp [sortOf]

theorem pack_shr {h so : Nat} (hh : h < 2 ^ 32) (hs : so ≤ 3) : pack h so >>> 32 = BitVec.ofNat 64 so := by
  apply BitVec.eq_of_toNat_eq
  simp only [pack, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem pack_low {h so : Nat} (hh : h < 2 ^ 32) (_hs : so ≤ 3) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (pack h so)) = BitVec.ofNat 64 h := by
  apply BitVec.eq_of_toNat_eq
  simp only [pack, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

variable [XHost]

/-! ## The stack -/

omit [XHost] in
/-- A reservation a caller can hand over fits the address space: the `d` bytes below the return cell do not
reach it. -/
theorem call_bound {d : Nat} {P : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (h : Kraken.X64.SysV.Call d P ra t) : d < 2 ^ 64 := by
  obtain ⟨-, -, a, b, -, hdisj, ha, b1, b2, hu2, -, ⟨bs, hbs, hb1⟩, -⟩ := h
  rcases Nat.lt_or_ge d (2 ^ 64) with hlt | hge
  · exact hlt
  · exfalso
    have hr1 : t.regs.rsp.toBitVec ∈ a := by
      rw [← ha, mem_At_iff]
      refine ⟨0, ?_, by simp⟩
      simp [Int.toBytes]
    have hr2 : t.regs.rsp.toBitVec ∈ b := by
      rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
      left
      rw [← hb1, mem_At_iff]
      refine ⟨d % 2 ^ 64, by omega, ?_⟩
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have h3 : t.regs.rsp.toBitVec ∈ a.inter b := by
      rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hr1, hr2⟩
    rw [hdisj] at h3
    exact Std.ExtHashMap.not_mem_empty h3

/-! ## The ends -/

end ConLecheX86.Prove.Pins.Ref
