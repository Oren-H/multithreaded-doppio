module

public import ConLecheX86.Check.Statement2

/-!
# The code-apart premise of the statement at concrete calls

The statement (`ConLecheX86/Check/Statement2.lean`) has a premise of the call, `V2.CodeApart`: no address of
the write set is an address of the text's instruction bytes. These lemmas show it at a call whose write set and
text lie in two ranges that do not meet below 2^64.
-/

@[expose] public section

namespace ConLecheX86.Check.V2

open Kraken.X64.SysV

/-- A block that does not wrap holds exactly the addresses `[p, p + n)`. -/
theorem inBlock_bound {p : BitVec 64} {n x : Nat} (hp : p.toNat + n ≤ 2 ^ 64) (h : InBlock p n x) :
    p.toNat ≤ x ∧ x < p.toNat + n := by
  obtain ⟨i, hi, rfl⟩ := h
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- The write set of a call whose work region and return cell do not wrap: `[work, work + wlen)` and
`[rsp, rsp + 8)` (`STACK_ROOM = 0`). -/
theorem writeSet_bound {a : CallArgs} {t : MachineData} {x : Nat}
    (hw : a.work.toNat + a.wlen ≤ 2 ^ 64) (hr : t.regs.rsp.toBitVec.toNat + 8 ≤ 2 ^ 64) (h : WriteSet a t x) :
    (a.work.toNat ≤ x ∧ x < a.work.toNat + a.wlen) ∨
      (t.regs.rsp.toBitVec.toNat ≤ x ∧ x < t.regs.rsp.toBitVec.toNat + 8) := by
  rcases h with h | h
  · exact .inl (inBlock_bound hw h)
  · have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 STACK_ROOM = t.regs.rsp.toBitVec := by
      simp [STACK_ROOM]
    rw [e] at h
    exact .inr (inBlock_bound (by simpa [STACK_ROOM] using hr) h)

/-- **Code apart, from two ranges**: if the text's instruction bytes lie in `[lo, hi)` (no wrap) and every
address of the write set lies outside `[lo, hi)`, the premise holds. -/
theorem codeApart_of_sep [Host] {code : Program} {k0 : Nat} {a : CallArgs} {t : MachineData} {lo hi : Nat}
    (hlo : lo ≤ (Host.addrOf k0).toBitVec.toNat)
    (hhi : (Host.addrOf k0).toBitVec.toNat +
      (Host.exe.sizeBefore (k0 + code.length) - Host.exe.sizeBefore k0) ≤ hi)
    (h64 : hi ≤ 2 ^ 64) (hw : ∀ x, WriteSet a t x → x < lo ∨ hi ≤ x) :
    CodeApart code k0 a t := by
  intro x hW hC
  obtain ⟨lb, ub⟩ := inBlock_bound (by omega) hC
  rcases hw x hW with h | h <;> omega

/-- **Code apart at a call below the text**: the text at `A` with at most `2^40` bytes, the work region and
the return cell below `A`. -/
theorem codeApart_below [Host] {code : Program} {k0 : Nat} {a : CallArgs} {t : MachineData} {A : Nat}
    (ha : (Host.addrOf k0).toBitVec.toNat = A) (hA : A + 2 ^ 40 ≤ 2 ^ 64)
    (hs : Host.exe.sizeBefore (k0 + code.length) - Host.exe.sizeBefore k0 ≤ 2 ^ 40)
    (hw : a.work.toNat + a.wlen ≤ A) (hr : t.regs.rsp.toBitVec.toNat + 8 ≤ A) :
    CodeApart code k0 a t :=
  codeApart_of_sep (lo := A) (hi := A + 2 ^ 40) (by omega) (by omega) hA fun x hx => by
    rcases writeSet_bound (by omega) (by omega) hx with h | h <;> omega

/-- **Code apart at a call above the text**: the text at `A` with at most `2^40` bytes, the work region and
the return cell at `A + 2^40` or above, below 2^64. -/
theorem codeApart_above [Host] {code : Program} {k0 : Nat} {a : CallArgs} {t : MachineData} {A : Nat}
    (ha : (Host.addrOf k0).toBitVec.toNat = A)
    (hs : Host.exe.sizeBefore (k0 + code.length) - Host.exe.sizeBefore k0 ≤ 2 ^ 40)
    (hw0 : A + 2 ^ 40 ≤ a.work.toNat) (hw : a.work.toNat + a.wlen ≤ 2 ^ 64)
    (hr0 : A + 2 ^ 40 ≤ t.regs.rsp.toBitVec.toNat) (hr : t.regs.rsp.toBitVec.toNat + 8 ≤ 2 ^ 64) :
    CodeApart code k0 a t :=
  codeApart_of_sep (lo := A) (hi := A + 2 ^ 40) (by omega) (by omega) (by omega) fun x hx => by
    rcases writeSet_bound hw hr hx with h | h <;> omega

end ConLecheX86.Check.V2
