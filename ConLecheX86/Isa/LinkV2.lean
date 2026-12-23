import ConLecheX86.Check.Statement2
import ConLecheX86.Isa.Statement2Bridge
import ConLecheX86.Isa.FirstReturnV2
import X86WP.Mech.Contract

open Kraken.X64

namespace ConLecheX86.Engine

open ConLecheX86.Check
open X86WP

@[reducible] def xhostOf [h : Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (t : MachineData) :
    XHost where
  toHost := h
  rd := V2.ReadSet code ro k0 k1 a t
  wr := V2.WriteSet a t
  ex := V2.ExecIn code k0
  wr_rd := fun _ hx => Or.inl hx

variable [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (t : MachineData)

/-- The library's checked effects are the statement's, clause for clause. -/
theorem allC_iff (post : MachineState → Prop) : ∀ e : Effects,
    @Kraken.Effects.AllC (xhostOf code ro k0 k1 a t) post e ↔
      V2.AllP (V2.ReadSet code ro k0 k1 a t) (V2.WriteSet a t) (V2.ExecIn code k0) post e
  | .done _ => Iff.rfl
  | .unimplemented _ => Iff.rfl
  | .gp_unaligned .. => Iff.rfl
  | .divide_error => Iff.rfl
  | .unaligned_sp .. => Iff.rfl
  | .nonmem_load .. => Iff.rfl
  | .nonmem_store .. => Iff.rfl
  | .nonmem_rmw .. => Iff.rfl
  | @Kraken.Effects.undefined _ _ _ cont => by
      simp only [Kraken.Effects.AllC, V2.AllP]
      exact forall_congr' fun v => allC_iff post (cont v)
  | .require_read_access r cont => by
      simp only [Kraken.Effects.AllC, V2.AllP]
      exact and_congr Iff.rfl (allC_iff post (cont ()))
  | .require_write_access r cont => by
      simp only [Kraken.Effects.AllC, V2.AllP]
      exact and_congr Iff.rfl (allC_iff post (cont ()))
  | .require_exec_access p cont => by
      simp only [Kraken.Effects.AllC, V2.AllP]
      exact and_congr Iff.rfl (allC_iff post (cont ()))

/-- **The library's checked step on the call's host is the statement's step, made in the text.** -/
theorem stepIn_of_step1C (s : MachineState) (post : MachineState → Prop)
    (h : @step1C (xhostOf code ro k0 k1 a t) Host.exe s post) :
    V2.FirstReturn.StepIn code k0 (V2.callStep code ro k0 k1 a t) s post := by
  obtain ⟨⟨b, hb⟩, hs⟩ := h
  exact ⟨V2.FirstReturn.inText_of_execIn hb, (allC_iff code ro k0 k1 a t post _).mp hs⟩

variable {code ro k0 k1 a t}

/-- A run proved with the library on the call's host is a run of the statement. -/
theorem callStepIn_of_step1C {P : MachineState → Prop} {s : MachineState}
    (h : Eventually (@step1C (xhostOf code ro k0 k1 a t) Host.exe) P s) :
    Eventually (V2.FirstReturn.StepIn code k0 (V2.callStep code ro k0 k1 a t)) P s :=
  V2.eventually_of_trans (fun s q hs => stepIn_of_step1C code ro k0 k1 a t s q hs) h

/-! ## The access facts at the call -/

/-- The stack room and the return cell of the call (`STACK_ROOM = 0`: the return cell) are readable and
writable: the library's `StackOK` at the call's reservation. -/
theorem stackOK_entry : @X86WP.Mech.StackOK (xhostOf code ro k0 k1 a t) STACK_ROOM t :=
  ⟨fun j hj => Or.inl (Or.inr ⟨j, hj, rfl⟩), fun j hj => Or.inr ⟨j, hj, rfl⟩⟩

/-- **The written code is executable where it is placed**: every instruction of `code` at `k0` has its span
`[addrOf (k0 + j), addrOf (k0 + j + 1))` inside the `.text` fragment (`V2.ExecIn`). -/
theorem xinfix_of_code (hc : Code code k0) : @XInfixAt (xhostOf code ro k0 k1 a t) code k0 := by
  refine ⟨hc, ?_⟩
  intro j i hj
  have hlt : j < code.length := by
    rcases Nat.lt_or_ge j code.length with h | h
    · exact h
    · simp [List.getElem?_eq_none h] at hj
  have hp : Host.prog[k0 + j]? = some (.instr i) := by
    rw [(List.isInfixAt_iff_getElem?.mp hc) j hlt, ← hj, List.getElem?_eq_getElem hlt]
  have hsize : Host.layout.size (k0 + j) = Host.layout.instrSize (k0 + j) := by
    simp [Kraken.Layout.size, hp]
  have hpos : 0 < Host.layout.size (k0 + j) := hsize ▸ Host.layout.instrSize_pos _
  have hex : Host.exe.program[k0 + j]? =
      some { directive := .instr i, size := Host.layout.size (k0 + j) } := by
    unfold Host.exe
    rw [Kraken.Layout.apply_getElem?, hp]; rfl
  have hsucc : Host.exe.sizeBefore (k0 + j + 1) = Host.exe.sizeBefore (k0 + j) + Host.layout.size (k0 + j) :=
    Kraken.Executable.sizeBefore_succ Host.exe hex
  have hmono1 := Kraken.Executable.sizeBefore_mono Host.exe (Nat.le_add_right k0 j)
  have hmono2 := Kraken.Executable.sizeBefore_mono Host.exe
    (show k0 + j + 1 ≤ k0 + code.length by omega)
  refine ⟨Host.exe.sizeBefore (k0 + j) - Host.exe.sizeBefore k0, Host.layout.size (k0 + j), ?_, ?_, ?_, ?_⟩
  · show _ ≤ Host.exe.sizeBefore (k0 + code.length) - Host.exe.sizeBefore k0
    omega
  · omega
  · show Host.addrOf (k0 + j) = Host.addrOf k0 + Int64.ofNat _
    unfold Host.addrOf Kraken.Executable.addrOf
    rw [Int64.add_assoc, ← Int64.ofNat_add, Nat.add_sub_cancel' hmono1]
  · show Host.addrOf (k0 + j + 1) = Host.addrOf (k0 + j) + Int64.ofNat _
    unfold Host.addrOf
    exact Kraken.Executable.addrOf_succ Host.exe hex

end ConLecheX86.Engine
