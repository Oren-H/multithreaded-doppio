module

public import X86WP.Mech.Contract
public import X86WP.Core
public import X86WP.Operand

@[expose] public section

open Kraken (Labels WellFormedLayout)
open Kraken.X64.Stack Kraken.X64.SysV

namespace X86WP.Mech

variable {α : Type}

/-- The branch target `tgt` evaluates to `a` in the state `s` at the instruction range `pr`. -/
def TargetIs [XHost] [AddressSize] (tgt : RelRegOrMem) (s : MachineData) (pr : Std.Rco Int64)
    (a : BitVec 64) : Prop :=
  ∀ (ret : BitVec 64 → MachineData → Effects) (P : MachineState → Prop),
    (ret a s).AllC P → (tgt.interp s pr ret).AllC P

/-- Through a memory cell: the 8 bytes at the operand's address hold `v`. -/
theorem TargetIs.mem [XHost] [AddressSize] (a : AddrExpr) (s : MachineData) (pr : Std.Rco Int64)
    {v : Int} (hload : Mem.loadInt s.dmem ((a.interp s.regs pr).zeroExtend 64) 8 = some v)
    (hr : X86WP.RdOK ((a.interp s.regs pr).zeroExtend 64) 8) :
    TargetIs (.mem a) s pr (BitVec.ofInt 64 v) := by
  intro ret P h
  simp only [RelRegOrMem.interp]
  unfold MachineData.load
  refine Kraken.Effects.AllC_require_read (by decide) hr ?_
  rw [show Width.W64.bytes = 8 from rfl, hload]
  exact h

/-- The state at the entry of a procedure called from `s` with return address `ra`. -/
def callEntry (s : MachineData) (ra : Int64) : MachineData :=
  { s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp - 8),
           dmem := Mem.storeInt s.dmem (s.regs.get64 .rsp - 8) 8 ra.toBitVec.toInt }

theorem call_step [XHost] {p : Program} {k i : Nat} {aw : Width} {tgt : RelRegOrMem}
    (hk : XInfixAt p k)
    (hi : p[i]? = some (.instr (.regular aw .W64 (.call tgt))))
    {s : MachineData} {a : BitVec 64}
    (htgt : @TargetIs _ (.mk aw) tgt s ⟨Host.addrOf (k + i), Host.addrOf (k + i + 1)⟩ a)
    {F : MemP} (hown : s.dmem =⋆ Owned 8 (s.regs.get64 .rsp - 8) ⋆ F)
    (hw : X86WP.WrOK (s.regs.get64 .rsp - 8) 8)
    {post : MachineState → Prop}
    (hnext : Eventually (step1C Host.exe) post
      ⟨callEntry s (Host.addrOf (k + i + 1)), Int64.ofBitVec a⟩) :
    Eventually (step1C Host.exe) post ⟨s, Host.addrOf (k + i)⟩ := by
  apply Host.step_infix hk hi
  simp only [Directive.body, Instr.body, Kraken.Effects.AllC, Operation.interp]
  apply htgt
  obtain ⟨bs, hbs, hm⟩ := Owned.elim hown
  have hload := Mem.loadInt_sep bs _ 8 F s.dmem hm hbs (by decide)
  unfold MachineData.store
  refine Kraken.Effects.AllC_require_write (by decide) hw ?_
  simp only [Reg64s.get64, Reg64s.set64]
  rw [show s.regs.rsp.toBitVec - Width.W64.bytesv = s.regs.get64 .rsp - 8 from rfl,
    show Width.W64.bytes = 8 from rfl, hload]
  exact hnext

/-- The stack pointer at the entry of a callee. -/
theorem callEntry_rsp (s : MachineData) (ra : Int64) :
    (callEntry s ra).regs.rsp.toBitVec = s.regs.get64 .rsp - 8 := by
  simp [callEntry, Reg64s.set64, Reg64s.get64]

/-- The System V entry conditions of a callee, from the caller's state before the `call`: the
stack pointer a multiple of 16, the direction flag clear, and the 8 bytes for the return cell and
the `d` bytes of the callee's reservation below the stack pointer owned. -/
theorem callEntry_call {s : MachineData} {ra : Int64} {d : Nat} {G : MemP}
    (hmem : s.dmem =⋆ Owned 8 (s.regs.get64 .rsp - 8) ⋆ (Reserve d (s.regs.get64 .rsp - 8) ⋆ G))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false) :
    Kraken.X64.SysV.Call d G ra (callEntry s ra) := by
  refine ⟨?_, hdf, ?_⟩
  · show (callEntry s ra).regs.rsp.toBitVec.toNat % 16 = 8
    rw [callEntry_rsp]
    simp only [Reg64s.get64]
    bv_omega
  · rw [callEntry_rsp]
    obtain ⟨bs, hbs, hm⟩ := Owned.elim hmem
    exact Mem.storeInt_sep _ 8 bs _ _ ⟨hm, hbs⟩ _

/-- **A call to a contract.** The `call` at index `i` of a fragment placed at `k` goes to an address
`a` whose code meets `c` with reservation `d`; the caller hands over the 8 bytes of the return
cell and the `d` bytes below it, the contract's memory and keeps the frame `R`. The run goes on
with every outcome of the contract. For a function behind a model, `hc` is the model's hypothesis;
the target is reached through the GOT (`TargetIs.mem_sep`), a label (`TargetIs.rel`), a table of
function pointers (`TargetIs.mem_sep`) or a register (`TargetIs.reg`). -/
theorem call_meets [XHost] {p : Program} {k i : Nat} {aw : Width} {tgt : RelRegOrMem}
    (hk : XInfixAt p k)
    (hi : p[i]? = some (.instr (.regular aw .W64 (.call tgt))))
    {s : MachineData} {a : BitVec 64}
    (htgt : @TargetIs _ (.mk aw) tgt s ⟨Host.addrOf (k + i), Host.addrOf (k + i + 1)⟩ a)
    {c : Contract α} {d : Nat} (hc : c.Meets d (Int64.ofBitVec a))
    {x : α} {R : X86WP.Heap.SepProp}
    (hmem : s.dmem =⋆ Owned 8 (s.regs.get64 .rsp - 8) ⋆ (Reserve d (s.regs.get64 .rsp - 8) ⋆
      X86WP.Heap.SepProp.Satisfies (c.pre x (callEntry s (Host.addrOf (k + i + 1))).noMem ∗ R)))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : c.args x (callEntry s (Host.addrOf (k + i + 1))).noMem)
    (hacc : c.acc x (callEntry s (Host.addrOf (k + i + 1))).noMem)
    (hstk : StackAt d (s.regs.get64 .rsp - 8))
    {post : MachineState → Prop}
    (hout : ∀ st, c.Outcome d x R (Host.addrOf (k + i + 1)) (callEntry s (Host.addrOf (k + i + 1))) st →
      Eventually (step1C Host.exe) post st) :
    Eventually (step1C Host.exe) post ⟨s, Host.addrOf (k + i)⟩ :=
  call_step hk hi htgt hmem (StackAt.ret_below hstk)
    (hc.use (callEntry_call hmem hal hdf) hargs hacc (by
      show StackAt d (callEntry s _).regs.rsp.toBitVec
      rw [callEntry_rsp]; exact hstk) hout)

/-- **A call to an end** (the entry of a panic function, a noreturn function behind a model): the
run stops at the callee's entry, where `post` holds. -/
theorem call_end [XHost] {p : Program} {k i : Nat} {aw : Width} {tgt : RelRegOrMem}
    (hk : XInfixAt p k)
    (hi : p[i]? = some (.instr (.regular aw .W64 (.call tgt))))
    {s : MachineData} {a : BitVec 64}
    (htgt : @TargetIs _ (.mk aw) tgt s ⟨Host.addrOf (k + i), Host.addrOf (k + i + 1)⟩ a)
    {F : MemP} (hown : s.dmem =⋆ Owned 8 (s.regs.get64 .rsp - 8) ⋆ F)
    (hw : X86WP.WrOK (s.regs.get64 .rsp - 8) 8)
    {post : MachineState → Prop}
    (hend : post ⟨callEntry s (Host.addrOf (k + i + 1)), Int64.ofBitVec a⟩) :
    Eventually (step1C Host.exe) post ⟨s, Host.addrOf (k + i)⟩ :=
  call_step hk hi htgt hown hw (.done _ hend)

/-- The step of a `jmp` at index `i` of a fragment placed at `k`, to the target `a`. -/
theorem jmp_step [XHost] {p : Program} {k i : Nat} {aw : Width} {tgt : RelRegOrMem}
    (hk : XInfixAt p k)
    (hi : p[i]? = some (.instr (.regular aw .W64 (.jmp tgt))))
    {s : MachineData} {a : BitVec 64}
    (htgt : @TargetIs _ (.mk aw) tgt s ⟨Host.addrOf (k + i), Host.addrOf (k + i + 1)⟩ a)
    {post : MachineState → Prop}
    (hnext : Eventually (step1C Host.exe) post ⟨s, Int64.ofBitVec a⟩) :
    Eventually (step1C Host.exe) post ⟨s, Host.addrOf (k + i)⟩ := by
  apply Host.step_infix hk hi
  simp only [Directive.body, Instr.body, Kraken.Effects.AllC, Operation.interp]
  exact htgt _ _ hnext

/-- **A tail jump to a contract**: the state at the `jmp` is itself an entry state of the target's
contract (the caller's return cell on top of the stack, its reservation below). -/
theorem jmp_meets [XHost] {p : Program} {k i : Nat} {aw : Width} {tgt : RelRegOrMem}
    (hk : XInfixAt p k)
    (hi : p[i]? = some (.instr (.regular aw .W64 (.jmp tgt))))
    {s : MachineData} {a : BitVec 64}
    (htgt : @TargetIs _ (.mk aw) tgt s ⟨Host.addrOf (k + i), Host.addrOf (k + i + 1)⟩ a)
    {c : Contract α} {d : Nat} (hc : c.Meets d (Int64.ofBitVec a))
    {x : α} {R : X86WP.Heap.SepProp} {ra : Int64}
    (hcall : Kraken.X64.SysV.Call d (X86WP.Heap.SepProp.Satisfies (c.pre x s.noMem ∗ R)) ra s)
    (hargs : c.args x s.noMem) (hacc : c.acc x s.noMem) (hstk : StackOK d s)
    {post : MachineState → Prop}
    (hout : ∀ st, c.Outcome d x R ra s st → Eventually (step1C Host.exe) post st) :
    Eventually (step1C Host.exe) post ⟨s, Host.addrOf (k + i)⟩ :=
  jmp_step hk hi htgt (hc.use hcall hargs hacc hstk hout)

section Block
variable [XHost]

/-- **A call to a contract, in block form.** The target evaluates to `a` from every memory `M` admits
(at every instruction range); the code at `a` meets `c`; the memory splits into the return cell, the
callee's reservation, the contract's memory and the frame `F` (for every return address); after a
return the block goes on from the returned state with the contract's memory; every end of the
contract is an exit of the block. -/
theorem wpS_call_meets {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {M : DataMem → Prop} {a : BitVec 64}
    (htgt : ∀ m, M m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr a)
    {c : Contract α} {d : Nat} (hc : c.Meets d (Int64.ofBitVec a)) {x : α} {F : X86WP.Heap.SepProp}
    (hmem : ∀ m, M m → ∀ ra : Int64, (Owned 8 (s.regs.get64 .rsp - 8) ⋆
      (Reserve d (s.regs.get64 .rsp - 8) ⋆
        X86WP.Heap.SepProp.Satisfies (c.pre x (callEntry s ra).noMem ∗ F))) m)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : ∀ ra : Int64, c.args x (callEntry s ra).noMem)
    (hacc : ∀ ra : Int64, c.acc x (callEntry s ra).noMem)
    (hstk : StackAt d (s.regs.get64 .rsp - 8))
    (hret : ∀ (ra : Int64) (s' : MachineData),
      Kraken.X64.SysV.Ret d (X86WP.Heap.SepProp.Satisfies (c.post x (callEntry s ra).noMem s'.noMem ∗ F))
        ra (callEntry s ra) s' →
      Kept (callEntry s ra) s' → c.res x (callEntry s ra).noMem s'.noMem →
      Program.wpC rest Q E s')
    (hend : ∀ (ra a' : Int64) (s' : MachineData), c.ends x (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ X86WP.Heap.SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s M := by
  intro m hm
  apply Program.wpC_cons
  intro k hk
  have hown := hmem m hm (Host.addrOf (k + 0 + 1))
  have hown' : ({ s with dmem := m } : MachineData).dmem =⋆
      Owned 8 (({ s with dmem := m } : MachineData).regs.get64 .rsp - 8) ⋆
      (Reserve d (({ s with dmem := m } : MachineData).regs.get64 .rsp - 8) ⋆
        X86WP.Heap.SepProp.Satisfies
          (c.pre x (callEntry { s with dmem := m } (Host.addrOf (k + 0 + 1))).noMem ∗ F)) := hown
  have h := call_meets (p := [Kraken.Directive.instr (.regular aw .W64 (.call tgt))]) (i := 0) hk rfl
    (htgt m hm _) hc hown' hal hdf (hargs (Host.addrOf (k + 0 + 1))) (hacc (Host.addrOf (k + 0 + 1))) hstk
    (post := fun st => (st.pc = Host.addrOf (k + 1) ∧ Program.wpC rest Q E st.data) ∨ E st.pc st.data)
    (fun st hout => by
      apply Eventually.done
      rcases hout with ⟨hpc, hret', hkept, hres⟩ | ⟨hends, hany⟩
      · exact Or.inl ⟨hpc, hret (Host.addrOf (k + 0 + 1)) st.data hret' hkept hres⟩
      · exact Or.inr (hend (Host.addrOf (k + 0 + 1)) st.pc st.data hends hany))
  simpa using h

/-- **A call to an end, in block form** (the entry of a panic function): the block exits at the target
with the memory after the push of the return address. -/
theorem wpS_call_end {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {M : DataMem → Prop} {a : BitVec 64}
    (htgt : ∀ m, M m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr a)
    {F : DataMem → Prop} (hown : ∀ m, M m → (Owned 8 (s.regs.get64 .rsp - 8) ⋆ F) m)
    (hw : X86WP.WrOK (s.regs.get64 .rsp - 8) 8)
    (hend : ∀ (m : DataMem) (ra : Int64), M m →
      E (Int64.ofBitVec a) (callEntry { s with dmem := m } ra)) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s M := by
  intro m hm
  apply Program.wpC_cons
  intro k hk
  have h := call_end (p := [Kraken.Directive.instr (.regular aw .W64 (.call tgt))]) (i := 0) hk rfl
    (htgt m hm _) (s := { s with dmem := m }) (hown m hm) hw
    (post := fun st => (st.pc = Host.addrOf (k + 1) ∧ Program.wpC rest Q E st.data) ∨ E st.pc st.data)
    (Or.inr (hend m _ hm))
  simpa using h

/-- **A tail jump to a contract, in block form** (`jmpq *f@GOTPCREL(%rip)`, `jmpq *32(%rax)`, `jmpq *%rax`): the
state at the `jmp` is an entry state of the target's contract (the caller's return cell on top of the stack, its
reservation below); every outcome of the contract is an exit of the block. -/
theorem wpS_jmp_meets {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {M : DataMem → Prop} {a : BitVec 64}
    (htgt : ∀ m, M m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr a)
    {c : Contract α} {d : Nat} (hc : c.Meets d (Int64.ofBitVec a)) {x : α} {R : X86WP.Heap.SepProp}
    {ra : Int64}
    (hcall : ∀ m, M m →
      Kraken.X64.SysV.Call d (X86WP.Heap.SepProp.Satisfies (c.pre x s.noMem ∗ R)) ra { s with dmem := m })
    (hargs : c.args x s.noMem) (hacc : c.acc x s.noMem) (hstk : StackOK d s)
    (hout : ∀ m st, M m → c.Outcome d x R ra { s with dmem := m } st → E st.pc st.data) :
    wpS (.instr (.regular aw .W64 (.jmp tgt)) :: rest) Q E s M := by
  intro m hm
  apply Program.wpC_cons
  intro k hk
  have h := jmp_meets (p := [Kraken.Directive.instr (.regular aw .W64 (.jmp tgt))]) (i := 0) hk rfl
    (htgt m hm _) hc (hcall m hm) hargs hacc hstk
    (post := fun st => (st.pc = Host.addrOf (k + 1) ∧ Program.wpC rest Q E st.data) ∨ E st.pc st.data)
    (fun st hst => Eventually.done _ (Or.inr (hout m st hm hst)))
  simpa using h

end Block

end X86WP.Mech
