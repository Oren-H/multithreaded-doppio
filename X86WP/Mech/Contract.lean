module

public import ConLecheStatement.KrakenWP.Host
public import Kraken.X64.OmniSemantics
public import Kraken.X64.SysV
public import Kraken.X64.Sep
public import X86WP.Heap.Laws
public import X86WP.Policy

open Kraken.X64

@[expose] public section

open Kraken (Labels WellFormedLayout)
open Kraken.X64.Stack Kraken.X64.SysV
open X86WP.Heap

namespace X86WP.Mech

/-- Assertions about the data memory. -/
abbrev MemP := Mem 64 → Prop

structure Contract (α : Type) where
  pre  : α → MachineData → X86WP.Heap.SepProp
  args : α → MachineData → Prop := fun _ _ => True
  post : α → MachineData → MachineData → X86WP.Heap.SepProp
  res  : α → MachineData → MachineData → Prop := fun _ _ _ => True
  ends : α → MachineData → Int64 → MachineData → Prop := fun _ _ _ _ => False
  acc  : α → MachineData → Prop := fun _ _ => True

variable {α : Type}

/-- The registers, flags and vector registers of a state, its memory left out: a contract's fields
read the entry and return states only through this view (their memory is described by `pre`/`post`). -/
abbrev _root_.Kraken.X64.MachineData.noMem (t : MachineData) : MachineData := { t with dmem := ∅ }

/-- The `i`-th constant that `Kept` compares with `0`: always `0`. A plain definition with no simp lemma, so that
`simp` neither closes a clause of `Kept` nor merges two of them. -/
def keptC (_ : Nat) : Nat := 0

abbrev Kept (_t _s : MachineData) : Prop :=
  keptC 0 = 0 ∧ keptC 1 = 0 ∧ keptC 2 = 0 ∧ keptC 3 = 0

/-- `Kept` holds of any two states. -/
theorem Kept.intro {t s : MachineData} : Kept t s := ⟨rfl, rfl, rfl, rfl⟩

/-- What holds when a run of a procedure entered in `t` (ghost `x`, caller's frame `R`, return
address `ra`, reservation `d`) stops at the machine state `st`: either it returned to `ra` with the
contract's memory and registers and the frame unchanged, or it reached one of the contract's ends,
with the frame unchanged. -/
def Contract.Outcome (c : Contract α) (d : Nat) (x : α) (R : X86WP.Heap.SepProp) (ra : Int64)
    (t : MachineData) (st : MachineState) : Prop :=
  (st.pc = ra ∧
      Kraken.X64.SysV.Ret d (X86WP.Heap.SepProp.Satisfies (c.post x t.noMem st.data.noMem ∗ R)) ra t st.data ∧
      Kept t st.data ∧ c.res x t.noMem st.data.noMem) ∨
  (c.ends x t.noMem st.pc st.data.noMem ∧ st.data.dmem ⊨ X86WP.Heap.SepProp.anyHeap ∗ R)

/-- The stack of an entry `t` with reservation `d` may be read and written: the `d` bytes below the
return cell and the return cell itself`). -/
def StackAt [XHost] (d : Nat) (r : BitVec 64) : Prop :=
  X86WP.RdOK (r - BitVec.ofNat 64 d) (d + 8) ∧ X86WP.WrOK (r - BitVec.ofNat 64 d) (d + 8)

/-- `StackAt` at the entry's stack pointer. -/
abbrev StackOK [XHost] (d : Nat) (t : MachineData) : Prop := StackAt d t.regs.rsp.toBitVec

/-- The 8 bytes of a callee's return cell are writable (the `call` pushes there). -/
theorem StackAt.ret_below [XHost] {d : Nat} {r : BitVec 64} (h : StackAt d r) : X86WP.WrOK r 8 := by
  have := h.2.sub d 8 (by omega)
  have e : r - BitVec.ofNat 64 d + BitVec.ofNat 64 d = r := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rwa [e] at this

theorem StackOK.sub_add {r : BitVec 64} {d j : Nat} (hj : j ≤ d) (hd : d < 2 ^ 64) :
    r - BitVec.ofNat 64 d + BitVec.ofNat 64 (d - j) = r - BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The bytes `[rsp - j, rsp - j + n)` of the stack may be read (`j ≤ d`, `n ≤ j + 8`). -/
theorem StackOK.rd [XHost] {d : Nat} {t : MachineData} (h : StackOK d t) (hd : d < 2 ^ 64) {j n : Nat}
    (hj : j ≤ d) (hn : n ≤ j + 8) : X86WP.RdOK (t.regs.rsp.toBitVec - BitVec.ofNat 64 j) n := by
  have := h.1.sub (d - j) n (by omega)
  rwa [StackOK.sub_add hj hd] at this

/-- The bytes `[rsp - j, rsp - j + n)` of the stack may be written (`j ≤ d`, `n ≤ j + 8`). -/
theorem StackOK.wr [XHost] {d : Nat} {t : MachineData} (h : StackOK d t) (hd : d < 2 ^ 64) {j n : Nat}
    (hj : j ≤ d) (hn : n ≤ j + 8) : X86WP.WrOK (t.regs.rsp.toBitVec - BitVec.ofNat 64 j) n := by
  have := h.2.sub (d - j) n (by omega)
  rwa [StackOK.sub_add hj hd] at this

/-- A reservation of `d'` bytes holds one of `d ≤ d'` bytes. -/
theorem StackAt.mono [XHost] {d d' : Nat} {r : BitVec 64} (h : StackAt d' r) (hdd : d ≤ d')
    (hd' : d' < 2 ^ 64) : StackAt d r := by
  have hr := r.isLt
  have e : ((r - BitVec.ofNat 64 d) - (r - BitVec.ofNat 64 d')).toNat = d' - d := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  exact ⟨h.1.within (by rw [e]; omega), h.2.within (by rw [e]; omega)⟩

/-- The return cell may be read. -/
theorem StackOK.ret [XHost] {d : Nat} {t : MachineData} (h : StackOK d t) (hd : d < 2 ^ 64) :
    X86WP.RdOK t.regs.rsp.toBitVec 8 := by
  have := h.rd hd (Nat.zero_le d) (Nat.le_refl 8)
  simpa using this

/-- **The stack area of a function that starts with the stack guard** (`cmpq S_STACK_LIMIT(%r14), %rsp;
jb cl_exhausted`): the bytes from `lo` up to the return cell at `r` are writable, `lo ≤ r`, nothing wraps. A
contract carries it in `acc` (with `lo` the stack area's lowest byte, the limit word `lo + slack`). -/
def StackArea [XHost] (lo r : BitVec 64) : Prop :=
  lo.toNat ≤ r.toNat ∧ r.toNat + 8 ≤ 2 ^ 64 ∧ X86WP.WrOK lo (r.toNat + 8 - lo.toNat)

/-- **The guard not taken** (`lo + slack ≤ rsp` as numbers): the frame of `slack` bytes below `rsp` and the
return cell may be read and written. -/
theorem StackArea.guard [XHost] {lo r : BitVec 64} {slack : Nat} (h : StackArea lo r)
    (hg : lo.toNat + slack ≤ r.toNat) : StackAt slack r := by
  obtain ⟨_, _, hw⟩ := h
  have e : ((r - BitVec.ofNat 64 slack) - lo).toNat = r.toNat - slack - lo.toNat := by
    have := r.isLt; have := lo.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hw' : X86WP.WrOK (r - BitVec.ofNat 64 slack) (slack + 8) := hw.within (by rw [e]; omega)
  exact ⟨X86WP.RdOK.of_wr hw', hw'⟩

/-- The stack area at a lower stack pointer (a callee's entry: `r - 8 - frame`), when it stays above `lo`. -/
theorem StackArea.below [XHost] {lo r : BitVec 64} {n : Nat} (h : StackArea lo r)
    (hn : lo.toNat + n ≤ r.toNat) : StackArea lo (r - BitVec.ofNat 64 n) := by
  obtain ⟨_, hr, hw⟩ := h
  have e : (r - BitVec.ofNat 64 n).toNat = r.toNat - n := by
    have := r.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨by rw [e]; omega, by rw [e]; omega, ?_⟩
  rw [e]
  exact hw.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega)

/-- The code of the host at `entry` meets the contract `c` with the stack reservation `d`: from
every entry state that the System V convention admits with the contract's memory and any frame
`R`, whose stack and handed-over bytes may be accessed (`StackOK`, `c.acc`), every run with every
access checked reaches an outcome. -/
def Contract.Meets [XHost] (c : Contract α) (d : Nat) (entry : Int64) : Prop :=
  ∀ (x : α) (R : X86WP.Heap.SepProp) (ra : Int64) (t : MachineData),
    Kraken.X64.SysV.Call d (X86WP.Heap.SepProp.Satisfies (c.pre x t.noMem ∗ R)) ra t → c.args x t.noMem →
    c.acc x t.noMem → StackOK d t →
    Eventually (step1C Host.exe) (c.Outcome d x R ra t) ⟨t, entry⟩

/-- Using a contract at its entry: a run that enters `entry` in a state the contract admits
reaches `post` if every outcome of the contract continues to `post`. -/
theorem Contract.Meets.use [XHost] {c : Contract α} {d : Nat} {entry : Int64} (hc : c.Meets d entry)
    {x : α} {R : X86WP.Heap.SepProp} {ra : Int64} {t : MachineData}
    (hcall : Kraken.X64.SysV.Call d (X86WP.Heap.SepProp.Satisfies (c.pre x t.noMem ∗ R)) ra t)
    (hargs : c.args x t.noMem) (hacc : c.acc x t.noMem) (hstk : StackOK d t)
    {post : MachineState → Prop}
    (hout : ∀ st, c.Outcome d x R ra t st → Eventually (step1C Host.exe) post st) :
    Eventually (step1C Host.exe) post ⟨t, entry⟩ :=
  eventually_trans _ _ _ _ (hc x R ra t hcall hargs hacc hstk) hout

/-! ## Labels of a fragment -/

private theorem findIdx?_label_of_nodup {p : Program} {j : Nat} {l : Kraken.Label}
    (hnd : (Kraken.Program.labels p).Nodup) (hj : p[j]? = some (.label l)) :
    p.findIdx? (·.isLabel l) = some j := by
  induction p generalizing j with
  | nil => simp at hj
  | cons d p ih =>
    have hnd' : (Kraken.Program.labels (d :: p)).Nodup := hnd
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      simp [List.findIdx?_cons, Kraken.Directive.isLabel]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      have hrest : (Kraken.Program.labels p).Nodup := by
        cases d <;> simp_all [Kraken.Program.labels]
      have hd : d.isLabel l = false := by
        cases d with
        | label l' =>
          simp only [Kraken.Directive.isLabel, beq_eq_false_iff_ne, ne_eq]
          intro he
          subst he
          have hmem : l' ∈ Kraken.Program.labels p :=
            List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hj, rfl⟩
          have h2 : Kraken.Program.labels (Kraken.Directive.label l' :: p) =
              l' :: Kraken.Program.labels p := rfl
          rw [h2] at hnd'
          exact (List.nodup_cons.mp hnd').1 hmem
        | _ => rfl
      rw [List.findIdx?_cons, hd]
      simp [ih hrest hj]

/-- A label at index `j` of the host resolves to the address of index `j`. -/
theorem Host.label_eq_addrOf [Host] {j : Nat} {l : Kraken.Label}
    (hj : Host.prog[j]? = some (.label l)) : Kraken.label! l = Host.addrOf j := by
  have hnd := Host.layout.unique_labels
  exact Labels.label!_of_label?
    (Kraken.label?_eq_some_addrOf (p := Host.prog) (findIdx?_label_of_nodup hnd hj))

/-- An element of a fragment placed at `k` (Kraken's `IsInfixAt`, any host) is the host's element at `k + i`. -/
theorem Host.getElem?_of_isInfixAt [Host] {p : Program} {k i : Nat} {d : Directive}
    (hk : p.IsInfixAt Host.prog k) (hi : p[i]? = some d) : Host.prog[k + i]? = some d := by
  have hlt : i < p.length := by
    rcases Nat.lt_or_ge i p.length with h | h
    · exact h
    · simp [List.getElem?_eq_none h] at hi
  rw [(List.isInfixAt_iff_getElem?.mp hk) i hlt]
  rw [List.getElem?_eq_getElem hlt] at hi
  exact hi

/-- An element of a fragment placed at `k` is the host's element at `k + i`. -/
theorem Host.getElem?_of_infix [XHost] {p : Program} {k i : Nat} {d : Directive}
    (hk : XInfixAt p k) (hi : p[i]? = some d) : Host.prog[k + i]? = some d :=
  Host.getElem?_of_isInfixAt hk.1 hi

/-- A label at index `i` of a fragment placed at `k` resolves to the address of `k + i`. -/
theorem Host.label_eq_addrOf_infix [XHost] {p : Program} {k i : Nat} {l : Kraken.Label}
    (hk : XInfixAt p k) (hi : p[i]? = some (.label l)) :
    Kraken.label! l = Host.addrOf (k + i) :=
  Host.label_eq_addrOf (Host.getElem?_of_infix hk hi)

/-- One step of the host at index `i` of a fragment placed at `k`, through the directive's body (the
execute check comes from the placement). -/
theorem Host.step_infix [XHost] {p : Program} {k i : Nat} {d : Directive}
    (hk : XInfixAt p k) (hi : p[i]? = some d)
    {post : MachineState → Prop} {s : MachineData}
    (h : (d.body s ⟨Host.addrOf (k + i), Host.addrOf (k + i + 1)⟩
        (fun s' => .done ⟨s', Host.addrOf (k + i + 1)⟩) (fun a s' => .done ⟨s', a⟩)).AllC
        (Eventually (step1C Host.exe) post)) :
    Eventually (step1C Host.exe) post ⟨s, Host.addrOf (k + i)⟩ :=
  eventually_trans _ _ _ _ (XHost.eventually_of_interp (Host.getElem?_of_infix hk hi)
    (XHost.pcExec_of_body (Host.getElem?_of_infix hk hi) (fun i' hi' => hk.2 i i' (hi' ▸ hi)) h)
    (Directive.AllC_interp_of_body (fun i' hi' => hk.2 i i' (hi' ▸ hi)) h)) fun _ h => h

end X86WP.Mech
