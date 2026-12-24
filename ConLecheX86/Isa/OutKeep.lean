-- Holds text of Kraken (https://github.com/AeneasVerif/kraken; MIT License, Copyright (c) 2026 AeneasVerif: LICENSES/Kraken-LICENSE), changed.
module

public import X86WP.Mech.Contract
public import X86WP.Heap.Bridge
public import X86WP.Heap.Pick
import all Kraken.Mem

open Kraken.X64

@[expose] public section

namespace ConLecheX86.Isa.OutKeep

open X86WP X86WP.Mech
open X86WP.Heap (memRegion)
open scoped X86WP.Heap

/-- Every successor state in the effect tree satisfies `S`, when the write requests on the way to it lie in `W` (the leaves without a successor count as kept: the checked step is `False` there). -/
def Keeps (W : Nat → Prop) (S : DataMem → Prop) : Effects → Prop
  | .done a => S a.data.dmem
  | .unimplemented _ => True
  | .gp_unaligned .. => True
  | .divide_error => True
  | .unaligned_sp .. => True
  | .nonmem_load .. => True
  | .nonmem_store .. => True
  | .nonmem_rmw .. => True
  | @Kraken.Effects.undefined _ α _ cont => ∀ v : α, Keeps W S (cont v)
  | .require_read_access _ cont => Keeps W S (cont ())
  | .require_write_access r cont => SpanIn W r → Keeps W S (cont ())
  | .require_exec_access _ cont => Keeps W S (cont ())

/-- `S` stays true over a store of mapped bytes that lie in `W`. -/
def StoreClosed (W : Nat → Prop) (S : DataMem → Prop) : Prop :=
  ∀ (m : DataMem) (a : BitVec 64) (n : Nat) (i v : Int), n < 2 ^ 64 → S m → Mem.loadInt m a n = some i →
    (∀ j, j < n → W ((a.toNat + j) % 2 ^ 64)) → S (Mem.storeInt m a n v)

variable {W : Nat → Prop} {S : DataMem → Prop}

theorem kk_undefined {α} {inst : Kraken.NondetSupportingType α} {cont : α → Effects} (h : ∀ v, Keeps W S (cont v)) :
    Keeps W S (@Kraken.Effects.undefined _ α inst cont) := h

theorem kk_unimplemented {msg : String} : Keeps W S (Kraken.Effects.unimplemented msg) := trivial

theorem kk_gp {a : BitVec 64} {n : Nat} : Keeps W S (Kraken.Effects.gp_unaligned a n) := trivial

theorem kk_divide_error : Keeps W S (Kraken.Effects.divide_error : Effects) := trivial

theorem kk_unaligned_sp {sp : BitVec 64} : Keeps W S (Kraken.Effects.unaligned_sp sp : Effects) := trivial

theorem kk_exec {r : Std.Rco Int64} {ok : Unit → Effects} (h : Keeps W S (ok ())) :
    Keeps W S (Kraken.Effects.require_exec_access r ok) := h

theorem kk_require_read {addr : BitVec 64} {bytes : UInt64} {ok : Unit → Effects} (h : Keeps W S (ok ())) :
    Keeps W S (Kraken.require_access require_read_access addr bytes ok) := by
  unfold Kraken.require_access; dsimp only; split <;> exact h

/-- **The write's request is used**: behind it the `n` bytes at `addr` lie in `W` (both halves of a span that wraps past 2^64). -/
theorem kk_require_write {addr : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) {ok : Unit → Effects}
    (h : (∀ j, j < n → W ((addr.toNat + j) % 2 ^ 64)) → Keeps W S (ok ())) :
    Keeps W S (Kraken.require_access require_write_access addr (UInt64.ofNat n) ok) := by
  have ha := addr.isLt
  have hb : (UInt64.ofNat n).toNat = n := by simp [Nat.mod_eq_of_lt hn]
  unfold Kraken.require_access
  simp only [Fin.val_castSucc, BitVec.val_toFin, hb]
  by_cases hle : addr.toNat + n ≤ UInt64.size
  · rw [dite_eq_left_of_eq_true (eq_true hle)]
    intro hs
    refine h fun j hj => ?_
    have := hs (addr.toNat + j) (by simp only [Fin.val_castSucc, BitVec.val_toFin]; omega) (by show _ < addr.toNat + n; omega)
    rwa [Nat.mod_eq_of_lt (by simp only [UInt64.size] at hle; omega)]
  · rw [dite_eq_right_of_eq_false (eq_false hle)]
    simp only [UInt64.size] at hle
    intro h1 h2
    refine h fun j hj => ?_
    by_cases hw : addr.toNat + j < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hw]
      exact h1 _ (by simp only [Fin.val_castSucc, BitVec.val_toFin]; omega) (by simp only [Fin.val_last, UInt64.size]; omega)
    · rw [show (addr.toNat + j) % 2 ^ 64 = addr.toNat + j - 2 ^ 64 by omega]
      exact h2 _ (by simp only [Fin.val_zero]; omega) (by show _ < addr.toNat + n - UInt64.size; simp only [UInt64.size]; omega)

theorem kk_load {s : MachineData} {addr : BitVec 64} {w : Width} {ret : w.type → MachineData → Effects}
    (hk : ∀ v s', S s'.dmem → Keeps W S (ret v s')) (hs : S s.dmem) :
    Keeps W S (s.load addr w ret) := by
  unfold MachineData.load
  apply kk_require_read
  split
  · exact hk _ _ hs
  · trivial

theorem kk_loadAvx {s : MachineData} {addr : BitVec 64} {w : AvxWidth} {ret : w.type → MachineData → Effects}
    {ca : Bool} (hk : ∀ v s', S s'.dmem → Keeps W S (ret v s')) (hs : S s.dmem) :
    Keeps W S (s.loadAvx addr w ret ca) := by
  unfold MachineData.loadAvx
  split
  · trivial
  apply kk_require_read
  split
  · exact hk _ _ hs
  · trivial

theorem kk_store (hcl : StoreClosed W S) {s : MachineData} {addr : BitVec 64} {w : Width} {v : w.type} {ret : MachineData → Effects}
    (hk : ∀ s', S s'.dmem → Keeps W S (ret s')) (hs : S s.dmem) :
    Keeps W S (s.store addr v ret) := by
  unfold MachineData.store
  refine kk_require_write (by cases w <;> decide) fun hw => ?_
  split
  · rename_i i hi
    exact hk _ (hcl _ _ _ _ _ (by cases w <;> decide) hs hi hw)
  · trivial

theorem kk_storeAvx (hcl : StoreClosed W S) {s : MachineData} {addr : BitVec 64} {w : AvxWidth} {v : w.type} {ret : MachineData → Effects}
    {ca : Bool} (hk : ∀ s', S s'.dmem → Keeps W S (ret s')) (hs : S s.dmem) :
    Keeps W S (s.storeAvx addr v ret ca) := by
  unfold MachineData.storeAvx
  split
  · trivial
  refine kk_require_write (by cases w <;> decide) fun hw => ?_
  split
  · rename_i i hi
    exact hk _ (hcl _ _ _ _ _ (by cases w <;> decide) hs hi hw)
  · trivial

theorem kk_rmw (hcl : StoreClosed W S) {s : MachineData} {addr : BitVec 64} {w : Width} {op : w.type → Option w.type}
    {ret : w.type → MachineData → Effects}
    (hk : ∀ v s', S s'.dmem → Keeps W S (ret v s')) (hs : S s.dmem) :
    Keeps W S (s.rmw addr w op ret) := by
  unfold MachineData.rmw Kraken.Effects.rmw
  apply kk_require_read
  refine kk_require_write (by cases w <;> decide) fun hw => ?_
  split
  · rename_i i hi
    dsimp only
    split
    · exact hk _ _ (hcl _ _ _ _ _ (by cases w <;> decide) hs hi hw)
    · exact hk _ _ hs
  · trivial

theorem kk_repeatString [AddressSize] {step : MachineData → (MachineData → Effects) → Effects}
    (hstep : ∀ s (k : MachineData → Effects), (∀ s', S s'.dmem → Keeps W S (k s')) →
      S s.dmem → Keeps W S (step s k)) :
    ∀ (count : Nat) {s : MachineData} {next : MachineData → Effects},
      (∀ s', S s'.dmem → Keeps W S (next s')) → S s.dmem →
      Keeps W S (MachineData.repeatString step count s next)
  | 0, _, _, hk, hs => hk _ hs
  | count + 1, _, _, hk, hs => hstep _ _ (fun _ hs' => kk_repeatString hstep count hk hs') hs

theorem foldl_stepString_dmem [AddressSize] (rs : List Reg64) (s : MachineData) :
    (rs.foldl (fun s r => s.stepString r 0) s).dmem = s.dmem := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => exact ih _

theorem kk_reg {w} {r : Reg w} {s : MachineData} {p : Std.Rco Int64}
    {ret : w.type → MachineData → Effects}
    (hk : ∀ v s', S s'.dmem → Keeps W S (ret v s')) (hs : S s.dmem) :
    Keeps W S (r.interp s p ret) := hk _ _ hs

section
variable [Kraken.Labels] [AddressSize]

theorem kk_regOrMem {w} {o : RegOrMem w} {s : MachineData} {p : Std.Rco Int64}
    {ret : w.type → MachineData → Effects}
    (hk : ∀ v s', S s'.dmem → Keeps W S (ret v s')) (hs : S s.dmem) :
    Keeps W S (o.interp s p ret) := by
  cases o with
  | reg => exact hk _ _ hs
  | mem => exact kk_load hk hs

theorem kk_avxRegOrMem {w} {o : AvxRegOrMem w} {s : MachineData} {p : Std.Rco Int64}
    {ret : w.type → MachineData → Effects} {ca : Bool}
    (hk : ∀ v s', S s'.dmem → Keeps W S (ret v s')) (hs : S s.dmem) :
    Keeps W S (o.interp s p ret ca) := by
  cases o with
  | avx => exact hk _ _ hs
  | mem => exact kk_loadAvx hk hs

theorem kk_set (hcl : StoreClosed W S) {w} {s : MachineData} {d : Dst w} {v : w.type} {p : Std.Rco Int64} {ret : MachineData → Effects}
    (hk : ∀ s', S s'.dmem → Keeps W S (ret s')) (hs : S s.dmem) :
    Keeps W S (s.set d v p ret) := by
  cases d with
  | reg => exact hk _ hs
  | mem => exact kk_store hcl hk hs

theorem kk_setAvx (hcl : StoreClosed W S) {w} {s : MachineData} {d : AvxDst w} {v : w.type} {p : Std.Rco Int64}
    {ret : MachineData → Effects} {ca : Bool}
    (hk : ∀ s', S s'.dmem → Keeps W S (ret s')) (hs : S s.dmem) :
    Keeps W S (s.setAvx d v p ret ca) := by
  cases d with
  | avx => exact hk _ hs
  | mem => exact kk_storeAvx hcl hk hs

theorem kk_setAvxLegacy (hcl : StoreClosed W S) {w} {s : MachineData} {d : AvxDst w} {v : w.type} {p : Std.Rco Int64}
    {ret : MachineData → Effects} {ca : Bool}
    (hk : ∀ s', S s'.dmem → Keeps W S (ret s')) (hs : S s.dmem) :
    Keeps W S (s.setAvxLegacy d v p ret ca) := by
  cases d with
  | avx => exact hk _ hs
  | mem => exact kk_storeAvx hcl hk hs

theorem kk_operand {w} {o : Operand w} {s : MachineData} {p : Std.Rco Int64}
    {ret : w.type → MachineData → Effects}
    (hk : ∀ v s', S s'.dmem → Keeps W S (ret v s')) (hs : S s.dmem) :
    Keeps W S (o.interp s p ret) := by
  cases o with
  | regOrMem o => exact kk_regOrMem hk hs
  | imm => exact hk _ _ hs

theorem kk_shiftCount {o : AvxShiftCount} {s : MachineData} {p : Std.Rco Int64}
    {ret : Nat → MachineData → Effects} {ca : Bool}
    (hk : ∀ v s', S s'.dmem → Keeps W S (ret v s')) (hs : S s.dmem) :
    Keeps W S (o.interp s p ret ca) := by
  cases o with
  | regOrMem o => exact kk_avxRegOrMem (ret := fun v s => ret (v.take 64).toNat s) (fun _ s' hs' => hk _ s' hs') hs
  | imm8 => exact hk _ _ hs

theorem kk_bitTest (hcl : StoreClosed W S) {w} {s : MachineData} {dst : RegOrMem w} {src : Operand w} {p : Std.Rco Int64}
    {update : Option (w.type → w.type → w.type)} {next : MachineData → Effects}
    (hk : ∀ s', S s'.dmem → Keeps W S (next s')) (hs : S s.dmem) :
    Keeps W S (s.bitTest dst src p update next) := by
  unfold MachineData.bitTest
  refine kk_operand (fun b s hs => ?_) hs
  dsimp only
  cases dst with
  | reg r => cases update with
    | none => exact fun _ => hk _ hs
    | some f => exact fun _ => hk _ hs
  | mem a =>
    refine kk_load (fun v s' hs' => ?_) hs
    cases update with
    | none => exact fun _ => hk _ hs'
    | some f => exact kk_store hcl (fun s'' hs'' => fun _ => hk _ hs'') hs'

theorem kk_relRegOrMem {o : RelRegOrMem} {s : MachineData} {p : Std.Rco Int64}
    {ret : BitVec 64 → MachineData → Effects}
    (hk : ∀ v s', S s'.dmem → Keeps W S (ret v s')) (hs : S s.dmem) :
    Keeps W S (o.interp s p ret) := by
  cases o with
  | rel => exact hk _ _ hs
  | reg => exact hk _ _ hs
  | mem => exact kk_load hk hs

omit [Kraken.Labels] in
theorem kk_repString {step : MachineData → (MachineData → Effects) → Effects} {rs : List Reg64}
    {s : MachineData} {next : MachineData → Effects}
    (hstep : ∀ s (k : MachineData → Effects), (∀ s', S s'.dmem → Keeps W S (k s')) →
      S s.dmem → Keeps W S (step s k))
    (hk : ∀ s', S s'.dmem → Keeps W S (next s')) (hs : S s.dmem) :
    Keeps W S (MachineData.repString step rs s next) := by
  unfold MachineData.repString
  dsimp only
  split
  · intro clear
    apply hk
    split
    · rw [foldl_stepString_dmem]; exact hs
    · exact hs
  · exact kk_repeatString hstep _ hk hs

end

/-- **Every arm of `Operation.interp` keeps `S`.** -/
theorem kk_operation (hcl : StoreClosed W S) [Kraken.Labels] [asz : AddressSize] {w} (i : Operation w) (p : Std.Rco Int64)
    (s : MachineData) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hnext : ∀ s', S s'.dmem → Keeps W S (next s'))
    (hjmp : ∀ a s', S s'.dmem → Keeps W S (jmp a s'))
    (hs : S s.dmem) :
    Keeps W S (Operation.interp i p s next jmp) := by
  cases i
  case movs =>
    simp only [Operation.interp]
    split
    · refine kk_repString (fun s k hk hs => ?_) hnext hs
      exact kk_load (fun v s' hs' => kk_store hcl (fun s'' hs'' => hk _ hs'') hs') hs
    · exact kk_load (fun v s' hs' => kk_store hcl (fun s'' hs'' => hnext _ hs'') hs') hs
  case stos =>
    simp only [Operation.interp]
    split
    · refine kk_repString (fun s k hk hs => ?_) hnext hs
      exact kk_store hcl (fun s'' hs'' => hk _ hs'') hs
    · exact kk_store hcl (fun s'' hs'' => hnext _ hs'') hs
  all_goals simp only [Operation.interp]; (
    repeat' (first
      | with_reducible apply kk_unimplemented
      | with_reducible apply kk_gp
      | with_reducible apply kk_divide_error
      | with_reducible apply kk_unaligned_sp
      | with_reducible apply kk_undefined
      | with_reducible apply kk_exec
      | with_reducible apply kk_reg
      | with_reducible apply kk_regOrMem
      | with_reducible apply kk_avxRegOrMem
      | with_reducible apply kk_set hcl
      | with_reducible apply kk_setAvx hcl
      | with_reducible apply kk_setAvxLegacy hcl
      | with_reducible apply kk_operand
      | with_reducible apply kk_relRegOrMem
      | with_reducible apply kk_shiftCount
      | with_reducible apply kk_bitTest hcl
      | with_reducible apply kk_rmw hcl
      | with_reducible apply kk_load
      | with_reducible apply kk_store hcl
      | with_reducible apply kk_loadAvx
      | with_reducible apply kk_storeAvx hcl
      | with_reducible apply hnext
      | with_reducible apply hjmp
      | with_reducible intro _
      | split
      | assumption))

/-- **Every arm of `AvxOperation.interp` keeps `S`.** -/
theorem kk_avxOperation (hcl : StoreClosed W S) [Kraken.Labels] [asz : AddressSize] {w} (i : AvxOperation w) (p : Std.Rco Int64)
    (s : MachineData) (next : MachineData → Effects)
    (hnext : ∀ s', S s'.dmem → Keeps W S (next s'))
    (hs : S s.dmem) :
    Keeps W S (AvxOperation.interp i p s next) := by
  cases i <;> simp only [AvxOperation.interp] <;> (
    repeat' (first
      | with_reducible apply kk_unimplemented
      | with_reducible apply kk_gp
      | with_reducible apply kk_divide_error
      | with_reducible apply kk_unaligned_sp
      | with_reducible apply kk_undefined
      | with_reducible apply kk_exec
      | with_reducible apply kk_reg
      | with_reducible apply kk_regOrMem
      | with_reducible apply kk_avxRegOrMem
      | with_reducible apply kk_set hcl
      | with_reducible apply kk_setAvx hcl
      | with_reducible apply kk_setAvxLegacy hcl
      | with_reducible apply kk_operand
      | with_reducible apply kk_relRegOrMem
      | with_reducible apply kk_shiftCount
      | with_reducible apply kk_bitTest hcl
      | with_reducible apply kk_rmw hcl
      | with_reducible apply kk_load
      | with_reducible apply kk_store hcl
      | with_reducible apply kk_loadAvx
      | with_reducible apply kk_storeAvx hcl
      | with_reducible apply hnext
      | with_reducible apply hjmp
      | with_reducible intro _
      | split
      | assumption))

theorem kk_instr (hcl : StoreClosed W S) [Kraken.Labels] (i : Instr) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hnext : ∀ s', S s'.dmem → Keeps W S (next s'))
    (hjmp : ∀ a s', S s'.dmem → Keeps W S (jmp a s'))
    (hs : S s.dmem) :
    Keeps W S (Instr.interp i s p next jmp) := by
  unfold Instr.interp
  apply kk_exec
  cases i with
  | regular a _ op => exact kk_operation hcl (asz := ⟨a⟩) op p s next jmp hnext hjmp hs
  | avx a _ op => exact kk_avxOperation hcl (asz := ⟨a⟩) op p s next hnext hs

theorem kk_directive (hcl : StoreClosed W S) [Kraken.Labels] (d : Directive) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hnext : ∀ s', S s'.dmem → Keeps W S (next s'))
    (hjmp : ∀ a s', S s'.dmem → Keeps W S (jmp a s'))
    (hs : S s.dmem) :
    Keeps W S (Directive.interp d s p next jmp) := by
  cases d with
  | instr i => exact kk_instr hcl i s p next jmp hnext hjmp hs
  | label => exact hnext s hs
  | byteArray bs =>
    simp only [Directive.interp]
    split
    · exact hnext s hs
    · trivial
  | word n _ =>
    cases n with
    | zero => exact hnext s hs
    | succ => trivial
  | align a b =>
    simp only [Directive.interp]
    split
    · exact hnext s hs
    · split
      · exact hnext s hs
      · cases b with
        | none => trivial
        | some b =>
          dsimp only
          split
          · exact kk_exec (hnext s hs)
          · trivial
  | nop _ => exact kk_exec (hnext s hs)
  | nops n =>
    simp only [Directive.interp]
    split
    · exact hnext s hs
    · exact kk_exec (hnext s hs)

theorem kk_directives (hcl : StoreClosed W S) [Kraken.Labels] (ds : List (Kraken.Sized Directive)) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects)
    (hret : ∀ a s', S s'.dmem → Keeps W S (ret a s'))
    (hs : S s.dmem) :
    Keeps W S (Directives.interp ds s pc ret) := by
  induction ds generalizing s pc with
  | nil => exact hret pc s hs
  | cons c ds ih =>
    simp only [Directives.interp]
    exact kk_directive hcl _ _ _ _ _ (fun s' hs' => ih s' _ hs') hret hs

/-- Kraken's step keeps `S` on every branch that reaches a successor. -/
theorem keeps_step (hcl : StoreClosed W S) (e : Executable) (s : MachineState) (hs : S s.data.dmem) :
    Keeps W S (Executable.step e s .done) := by
  unfold Executable.step
  letI := e.labels
  exact kk_directives hcl _ _ _ _ (fun _ _ hs' => hs') hs

/-! ## The checked run -/

/-- A checked tree whose leaves keep `S` admits only successors with `S`. -/
theorem allC_keeps [XHost] {post : MachineState → Prop} (e : Effects) (h : e.AllC post) (hk : Keeps XHost.wr S e) :
    e.AllC (fun s' => post s' ∧ S s'.data.dmem) := by
  induction e with
  | done _ => exact ⟨h, hk⟩
  | unimplemented _ => exact h.elim
  | gp_unaligned _ _ => exact h.elim
  | divide_error => exact h.elim
  | unaligned_sp _ => exact h.elim
  | nonmem_load _ _ _ _ _ => exact h.elim
  | nonmem_store _ _ _ _ _ => exact h.elim
  | nonmem_rmw => exact h.elim
  | undefined _ ih => exact fun v => ih v (h v) (hk v)
  | require_read_access _ _ ih => exact ⟨h.1, ih () h.2 hk⟩
  | require_write_access _ _ ih => exact ⟨h.1, ih () h.2 (hk h.1)⟩
  | require_exec_access _ _ ih => exact ⟨h.1, ih () h.2 hk⟩

/-- **A checked run keeps what stays true over every store into its writable bytes.** -/
theorem eventually_keeps [XHost] (hcl : StoreClosed XHost.wr S) {post : MachineState → Prop} {s0 : MachineState} (hs : S s0.data.dmem)
    (h : Eventually (step1C Host.exe) post s0) : Eventually (step1C Host.exe) (fun s' => post s' ∧ S s'.data.dmem) s0 := by
  induction h with
  | done s hp => exact .done s ⟨hp, hs⟩
  | step s mid hst _ ih =>
    exact .step s (fun s' => mid s' ∧ S s'.data.dmem) ⟨hst.1, allC_keeps _ hst.2 (keeps_step hcl _ s hs)⟩ fun mid' ⟨hmid, hs'⟩ => ih mid' hmid hs'

/-- `m'` has the values of `m` at every address outside `W`. -/
def SameOut (W : Nat → Prop) (m m' : DataMem) : Prop := ∀ a : BitVec 64, ¬ W a.toNat → m'[a]? = m[a]?

/-- A store into `W` changes nothing outside. -/
theorem sameOut_closed (W : Nat → Prop) (m0 : DataMem) : StoreClosed W (SameOut W m0) := by
  intro m a n i v hn hs _ hw x hx
  rw [← hs x hx]
  unfold Mem.storeInt Mem.storeBytes
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  have hno : x ∉ (Int.toBytes n v).At a := by
    rw [mem_At_iff, Int.toBytes_length]
    rintro ⟨j, hj, rfl⟩
    refine hx ?_
    have e := hw j hj
    rwa [show (a + BitVec.ofNat 64 j).toNat = (a.toNat + j) % 2 ^ 64 by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
  rw [Std.ExtHashMap.getElem?_eq_none hno]; rfl

/-- **L1. In a checked run a byte that may not be written keeps its value**, at every end. -/
theorem eventually_sameOut [XHost] {post : MachineState → Prop} {s0 : MachineState} (h : Eventually (step1C Host.exe) post s0) :
    Eventually (step1C Host.exe) (fun s' => post s' ∧ ∀ a : BitVec 64, ¬ XHost.wr a.toNat → s'.data.dmem[a]? = s0.data.dmem[a]?) s0 :=
  eventually_keeps (sameOut_closed XHost.wr s0.data.dmem) (fun _ _ => rfl) h

/-! ## Fewer writable bytes -/

/-- The host with a smaller set of writable bytes. -/
@[reducible] def _root_.X86WP.XHost.narrow (h : XHost) (Q : Nat → Prop) : XHost := { h with wr := fun x => h.wr x ∧ Q x, wr_rd := fun x hx => h.wr_rd x hx.1 }

theorem allC_widen (h : XHost) (Q : Nat → Prop) {post : MachineState → Prop} : ∀ e : Effects, @Kraken.Effects.AllC (h.narrow Q) post e → @Kraken.Effects.AllC h post e
  | .done _, H => H
  | .unimplemented _, H => H.elim
  | .gp_unaligned .., H => H.elim
  | .divide_error, H => H.elim
  | .unaligned_sp .., H => H.elim
  | .nonmem_load .., H => H.elim
  | .nonmem_store .., H => H.elim
  | .nonmem_rmw .., H => H.elim
  | @Kraken.Effects.undefined _ _ _ cont, H => fun v => allC_widen h Q (cont v) (H v)
  | .require_read_access _ cont, H => ⟨H.1, allC_widen h Q (cont ()) H.2⟩
  | .require_write_access _ cont, H => ⟨fun x h1 h2 => (H.1 x h1 h2).1, allC_widen h Q (cont ()) H.2⟩
  | .require_exec_access _ cont, H => ⟨H.1, allC_widen h Q (cont ()) H.2⟩

/-- **L2. A run that is right with fewer writable bytes is right with more.** -/
theorem eventually_widen (h : XHost) (Q : Nat → Prop) {post : MachineState → Prop} {s0 : MachineState}
    (H : @Eventually _ (@step1C (h.narrow Q) h.toHost.exe) post s0) : @Eventually _ (@step1C h h.toHost.exe) post s0 := by
  induction H with
  | done s hp => exact .done s hp
  | step s mid hst _ ih => exact .step s mid ⟨hst.1, allC_widen h Q _ hst.2⟩ ih

end ConLecheX86.Isa.OutKeep
