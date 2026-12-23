-- Holds text of Kraken (https://github.com/AeneasVerif/kraken; MIT License, Copyright (c) 2026 AeneasVerif: LICENSES/Kraken-LICENSE), changed.
module

public import ConLecheX86.Check.Statement2
public import ConLecheX86.Isa.Statement2Bridge
public import ConLecheX86.Isa.FirstReturnV2
import all Kraken.Mem

open Kraken.X64

@[expose] public section

namespace ConLecheX86.Check.V2

namespace DomKeep

/-- The keys of `m'` are the keys of `m`. -/
def SameKeys (m m' : DataMem) : Prop := ∀ x : BitVec 64, x ∈ m' ↔ x ∈ m

/-- Every successor state in the effect tree has the keys of `m` (the leaves without a successor count as kept:
`AllP` is `False` at each of them). -/
def KeysKept (m : DataMem) : Effects → Prop
  | .done a => SameKeys m a.data.dmem
  | .unimplemented _ => True
  | .gp_unaligned .. => True
  | .divide_error => True
  | .unaligned_sp .. => True
  | .nonmem_load .. => True
  | .nonmem_store .. => True
  | .nonmem_rmw .. => True
  | @Kraken.Effects.undefined _ α _ cont => ∀ v : α, KeysKept m (cont v)
  | .require_read_access _ cont => KeysKept m (cont ())
  | .require_write_access _ cont => KeysKept m (cont ())
  | .require_exec_access _ cont => KeysKept m (cont ())

/-- `mapM id` of a list of options is `some` only if every entry is `some`. -/
theorem mapM_id_isSome {α} : ∀ {l : List (Option α)} {bs : List α}, l.mapM id = some bs → ∀ o ∈ l, o.isSome
  | [], _, _, o, ho => by simp at ho
  | a :: l, bs, h, o, ho => by
    cases a with
    | none => simp at h
    | some a =>
      cases hl : l.mapM id with
      | none => simp [List.mapM_cons, hl] at h
      | some bs' =>
        rcases List.mem_cons.mp ho with rfl | ho
        · rfl
        · exact mapM_id_isSome hl o ho

/-- **A store where `Mem.loadInt` found every byte keeps the keys.** -/
theorem storeInt_keys {m : DataMem} {a : BitVec 64} {n : Nat} {i : Int} (h : Mem.loadInt m a n = some i)
    (v : Int) (x : BitVec 64) : x ∈ Mem.storeInt m a n v ↔ x ∈ m := by
  unfold Mem.storeInt Mem.storeBytes
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff, mem_At_iff, Int.toBytes_length]
  constructor
  · rintro (hx | ⟨j, hj, rfl⟩)
    · exact hx
    · unfold Mem.loadInt at h
      cases hb : Mem.loadBytes m a n with
      | none => simp [hb] at h
      | some bs =>
        unfold Mem.loadBytes at hb
        have := mapM_id_isSome hb (m.get? (a + BitVec.ofNat 64 j))
          (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
        rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.isSome_getElem?_iff_mem] at this
        exact this
  · exact Or.inl

variable {m : DataMem}

theorem kk_undefined {α} {inst : Kraken.NondetSupportingType α} {cont : α → Effects} (h : ∀ v, KeysKept m (cont v)) :
    KeysKept m (@Kraken.Effects.undefined _ α inst cont) := h

theorem kk_unimplemented {msg : String} : KeysKept m (Kraken.Effects.unimplemented msg) := trivial

theorem kk_gp {a : BitVec 64} {n : Nat} : KeysKept m (Kraken.Effects.gp_unaligned a n) := trivial

theorem kk_divide_error : KeysKept m (Kraken.Effects.divide_error : Effects) := trivial

theorem kk_unaligned_sp {sp : BitVec 64} : KeysKept m (Kraken.Effects.unaligned_sp sp : Effects) := trivial

theorem kk_exec {r : Std.Rco Int64} {ok : Unit → Effects} (h : KeysKept m (ok ())) :
    KeysKept m (Kraken.Effects.require_exec_access r ok) := h

theorem kk_require_read {addr : BitVec 64} {bytes : UInt64} {ok : Unit → Effects} (h : KeysKept m (ok ())) :
    KeysKept m (Kraken.require_access require_read_access addr bytes ok) := by
  unfold Kraken.require_access; dsimp only; split <;> exact h

theorem kk_require_write {addr : BitVec 64} {bytes : UInt64} {ok : Unit → Effects} (h : KeysKept m (ok ())) :
    KeysKept m (Kraken.require_access require_write_access addr bytes ok) := by
  unfold Kraken.require_access; dsimp only; split <;> exact h

theorem kk_load {s : MachineData} {addr : BitVec 64} {w : Width} {ret : w.type → MachineData → Effects}
    (hk : ∀ v s', SameKeys m s'.dmem → KeysKept m (ret v s')) (hs : SameKeys m s.dmem) :
    KeysKept m (s.load addr w ret) := by
  unfold MachineData.load
  apply kk_require_read
  split
  · exact hk _ _ hs
  · trivial

theorem kk_loadAvx {s : MachineData} {addr : BitVec 64} {w : AvxWidth} {ret : w.type → MachineData → Effects}
    {ca : Bool} (hk : ∀ v s', SameKeys m s'.dmem → KeysKept m (ret v s')) (hs : SameKeys m s.dmem) :
    KeysKept m (s.loadAvx addr w ret ca) := by
  unfold MachineData.loadAvx
  split
  · trivial
  apply kk_require_read
  split
  · exact hk _ _ hs
  · trivial

theorem kk_store {s : MachineData} {addr : BitVec 64} {w : Width} {v : w.type} {ret : MachineData → Effects}
    (hk : ∀ s', SameKeys m s'.dmem → KeysKept m (ret s')) (hs : SameKeys m s.dmem) :
    KeysKept m (s.store addr v ret) := by
  unfold MachineData.store
  apply kk_require_write
  split
  · rename_i i hi
    exact hk _ (fun x => (storeInt_keys hi _ x).trans (hs x))
  · trivial

theorem kk_storeAvx {s : MachineData} {addr : BitVec 64} {w : AvxWidth} {v : w.type} {ret : MachineData → Effects}
    {ca : Bool} (hk : ∀ s', SameKeys m s'.dmem → KeysKept m (ret s')) (hs : SameKeys m s.dmem) :
    KeysKept m (s.storeAvx addr v ret ca) := by
  unfold MachineData.storeAvx
  split
  · trivial
  apply kk_require_write
  split
  · rename_i i hi
    exact hk _ (fun x => (storeInt_keys hi _ x).trans (hs x))
  · trivial

theorem kk_rmw {s : MachineData} {addr : BitVec 64} {w : Width} {op : w.type → Option w.type}
    {ret : w.type → MachineData → Effects}
    (hk : ∀ v s', SameKeys m s'.dmem → KeysKept m (ret v s')) (hs : SameKeys m s.dmem) :
    KeysKept m (s.rmw addr w op ret) := by
  unfold MachineData.rmw Kraken.Effects.rmw
  apply kk_require_read
  apply kk_require_write
  split
  · rename_i i hi
    dsimp only
    split
    · exact hk _ _ (fun x => (storeInt_keys hi _ x).trans (hs x))
    · exact hk _ _ hs
  · trivial

theorem kk_repeatString [AddressSize] {step : MachineData → (MachineData → Effects) → Effects}
    (hstep : ∀ s (k : MachineData → Effects), (∀ s', SameKeys m s'.dmem → KeysKept m (k s')) →
      SameKeys m s.dmem → KeysKept m (step s k)) :
    ∀ (count : Nat) {s : MachineData} {next : MachineData → Effects},
      (∀ s', SameKeys m s'.dmem → KeysKept m (next s')) → SameKeys m s.dmem →
      KeysKept m (MachineData.repeatString step count s next)
  | 0, _, _, hk, hs => hk _ hs
  | count + 1, _, _, hk, hs => hstep _ _ (fun _ hs' => kk_repeatString hstep count hk hs') hs

theorem foldl_stepString_dmem [AddressSize] (rs : List Reg64) (s : MachineData) :
    (rs.foldl (fun s r => s.stepString r 0) s).dmem = s.dmem := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => exact ih _

theorem kk_reg {w} {r : Reg w} {s : MachineData} {p : Std.Rco Int64}
    {ret : w.type → MachineData → Effects}
    (hk : ∀ v s', SameKeys m s'.dmem → KeysKept m (ret v s')) (hs : SameKeys m s.dmem) :
    KeysKept m (r.interp s p ret) := hk _ _ hs

section
variable [Kraken.Labels] [AddressSize]

theorem kk_regOrMem {w} {o : RegOrMem w} {s : MachineData} {p : Std.Rco Int64}
    {ret : w.type → MachineData → Effects}
    (hk : ∀ v s', SameKeys m s'.dmem → KeysKept m (ret v s')) (hs : SameKeys m s.dmem) :
    KeysKept m (o.interp s p ret) := by
  cases o with
  | reg => exact hk _ _ hs
  | mem => exact kk_load hk hs

theorem kk_avxRegOrMem {w} {o : AvxRegOrMem w} {s : MachineData} {p : Std.Rco Int64}
    {ret : w.type → MachineData → Effects} {ca : Bool}
    (hk : ∀ v s', SameKeys m s'.dmem → KeysKept m (ret v s')) (hs : SameKeys m s.dmem) :
    KeysKept m (o.interp s p ret ca) := by
  cases o with
  | avx => exact hk _ _ hs
  | mem => exact kk_loadAvx hk hs

theorem kk_set {w} {s : MachineData} {d : Dst w} {v : w.type} {p : Std.Rco Int64} {ret : MachineData → Effects}
    (hk : ∀ s', SameKeys m s'.dmem → KeysKept m (ret s')) (hs : SameKeys m s.dmem) :
    KeysKept m (s.set d v p ret) := by
  cases d with
  | reg => exact hk _ hs
  | mem => exact kk_store hk hs

theorem kk_setAvx {w} {s : MachineData} {d : AvxDst w} {v : w.type} {p : Std.Rco Int64}
    {ret : MachineData → Effects} {ca : Bool}
    (hk : ∀ s', SameKeys m s'.dmem → KeysKept m (ret s')) (hs : SameKeys m s.dmem) :
    KeysKept m (s.setAvx d v p ret ca) := by
  cases d with
  | avx => exact hk _ hs
  | mem => exact kk_storeAvx hk hs

theorem kk_setAvxLegacy {w} {s : MachineData} {d : AvxDst w} {v : w.type} {p : Std.Rco Int64}
    {ret : MachineData → Effects} {ca : Bool}
    (hk : ∀ s', SameKeys m s'.dmem → KeysKept m (ret s')) (hs : SameKeys m s.dmem) :
    KeysKept m (s.setAvxLegacy d v p ret ca) := by
  cases d with
  | avx => exact hk _ hs
  | mem => exact kk_storeAvx hk hs

theorem kk_operand {w} {o : Operand w} {s : MachineData} {p : Std.Rco Int64}
    {ret : w.type → MachineData → Effects}
    (hk : ∀ v s', SameKeys m s'.dmem → KeysKept m (ret v s')) (hs : SameKeys m s.dmem) :
    KeysKept m (o.interp s p ret) := by
  cases o with
  | regOrMem o => exact kk_regOrMem hk hs
  | imm => exact hk _ _ hs

theorem kk_shiftCount {o : AvxShiftCount} {s : MachineData} {p : Std.Rco Int64}
    {ret : Nat → MachineData → Effects} {ca : Bool}
    (hk : ∀ v s', SameKeys m s'.dmem → KeysKept m (ret v s')) (hs : SameKeys m s.dmem) :
    KeysKept m (o.interp s p ret ca) := by
  cases o with
  | regOrMem o => exact kk_avxRegOrMem (ret := fun v s => ret (v.take 64).toNat s) (fun _ s' hs' => hk _ s' hs') hs
  | imm8 => exact hk _ _ hs

theorem kk_bitTest {w} {s : MachineData} {dst : RegOrMem w} {src : Operand w} {p : Std.Rco Int64}
    {update : Option (w.type → w.type → w.type)} {next : MachineData → Effects}
    (hk : ∀ s', SameKeys m s'.dmem → KeysKept m (next s')) (hs : SameKeys m s.dmem) :
    KeysKept m (s.bitTest dst src p update next) := by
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
    | some f => exact kk_store (fun s'' hs'' => fun _ => hk _ hs'') hs'

theorem kk_relRegOrMem {o : RelRegOrMem} {s : MachineData} {p : Std.Rco Int64}
    {ret : BitVec 64 → MachineData → Effects}
    (hk : ∀ v s', SameKeys m s'.dmem → KeysKept m (ret v s')) (hs : SameKeys m s.dmem) :
    KeysKept m (o.interp s p ret) := by
  cases o with
  | rel => exact hk _ _ hs
  | reg => exact hk _ _ hs
  | mem => exact kk_load hk hs

omit [Kraken.Labels] in
theorem kk_repString {step : MachineData → (MachineData → Effects) → Effects} {rs : List Reg64}
    {s : MachineData} {next : MachineData → Effects}
    (hstep : ∀ s (k : MachineData → Effects), (∀ s', SameKeys m s'.dmem → KeysKept m (k s')) →
      SameKeys m s.dmem → KeysKept m (step s k))
    (hk : ∀ s', SameKeys m s'.dmem → KeysKept m (next s')) (hs : SameKeys m s.dmem) :
    KeysKept m (MachineData.repString step rs s next) := by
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

set_option hygiene false in
/-- One step of the walk of an arm: a reader or writer lemma, a continuation hypothesis (`hnext`, `hjmp`), an
`intro`, a `split`, or an assumption for a state goal. -/
macro "domkeep_auto" : tactic => `(tactic| repeat' (first
  | with_reducible apply kk_unimplemented
  | with_reducible apply kk_gp
  | with_reducible apply kk_divide_error
  | with_reducible apply kk_unaligned_sp
  | with_reducible apply kk_undefined
  | with_reducible apply kk_exec
  | with_reducible apply kk_reg
  | with_reducible apply kk_regOrMem
  | with_reducible apply kk_avxRegOrMem
  | with_reducible apply kk_set
  | with_reducible apply kk_setAvx
  | with_reducible apply kk_setAvxLegacy
  | with_reducible apply kk_operand
  | with_reducible apply kk_relRegOrMem
  | with_reducible apply kk_shiftCount
  | with_reducible apply kk_bitTest
  | with_reducible apply kk_rmw
  | with_reducible apply kk_load
  | with_reducible apply kk_store
  | with_reducible apply kk_loadAvx
  | with_reducible apply kk_storeAvx
  | with_reducible apply hnext
  | with_reducible apply hjmp
  | with_reducible intro _
  | split
  | assumption))

/-- **Every arm of `Operation.interp` keeps the keys.** -/
theorem kk_operation [Kraken.Labels] [asz : AddressSize] {w} (i : Operation w) (p : Std.Rco Int64)
    (s : MachineData) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hnext : ∀ s', SameKeys m s'.dmem → KeysKept m (next s'))
    (hjmp : ∀ a s', SameKeys m s'.dmem → KeysKept m (jmp a s'))
    (hs : SameKeys m s.dmem) :
    KeysKept m (Operation.interp i p s next jmp) := by
  cases i
  case movs =>
    simp only [Operation.interp]
    split
    · refine kk_repString (fun s k hk hs => ?_) hnext hs
      exact kk_load (fun v s' hs' => kk_store (fun s'' hs'' => hk _ hs'') hs') hs
    · exact kk_load (fun v s' hs' => kk_store (fun s'' hs'' => hnext _ hs'') hs') hs
  case stos =>
    simp only [Operation.interp]
    split
    · refine kk_repString (fun s k hk hs => ?_) hnext hs
      exact kk_store (fun s'' hs'' => hk _ hs'') hs
    · exact kk_store (fun s'' hs'' => hnext _ hs'') hs
  all_goals simp only [Operation.interp]; domkeep_auto

/-- **Every arm of `AvxOperation.interp` keeps the keys.** -/
theorem kk_avxOperation [Kraken.Labels] [asz : AddressSize] {w} (i : AvxOperation w) (p : Std.Rco Int64)
    (s : MachineData) (next : MachineData → Effects)
    (hnext : ∀ s', SameKeys m s'.dmem → KeysKept m (next s'))
    (hs : SameKeys m s.dmem) :
    KeysKept m (AvxOperation.interp i p s next) := by
  cases i <;> simp only [AvxOperation.interp] <;> domkeep_auto

theorem kk_instr [Kraken.Labels] (i : Instr) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hnext : ∀ s', SameKeys m s'.dmem → KeysKept m (next s'))
    (hjmp : ∀ a s', SameKeys m s'.dmem → KeysKept m (jmp a s'))
    (hs : SameKeys m s.dmem) :
    KeysKept m (Instr.interp i s p next jmp) := by
  unfold Instr.interp
  apply kk_exec
  cases i with
  | regular a _ op => exact kk_operation (asz := ⟨a⟩) op p s next jmp hnext hjmp hs
  | avx a _ op => exact kk_avxOperation (asz := ⟨a⟩) op p s next hnext hs

theorem kk_directive [Kraken.Labels] (d : Directive) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hnext : ∀ s', SameKeys m s'.dmem → KeysKept m (next s'))
    (hjmp : ∀ a s', SameKeys m s'.dmem → KeysKept m (jmp a s'))
    (hs : SameKeys m s.dmem) :
    KeysKept m (Directive.interp d s p next jmp) := by
  cases d with
  | instr i => exact kk_instr i s p next jmp hnext hjmp hs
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

theorem kk_directives [Kraken.Labels] (ds : List (Kraken.Sized Directive)) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects)
    (hret : ∀ a s', SameKeys m s'.dmem → KeysKept m (ret a s'))
    (hs : SameKeys m s.dmem) :
    KeysKept m (Directives.interp ds s pc ret) := by
  induction ds generalizing s pc with
  | nil => exact hret pc s hs
  | cons c ds ih =>
    simp only [Directives.interp]
    exact kk_directive _ _ _ _ _ (fun s' hs' => ih s' _ hs') hret hs

/-- Kraken's step keeps the mapped addresses on every branch that reaches a successor. -/
theorem keysKept_step (e : Executable) (s : MachineState) :
    KeysKept s.data.dmem (Executable.step e s .done) := by
  unfold Executable.step
  letI := e.labels
  exact kk_directives _ _ _ _ (fun _ _ hs' => hs') (fun _ => Iff.rfl)

/-- A checked tree whose leaves keep the keys admits only successors with the keys. -/
theorem allP_keysKept {Rd Wr : Nat → Prop} {Ex : Std.Rco Int64 → Prop} {post : MachineState → Prop}
    (e : Effects) (h : AllP Rd Wr Ex post e) (hk : KeysKept m e) :
    AllP Rd Wr Ex (fun s' => post s' ∧ SameKeys m s'.data.dmem) e := by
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
  | require_write_access _ _ ih => exact ⟨h.1, ih () h.2 hk⟩
  | require_exec_access _ _ ih => exact ⟨h.1, ih () h.2 hk⟩

end DomKeep

open DomKeep
open X86WP.Heap

/-- The mapped data addresses of two states are the same. -/
def SameMap (s s' : MachineState) : Prop := ∀ x : BitVec 64, x ∈ s'.data.dmem ↔ x ∈ s.data.dmem

/-- **(A)** every successor a checked step admits has the same mapped addresses. -/
theorem step1P_sameMap {Rd Wr : Nat → Prop} {Ex : Std.Rco Int64 → Prop} {e : Executable} {s : MachineState}
    {post : MachineState → Prop} (h : step1P Rd Wr Ex e s post) :
    step1P Rd Wr Ex e s (fun s' => post s' ∧ SameMap s s') :=
  allP_keysKept _ h (keysKept_step e s)

/-- **(B)** so every checked run keeps them. -/
theorem eventually_sameMap {Rd Wr : Nat → Prop} {Ex : Std.Rco Int64 → Prop} {e : Executable}
    {post : MachineState → Prop} {s0 : MachineState}
    (h : Eventually (step1P Rd Wr Ex e) post s0) :
    Eventually (step1P Rd Wr Ex e) (fun s' => post s' ∧ SameMap s0 s') s0 := by
  induction h with
  | done s hp => exact .done s ⟨hp, fun _ => Iff.rfl⟩
  | step s mid hs _ ih =>
    refine .step s (fun s' => mid s' ∧ SameMap s s') (step1P_sameMap hs) ?_
    rintro mid' ⟨hmid, hsm⟩
    exact eventually_weaken _ _ _ _ (fun s' ⟨hp, hsm'⟩ => ⟨hp, fun x => (hsm' x).trans (hsm x)⟩) (ih mid' hmid)

/-- **(B')** the same for a run whose steps are all made in the text. -/
theorem eventually_sameMapIn [Host] {code : Program} {k0 : Nat} {Rd Wr : Nat → Prop} {Ex : Std.Rco Int64 → Prop}
    {e : Executable} {post : MachineState → Prop} {s0 : MachineState}
    (h : Eventually (FirstReturn.StepIn code k0 (step1P Rd Wr Ex e)) post s0) :
    Eventually (FirstReturn.StepIn code k0 (step1P Rd Wr Ex e)) (fun s' => post s' ∧ SameMap s0 s') s0 := by
  induction h with
  | done s hp => exact .done s ⟨hp, fun _ => Iff.rfl⟩
  | step s mid hs _ ih =>
    refine .step s (fun s' => mid s' ∧ SameMap s s') ⟨hs.1, step1P_sameMap hs.2⟩ ?_
    rintro mid' ⟨hmid, hsm⟩
    exact eventually_weaken _ _ _ _ (fun s' ⟨hp, hsm'⟩ => ⟨hp, fun x => (hsm' x).trans (hsm x)⟩) (ih mid' hmid)

end ConLecheX86.Check.V2
