module

public import Kraken.X64.OmniSemantics
public import ConLecheStatement.KrakenWP.Host
public import Kraken.X64.Sep
public import Kraken.X64.Stack
public import Kraken.X64.SysV
public import X86WP.Policy

open Kraken.X64

@[expose] public section

open Std Std.ExtHashMap

namespace X86WP

/-- The `w.bytes` bytes at `a` hold `v`, least significant byte first. -/
abbrev cell (w : Width) (a : BitVec 64) (v : w.type) : DataMem → Prop :=
  Eq ((Int.toBytes w.bytes v.toInt).At a)

variable [XHost]

def wpS (p : Program) (Q : MachineData → Prop) (E : Int64 → MachineData → Prop)
    (s : MachineData) (M : DataMem → Prop) : Prop :=
  ∀ m, M m → Program.wpC p Q E { s with dmem := m }

/-! ## Structural rules -/

theorem wp_nil {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (h : Q s) : Program.wpC [] Q E s := by
  intro k _
  exact Eventually.done _ (Or.inl ⟨by simp, h⟩)

theorem wpS_nil {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} (h : ∀ m, M m → Q { s with dmem := m }) : wpS [] Q E s M :=
  fun m hm => wp_nil (h m hm)

/-- The WP of one directive from the interpreter: the only bridge to the semantics. The directive's
body (`Directive.body`: its meaning after the execute check, which the placement discharges) runs
with every access request checked (`Kraken.Effects.AllC`). -/
theorem wp_one {d : Directive} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData}
    (h : ∀ k, (d.body s ⟨Host.addrOf k, Host.addrOf (k+1)⟩
      (fun s' => .done ⟨s', Host.addrOf (k+1)⟩) (fun a s' => .done ⟨s', a⟩)).AllC
      (fun st => (st.pc = Host.addrOf (k + 1) ∧ Program.wpC rest Q E st.data) ∨ E st.pc st.data)) :
    Program.wpC (d :: rest) Q E s := by
  apply Program.wpC_cons
  intro k hk
  exact XHost.eventually_of_body (p := []) hk (h k)

theorem wpS_label {l : String} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {M : DataMem → Prop}
    (h : wpS rest Q E s M) : wpS (.label l :: rest) Q E s M := by
  intro m hm
  apply wp_one; intro k
  simp only [Directive.body, Kraken.Effects.AllC]
  exact Or.inl ⟨trivial, h m hm⟩

/-- Weakening of the memory assertion (the rule of consequence on `M`). -/
theorem wpS_conseq {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M M' : DataMem → Prop} (hM : ∀ m, M m → M' m) (h : wpS p Q E s M') :
    wpS p Q E s M :=
  fun m hm => h m (hM m hm)

/-- Opening an existential in the memory assertion. -/
theorem wpS_exists {α : Sort _} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {M : α → DataMem → Prop}
    (h : ∀ x, wpS p Q E s (M x)) : wpS p Q E s (fun m => ∃ x, M x m) :=
  fun m ⟨x, hx⟩ => h x m hx

theorem wpS_mono {p : Program} {Q Q' : MachineData → Prop} {E E' : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} (hQ : ∀ s, Q s → Q' s) (hE : ∀ a s, E a s → E' a s)
    (h : wpS p Q E s M) : wpS p Q' E' s M :=
  fun m hm => Program.wpC_mono hQ hE (h m hm)

theorem wpS_congr {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s s' : MachineData} {M : DataMem → Prop} (hs : s = s') (h : wpS p Q E s' M) :
    wpS p Q E s M := hs ▸ h

/-- Normalisation of the state and of the memory assertion (used by the stepping tactic). -/
theorem wpS_congr2 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s s' : MachineData} {M M' : DataMem → Prop} (hs : s = s') (hM : M = M')
    (h : wpS p Q E s' M') : wpS p Q E s M := hs ▸ hM ▸ h

omit [XHost] in
theorem pick_lhere {X B : DataMem → Prop} : ∀ m, (X ⋆ B) m → (X ⋆ B) m := fun _ h => h

omit [XHost] in
theorem pick_rhere {A X : DataMem → Prop} : ∀ m, (A ⋆ X) m → (X ⋆ A) m := fun m h => by
  rw [sep_comm]; exact h

omit [XHost] in
theorem pick_one {X : DataMem → Prop} : ∀ m, X m → (X ⋆ emp) m := fun m h => by
  rw [sep_emp]; exact h

omit [XHost] in
theorem pick_left {A B X FA : DataMem → Prop} (h : ∀ m, A m → (X ⋆ FA) m) :
    ∀ m, (A ⋆ B) m → (X ⋆ (FA ⋆ B)) m := fun m hm => by
  rw [← sep_assoc]; exact sep_mono h (fun _ h => h) hm

omit [XHost] in
theorem pick_right {A B X FB : DataMem → Prop} (h : ∀ m, B m → (X ⋆ FB) m) :
    ∀ m, (A ⋆ B) m → (X ⋆ (A ⋆ FB)) m := fun m hm => by
  rw [sep_comm_l]; exact sep_mono (fun _ h => h) h hm

/-! ## Entailment by cancellation (`xsep`) -/

omit [XHost] in
theorem ent_refl {P : DataMem → Prop} : ∀ m, P m → P m := fun _ h => h

omit [XHost] in
theorem ent_assoc {Q A B C : DataMem → Prop} (h : ∀ m, Q m → (A ⋆ (B ⋆ C)) m) :
    ∀ m, Q m → (A ⋆ B ⋆ C) m := fun m hm => by rw [sep_assoc]; exact h m hm

omit [XHost] in
theorem ent_step {Q X F P : DataMem → Prop} (h1 : ∀ m, Q m → (X ⋆ F) m) (h2 : ∀ m, F m → P m) :
    ∀ m, Q m → (X ⋆ P) m := fun m hm => sep_mono (fun _ h => h) h2 (h1 m hm)

omit [XHost] in
theorem ent_emp_l {B P : DataMem → Prop} (h : ∀ m, B m → P m) : ∀ m, (emp ⋆ B) m → P m :=
  fun m hm => by rw [emp_sep] at hm; exact h m hm

omit [XHost] in
theorem ent_emp_r {B P : DataMem → Prop} (h : ∀ m, B m → P m) : ∀ m, (B ⋆ emp) m → P m :=
  fun m hm => by rw [sep_emp] at hm; exact h m hm

omit [XHost] in
/-- A cell satisfies `Owned` of its size: picking an `Owned` factor out of a cell. -/
theorem pick_owned_cell {Q F : DataMem → Prop} {n : Nat} {w : Width} {a : BitVec 64} {v : w.type}
    (h : ∀ m, Q m → (cell w a v ⋆ F) m) (hn : w.bytes = n) :
    ∀ m, Q m → (Kraken.Stack.Owned n a ⋆ F) m :=
  fun m hm => hn ▸ sep_mono (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) (fun _ h => h) (h m hm)

omit [XHost] in
theorem ent_leaf {Q X : DataMem → Prop} (h : ∀ m, Q m → (X ⋆ emp) m) : ∀ m, Q m → X m :=
  fun m hm => by have := h m hm; rw [sep_emp] at this; exact this

/-- Every memory admitted by `M` holds `v` in the `w.bytes` bytes at `a`. -/
def MemRd (M : DataMem → Prop) (a : BitVec 64) (w : Width) (v : w.type) : Prop :=
  ∀ m, M m → ∃ i, Mem.loadInt m a w.bytes = some i ∧ BitVec.ofInt w.bits i = v

/-- In every memory admitted by `M` the `w.bytes` bytes at `a` are data memory, and storing `v` there
gives a memory admitted by `M'`. -/
def MemWr (M : DataMem → Prop) (a : BitVec 64) (w : Width) (v : w.type) (M' : DataMem → Prop) : Prop :=
  ∀ m, M m → (Mem.loadInt m a w.bytes).isSome ∧ M' (Mem.storeInt m a w.bytes v.toInt)

omit [XHost] in
theorem MemRd.of_cell {M F : DataMem → Prop} {a : BitVec 64} {w : Width} {v : w.type}
    (h : ∀ m, M m → (cell w a v ⋆ F) m) : MemRd M a w v := fun m hm =>
  ⟨_, Mem.loadInt_sep _ a w.bytes F m (h m hm) (Int.toBytes_length _ _) (by cases w <;> decide),
    BitVec.ofInt_ofBytes_toBytes w.bits w.bytes (by cases w <;> rfl) v⟩

omit [XHost] in
theorem MemWr.of_owned {M F : DataMem → Prop} {a : BitVec 64} {w : Width} {v : w.type}
    (h : ∀ m, M m → (Kraken.Stack.Owned w.bytes a ⋆ F) m) : MemWr M a w v (cell w a v ⋆ F) :=
  fun m hm => by
    obtain ⟨bs, hbs, hsep⟩ := Kraken.Stack.Owned.elim (h m hm)
    refine ⟨?_, Mem.storeInt_sep _ _ bs F m ⟨hsep, hbs⟩ v.toInt⟩
    rw [Mem.loadInt_sep bs a w.bytes F m hsep hbs (by cases w <;> decide)]; rfl

omit [XHost] in
theorem MemWr.of_cell {M F : DataMem → Prop} {a : BitVec 64} {w : Width} {v old : w.type}
    (h : ∀ m, M m → (cell w a old ⋆ F) m) : MemWr M a w v (cell w a v ⋆ F) :=
  MemWr.of_owned (fun m hm => sep_mono (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) (fun _ h => h) (h m hm))

/-! ## The stack grant -/

omit [XHost] in
/-- Taking `n` bytes off the top of a stack grant: `Reserve d r` is the `n` bytes just below `r` and the
grant of `d - n` bytes below them. -/
theorem reserve_split {d n : Nat} {r : BitVec 64} (hn : n ≤ d) (hd : d < 2 ^ 64) :
    Kraken.Stack.Reserve d r =
      Kraken.Stack.Owned n (r - BitVec.ofNat 64 n) ⋆ Kraken.Stack.Reserve (d - n) (r - BitVec.ofNat 64 n) := by
  unfold Kraken.Stack.Reserve
  have hsplit := Kraken.Stack.Owned.split (d - n) n (r - BitVec.ofNat 64 d) (by omega)
  rw [show d - n + n = d by omega] at hsplit
  rw [hsplit, sep_comm]
  congr 2
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

omit [XHost] in
/-- A store just below the top of a stack grant (a `push`, a `call`'s return slot). -/
theorem MemWr.of_reserve {M F : DataMem → Prop} {d : Nat} {r : BitVec 64} {w : Width} {v : w.type}
    (h : ∀ m, M m → (Kraken.Stack.Reserve d r ⋆ F) m) (hn : w.bytes ≤ d) (hd : d < 2 ^ 64) :
    MemWr M (r - BitVec.ofNat 64 w.bytes) w v
      (cell w (r - BitVec.ofNat 64 w.bytes) v ⋆
        (Kraken.Stack.Reserve (d - w.bytes) (r - BitVec.ofNat 64 w.bytes) ⋆ F)) :=
  MemWr.of_owned (fun m hm => by
    have := h m hm
    rw [reserve_split hn hd, sep_assoc] at this
    exact this)

/-! ## Operand facts -/

/-- Reading the register-or-memory operand `o` (at address size `asz`) in `s`, with memory satisfying
`M`, gives `v` and leaves the state as it is, at every instruction position. -/
def RdM (asz : Width) {w : Width} (s : MachineData) (M : DataMem → Prop) (o : RegOrMem w)
    (v : w.type) : Prop :=
  ∀ m, M m → ∀ (p : Std.Rco Int64) (ret : w.type → MachineData → Effects) (post : MachineState → Prop),
    (ret v { s with dmem := m }).AllC post →
    (@RegOrMem.interp w _ ⟨asz⟩ o { s with dmem := m } p ret).AllC post

/-- As `RdM`, for an operand that may be an immediate. -/
def OpRdM (asz : Width) {w : Width} (s : MachineData) (M : DataMem → Prop) (o : Operand w)
    (v : w.type) : Prop :=
  ∀ m, M m → ∀ (p : Std.Rco Int64) (ret : w.type → MachineData → Effects) (post : MachineState → Prop),
    (ret v { s with dmem := m }).AllC post →
    (@Operand.interp w _ ⟨asz⟩ o { s with dmem := m } p ret).AllC post

/-- Writing `v` to the destination `d` in `s`, with memory satisfying `M`, gives the state `s'` with
memory satisfying `M'`, at every instruction position and for every value of the status flags (a write
neither reads nor changes them; the rules set the flags apart). -/
def WrM (asz : Width) {w : Width} (s : MachineData) (M : DataMem → Prop) (d : Dst w)
    (v : w.type) (s' : MachineData) (M' : DataMem → Prop) : Prop :=
  ∀ m, M m → ∀ (st : StatusFlags) (p : Std.Rco Int64) (ret : MachineData → Effects)
    (post : MachineState → Prop),
    (∀ m', M' m' → (ret { s' with dmem := m', status := st }).AllC post) →
    (@MachineData.set w _ ⟨asz⟩ { s with dmem := m, status := st } d v p ret).AllC post

theorem OpRdM.of_rm {asz w : Width} {s : MachineData} {M : DataMem → Prop}
    {o : RegOrMem w} {v : w.type} (h : RdM asz s M o v) : OpRdM asz s M (.regOrMem o) v :=
  fun m hm p ret post hk => by
    simp only [Operand.interp]
    exact h m hm p ret post hk

/-! ## Flag terms -/

namespace Flags

/-- The flags of `a + b`. -/
def add {w : Width} (a b : w.type) : StatusFlags :=
  .from_result (a + b) {
    cf := (a + b).unsigned != a.unsigned + b.unsigned
    af := ((a + b).take 4).unsigned != (a.take 4).unsigned + (b.take 4).unsigned,
    of := (a + b).signed != a.signed + b.signed }

/-- The flags of `b - a` (as `sub` and `cmp` leave them). -/
def sub {w : Width} (b a : w.type) : StatusFlags :=
  .from_result (b - a) {
    cf := (b - a).unsigned != b.unsigned - a.unsigned
    af := ((b - a).take 4).unsigned != (b.take 4).unsigned - (a.take 4).unsigned,
    of := (b - a).signed != b.signed - a.signed }

/-- The flags of a bitwise operation with result `v`; `af` is undefined. -/
def logic {w : Width} (v : w.type) (af : Bool) : StatusFlags :=
  .from_result v { cf := false, af, of := false }

end Flags

end X86WP
