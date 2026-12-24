-- Holds text of Kraken (https://github.com/AeneasVerif/kraken; MIT License, Copyright (c) 2026 AeneasVerif: LICENSES/Kraken-LICENSE), changed.
module

public import Doppio.Headline.Safety
public import Doppio.Start.State
public import Doppio.Start.Lift
public import Doppio.Bytes.PlaceRun
public import Kraken.X64.Sep
public import Kraken.X64.OmniSemantics

open Kraken.X64

@[expose] public section

namespace ConLecheX86.Start.Safe

open Kraken (Labels WellFormedLayout require_access)
open ConLecheX86.Check
open Doppio (BlockIn)

/-- **Kraken's `Effects.All` with every read and write request checked.** An execute request is not checked. -/
def AllS (Rd Wr : Nat → Prop) (post : MachineState → Prop) : Effects → Prop
  | .done a => post a
  | .unimplemented _ => False
  | .gp_unaligned .. => False
  | .divide_error => False
  | .unaligned_sp .. => False
  | .nonmem_load .. => False
  | .nonmem_store .. => False
  | .nonmem_rmw .. => False
  | @Kraken.Effects.undefined _ α _ cont => ∀ v : α, AllS Rd Wr post (cont v)
  | .require_read_access r cont => V2.SpanIn Rd r ∧ AllS Rd Wr post (cont ())
  | .require_write_access r cont => V2.SpanIn Wr r ∧ AllS Rd Wr post (cont ())
  | .require_exec_access _ cont => AllS Rd Wr post (cont ())

variable {Rd Wr : Nat → Prop} {post : MachineState → Prop}

/-- `AllS` is the checked outcome of the statements with no condition on what is executed. -/
theorem allS_iff (eff : Effects) : AllS Rd Wr post eff ↔ V2.AllP Rd Wr (fun _ => True) post eff := by
  induction eff with
  | done a => exact Iff.rfl
  | unimplemented _ => exact Iff.rfl
  | gp_unaligned _ _ => exact Iff.rfl
  | divide_error => exact Iff.rfl
  | unaligned_sp _ => exact Iff.rfl
  | nonmem_load _ _ _ _ _ => exact Iff.rfl
  | nonmem_store _ _ _ _ _ => exact Iff.rfl
  | nonmem_rmw _ _ _ _ _ _ => exact Iff.rfl
  | undefined cont ih => exact forall_congr' ih
  | require_read_access r cont ih => exact and_congr Iff.rfl (ih ())
  | require_write_access r cont ih => exact and_congr Iff.rfl (ih ())
  | require_exec_access p cont ih => exact ⟨fun h => ⟨trivial, (ih ()).mp h⟩, fun h => (ih ()).mpr h.2⟩

/-- A checked outcome is an outcome. -/
theorem all_of_allS (eff : Effects) : AllS Rd Wr post eff → Kraken.Effects.All post eff :=
  fun h => all_of_allP eff ((allS_iff eff).mp h)

/-- **The checked step of an executable.** -/
def stepS (Rd Wr : Nat → Prop) (e : Executable) (s : MachineState) (post : MachineState → Prop) : Prop :=
  AllS Rd Wr post (Executable.step e s .done)

theorem stepS_iff {e : Executable} {s : MachineState} :
    stepS Rd Wr e s post ↔ V2.step1P Rd Wr (fun _ => True) e s post :=
  allS_iff _

/-! ## The access requests of a load and of a store -/

theorem blockIn_mod {S : Nat → Prop} {addr : BitVec 64} {n : Nat} (h : BlockIn S addr n) :
    ∀ j, j < n → S ((addr.toNat + j) % 2 ^ 64) := by
  intro j hj
  have := h j hj
  rwa [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod] at this

/-- The spans of `require_access` lie in `S` exactly when the request is granted: both halves of a span that wraps
past 2^64. (As `X86WP.spans_of_bytes`, with no host.) -/
theorem spans_of_bytes {S : Nat → Prop} {addr : BitVec 64} {n : Nat} (hn : n < 2 ^ 64)
    (h : ∀ j, j < n → S ((addr.toNat + j) % 2 ^ 64))
    {acc : Std.Rco Kraken.AddressBound → (Unit → Effects) → Effects} {ok : Unit → Effects} {P : Effects → Prop}
    (hacc : ∀ r k, V2.SpanIn S r → P (k ()) → P (acc r k)) (hok : P (ok ())) :
    P (require_access acc addr (UInt64.ofNat n) ok) := by
  have ha := addr.isLt
  have hb : (UInt64.ofNat n).toNat = n := by simp [Nat.mod_eq_of_lt hn]
  unfold require_access
  simp only [Fin.val_castSucc, BitVec.val_toFin, hb]
  by_cases hle : addr.toNat + n ≤ UInt64.size
  · rw [dite_eq_left_of_eq_true (eq_true hle)]
    refine hacc _ _ ?_ hok
    intro x hx1 hx2
    simp only [Fin.val_castSucc, BitVec.val_toFin] at hx1 hx2
    have e := h (x - addr.toNat) (by omega)
    rwa [show addr.toNat + (x - addr.toNat) = x by omega,
      Nat.mod_eq_of_lt (by simp only [UInt64.size] at hle; omega)] at e
  · rw [dite_eq_right_of_eq_false (eq_false hle)]
    simp only [UInt64.size] at hle
    refine hacc _ _ ?_ (hacc _ _ ?_ hok)
    · intro x hx1 hx2
      simp only [Fin.val_castSucc, BitVec.val_toFin, Fin.val_last, UInt64.size] at hx1 hx2
      have e := h (x - addr.toNat) (by omega)
      rwa [show addr.toNat + (x - addr.toNat) = x by omega, Nat.mod_eq_of_lt (by omega)] at e
    · intro x hx1 hx2
      simp only [Fin.val_zero, UInt64.size] at hx1 hx2
      have e := h (x + 2 ^ 64 - addr.toNat) (by omega)
      rwa [show addr.toNat + (x + 2 ^ 64 - addr.toNat) = x + 2 ^ 64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at e

/-- A read request of `n` bytes that all lie in `Rd`. -/
theorem allS_require_read {addr : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (h : BlockIn Rd addr n)
    (ok : Unit → Effects) :
    AllS Rd Wr post (require_access require_read_access addr (UInt64.ofNat n) ok) = AllS Rd Wr post (ok ()) := by
  apply propext
  constructor
  · intro hh
    dsimp only [require_access] at hh
    split at hh
    · exact hh.2
    · exact hh.2.2
  · intro hk
    exact spans_of_bytes (P := fun e => AllS Rd Wr post e) hn (blockIn_mod h) (fun _ _ hr hk => ⟨hr, hk⟩) hk

/-- A write request of `n` bytes that all lie in `Wr`. -/
theorem allS_require_write {addr : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (h : BlockIn Wr addr n)
    (ok : Unit → Effects) :
    AllS Rd Wr post (require_access require_write_access addr (UInt64.ofNat n) ok) = AllS Rd Wr post (ok ()) := by
  apply propext
  constructor
  · intro hh
    dsimp only [require_access] at hh
    split at hh
    · exact hh.2
    · exact hh.2.2
  · intro hk
    exact spans_of_bytes (P := fun e => AllS Rd Wr post e) hn (blockIn_mod h) (fun _ _ hr hk => ⟨hr, hk⟩) hk

open Std Std.ExtHashMap in
theorem load_sepS (Rd Wr : Nat → Prop) (post : MachineState → Prop) (s : MachineData) (addr : BitVec 64) (w : Width)
    (ret : w.type → MachineData → Effects) (bs : List UInt8) (R : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R) (h_len : bs.length = w.bytes) (h_acc : BlockIn Rd addr w.bytes) :
    AllS Rd Wr post (MachineData.load s addr w ret) = AllS Rd Wr post (ret (.ofInt w.bits (Int.ofBytes bs)) s) := by
  rw [load_sep s addr w ret bs R h_mem h_len]
  exact allS_require_read (by cases w <;> decide) h_acc _

open Std Std.ExtHashMap in
theorem store_sepS (Rd Wr : Nat → Prop) (post : MachineState → Prop) (s : MachineData) (addr : BitVec 64) (w : Width)
    (v : w.type) (ret : MachineData → Effects) (bs : List UInt8) (R : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R) (h_len : bs.length = w.bytes) (h_acc : BlockIn Wr addr w.bytes) :
    have mem' := Mem.storeInt s.dmem addr w.bytes v.toInt
    AllS Rd Wr post (MachineData.store s addr v ret) = AllS Rd Wr post (ret { s with dmem := mem' }) := by
  intro mem'
  rw [store_sep s addr w v ret bs R h_mem h_len]
  exact allS_require_write (by cases w <;> decide) h_acc _

/-! ## One directive of a program, checked -/

theorem eventually_of_interpS {p : Program} [l : WellFormedLayout p]
    {k : Nat} {d : Directive} (hd : p[k]? = some d) {post : MachineState → Prop} {s : MachineData}
    (h : letI := p.toExecutable.labels
      AllS Rd Wr post (d.interp s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩))) :
    Eventually (stepS Rd Wr p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  have hc : p.toExecutable.program[k]? = some {directive := d, size := l.size k} := by
    simp [Kraken.Layout.apply_getElem?, hd]
  have hsucc := p.toExecutable.addrOf_succ hc
  letI : Labels := p.toExecutable.labels
  match hsize : l.size k with
  | 0 =>
    apply Eventually.done
    have haddr : p.toExecutable.addrOf (k + 1) = p.toExecutable.addrOf k := by
      simpa [hsize] using hsucc
    simpa [haddr, inert_of_size_zero hd hsize _ ⟨_, _⟩ rfl, AllS] using h
  | _ + 1 =>
    refine .step _ post ?_ fun _ => .done _
    unfold stepS Executable.step
    dsimp only
    rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix
      (Kraken.Program.directivesAtAddress_addrOf p hd (by grind only))]
    simpa [Directives.interp, hsucc, hsize] using h

/-- **The step rule of the tactic `kstep`**: Kraken's `step_at` for the checked step. -/
theorem step_atS {Rd Wr : Nat → Prop} {p : Program} [WellFormedLayout p] {k : Nat} {d : Directive}
    (hd : p[k]? = some d) {post : MachineState → Prop} {s : MachineData}
    (h : letI := p.toExecutable.labels
      AllS Rd Wr (Eventually (stepS Rd Wr p.toExecutable) post) (d.interp s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩))) :
    Eventually (stepS Rd Wr p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  eventually_trans _ _ _ _ (eventually_of_interpS hd h) fun _ => id

/-- A conditional jump: both ways. -/
theorem allS_ite {c : Prop} [Decidable c] {a b : Effects}
    (ha : c → AllS Rd Wr post a) (hb : ¬ c → AllS Rd Wr post b) :
    AllS Rd Wr post (if c then a else b) := by
  by_cases h : c
  · simpa only [h, ↓reduceIte] using ha h
  · simpa only [h, ↓reduceIte] using hb h

/-! ## The checked step of the process -/

/-- **What the kernel touches for the process at the call `c`**, made with the registers and the memory `t`: over a set
`Ow` (memory the process mapped itself), a set `image` (the file's own image) and a set `Ar` (the bytes of the command
line). `Doppio.kernelTouch` is this at `Own p0`, `f.image` and `ArgByte args p0`. -/
def touch (image Ow Ar : Nat → Prop) (c : OsCall) (t : MachineData) : Prop :=
  match c with
  | .read => BlockIn Ow t.regs.rsi.toBitVec t.regs.rdx.toNat
  | .write => (t.regs.rdi.toNat = 1 ∨ t.regs.rdi.toNat = 2) ∧ BlockIn image t.regs.rsi.toBitVec t.regs.rdx.toNat
  | .openat => ∀ name, CStr t.dmem t.regs.rsi.toBitVec name → BlockIn Ar t.regs.rsi.toBitVec (name.length + 1)
  | .madvise => BlockIn Ow t.regs.rdi.toBitVec (pageUp t.regs.rsi.toNat)
  | .mmap => True
  | .exit => True

/-- What the kernel touches does not depend on `rax`. -/
theorem touch_rax {image Ow Ar : Nat → Prop} {c : OsCall} {t : MachineData} (v : UInt64)
    (h : touch image Ow Ar c t) : touch image Ow Ar c { t with regs := { t.regs with rax := v } } := by
  cases c <;> exact h

section
variable [Host] (image Ow Ar Rd Wr : Nat → Prop)

/-- **A call of a routine, as one checked step**: `osCall`, and besides: what the kernel
touches is as `touch` says, and the 8 bytes at `rsp`, which the routine's `retq` reads, lie in `Rd`. -/
def osCallS (c : OsCall) (p : Proc) (post : Proc → Prop) : Prop :=
  touch image Ow Ar c p.m.data ∧ BlockIn Rd p.m.data.regs.rsp.toBitVec 8 ∧ osCall image c p post

/-- **The checked step of the process**: `sysStep` with `osCallS` at a routine and the checked step `stepS` elsewhere. -/
def sysStepS (p : Proc) (post : Proc → Prop) : Prop :=
  (∃ c : OsCall, p.m.pc = entry c ∧ (∀ c' : OsCall, p.m.pc = entry c' → c' = c) ∧
    osCallS image Ow Ar Rd c p post) ∨
  ((∀ c : OsCall, p.m.pc ≠ entry c) ∧ stepS Rd Wr Host.exe p.m fun m' => post ⟨m', p.input⟩)

variable {image Ow Ar Rd Wr}

/-- A run of the checked step of the program, continued from its end states, is a run of the checked process. -/
theorem sysS_of_stepS (E : OsEntries) {Q : MachineState → Prop} {s : MachineState} {input : Option Input}
    {post : Proc → Prop} (h : Eventually (stepS Rd Wr Host.exe) Q s)
    (hQ : ∀ m, Q m → Eventually (sysStepS image Ow Ar Rd Wr) post ⟨m, input⟩) :
    Eventually (sysStepS image Ow Ar Rd Wr) post ⟨s, input⟩ := by
  induction h with
  | done s hq => exact hQ s hq
  | step s mid ht _ ih =>
    refine .step _ (fun p => mid p.m ∧ p.input = input) (Or.inr ⟨?_, ?_⟩) ?_
    · intro c hc
      exact E.noStep c s.data mid (hc ▸ all_of_allS _ ht)
    · have e : (fun m' : MachineState => mid m' ∧ input = input) = mid :=
        funext fun _ => propext ⟨And.left, fun h => ⟨h, rfl⟩⟩
      show stepS Rd Wr Host.exe s (fun m' : MachineState => mid m' ∧ input = input)
      rw [e]
      exact ht
    · rintro ⟨m, f⟩ ⟨hm, rfl⟩
      exact ih m hm

/-- At the address of a routine of `os.s`, its checked call is a step of the checked process. -/
theorem sysS_call (E : OsEntries) (c : OsCall) {d : MachineData} {input : Option Input} {post : Proc → Prop}
    (ht : touch image Ow Ar c d) (hr : BlockIn Rd d.regs.rsp.toBitVec 8)
    (h : osCall image c ⟨⟨d, entry c⟩, input⟩ (Eventually (sysStepS image Ow Ar Rd Wr) post)) :
    Eventually (sysStepS image Ow Ar Rd Wr) post ⟨⟨d, entry c⟩, input⟩ :=
  .step _ _ (Or.inl ⟨c, rfl, fun c' hc' => (E.distinct c c' hc').symm, ht, hr, h⟩) fun _ => id

omit [Host] in
/-- A run of the checked step of the statements, with smaller sets and any condition on what is executed, is a run of
the checked step of the program. -/
theorem stepS_of_checked {Rd' Wr' : Nat → Prop} {Ex : Std.Rco Int64 → Prop} {e : Executable}
    {Q : MachineState → Prop} {s : MachineState} (hR : ∀ x, Rd' x → Rd x) (hW : ∀ x, Wr' x → Wr x)
    (h : Eventually (V2.step1P Rd' Wr' Ex e) Q s) : Eventually (stepS Rd Wr e) Q s := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid ht _ ih =>
    exact .step s mid ((allS_iff _).mpr (Doppio.Bytes.allP_mono hR hW (fun _ _ => trivial) _ ht)) ih

/-- A run of a call of the checker, continued from its end states, is a run of the checked process. -/
theorem sysS_of_checked (E : OsEntries) {Rd' Wr' : Nat → Prop} {Ex : Std.Rco Int64 → Prop}
    {Q : MachineState → Prop} {s : MachineState} {inp : Option Input} {post : Proc → Prop}
    (hR : ∀ x, Rd' x → Rd x) (hW : ∀ x, Wr' x → Wr x)
    (h : Eventually (V2.step1P Rd' Wr' Ex Host.exe) Q s)
    (hQ : ∀ m, Q m → Eventually (sysStepS image Ow Ar Rd Wr) post ⟨m, inp⟩) :
    Eventually (sysStepS image Ow Ar Rd Wr) post ⟨s, inp⟩ :=
  sysS_of_stepS E (stepS_of_checked hR hW h) hQ

end

/-- A run of the checked step that ends where runs of the checked process go on is a run of the checked process. -/
theorem sysS_run (rest : Program) [L : WellFormedLayout (ConLecheX86.Text.Start.code ++ rest)]
    {image Ow Ar Rd Wr : Nat → Prop} (E : @OsEntries (host rest)) {s : MachineState} {inp : Option Input}
    {post : Proc → Prop}
    (h : Eventually (stepS Rd Wr (ConLecheX86.Text.Start.code ++ rest).toExecutable)
      (fun m => Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) post ⟨m, inp⟩) s) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) post ⟨s, inp⟩ :=
  @sysS_of_stepS (host rest) image Ow Ar Rd Wr E _ s inp post h fun _ hm => hm

end ConLecheX86.Start.Safe
