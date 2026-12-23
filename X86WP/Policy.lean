-- Holds text of Kraken (https://github.com/AeneasVerif/kraken; MIT License, Copyright (c) 2026 AeneasVerif: LICENSES/Kraken-LICENSE), changed.
module

public import Kraken.X64.OmniSemantics
public import ConLecheStatement.KrakenWP.Host

open Kraken.X64

@[expose] public section

open Kraken (Labels AddressBound require_access)

namespace X86WP

/-- A host program with the bytes a run may read and write and the instruction spans it may execute. -/
class XHost extends Host where
  /-- The readable bytes (addresses `0 ≤ x < 2^64`). -/
  rd : Nat → Prop
  /-- The writable bytes. -/
  wr : Nat → Prop
  /-- The executable instruction spans. -/
  ex : Std.Rco Int64 → Prop
  /-- A writable byte is readable. -/
  wr_rd : ∀ x, wr x → rd x

/-- Every address of the access span `r` (Kraken's `Std.Rco AddressBound`, bounds in `[0, 2^64]`) lies in `S`. -/
def SpanIn (S : Nat → Prop) (r : Std.Rco AddressBound) : Prop :=
  ∀ x : Nat, r.lower.val ≤ x → x < r.upper.val → S x

variable [XHost]

/-- **Kraken's `Effects.All` with every access request checked**. -/
def _root_.Kraken.Effects.AllC (post : MachineState → Prop) : Effects → Prop
  | .done a => post a
  | .unimplemented _ => False
  | .gp_unaligned .. => False
  | .divide_error => False
  | .unaligned_sp .. => False
  | .nonmem_load .. => False
  | .nonmem_store .. => False
  | .nonmem_rmw .. => False
  | @Kraken.Effects.undefined _ α _ cont => ∀ v : α, (cont v).AllC post
  | .require_read_access r cont => SpanIn XHost.rd r ∧ (cont ()).AllC post
  | .require_write_access r cont => SpanIn XHost.wr r ∧ (cont ()).AllC post
  | .require_exec_access p cont => XHost.ex p ∧ (cont ()).AllC post

/-! ## Access facts -/

/-- The `n` bytes at `a` (modulo 2^64, as the heap logic places cells) are readable. -/
def RdOK (a : BitVec 64) (n : Nat) : Prop := ∀ j, j < n → XHost.rd ((a.toNat + j) % 2 ^ 64)

/-- The `n` bytes at `a` (modulo 2^64) are writable. -/
def WrOK (a : BitVec 64) (n : Nat) : Prop := ∀ j, j < n → XHost.wr ((a.toNat + j) % 2 ^ 64)

/-- The spans of `require_access` lie in `S` when the bytes do (both halves of a span that wraps past 2^64). -/
theorem spans_of_bytes {S : Nat → Prop} {addr : BitVec 64} {n : Nat} (hn : n < 2 ^ 64)
    (h : ∀ j, j < n → S ((addr.toNat + j) % 2 ^ 64))
    {acc : Std.Rco AddressBound → (Unit → Effects) → Effects} {ok : Unit → Effects} {P : Effects → Prop}
    (hacc : ∀ r k, SpanIn S r → P (k ()) → P (acc r k)) (hok : P (ok ())) :
    P (require_access acc addr (UInt64.ofNat n) ok) := by
  have ha := addr.isLt
  have hb : (UInt64.ofNat n).toNat = n := by simp [UInt64.toNat_ofNat, Nat.mod_eq_of_lt hn]
  unfold require_access
  simp only [Fin.val_castSucc, BitVec.val_toFin, hb]
  by_cases hle : addr.toNat + n ≤ UInt64.size
  · rw [dite_cond_eq_true (eq_true hle)]
    refine hacc _ _ ?_ hok
    intro x hx1 hx2
    simp only [Fin.val_castSucc, BitVec.val_toFin] at hx1 hx2
    have e := h (x - addr.toNat) (by omega)
    rwa [show addr.toNat + (x - addr.toNat) = x by omega,
      Nat.mod_eq_of_lt (by simp only [UInt64.size] at hle; omega)] at e
  · rw [dite_cond_eq_false (eq_false hle)]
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

/-- A read request of `n` readable bytes. -/
theorem _root_.Kraken.Effects.AllC_require_read {addr : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (h : RdOK addr n)
    {ok : Unit → Effects} {post : MachineState → Prop} (hk : (ok ()).AllC post) :
    (require_access require_read_access addr (UInt64.ofNat n) ok).AllC post :=
  spans_of_bytes (P := fun e => e.AllC post) hn h (fun _ _ hr hk => ⟨hr, hk⟩) hk

/-- A write request of `n` writable bytes. -/
theorem _root_.Kraken.Effects.AllC_require_write {addr : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (h : WrOK addr n)
    {ok : Unit → Effects} {post : MachineState → Prop} (hk : (ok ()).AllC post) :
    (require_access require_write_access addr (UInt64.ofNat n) ok).AllC post :=
  spans_of_bytes (P := fun e => e.AllC post) hn h (fun _ _ hr hk => ⟨hr, hk⟩) hk

omit [XHost] in
theorem _root_.Kraken.X64.Width.bytes_lt (w : Width) : w.bytes < 2 ^ 64 := by cases w <;> decide

omit [XHost] in
theorem _root_.Kraken.X64.AvxWidth.bytes_lt (w : AvxWidth) : w.bytes < 2 ^ 64 := by cases w <;> decide

/-! ## Region facts: a cell inside a checked region -/

theorem RdOK.sub {a : BitVec 64} {n : Nat} (h : RdOK a n) (off len : Nat) (hle : off + len ≤ n) :
    RdOK (a + BitVec.ofNat 64 off) len := by
  intro j hj
  have e := h (off + j) (by omega)
  have q : ((a + BitVec.ofNat 64 off).toNat + j) % 2 ^ 64 = (a.toNat + (off + j)) % 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [q]; exact e

theorem WrOK.sub {a : BitVec 64} {n : Nat} (h : WrOK a n) (off len : Nat) (hle : off + len ≤ n) :
    WrOK (a + BitVec.ofNat 64 off) len := by
  intro j hj
  have e := h (off + j) (by omega)
  have q : ((a + BitVec.ofNat 64 off).toNat + j) % 2 ^ 64 = (a.toNat + (off + j)) % 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [q]; exact e

/-- The `j`-th 64-bit word of a readable array of `L` words. -/
theorem RdOK.word {a j : BitVec 64} {L : Nat} (h : RdOK a (8 * L)) (hj : j.toNat < L) :
    RdOK (a + j * 8#64) 8 := by
  have e : j * 8#64 = BitVec.ofNat 64 (8 * j.toNat) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  rw [e]; exact h.sub _ _ (by omega)

/-- The `j`-th 64-bit word of a writable array of `L` words. -/
theorem WrOK.word {a j : BitVec 64} {L : Nat} (h : WrOK a (8 * L)) (hj : j.toNat < L) :
    WrOK (a + j * 8#64) 8 := by
  have e : j * 8#64 = BitVec.ofNat 64 (8 * j.toNat) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  rw [e]; exact h.sub _ _ (by omega)

omit [XHost] in
/-- `base + off - base = off` (for the offset of a span from its base). -/
theorem bv_add_sub_cancel_left {w : Nat} (x y : BitVec w) : x + y - x = y := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

/-- A span inside a readable span (the offset from its base, modulo 2^64). The stepping tactic closes a
read check from a fact of the context with this lemma and `omega` on the offset. -/
theorem RdOK.within {base ea : BitVec 64} {N n : Nat} (h : RdOK base N)
    (hoff : (ea - base).toNat + n ≤ N) : RdOK ea n := by
  intro j hj
  have e := h ((ea - base).toNat + j) (by omega)
  have q : (base.toNat + ((ea - base).toNat + j)) % 2 ^ 64 = (ea.toNat + j) % 2 ^ 64 := by
    have := ea.isLt; have := base.isLt
    rw [BitVec.toNat_sub]; omega
  rwa [q] at e

/-- A span inside a writable span. -/
theorem WrOK.within {base ea : BitVec 64} {N n : Nat} (h : WrOK base N)
    (hoff : (ea - base).toNat + n ≤ N) : WrOK ea n := by
  intro j hj
  have e := h ((ea - base).toNat + j) (by omega)
  have q : (base.toNat + ((ea - base).toNat + j)) % 2 ^ 64 = (ea.toNat + j) % 2 ^ 64 := by
    have := ea.isLt; have := base.isLt
    rw [BitVec.toNat_sub]; omega
  rwa [q] at e

/-- Writable bytes are readable. -/
theorem RdOK.of_wr {a : BitVec 64} {n : Nat} (h : WrOK a n) : RdOK a n :=
  fun j hj => XHost.wr_rd _ (h j hj)

/-- A span inside a writable span is readable. -/
theorem RdOK.within_wr {base ea : BitVec 64} {N n : Nat} (h : WrOK base N)
    (hoff : (ea - base).toNat + n ≤ N) : RdOK ea n :=
  RdOK.of_wr (h.within hoff)

theorem RdOK.zero (a : BitVec 64) : RdOK a 0 := fun _ h => absurd h (Nat.not_lt_zero _)
theorem WrOK.zero (a : BitVec 64) : WrOK a 0 := fun _ h => absurd h (Nat.not_lt_zero _)

/-! ## Executable placements -/

/-- The instructions of the fragment `p` placed at `k` are executable. -/
def XFrag (p : Program) (k : Nat) : Prop :=
  ∀ j i, p[j]? = some (.instr i) → XHost.ex ⟨Host.addrOf (k + j), Host.addrOf (k + j + 1)⟩

/-- **The placement of a fragment in a checked run**: Kraken's `IsInfixAt` and its instructions executable. -/
def XInfixAt (p : Program) (k : Nat) : Prop := p.IsInfixAt Host.prog k ∧ XFrag p k

theorem XFrag.append_left {a b : Program} {k : Nat} (h : XFrag (a ++ b) k) : XFrag a k := fun j i hj =>
  h j i (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]; exact hj)

theorem XFrag.append_right {a b : Program} {k : Nat} (h : XFrag (a ++ b) k) : XFrag b (k + a.length) :=
  fun j i hj => by
    have := h (a.length + j) i (by rw [List.getElem?_append_right (by omega)]; simpa using hj)
    rwa [show k + (a.length + j) = k + a.length + j by omega] at this

theorem XInfixAt.append_left {a b : Program} {k : Nat} (h : XInfixAt (a ++ b) k) : XInfixAt a k :=
  ⟨(List.IsInfixAt.append h.1).1, h.2.append_left⟩

theorem XInfixAt.append_right {a b : Program} {k : Nat} (h : XInfixAt (a ++ b) k) :
    XInfixAt b (k + a.length) :=
  ⟨(List.IsInfixAt.append h.1).2, h.2.append_right⟩

theorem XInfixAt.cons {d : Directive} {p : Program} {k : Nat} (h : XInfixAt (d :: p) k) :
    XInfixAt [d] k ∧ XInfixAt p (k + 1) :=
  ⟨XInfixAt.append_left (a := [d]) (b := p) h, XInfixAt.append_right (a := [d]) (b := p) h⟩

/-- The meaning of an instruction after its execute check (the body of Kraken's `Instr.interp`). -/
def _root_.Kraken.X64.Instr.body [Labels] (i : Instr) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) : Effects :=
  match i with
  | .regular addr_sz op_sz op =>
      Operation.interp (w := op_sz) (address_size := .mk addr_sz) op p s next jmp
  | .avx addr_sz op_sz op =>
      AvxOperation.interp (w := op_sz) (address_size := .mk addr_sz) op p s next

theorem _root_.Kraken.X64.Instr.interp_eq_body [Labels] (i : Instr) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    i.interp s p next jmp = require_exec_access p (fun _ => i.body s p next jmp) := by
  cases i <;> rfl

/-- A directive's meaning after the execute check of an instruction. -/
def _root_.Kraken.X64.Directive.body [Labels] (d : Directive) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) : Effects :=
  match d with
  | .instr i => i.body s p next jmp
  | .label _ => next s
  | .byteArray bs => Directive.interp (.byteArray bs) s p next jmp
  | .word n v => Directive.interp (.word n v) s p next jmp
  | .align a v => .require_exec_access p fun _ => Directive.interp (.align a v) s p next jmp
  | .nop n => Directive.interp (.nop n) s p next jmp
  | .nops n => Directive.interp (.nops n) s p next jmp

/-- A directive whose instruction (if any) may execute at `p` steps as its body. -/
theorem _root_.Kraken.X64.Directive.AllC_interp_of_body [Labels] {d : Directive} {s : MachineData} {p : Std.Rco Int64}
    {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects} {post : MachineState → Prop}
    (hx : ∀ i, d = .instr i → XHost.ex p) (h : (d.body s p next jmp).AllC post) :
    (d.interp s p next jmp).AllC post := by
  cases d with
  | instr i =>
    show (Instr.interp i s p next jmp).AllC post
    rw [Instr.interp_eq_body]
    exact ⟨hx i rfl, h⟩
  | label => exact h
  | byteArray => exact h
  | word => exact h
  | align => exact h.2
  | nop => exact h
  | nops => exact h

/-! ## The checked step and the WP of a fragment -/

/-- The address `a` begins an executable span. -/
def PcExec (a : Int64) : Prop := ∃ b, XHost.ex ⟨a, b⟩

/-- **The checked step**, made at an executable address only: Kraken's own
step asks for an executable span at an instruction, and goes over a directive without one (`.align 0`, to which a layout
may give any size) unasked. -/
def step1C (e : Executable) (s : MachineState) (post : @Post MachineState) : Prop :=
  PcExec s.pc ∧ (Executable.step e s .done).AllC post

/-- The WP of a fragment in a checked run: Kraken's `Program.wp` over `step1C`, at every placement whose
instructions are executable. -/
def Program.wpC (p : Program) (Q : MachineData → Prop) (E : Int64 → MachineData → Prop)
    (s : MachineData) : Prop :=
  ∀ k, XInfixAt p k →
    Eventually (step1C Host.exe)
      (fun st => (st.pc = Host.addrOf (k + p.length) ∧ Q st.data) ∨ E st.pc st.data)
      ⟨s, Host.addrOf k⟩

theorem Program.wpC_mono {p : Program} {Q₁ Q₂ : MachineData → Prop}
    {E₁ E₂ : Int64 → MachineData → Prop} (hQ : ∀ s, Q₁ s → Q₂ s) (hE : ∀ a s, E₁ a s → E₂ a s)
    {s : MachineData} (h : Program.wpC p Q₁ E₁ s) : Program.wpC p Q₂ E₂ s :=
  fun k hk => eventually_trans _ _ _ _ (h k hk) fun _ hb => Eventually.done _ <|
    hb.imp (fun ⟨ha, hq⟩ => ⟨ha, hQ _ hq⟩) (hE _ _)

theorem Program.wpC_cons {d : Directive} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData}
    (h : Program.wpC [d] (fun s' => Program.wpC p Q E s') E s) : Program.wpC (d :: p) Q E s := by
  intro k hk
  obtain ⟨hd, hp⟩ := XInfixAt.cons hk
  refine eventually_trans _ _ _ _ (h k hd) ?_
  rintro ⟨s', a⟩ (⟨ha, hrun⟩ | hE)
  · dsimp only at ha hrun
    subst ha
    refine eventually_trans _ _ _ _ (hrun (k + 1) hp) fun _ hb => Eventually.done _ ?_
    rcases hb with ⟨hend, hq⟩ | hE
    · exact Or.inl ⟨by rw [hend, List.length_cons]; congr 1; omega, hq⟩
    · exact Or.inr hE
  · exact Eventually.done _ (Or.inr hE)

/-- One directive of the host, interpreted with its access requests checked, is a checked step. -/
theorem XHost.eventually_of_interp {k : Nat} {d : Directive} (hd : Host.prog[k]? = some d)
    {post : @Post MachineState} {s : MachineData} (hx : 0 < Host.layout.size k → PcExec (Host.addrOf k))
    (h : (d.interp s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).AllC post) :
    Eventually (step1C Host.exe) post ⟨s, Host.addrOf k⟩ := by
  unfold Host.addrOf Host.exe at *
  have hc : Host.prog.toExecutable.program[k]? = some {directive := d, size := Host.layout.size k} := by
    simp [Kraken.Layout.apply_getElem?, hd]
  have hsucc := Host.prog.toExecutable.addrOf_succ hc
  match hsize : Host.layout.size k with
  | 0 =>
    apply Eventually.done
    simpa [hsucc, hsize, inert_of_size_zero hd hsize, Kraken.Effects.AllC] using h
  | _ + 1 =>
    refine .step _ post ⟨hx (by omega), ?_⟩ fun _ => .done _
    unfold Executable.step
    dsimp only
    rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix
      (Kraken.Program.directivesAtAddress_addrOf Host.prog hd (by grind only))]
    simp only [Directives.interp, hsucc, hsize] at h ⊢
    exact h

/-- A directive of positive size whose body steps with its access requests checked begins an executable span. -/
theorem XHost.pcExec_of_body {k : Nat} {d : Directive} (hd : Host.prog[k]? = some d)
    (hx : ∀ i, d = .instr i → XHost.ex ⟨Host.addrOf k, Host.addrOf (k + 1)⟩) {post : @Post MachineState}
    {s : MachineData}
    (h : (d.body s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).AllC post)
    (hz : 0 < Host.layout.size k) : PcExec (Host.addrOf k) := by
  unfold Kraken.Layout.size at hz
  rw [hd] at hz
  cases d with
  | instr i => exact ⟨_, hx i rfl⟩
  | label _ => exact absurd hz (Nat.lt_irrefl 0)
  | byteArray bs =>
    simp only [Directive.body, Directive.interp] at h
    split at h
    · rename_i he
      exact absurd (show bs.size = 0 by simpa [ByteArray.isEmpty] using he) (Nat.ne_of_gt hz)
    · exact h.elim
  | word n _ =>
    simp only [Directive.body, Directive.interp] at h
    split at h
    · rename_i he
      exact absurd (show n = 0 by simpa using he) (Nat.ne_of_gt hz)
    · exact h.elim
  | align _ _ => exact ⟨_, h.1⟩
  | nop _ => exact ⟨_, h.1⟩
  | nops n =>
    simp only [Directive.body, Directive.interp] at h
    split at h
    · rename_i he
      exact absurd (show n = 0 by simpa using he) (Nat.ne_of_gt hz)
    · exact ⟨_, h.1⟩

/-- One directive of a placed fragment, through its body: the execute check comes from the placement. -/
theorem XHost.eventually_of_body {k : Nat} {d : Directive} {p : Program} (hdp : XInfixAt (d :: p) k)
    {post : @Post MachineState} {s : MachineData}
    (h : (d.body s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).AllC post) :
    Eventually (step1C Host.exe) post ⟨s, Host.addrOf k⟩ := by
  have hi : ∀ i, d = .instr i → XHost.ex ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ := by
    intro i hi
    have := hdp.2 0 i (by simp [hi])
    simpa using this
  exact XHost.eventually_of_interp hdp.1.cons.1 (XHost.pcExec_of_body hdp.1.cons.1 hi h)
    (Directive.AllC_interp_of_body hi h)

end X86WP

/-! The names a proof writes in its statements, at the root (as Kraken's `Host`). -/
export X86WP (XHost XInfixAt RdOK WrOK)
