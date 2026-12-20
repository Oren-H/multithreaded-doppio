module

public import Leap.Bytes.Place
public import Leap.Binary.Machine

/-!
# A run of Kraken's program is a run of the bytes

`Leap/Bytes/Place.lean` joins a part of a Kraken program with the section that holds it. This file takes the
whole program: when every instruction of the program is an instruction of such a part (`Placed`), a step of
Kraken's program is a step of the machine that runs the bytes (`Leap.Machine.step`), or no step at all, and so a
run of the program is a run of the bytes (`Placed.eventually`, `Placed.firstReach`, and the same with no access
checked, `Placed.eventuallyAll`). Nothing here is trusted.
-/

public section

namespace Leap.Bytes

open Kraken (Labels label? label! Layout WellFormedLayout)
open ConLecheX86.Check
open Leap.Machine

/-- **The program is placed over the code sections `secs`**: its labels are among the labels `L`, and every
instruction of it is an instruction of a part that a section of `secs` holds (`Seg`), inside the section, and names
only labels of the program. -/
structure Placed (L : Labels) (prog : Program) [W : WellFormedLayout prog] (secs : List Section) : Prop where
  sub : prog.toExecutable.labels ⊆ L
  code : ∀ k inst, prog[k]? = some (.instr inst) →
    (∀ lbl ∈ inst.usedLabels, (prog.toExecutable.labels.label? lbl).isSome) ∧
    ∃ s, s ∈ secs ∧ ∃ K o ds o', Seg L prog W.toLayout s K o ds o' ∧
      prog.toExecutable.addrOf K = s.at o ∧ o' ≤ s.size ∧ K ≤ k ∧ k < K + ds.length

variable {L : Labels} {prog : Program} [W : WellFormedLayout prog] {secs : List Section}

/-- At the address of an instruction of the program, the machine that runs the bytes fetches an instruction, and
Kraken's step of the program runs it. -/
theorem Placed.fetch (P : Placed L prog secs) {k : Nat} {inst : Instr} (hk : prog[k]? = some (.instr inst)) :
    ∃ dd next, Fetch secs (prog.toExecutable.addrOf k) dd next ∧
      ∀ (data : MachineData) (ret : MachineState → Effects),
        Executable.step prog.toExecutable ⟨data, prog.toExecutable.addrOf k⟩ ret =
          @Decoded.interp noLabels dd data ⟨prog.toExecutable.addrOf k, next⟩ (fun m => ret ⟨m, next⟩)
            (fun a m => ret ⟨m, a⟩) := by
  obtain ⟨hused, s, hs, K, o, ds, o', hseg, hK, hsz, hKk, hkK⟩ := P.code k inst hk
  obtain ⟨i, rfl⟩ : ∃ i, k = K + i := ⟨k - K, by omega⟩
  have hi : i < ds.length := by omega
  have hd : ds[i]? = some (.instr inst) := (hseg.sits i hi).symm.trans hk
  obtain ⟨oi, dd, n, hdec, hle, haddr, hstep⟩ := hseg.instr hK P.sub hd hused
  refine ⟨dd, s.at (oi + n), ⟨s, hs, oi, n, by omega, haddr, rfl, hdec⟩, fun data ret => ?_⟩
  rw [haddr]
  exact hstep noLabels data ret

/-! ## A checked outcome, with larger sets -/

theorem spanIn_mono {S S' : Nat → Prop} (h : ∀ x, S x → S' x) {r : Std.Rco Kraken.AddressBound}
    (hs : V2.SpanIn S r) : V2.SpanIn S' r :=
  fun x h1 h2 => h x (hs x h1 h2)

/-- A checked outcome stays one when the sets of the check grow. -/
theorem allP_mono {Rd Rd' Wr Wr' : Nat → Prop} {Ex Ex' : Std.Rco Int64 → Prop} {post : MachineState → Prop}
    (hR : ∀ x, Rd x → Rd' x) (hW : ∀ x, Wr x → Wr' x) (hE : ∀ p, Ex p → Ex' p) (eff : Effects) :
    V2.AllP Rd Wr Ex post eff → V2.AllP Rd' Wr' Ex' post eff := by
  induction eff with
  | done a => exact id
  | unimplemented _ => exact id
  | gp_unaligned _ _ => exact id
  | divide_error => exact id
  | unaligned_sp _ => exact id
  | nonmem_load _ _ _ _ _ => exact id
  | nonmem_store _ _ _ _ _ => exact id
  | undefined cont ih => exact fun h v => ih v (h v)
  | require_read_access r cont ih => exact fun h => ⟨spanIn_mono hR h.1, ih () h.2⟩
  | require_write_access r cont ih => exact fun h => ⟨spanIn_mono hW h.1, ih () h.2⟩
  | require_exec_access p cont ih => exact fun h => ⟨hE p h.1, ih () h.2⟩

/-! ## One step -/

/-- What Kraken's step of the program is at any state: the step of an instruction that the machine of the bytes
fetches there, or no step at all (the state itself), or a step that no run passes. Stated for any reading `A` of
an outcome that gives nothing at `unimplemented`. -/
theorem Placed.step_cases (P : Placed L prog secs) (s : MachineState) :
    (∃ dd next, Fetch secs s.pc dd next ∧
        Executable.step prog.toExecutable s .done = run dd s next) ∨
      Executable.step prog.toExecutable s .done = .done s ∨
      ∃ msg, Executable.step prog.toExecutable s .done = .unimplemented msg := by
  obtain ⟨data, pc⟩ := s
  by_cases hex : ∃ k d, prog[k]? = some d ∧ 0 < W.toLayout.size k ∧ pc = prog.toExecutable.addrOf k
  · obtain ⟨k, d, hd, hz, rfl⟩ := hex
    cases d with
    | instr inst =>
      obtain ⟨dd, next, hf, hstep⟩ := P.fetch hd
      exact .inl ⟨dd, next, hf, hstep data .done⟩
    | label l =>
      exfalso
      unfold Layout.size at hz
      rw [hd] at hz
      exact Nat.lt_irrefl _ hz
    | byteArray arr =>
      refine .inr (.inr ?_)
      have hne : arr.isEmpty = false := by
        unfold Layout.size at hz
        rw [hd] at hz
        simp only [ByteArray.isEmpty]
        exact decide_eq_false (Nat.pos_iff_ne_zero.mp hz)
      unfold Executable.step
      dsimp only
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix
        (Kraken.Program.directivesAtAddress_addrOf prog hd hz)]
      simp only [Directives.interp, Directive.interp, hne]
      exact ⟨_, rfl⟩
    | word n e =>
      refine .inr (.inr ?_)
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
        unfold Layout.size at hz
        rw [hd] at hz
        have hz' : 0 < n := hz
        exact ⟨n - 1, by omega⟩
      unfold Executable.step
      dsimp only
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix
        (Kraken.Program.directivesAtAddress_addrOf prog hd hz)]
      simp only [Directives.interp, Directive.interp]
      exact ⟨_, rfl⟩
  · refine .inr (.inl ?_)
    have hall0 : Kraken.ZeroSizePrefix (prog.toExecutable.directivesAtAddress pc) [] := by
      refine ⟨prog.toExecutable.directivesAtAddress pc, by simp, fun c hc => ?_⟩
      obtain ⟨i, rfl, hi⟩ := Kraken.Program.mem_directivesAtAddress prog hc
      refine Classical.byContradiction fun hne => hex ⟨i, prog[i], List.getElem?_eq_getElem i.isLt, ?_, hi.symm⟩
      exact Nat.pos_of_ne_zero hne
    unfold Executable.step
    dsimp only
    rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hall0]
    rfl

/-- At the address of a block of data that is not empty, Kraken's step of the program is a step that no run
passes. -/
theorem step_data {prog : Program} [W : WellFormedLayout prog] {k : Nat} {arr : ByteArray}
    (hd : prog[k]? = some (.byteArray arr)) (hz : 0 < arr.size) (data : MachineData) :
    ∃ msg, Executable.step prog.toExecutable ⟨data, prog.toExecutable.addrOf k⟩ .done = .unimplemented msg := by
  have hz' : 0 < W.toLayout.size k := by
    unfold Layout.size
    rw [hd]
    exact hz
  have hne : arr.isEmpty = false := by
    simp only [ByteArray.isEmpty]
    exact decide_eq_false (Nat.pos_iff_ne_zero.mp hz)
  unfold Executable.step
  dsimp only
  rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix
    (Kraken.Program.directivesAtAddress_addrOf prog hd hz')]
  simp only [Directives.interp, Directive.interp, hne]
  exact ⟨_, rfl⟩

/-- A label takes no byte: the directive after it is at its address. -/
theorem addrOf_succ_label {prog : Program} [W : WellFormedLayout prog] {k : Nat} {lbl : Kraken.Label}
    (hd : prog[k]? = some (.label lbl)) :
    prog.toExecutable.addrOf (k + 1) = prog.toExecutable.addrOf k := by
  have hc : prog.toExecutable.program[k]? = some { directive := .label lbl, size := W.toLayout.size k } := by
    rw [Layout.apply_getElem?, hd]; rfl
  have hs : W.toLayout.size k = 0 := by
    unfold Layout.size
    rw [hd]
  simp only [Kraken.Executable.addrOf, Kraken.Executable.sizeBefore_succ _ hc, hs, Nat.add_zero]

/-- **A checked step of Kraken's program is a step of the bytes, or no step.** -/
theorem Placed.step1P (P : Placed L prog secs) {Rd Rd' Wr Wr' : Nat → Prop} {Ex : Std.Rco Int64 → Prop}
    (hR : ∀ x, Rd x → Rd' x) (hW : ∀ x, Wr x → Wr' x) (hE : ∀ p, Ex p → InCode secs p)
    {s : MachineState} {mid : MachineState → Prop}
    (h : V2.step1P Rd Wr Ex prog.toExecutable s mid) : mid s ∨ Leap.Machine.step secs Rd' Wr' s mid := by
  unfold V2.step1P at h
  rcases P.step_cases s with ⟨dd, next, hf, e⟩ | e | ⟨msg, e⟩
  · rw [e] at h
    exact .inr ⟨dd, next, hf, allP_mono hR hW hE _ h⟩
  · rw [e] at h
    exact .inl h
  · rw [e] at h
    exact h.elim

/-- **A step of Kraken's program is a step of the bytes, or no step** (no access checked). -/
theorem Placed.step1 (P : Placed L prog secs) {s : MachineState} {mid : MachineState → Prop}
    (h : _root_.step1 prog.toExecutable s mid) : mid s ∨ stepAll secs s mid := by
  unfold _root_.step1 at h
  rcases P.step_cases s with ⟨dd, next, hf, e⟩ | e | ⟨msg, e⟩
  · rw [e] at h
    exact .inr ⟨dd, next, hf, h⟩
  · rw [e] at h
    exact .inl h
  · rw [e] at h
    exact h.elim

/-! ## A run -/

/-- **A checked run of Kraken's program is a checked run of the bytes.** -/
theorem Placed.eventually (P : Placed L prog secs) {Rd Rd' Wr Wr' : Nat → Prop} {Ex : Std.Rco Int64 → Prop}
    (hR : ∀ x, Rd x → Rd' x) (hW : ∀ x, Wr x → Wr' x) (hE : ∀ p, Ex p → InCode secs p)
    {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (V2.step1P Rd Wr Ex prog.toExecutable) Q s) :
    Eventually (Leap.Machine.step secs Rd' Wr') Q s := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid ht _ ih =>
    rcases P.step1P hR hW hE ht with hm | hs
    · exact ih s hm
    · exact .step s mid hs ih

/-- **The same at the first state that meets `stop`.** -/
theorem Placed.firstReach (P : Placed L prog secs) {Rd Rd' Wr Wr' : Nat → Prop} {Ex : Std.Rco Int64 → Prop}
    (hR : ∀ x, Rd x → Rd' x) (hW : ∀ x, Wr x → Wr' x) (hE : ∀ p, Ex p → InCode secs p)
    {stop Q : MachineState → Prop} {s : MachineState}
    (h : FirstReach (V2.step1P Rd Wr Ex prog.toExecutable) stop Q s) :
    FirstReach (Leap.Machine.step secs Rd' Wr') stop Q s := by
  induction h with
  | done s hs hq => exact .done s hs hq
  | step s mid hn ht _ ih =>
    rcases P.step1P hR hW hE ht with hm | hs
    · exact ih s hm
    · exact .step s mid hn hs ih

/-- **A run of Kraken's program is a run of the bytes** (no access checked). -/
theorem Placed.eventuallyAll (P : Placed L prog secs) {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (_root_.step1 prog.toExecutable) Q s) : Eventually (stepAll secs) Q s := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid ht _ ih =>
    rcases P.step1 ht with hm | hs
    · exact ih s hm
    · exact .step s mid hs ih

/-! ## The machine fetches one instruction at an address -/

omit W in
/-- **Code sections that do not overlap hold at most one instruction at an address**: what the machine fetches
at `pc`, and where the instruction ends, is determined by `pc`. -/
theorem fetch_unique (hfit : ∀ s ∈ secs, s.addr + s.size ≤ 2 ^ 64)
    (hapart : ∀ s ∈ secs, ∀ s' ∈ secs, s = s' ∨ s.addr + s.size ≤ s'.addr ∨ s'.addr + s'.size ≤ s.addr)
    {pc : Int64} {d d' : Decoded} {next next' : Int64}
    (h : Fetch secs pc d next) (h' : Fetch secs pc d' next') : d = d' ∧ next = next' := by
  obtain ⟨tx, htx, o, n, hle, rfl, rfl, hdec⟩ := h
  obtain ⟨tx', htx', o', n', hle', hpc, rfl, hdec'⟩ := h'
  have hn := (decode_pos hdec).1
  have hn' := (decode_pos hdec').1
  have h1 := hfit tx htx
  have h2 := hfit tx' htx'
  have e : tx.addr + o = tx'.addr + o' := by
    have hb := congrArg (fun x : Int64 => x.toBitVec.toNat) hpc
    simp only [Section.at, Int64.toBitVec_ofNat', BitVec.toNat_ofNat] at hb
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hb
    exact hb
  rcases hapart tx htx tx' htx' with rfl | hd | hd
  · obtain rfl : o = o' := by omega
    rw [hdec] at hdec'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hdec')
    exact ⟨rfl, rfl⟩
  · omega
  · omega

end Leap.Bytes
