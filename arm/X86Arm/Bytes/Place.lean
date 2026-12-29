import X86Arm.Bytes.Resolve
import X86Arm.Routine

/-!
# A file that holds a program: the program's placement, and its runs

`Holds f q lab pos last` says that the file `f` holds the program `q`: its directive `i` is at the address `pos i`, as the
bytes that a processor or a load reads there. Then `q` has a placement (`layout`), and what is true of every run of the
process of `q` at that placement (`procStep`) is true of every run of the process of the file (`step`): `run_file`.
Nothing here is trusted.
-/

namespace X86Arm.Bytes

open Kraken (Directive Program Layout WellFormedLayout Label Labels)
open Doppio (File Segment)
open ConLecheX86.Start (OsCall Input kernel kernel_mono)
open ConLecheX86.Check

/-- The `n` bytes at the address `a` come from the file. -/
def Within (f : File) (g : Segment) (a n : Nat) : Prop := g ∈ f.loaded ∧ g.addr ≤ a ∧ a + n ≤ g.addr + g.filesz

/-- At the address `a` the file has the bytes `bs`. -/
def HasData (f : File) (a : Nat) (bs : List (BitVec 8)) : Prop :=
  ∃ g, Within f g a bs.length ∧ ∀ j b, bs[j]? = some b → f.byte (g.offset + (a - g.addr) + j) = b.toNat

/-- The file holds the directive `d`, the `i`-th of the program, at the address `a`, and `b` is the address after it. -/
def Cell (f : File) (lab : Places) (i : Nat) (d : ADir) (a b : Nat) : Prop :=
  match d with
  | .label l => lab l = some (a, i) ∧ b = a
  | .instr x => b = a + 4 ∧ (∃ g, Within f g a 4) ∧
      ∃ y, resolve lab a x = some y ∧ fetch f (.ofNat a) = some (.instr y)
  | .word n (.int64 v) => b = a + n ∧ HasData f a (@dirImage noLabels (.word n (.int64 v)) 0) ∧
      ((.word n (.int64 v) : ADir) = svc → fetch f (.ofNat a) = some .syscall)
  | .byteArray c => b = a + c.size ∧ HasData f a (@dirImage noLabels (.byteArray c) 0)
  | .align n none => n ≠ 0 ∧ a ≤ b
  | _ => False

/-- **The file `f` holds the program `q`.** -/
structure Holds (f : File) (q : AProg) (lab : Places) (pos : Nat → Nat) : Prop where
  cell : ∀ i d, q[i]? = some d → Cell f lab i d (pos i) (pos (i + 1))
  last : pos q.length < 2 ^ 32
  /-- Every label that has a place is in the program. -/
  known : ∀ l b, lab l = some b → q[b.2]? = some (.label l) ∧ b.1 = pos b.2
  entry : ∃ i, lab "_arm_start" = some (f.entry, i)
  /-- No segment takes less memory than it has bytes in the file. -/
  memsz : ∀ g ∈ f.loaded, g.filesz ≤ g.memsz

theorem dirImage_eq {L L' : Labels} {d : ADir} (h : (∃ c, d = .byteArray c) ∨ ∃ n v, d = .word n (.int64 v)) (a a' : Int64) :
    @dirImage L d a = @dirImage L' d a' := by
  rcases h with ⟨c, rfl⟩ | ⟨n, v, rfl⟩ <;> rfl

section
variable {f : File} {q : AProg} {lab : Places} {pos : Nat → Nat}

theorem Cell.le {i : Nat} {d : ADir} {a b : Nat} (h : Cell f lab i d a b) : a ≤ b := by
  unfold Cell at h
  split at h
  · exact Nat.le_of_eq h.2.symm
  · rw [h.1]; exact Nat.le_add_right _ _
  · rw [h.1]; exact Nat.le_add_right _ _
  · rw [h.1]; exact Nat.le_add_right _ _
  · exact h.2
  · exact h.elim

theorem Holds.mono (h : Holds f q lab pos) : ∀ {j i : Nat}, i ≤ j → j ≤ q.length → pos i ≤ pos j
  | 0, i, h1, _ => by obtain rfl : i = 0 := by omega
                      exact Nat.le_refl _
  | j + 1, i, h1, h2 => by
    by_cases e : i = j + 1
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_trans (h.mono (by omega) (by omega)) (h.cell j _ (List.getElem?_eq_getElem (by omega))).le

theorem Holds.small (h : Holds f q lab pos) {i : Nat} (hi : i ≤ q.length) : pos i < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (h.mono hi (Nat.le_refl _)) h.last

/-! ## The placement -/

/-- The placement that the file gives the program, as sizes. -/
@[instance_reducible] def layout (q : AProg) (pos : Nat → Nat) : Layout q where
  start := .ofNat (pos 0)
  instrSize := fun _ => 4
  instrSize_pos := fun _ => by decide
  alignSize := fun i => pos (i + 1) - pos i

theorem Holds.size (h : Holds f q lab pos) {i : Nat} {d : ADir} (hd : q[i]? = some d) :
    pos i + (layout q pos).size i = pos (i + 1) := by
  have hc := h.cell i d hd
  have hle := hc.le
  unfold Layout.size
  rw [hd]
  unfold Cell at hc
  split at hc
  · exact hc.2.symm
  · exact hc.1.symm
  · exact hc.1.symm
  · exact hc.1.symm
  · exact Nat.add_sub_cancel' hle
  · exact hc.elim

theorem Holds.before (h : Holds f q lab pos) : ∀ {i : Nat}, i ≤ q.length →
    letI := layout q pos; pos 0 + q.toExecutable.sizeBefore i = pos i
  | 0, _ => by simp [Kraken.Executable.sizeBefore]
  | i + 1, hi => by
    letI := layout q pos
    have hd : q[i]? = some q[i] := List.getElem?_eq_getElem (by omega)
    have h1 : q.toExecutable.sizeBefore (i + 1) = q.toExecutable.sizeBefore i + (layout q pos).size i := size_eq q hd
    have h2 := h.size hd
    have h3 : pos 0 + q.toExecutable.sizeBefore i = pos i := h.before (by omega)
    show pos 0 + q.toExecutable.sizeBefore (i + 1) = _
    rw [h1, ← Nat.add_assoc, h3, h2]

/-- The directive `i` is at `pos i`. -/
theorem Holds.addr (h : Holds f q lab pos) {i : Nat} (hi : i ≤ q.length) :
    letI := layout q pos; q.toExecutable.addrOf i = Int64.ofNat (pos i) := by
  letI := layout q pos
  show Int64.ofNat (pos 0) + Int64.ofNat _ = _
  rw [← Int64.ofNat_add, h.before hi]

theorem Holds.nodup (h : Holds f q lab pos) : (Program.labels q).Nodup := by
  have key : ∀ (p : AProg) (n : Nat), (∀ i l, p[i]? = some (.label l) → ∃ a, lab l = some (a, n + i)) →
      (Program.labels p).Nodup := by
    intro p
    induction p with
    | nil => intro _ _; exact List.nodup_nil
    | cons d p ih =>
      intro n hp
      have ht := ih (n + 1) fun i l hi => by
        obtain ⟨a, ha⟩ := hp (i + 1) l hi
        exact ⟨a, by rw [ha, Nat.add_assoc, Nat.add_comm 1]⟩
      unfold Program.labels at ht ⊢
      rw [List.filterMap_cons]
      split
      · exact ht
      · rename_i l e
        refine List.nodup_cons.mpr ⟨fun hm => ?_, ht⟩
        cases d <;> simp at e
        subst e
        obtain ⟨j, hj⟩ := labels_get (p := p) hm
        obtain ⟨a, ha⟩ := hp 0 _ rfl
        obtain ⟨b, hb⟩ := hp (j + 1) _ hj
        rw [ha] at hb
        cases hb
  refine key q 0 fun i l hi => ⟨pos i, ?_⟩
  rw [Nat.zero_add]
  exact (h.cell i _ hi).1

/-- **The placement that the file gives the program.** -/
@[instance_reducible] def Holds.wf (h : Holds f q lab pos) : WellFormedLayout q where
  toLayout := layout q pos
  no_overflow := by
    letI := layout q pos
    have h1 : q.toExecutable.sizeBefore q.length = Program.size q := by
      rw [Kraken.Executable.sizeBefore, ← Program.map_size_toExecutable_eq q, List.take_of_length_le]
      simp [Layout.apply]
    have h2 : pos 0 + q.toExecutable.sizeBefore q.length = pos q.length := h.before (Nat.le_refl _)
    have := h.last
    omega
  unique_labels := h.nodup

theorem Holds.four (h : Holds f q lab pos) : letI := h.wf; Four q := fun _ _ _ => rfl

theorem Holds.label (h : Holds f q lab pos) (l : String) (b : Nat × Nat) (hl : lab l = some b) :
    letI := h.wf; @Labels.label! q.toExecutable.labels l = Int64.ofNat b.1 := by
  letI := h.wf
  obtain ⟨h1, h2⟩ := h.known l b hl
  rw [label_addr q h1, h2]
  exact h.addr (Nat.le_of_lt (List.getElem?_eq_some_iff.mp h1).1)

/-! ## The bytes of the program are bytes of the file -/

theorem Within.image (h : Holds f q lab pos) {g : Segment} {a n r : Nat} (hg : Within f g a n) (hr : r < n) :
    f.image (a + r) :=
  ⟨g, hg.1, by have := hg.2.1; omega, by have := hg.2.2; have := h.memsz g hg.1; omega⟩

theorem Holds.own (h : Holds f q lab pos) (x : Nat) (hx : letI := h.wf; OwnSet q x) : f.image x := by
  letI := h.wf
  obtain ⟨i, d, hd, hal, r, hr, rfl⟩ := hx
  have hr : r < (layout q pos).size i := hr
  have hi := (List.getElem?_eq_some_iff.mp hd).1
  have hs := h.size hd
  have hc := h.cell i d hd
  have hb := h.small (i := i + 1) hi
  have e : (q.toExecutable.addrOf i).toBitVec.toNat = pos i := by
    rw [show q.toExecutable.addrOf i = _ from h.addr (Nat.le_of_lt hi), Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
    omega
  have e2 : ((q.toExecutable.addrOf i).toBitVec.toNat + r) % 2 ^ 64 = pos i + r := by rw [e]; omega
  rw [e2]
  unfold Cell at hc
  split at hc
  · omega
  · obtain ⟨e, ⟨g, hg⟩, _⟩ := hc; exact hg.image h (by omega)
  · rename_i n v
    obtain ⟨e, ⟨g, hg, _⟩, _⟩ := hc
    refine hg.image h ?_
    have : (@dirImage noLabels (.word n (.int64 v)) 0).length = n := by
      simp [dirImage, Int.toBytes_length]
    omega
  · rename_i c
    obtain ⟨e, ⟨g, hg, _⟩⟩ := hc
    refine hg.image h ?_
    have : (@dirImage noLabels (.byteArray c) 0).length = c.size := by simp [dirImage]
    omega
  · exact absurd rfl (hal _)
  · exact hc.elim

/-! ## The start -/

/-- **The state in which Linux starts the file is one in which it starts the program.** -/
theorem Holds.started (h : Holds f q lab pos) {args : List (List UInt8)} {p : Proc} (hs : Started f args p) :
    letI := h.wf; Entry q args p := by
  letI := h.wf
  refine ⟨?_, hs.aligned, hs.args, fun x hx => ⟨(hs.stack x hx).1, fun ho => (hs.stack x hx).2 (h.own _ ho)⟩, ?_, hs.input⟩
  · obtain ⟨i, hi⟩ := h.entry
    rw [hs.pc, h.label _ _ hi]
  · intro i d hd j b hj
    have hi := (List.getElem?_eq_some_iff.mp hd).1
    have hc := h.cell i d hd
    rw [show q.toExecutable.addrOf i = _ from h.addr (Nat.le_of_lt hi)] at hj ⊢
    have key : (∃ c, d = .byteArray c) ∨ (∃ n v, d = .word n (.int64 v)) →
        HasData f (pos i) (@dirImage noLabels d 0) →
        p.m.data.dmem[(Int64.ofNat (pos i)).toBitVec + .ofNat 64 j]? = some (.ofBitVec b) := by
      intro hd ⟨g, hg, hb⟩
      rw [dirImage_eq hd (L' := noLabels) _ 0] at hj
      have hjl := (List.getElem?_eq_some_iff.mp hj).1
      have h1 := hg.2.1
      have h2 := hg.2.2
      have h3 := h.memsz g hg.1
      have := hs.loaded g hg.1 (pos i - g.addr + j) (by omega)
      rw [ite_eq_left (by omega), ← Nat.add_assoc, ← Nat.add_assoc, hb j b hj] at this
      rw [Int64.toBitVec_ofNat', ← BitVec.ofNat_add, show pos i + j = g.addr + (pos i - g.addr) + j by omega, this]
      congr 1
      apply UInt8.toBitVec_inj.mp
      exact BitVec.ofNat_toNat 8 b
    unfold Cell at hc
    split at hc
    · simp [dirImage] at hj
    · simp [dirImage] at hj
    · exact key (.inr ⟨_, _, rfl⟩) hc.2.1
    · exact key (.inl ⟨_, rfl⟩) hc.2
    · simp [dirImage] at hj
    · exact hc.elim

/-! ## The runs -/

theorem all_of_allP {Rd Wr : Nat → Prop} {Ex : Std.Rco Int64 → Prop} {post : Kraken.AArch64.MachineState → Prop} :
    ∀ {e : Kraken.AArch64.Effects}, AllP Rd Wr Ex post e → e.All post
  | .done _, h => h
  | @Kraken.Effects.undefined _ _ _ cont, h => fun v => all_of_allP (e := cont v) (h v)
  | .require_read_access _ cont, h => all_of_allP (e := cont ()) h.2
  | .require_write_access _ cont, h => all_of_allP (e := cont ()) h.2
  | .require_exec_access _ cont, h => all_of_allP (e := cont ()) h.2
  | .unimplemented _, h => h.elim
  | .gp_unaligned .., h => h.elim
  | .divide_error, h => h.elim
  | .unaligned_sp .., h => h.elim
  | .nonmem_load .., h => h.elim
  | .nonmem_store .., h => h.elim
  | .nonmem_rmw .., h => h.elim

theorem fresh_image {im im' : Nat → Prop} (hi : ∀ x, im' x → im x) {c : OsCall} {t : XData} {input : Option Input} {k}
    (h : kernel im' c t input k) : kernel im c t input k := by
  cases c <;> try exact h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, fun p hp => h6 p ⟨hp.1, hp.2.1, hp.2.2.1, fun i hi' hx => hp.2.2.2 i hi' (hi _ hx)⟩⟩

theorem svc_at (h : Holds f q lab pos) {i : Nat} (hi : q[i]? = some svc) :
    fetch f (.ofNat (pos i)) = some .syscall ∧ Int64.ofNat (pos (i + 1)) = Int64.ofNat (pos i) + 4 := by
  obtain ⟨e, _, h3⟩ : Cell f lab i (.word 4 (.int64 0xd4000001)) _ _ := h.cell i svc hi
  exact ⟨h3 rfl, by rw [e, Int64.ofNat_add]; rfl⟩

/-- One step of the program's process is one of the file's, or none at all. -/
theorem Holds.step (h : Holds f q lab pos) {p : Proc} {post : Proc → Prop}
    (hs : letI := h.wf; procStep q (OwnSet q) p post) : post p ∨ step f p post := by
  letI := h.wf
  obtain ⟨⟨t, v⟩, input⟩ := p
  rcases hs with ⟨c, next, ⟨i, hi, hv, rfl, h8⟩, hk⟩ | hs
  · right
    have hlt := (List.getElem?_eq_some_iff.mp hi).1
    dsimp only at hv h8 hk
    rw [show q.toExecutable.addrOf i = _ from h.addr (Nat.le_of_lt hlt)] at hv
    rw [show q.toExecutable.addrOf (i + 1) = _ from h.addr hlt] at hk
    obtain ⟨h1, h2⟩ := svc_at h hi
    subst hv
    unfold Bytes.step
    dsimp only
    rw [h1]
    refine ⟨c, h8, fresh_image (fun x => h.own x) (kernel_mono ?_ hk)⟩
    intro res mem input' hp flags
    rw [h2] at hp
    exact hp flags
  · rcases dirs_at q v with hz | ⟨m, d, hd, hz, rfl⟩
    · exact .inl (stepA_stuck hz hs)
    · right
      have hs := (stepA_iff hd hz).mp hs
      have hlt := (List.getElem?_eq_some_iff.mp hd).1
      have hc := h.cell m d hd
      have hsz := h.size hd
      have hz : 0 < (layout q pos).size m := hz
      rw [show q.toExecutable.addrOf m = _ from h.addr (Nat.le_of_lt hlt),
        show q.toExecutable.addrOf (m + 1) = _ from h.addr hlt] at hs
      rw [show q.toExecutable.addrOf m = _ from h.addr (Nat.le_of_lt hlt)]
      unfold Cell at hc
      split at hc
      · omega
      · rename_i x
        obtain ⟨e, _, y, h1, h2⟩ := hc
        have e4 : Int64.ofNat (pos (m + 1)) = Int64.ofNat (pos m) + 4 := by rw [e, Int64.ofNat_add]; rfl
        rw [e4] at hs
        unfold Bytes.step
        dsimp only
        rw [h2]
        have hr := resolve_meaning (L := q.toExecutable.labels) h.label h1 t fun a s => .done ⟨s, a⟩
        dsimp only at hr ⊢
        rw [hr]
        exact all_of_allP hs
      · rename_i n w
        have : (n == 0) = false := beq_false_of_ne (by omega)
        simp [Kraken.AArch64.Directive.interp, this, AllP] at hs
      · rename_i c
        have : c.isEmpty = false := beq_false_of_ne (by omega)
        simp [Kraken.AArch64.Directive.interp, this, AllP] at hs
      · rename_i a
        have hne : (Int64.ofNat (pos m) == Int64.ofNat (pos (m + 1))) = false := by
          refine beq_false_of_ne fun e => ?_
          have h1 := h.small (i := m) (Nat.le_of_lt hlt)
          have h2 := h.small (i := m + 1) hlt
          have := congrArg (fun v : Int64 => v.toBitVec.toNat) e
          simp only [Int64.toBitVec_ofNat', BitVec.toNat_ofNat] at this
          omega
        unfold Kraken.AArch64.Directive.interp at hs
        dsimp only at hs
        rw [ite_eq_right (by simp [hc.1]), ite_eq_right (by simp [hne])] at hs
        exact hs.elim
      · exact hc.elim

/-- **Every run of the file comes to where every run of the program comes to.** -/
theorem Holds.run (h : Holds f q lab pos) {p : Proc} {post : Proc → Prop}
    (hr : letI := h.wf; Eventually (procStep q (OwnSet q)) post p) : Eventually (Bytes.step f) post p := by
  letI := h.wf
  induction hr with
  | done _ hp => exact .done _ hp
  | step s mid h1 _ ih =>
    rcases h.step h1 with h2 | h2
    · exact ih _ h2
    · exact .step _ _ h2 ih

/-- At the program's exit the file's process exits, with `x0` as its status. -/
theorem Holds.exits (h : Holds f q lab pos) {p : Proc} (hx : letI := h.wf; AtExit q p) :
    Exits f p (p.m.data.regs.X0.toNat % 256) := by
  letI := h.wf
  obtain ⟨next, i, hi, hv, _, h8⟩ := hx
  rw [show q.toExecutable.addrOf i = _ from h.addr (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi).1)] at hv
  exact ⟨by rw [hv]; exact (svc_at h hi).1, h8, rfl⟩

end

end X86Arm.Bytes
