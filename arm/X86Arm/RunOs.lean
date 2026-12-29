import X86Arm.Joined
import X86Arm.System
import Doppio.Start.OsFacts

/-!
# Runs with system calls

`Program.lean` follows runs of Kraken's step. Here a run may call the operating system: the x86-64 process of the
release (`ConLecheX86.Start.sysStep`), where the call of a routine of `os.s` is one step. `runs_os` follows the process
in both placements to AArch64, where the call of a routine is one step too (`blockStep`). `Routine.lean` puts the
routines' instructions in the place of that step.
-/

namespace X86Arm

open Kraken (Directive Program Layout WellFormedLayout Sized Label Labels label! ZeroSizePrefix)
open Kraken.X64 (Host)
open ConLecheX86.Start (OsCall Input kernel sysStep osCall entry back RetAddr kernel_mono)

/-! ## The contract -/

/-- The contract sees six registers and the memory. -/
theorem kernel_congr {image : Nat → Prop} {c : OsCall} {t t' : XData} {input : Option Input} {k}
    (h1 : t.regs.rdi = t'.regs.rdi) (h2 : t.regs.rsi = t'.regs.rsi) (h3 : t.regs.rdx = t'.regs.rdx)
    (h4 : t.regs.r10 = t'.regs.r10) (h5 : t.regs.r9 = t'.regs.r9) (h6 : t.dmem = t'.dmem)
    (hk : kernel image c t input k) : kernel image c t' input k := by
  unfold kernel at hk ⊢
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6]
  exact hk

theorem hasAt_unique {m : DataMem} {a : BitVec 64} {u v : List UInt8} (hu : ConLecheX86.Start.CStr m a u)
    (hv : ConLecheX86.Start.CStr m a v) : u = v := by
  have key : ∀ {u v : List UInt8}, ConLecheX86.Start.CStr m a u → ConLecheX86.Start.CStr m a v →
      ¬ u.length < v.length := by
    intro u v hu hv hlt
    have a1 := hu.1 u.length (by simp)
    have a2 := hv.1 u.length (by simp; omega)
    rw [a1] at a2
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton,
      List.getElem_append_left hlt, Option.some.injEq] at a2
    exact hv.2.1 (a2 ▸ List.getElem_mem hlt)
  have hl : u.length = v.length := by have := key hu hv; have := key hv hu; omega
  refine List.ext_getElem hl fun i i1 i2 => ?_
  have a1 := hu.1 i (by simp; omega)
  have a2 := hv.1 i (by simp; omega)
  rw [a1] at a2
  simpa [List.getElem_append_left i1, List.getElem_append_left i2] using a2

/-- What holds of every outcome by itself holds of every outcome together. -/
theorem kernel_and {image : Nat → Prop} {c : OsCall} {t : XData} {input : Option Input} {k k' : _ → _ → _ → Prop}
    (h : kernel image c t input k) (h' : kernel image c t input k') :
    kernel image c t input fun r m i => k r m i ∧ k' r m i := by
  cases c with
  | openat =>
    obtain ⟨h0, h1, h2, n, h3, h4, h5⟩ := h
    obtain ⟨_, _, _, n', h3', h4', h5'⟩ := h'
    obtain rfl := hasAt_unique h3 h3'
    exact ⟨h0, h1, h2, n, h3, fun r hr => ⟨h4 r hr, h4' r hr⟩, fun r hr => ⟨h5 r hr, h5' r hr⟩⟩
  | read =>
    obtain ⟨f, h1, h2, h3, h4, h5⟩ := h
    obtain ⟨f', h1', _, _, _, h5'⟩ := h'
    obtain rfl := Option.some.inj (h1.symm.trans h1')
    exact ⟨f, h1, h2, h3, h4, fun mem hm => ⟨fun r hr => ⟨(h5 mem hm).1 r hr, (h5' mem hm).1 r hr⟩,
      fun bs hl hb => ⟨(h5 mem hm).2 bs hl hb, (h5' mem hm).2 bs hl hb⟩⟩⟩
  | mmap =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    obtain ⟨_, _, _, _, h5', h6'⟩ := h'
    exact ⟨h1, h2, h3, h4, fun r hr => ⟨h5 r hr, h5' r hr⟩, fun p hp => ⟨h6 p hp, h6' p hp⟩⟩
  | madvise =>
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact .inl ⟨h1, fun r => ⟨h2 r, h2' r⟩⟩
    · exact absurd (h1.symm.trans h1') (by decide)
    · exact absurd (h1.symm.trans h1') (by decide)
    · exact .inr ⟨h1, fun r mem hm => ⟨h2 r mem hm, h2' r mem hm⟩⟩
  | write => exact fun r => ⟨h r, h' r⟩
  | exit => exact h.elim

/-! ## The step on AArch64 -/

/-- The registers that a routine of `os.s` keeps, the answer and the stack pointer: `t'` after a call at `t`. -/
def Kept (t : AData) (res : BitVec 64) (t' : AData) : Prop :=
  ∀ r : Kraken.X64.Reg64, r ≠ .rcx → r ≠ .r11 → (abs t').reg (gpr r) =
    if r = .rax then res else if r = .rsp then (abs t).reg (gpr r) + 8 else (abs t).reg (gpr r)

/-- **The call of a routine, as one step**: the contract, then the return to the address at the stack pointer. -/
def blockCall (image : Nat → Prop) (c : OsCall) (p : Proc) (post : Proc → Prop) : Prop :=
  kernel image c (view p.m.data) p.input fun res mem input =>
    ∃ ra : Int64, RetAddr { view p.m.data with dmem := mem } ra ∧
      ∀ t', t'.dmem = mem → Kept p.m.data res t' → post ⟨⟨t', ra⟩, input⟩

/-- **A step of the process with the routines as blocks.** -/
def blockStep (q : AProg) [Layout q] (image : Nat → Prop) (p : Proc) (post : Proc → Prop) : Prop :=
  (∃ c : OsCall, p.m.pc = @Labels.label! q.toExecutable.labels c.name ∧ blockCall image c p post) ∨
  stepA (fun _ => True) (fun _ => True) (ExecIn q) q.toExecutable p.m fun m => post ⟨m, p.input⟩

theorem blockCall_mono {image c p} {post post' : Proc → Prop} (h : ∀ p, post p → post' p)
    (hk : blockCall image c p post) : blockCall image c p post' :=
  kernel_mono (fun _ _ _ ⟨ra, h1, h2⟩ => ⟨ra, h1, fun t' h3 h4 => h _ (h2 t' h3 h4)⟩) hk

theorem allP_mono {Data : Type} {Rd Wr : Nat → Prop} {Ex Ex' : Std.Rco Int64 → Prop}
    {post post' : Kraken.MachineState Data → Prop} (he : ∀ x, Ex x → Ex' x) (hp : ∀ s, post s → post' s) :
    ∀ {e : Kraken.Effects Data}, AllP Rd Wr Ex post e → AllP Rd Wr Ex' post' e
  | .done _, h => hp _ h
  | @Kraken.Effects.undefined _ _ _ cont, h => fun v => allP_mono he hp (e := cont v) (h v)
  | .require_read_access _ _, h => ⟨h.1, allP_mono he hp h.2⟩
  | .require_write_access _ _, h => ⟨h.1, allP_mono he hp h.2⟩
  | .require_exec_access _ _, h => ⟨he _ h.1, allP_mono he hp h.2⟩
  | .unimplemented _, h => h.elim
  | .gp_unaligned .., h => h.elim
  | .divide_error, h => h.elim
  | .unaligned_sp .., h => h.elim
  | .nonmem_load .., h => h.elim
  | .nonmem_store .., h => h.elim
  | .nonmem_rmw .., h => h.elim

theorem all_allP {post} : ∀ {e : Kraken.X64.Effects}, e.All post →
    AllP (fun _ => True) (fun _ => True) (fun _ => True) post e
  | .done _, h => h
  | @Kraken.Effects.undefined _ _ _ cont, h => fun v => all_allP (e := cont v) (h v)
  | .require_read_access _ cont, h => ⟨fun _ _ _ => trivial, all_allP (e := cont ()) h⟩
  | .require_write_access _ cont, h => ⟨fun _ _ _ => trivial, all_allP (e := cont ()) h⟩
  | .require_exec_access _ cont, h => ⟨trivial, all_allP (e := cont ()) h⟩
  | .unimplemented _, h => h.elim
  | .gp_unaligned .., h => h.elim
  | .divide_error, h => h.elim
  | .unaligned_sp .., h => h.elim
  | .nonmem_load .., h => h.elim
  | .nonmem_store .., h => h.elim
  | .nonmem_rmw .., h => h.elim

section
variable {L : LabelLive} {p : List (Live × XDir)} {bs : List (List ADir)}
variable [l : WellFormedLayout (Instr := AInstr) (Const := Kraken.AArch64.ConstExpr) bs.flatten]
variable {image : Nat → Prop}

/-- A run of Kraken's step is a run of the process. -/
theorem run_block {input : Option Input} {post : Proc → Prop} {m : Kraken.AArch64.MachineState}
    (h : RunA (fun _ => True) (fun _ => True) bs (fun m => Eventually (blockStep (arm bs) image) post ⟨m, input⟩) m) :
    Eventually (blockStep (arm bs) image) post ⟨m, input⟩ := by
  induction h with
  | done _ h => exact h
  | step s mid h1 _ ih =>
    refine .step _ (fun p' => mid p'.m ∧ p'.input = input) (.inr ?_) fun p' hp' => ?_
    · exact allP_mono (fun _ h => h) (fun _ h => ⟨h, rfl⟩) h1
    · obtain ⟨m', i'⟩ := p'
      obtain ⟨h2, rfl⟩ := hp'
      exact ih _ h2

/-- From an address where no directive and no routine starts, the process gets nowhere. -/
theorem stuck_os [Host] {v : Int64} {s : XData} {input} {post : ConLecheX86.Start.Proc → Prop}
    (h : ZeroSizePrefix (Host.exe.directivesAtAddress v) []) (hn : ∀ c, v ≠ entry c)
    (hs : Eventually (sysStep image) post ⟨⟨s, v⟩, input⟩) : post ⟨⟨s, v⟩, input⟩ := by
  generalize hx : (⟨⟨s, v⟩, input⟩ : ConLecheX86.Start.Proc) = x at hs
  induction hs with
  | done _ h => exact h
  | step y mid hm _ ih =>
    subst hx
    rcases hm with ⟨c, h1, _⟩ | ⟨_, h1⟩
    · exact absurd h1 (hn c)
    · exact ih _ (stepX_stuck (Rd := fun _ => True) (Wr := fun _ => True) (Ex := fun _ => True) h (all_allP h1)) rfl

/-- **No address with a live flag is the address of a routine.** -/
theorem live_not_label (h4 : Four bs.flatten) (h : trBlocks L p = some bs) (h0 : headLive p = .none) {n : Label}
    (hn : L n = some .none) (hm : n ∈ Program.labels (prog p)) {k : Nat} (hk : k ≤ p.length)
    (hf : liveAt p k ≠ .none) {c : Nat} (hc : c = 1 ∨ c = 2) :
    ax p bs c k ≠ (letI := placeWf h4 h h0 c (by omega); @Labels.label! (prog p).toExecutable.labels n) := by
  obtain ⟨j, hj⟩ := labels_get hm
  obtain ⟨f, hp⟩ := prog_get hj
  have hlt := (List.getElem?_eq_some_iff.mp hp).1
  have hlj : liveAt p j = .none := by
    obtain ⟨b, hb, ht⟩ := (trBlocks_get h).2 j _ _ hp
    simp only [trDir, hn] at ht
    split at ht
    · rename_i h1; rw [liveAt_get hp]; exact (Option.some.inj h1.1).symm
    · cases ht
  rw [(letI := placeWf h4 h h0 c (by omega); label_addr (prog p) hj), ax_eq h4 h h0 (by omega) (Nat.le_of_lt hlt)]
  intro e
  have e := ax_inj h4 h h0 (by omega) (by omega) hk (Nat.le_of_lt hlt) e
  have g := gap h4 h (k := k) (j := j) hf (Nat.le_of_lt hlt)
  unfold pos shift at e
  simp only [hf, hlj, ite_true, ite_false] at e
  omega

/-- **States that belong together**, with the end of one of the two runs. -/
def MatchOs (p : List (Live × XDir)) (bs : List (List ADir))
    [WellFormedLayout (Instr := AInstr) (Const := Kraken.AArch64.ConstExpr) bs.flatten]
    (post1 post2 : ConLecheX86.Start.Proc → Prop) (t : Proc) : Prop :=
  ∃ g s v1 v2, At p bs g v1 v2 t.m.pc ∧ Rel g s (abs t.m.data) ∧
    (post1 ⟨⟨s, v1⟩, t.input⟩ ∨ post2 ⟨⟨s, v2⟩, t.input⟩)

theorem rel_back {g : Live} {s : XData} {t t' : AData} {res : BitVec 64} {mem : DataMem} (hr : Rel g s (abs t))
    (hm : t'.dmem = mem) (hk : Kept t res t') :
    Rel .none (back s res mem (.ofBitVec ((abs t').reg .X1)) (.ofBitVec ((abs t').reg .X11)) s.status s.zmms)
      (abs t') := by
  refine ⟨fun r => ?_, hm, frel_none _ _⟩
  have e := hr.reg r
  by_cases h1 : r = .rcx
  · subst h1; rfl
  by_cases h2 : r = .r11
  · subst h2; rfl
  rw [hk r h1 h2]
  cases r <;> simp_all [back, Kraken.X64.Reg64s.get64]

/-- **The runs of the process.** -/
theorem runs_os (h4 : Four bs.flatten) (h : trBlocks L p = some bs) (h0 : headLive p = .none)
    (hL : ∀ c : OsCall, L c.name = some .none) (hos : ∀ c : OsCall, c.name ∈ Program.labels (prog p))
    {post1 post2 : ConLecheX86.Start.Proc → Prop} {x : ConLecheX86.Start.Proc}
    (r1 : Eventually (@sysStep (host h4 h h0 1 (by omega)) image) post1 x)
    {v2 v3 : Int64} (r2 : Eventually (@sysStep (host h4 h h0 2 (by omega)) image) post2 ⟨⟨x.m.data, v2⟩, x.input⟩)
    {g : Live} {t : AData} (ha : At p bs g x.m.pc v2 v3) (hr : Rel g x.m.data (abs t)) :
    Eventually (blockStep (arm bs) image) (MatchOs p bs post1 post2) ⟨⟨t, v3⟩, x.input⟩ := by
  have ent (c : OsCall) := LabAt.clean (fun n f hn => label_at h4 h h0 hn) (hL c)
  induction r1 generalizing v2 v3 g t with
  | done x hp => exact .done _ ⟨g, x.m.data, x.m.pc, v2, ha, hr, .inl hp⟩
  | step x mid1 h1 h1' ih =>
    have r2' := r2
    cases r2 with
    | done _ hp => exact .done _ ⟨g, x.m.data, x.m.pc, v2, ha, hr, .inr hp⟩
    | step _ mid2 h2 h2' =>
      by_cases hc : ∃ c, x.m.pc = @entry (host h4 h h0 1 (by omega)) c ∨ v2 = @entry (host h4 h h0 2 (by omega)) c
      · obtain ⟨c, hc⟩ := hc
        have hf : g = .none := by
          generalize hv : x.m.pc = v1 at ha hc
          cases ha with
          | any => rfl
          | dir k hk =>
            refine Classical.byContradiction fun hf => ?_
            rcases hc with hc | hc
            · exact live_not_label h4 h h0 (hL c) (hos c) hk hf (.inl rfl) hc
            · exact live_not_label h4 h h0 (hL c) (hos c) hk hf (.inr rfl) hc
        subst hf
        obtain ⟨e1, e2⟩ := ha.clean
        have a1 : x.m.pc = @entry (host h4 h h0 1 (by omega)) c := by
          rcases hc with hc | hc
          · exact hc
          · rw [e1, ← e2, hc]; exact (ent c).2.trans (ent c).1.symm
        have a2 : v2 = @entry (host h4 h h0 2 (by omega)) c := by
          rw [e2, ← e1, a1]; exact (ent c).1.trans (ent c).2.symm
        obtain ⟨c1, _, g1, h1⟩ := h1.resolve_right fun g => g.1 c a1
        obtain ⟨c2, _, g2, h2⟩ := h2.resolve_right fun g => g.1 c a2
        obtain rfl := g1 c a1
        obtain rfl := g2 c a2
        obtain ⟨w1, w2⟩ := view_of_rel hr
        refine .step _ (Eventually (blockStep (arm bs) image) (MatchOs p bs post1 post2))
          (.inl ⟨c, by rw [← e1, a1]; exact (ent c).1, ?_⟩) fun _ h => h
        refine kernel_congr (t := x.m.data) ?_ ?_ ?_ ?_ ?_ w2.symm (kernel_mono ?_ (kernel_and h1 h2)) <;>
          try (rw [w1])
        rintro res mem input ⟨⟨ra, hra, p1⟩, ⟨ra', hra', p2⟩⟩
        obtain rfl : ra' = ra := by
          obtain ⟨u, u1, u2⟩ := hra
          obtain ⟨u', u1', u2'⟩ := hra'
          obtain rfl := Option.some.inj (u1.symm.trans u1')
          exact u2'.trans u2.symm
        refine ⟨ra', by rw [show view t = { view t with regs := x.m.data.regs } by rw [← w1]]; exact hra, ?_⟩
        intro t' hm hk
        have hb := rel_back hr hm hk
        exact ih ⟨⟨_, ra'⟩, input⟩ (p1 _ _ _ _) (h2' ⟨⟨_, ra'⟩, input⟩ (p2 _ _ _ _)) (.any _) hb
      · have n1 : ∀ c, x.m.pc ≠ @entry (host h4 h h0 1 (by omega)) c := fun c e => hc ⟨c, .inl e⟩
        have n2 : ∀ c, v2 ≠ @entry (host h4 h h0 2 (by omega)) c := fun c e => hc ⟨c, .inr e⟩
        rcases h1 with ⟨c1, e, _⟩ | ⟨_, h1⟩
        · exact absurd e (n1 c1)
        rcases h2 with ⟨c2, e, _⟩ | ⟨_, h2⟩
        · exact absurd e (n2 c2)
        obtain ⟨⟨s, v1⟩, input⟩ := x
        rcases step_next h4 h h0 (s := s) (v1 := v1) (all_allP h1) (all_allP h2) ha hr with hs | hs |
          ⟨g', s', t', w1, w2, w3, b1, b2, b3, b4, b5⟩
        · exact .done _ ⟨g, s, v1, v2, ha, hr, .inl
            (@stuck_os image (host h4 h h0 1 (by omega)) _ _ _ _ hs n1 (.step _ _ (.inr ⟨n1, h1⟩) h1'))⟩
        · exact .done _ ⟨g, s, v1, v2, ha, hr, .inr
            (@stuck_os image (host h4 h h0 2 (by omega)) _ _ _ _ hs n2 r2')⟩
        · refine run_block (b5 _ (.done _ ?_))
          exact ih ⟨⟨s', w1⟩, input⟩ b3 (h2' ⟨⟨s', w2⟩, input⟩ b4) b1 b2

end

end X86Arm
