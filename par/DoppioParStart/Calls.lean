import DoppioParStart.Setup
import DoppioParStart.Child
import Doppio.Start.Calls
import Kraken.Tactics
import Kraken.X64.Sep

/-!
# The start code calls `cl_parse`, and `cl_fold` for the whole list

The release's `Doppio/Start/Calls.lean` for the start code of `doppio-par`.

* `ready_run` (150): the call of the release's `cl_parse`. Every run ends (an answer 1 to 3, or a failure), or comes to 167 in the
  state `Shared`, from which the workers are started (`Parsed4`): `cl_parse` answered 4, and the input's pages were given back.
* `fold_run` (174): without children: the call of the release's `cl_fold`, which checks the whole list, and its answer.

What the two routines do is assumed here, in the words of the release's statement about its two calls (`Strong.ParseStepAt`,
`Strong.FoldStepAt`).
-/

open Kraken.X64

namespace Doppio.Par.Fork

open Kraken (WellFormedLayout Labels)
open ConLecheX86.Check ConLecheX86.Start
open Std Std.ExtHashMap

variable (rest : Program) [L : WellFormedLayout (Text.Start.code ++ rest)] (image : Nat → Prop)
  (isFile : ZeroMeans)

/-- **Where the part with `cl_parse` ends**: at the end of the run, or behind the call (167) in the state `Shared`, with an input that
was read to its end and has at most 2^63 bytes, the work region as `cl_parse` left it (`P`), and 1 to 16 jobs. -/
def Parsed4 (himg : X86WP.Heap.Heap) (P : Strong.CallArgs → List (BitVec 8) → Prop) (q : Proc) : Prop :=
  @Ended (host rest) isFile q ∨
    (q.m.pc = (Text.Start.code ++ rest).toExecutable.addrOf 167 ∧ ∃ (f : Input) (w : List (BitVec 8)),
      q.input = some f ∧ f.ended = true ∧ isFile f.name ∧ Shared image himg f.bytes w q.m.data ∧
      P ⟨q.m.data.regs.rbx.toBitVec, f.bytes, q.m.data.regs.r12.toBitVec, q.m.data.regs.r13.toNat⟩ w ∧ Jobs q.m.data ∧
      f.bytes.size ≤ 2 ^ 63)

/-- A run that ends is a run that comes there. -/
theorem parsed4_die {himg : X86WP.Heap.Heap} {P : Strong.CallArgs → List (BitVec 8) → Prop} {p : Proc}
    (h : Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile) p) :
    Eventually (@sysStep (host rest) image) (Parsed4 rest image isFile himg P) p :=
  eventually_weaken _ _ _ _ (fun _ h => Or.inl h) h

/-- **After the input's pages were given back** (`os_madvise` with the advice 4 over the memory for the input): the state is as before.
The pages stay mapped; what they hold does not matter. -/
theorem Shared.given {himg : X86WP.Heap.Heap} {b : ByteArray} {w : List (BitVec 8)} {d d' : MachineData}
    {v : Int} {n : Nat} (h : Shared image himg b w d) (hdf : d'.df = d.df)
    (hregs : d'.regs.rsp.toBitVec = d.regs.rsp.toBitVec ∧ d'.regs.rbx = d.regs.rbx ∧ d'.regs.rbp = d.regs.rbp ∧
      d'.regs.r12 = d.regs.r12 ∧ d'.regs.r13 = d.regs.r13)
    (hg : ChangedIn (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8 v) d.regs.rbx.toBitVec n d'.dmem)
    (hn : n = d.regs.r13.toNat := by rfl) :
    Shared image himg b w d' := by
  subst hn
  exact h.keeps image hdf hregs.1 hregs.2.1 hregs.2.2.1 hregs.2.2.2.1 hregs.2.2.2.2
    (fun x hx => (hg.1 x).mpr (mem_storeInt hx))
    fun x h1 h2 => (hg.2 x h2).trans (getElem?_storeInt_out (by omega) h1)

/-- A run of the checked step of the program, continued from its end states, is a run of the process. -/
theorem sys_of_checked (E : @OsEntries (host rest)) {Rd Wr : Nat → Prop} {Ex : Std.Rco Int64 → Prop}
    {Q : MachineState → Prop} {s : MachineState} {inp : Option Input} {post : Proc → Prop}
    (h : Eventually (V2.step1P Rd Wr Ex (@Host.exe (host rest))) Q s)
    (hQ : ∀ m, Q m → Eventually (@sysStep (host rest) image) post ⟨m, inp⟩) :
    Eventually (@sysStep (host rest) image) post ⟨s, inp⟩ :=
  @sys_of_step1 (host rest) image E _ _ _ _ (eventually_step1_of_checked h) hQ

#guard_msgs (drop info) in
/-- 165: after the `os_madvise` that gives the input's pages back. A failure: the failure line. Else
the state is `Shared`, and this part ends. -/
theorem after_give_run (E : @OsEntries (host rest))
    {P : Strong.CallArgs → List (BitVec 8) → Prop}
    (d : MachineData) (f : Input) (hend : f.ended = true) (hname : isFile f.name) (himg : X86WP.Heap.Heap) (w : List (BitVec 8))
    (hP : P ⟨d.regs.rbx.toBitVec, f.bytes, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ w)
    (hs : Shared image himg f.bytes w d) (hj : Jobs d) (hsz : f.bytes.size ≤ 2 ^ 63) :
    Eventually (@sysStep (host rest) image) (Parsed4 rest image isFile himg P)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 165⟩, some f⟩ := by
  apply sys_run rest image E
  sym =>
  kstep
  tactic =>
  rename_i vt _
  have hvt : vt = d.regs.rax.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  by_cases hneg : d.regs.rax.toBitVec.msb = true
  · simp only [hvt, hneg, ↓reduceIte]
    exact .done _ (parsed4_die rest image isFile (die_no_give_back rest image isFile E _ _ hs.cell))
  · simp only [hvt, hneg, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (.done _ (.inr ⟨rfl, f, w, rfl, hend, hname, hs.regs image rfl rfl rfl rfl rfl rfl rfl, hP, hj, hsz⟩))

#guard_msgs (drop info) in
open X86WP.Heap in
/-- 150: the state is `Ready`: the call of `cl_parse`. Its answer 0: the failure line. Another answer than 4:
that answer. The answer 4: the memory for the input is given back, then `after_give_run`. -/
theorem ready_run (E : @OsEntries (host rest)) {code ro : Program} {k0 k1 : Nat}
    (himage : ∀ x : Nat, @V2.CodeSet (host rest) code k0 x → image x)
    {P : Strong.CallArgs → List (BitVec 8) → Prop}
    (hparse : @Strong.ParseStepAt (host rest) (@Strong.ParseConcl P code ro (host rest)) code ro k0 k1) (himg : X86WP.Heap.Heap)
    (hI : (@textImage (host rest) code ro k0 k1).holds himg) (d : MachineData) (f : Input) (hb : Big d) (hend : f.ended = true)
    (hname : isFile f.name) (hr : Ready image himg f.bytes d) :
    Eventually (@sysStep (host rest) image) (Parsed4 rest image isFile himg P)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 150⟩, some f⟩ := by
  obtain ⟨bs, hl, hf⟩ := hr.cell.focus
  have hfits := hr.fits
  have hok := hr.ok
  apply sys_run rest image E
  sym =>
  kstep
  tactic =>
  refine .done _ ?_
  have hio : f.bytes.size ≤ 2 ^ 64 := by omega
  have hio' : d.regs.rbx.toBitVec.toNat + f.bytes.size ≤ 2 ^ 64 := by omega
  have hwo : d.regs.r13.toNat ≤ 2 ^ 64 := by omega
  have hin : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < f.bytes.size →
      (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat := fun x hx => Nat.lt_of_lt_of_le hx hfits
  refine sys_of_checked rest image E
    (hparse ⟨d.regs.rbx.toBitVec, f.bytes, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ X86WP.Heap.emp
      ((Text.Start.code ++ rest).toExecutable.addrOf 157) _ ⟨?_, hr.df, ?_⟩
      ⟨rfl, hr.inLen, rfl, rfl, hio', hr.workOk, Nat.zero_le _⟩ ?_) ?_
  · show (d.regs.rsp.toBitVec - 8#64).toNat % 16 = 8
    have := hr.aligned
    bv_omega
  · obtain ⟨h, hh, hkm, hcells⟩ := @satisfies_callPre (host rest) code ro k0 k1
      ⟨d.regs.rbx.toBitVec, f.bytes, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ himg d.dmem hI hr.tablesIn hr.bytes hr.work
      hio hwo (fun x hx => hr.workIn x (hin x hx)) (fun x hx => hr.tables x (hin x hx)) hr.workTables
    refine call_mem _ hr.cell (satisfies_without hh hkm fun x hx => ?_)
    apply Classical.byContradiction
    intro hne
    rcases hcells x hne with h1 | h2 | h3
    · exact hr.stack x (hin x h1) hx
    · exact hr.workStack x h2 hx
    · exact h3 (hr.tablesOff x hx)
  · intro x hx hcs
    have himg' := himage x hcs
    rcases hx with hw | hs
    · exact not_image_of_inBlock image hwo hr.workApart hw himg'
    · refine not_image_of_inBlock image (n := 8) (by omega) (fun y hy => hr.cellApart y ?_) hs himg'
      have e : d.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 STACK_ROOM = d.regs.rsp.toBitVec - 8#64 := by
        simp [STACK_ROOM]
      rw [← e]
      exact hy
  · rintro ⟨s, pc⟩ ⟨hpc, ⟨w, hwl, hret, hP⟩, hkept, h1, h4⟩
    dsimp only at hpc hwl hret hP hkept h1 h4
    subst hpc
    -- the state after the return, in the registers of the state before the call
    have ersp : s.regs.rsp.toBitVec = d.regs.rsp.toBitVec := by
      rw [hret.1]
      exact BitVec.sub_add_cancel _ _
    obtain ⟨ebx, ebp, e12, e13, -, e15⟩ := hret.2.2.1
    have ebx' : s.regs.rbx = d.regs.rbx := ebx
    have ebp' : s.regs.rbp = d.regs.rbp := ebp
    have e12' : s.regs.r12 = d.regs.r12 := e12
    have e13' : s.regs.r13 = d.regs.r13 := e13
    have e15' : s.regs.r15 = d.regs.r15 := e15
    obtain ⟨hwk, htab⟩ := @parse_ret_facts (host rest) code ro k0 k1 _ w himg _ _ s hI (by rw [hwl]; exact hwo) hret
    have hfo : Folding image himg f.bytes w s := by
      refine ⟨⟨hret.2.1, ersp ▸ hr.aligned, ?_, ?_, htab, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ersp]
        exact fun i hi => (hkept _).mpr (mem_storeInt (hr.cell i hi))
      · rw [ersp]
        exact hr.cellApart
      · rw [ersp]
        exact hr.tablesOff
      · rw [ebp']
        exact hr.inLen
      · rw [ebx']
        exact hio'
      · rw [e13']
        exact hwl
      · rw [e12']
        exact hwk
      · rw [e12', e13']
        exact hr.workOk
      · rw [e12', e13', ersp]
        exact hr.workStack
      · rw [e12', e13']
        exact hr.workTables
      · rw [e12', e13']
        exact hr.workApart
    have hsh : Shared image himg f.bytes w s := by
      refine ⟨hfo, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ebx', e13']
        exact hr.ok
      · rw [ebx', e13']
        exact fun x hx => (hkept _).mpr (mem_storeInt (hr.mapped x hx))
      · rw [ebx', e13', ersp]
        exact hr.stack
      · rw [ebx', e13']
        exact hr.tables
      · rw [ebx', e12', e13']
        exact hr.workIn
      · rw [e13']
        have := hb.1
        omega
    obtain ⟨bs', hl', hf'⟩ := hfo.cell.focus
    apply sys_run rest image E
    sym =>
    kstep
    tactic =>
    rename_i vt _
    have hvt : vt = s.regs.rax.toBitVec := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        BitVec.and_self]
    by_cases h0 : s.regs.rax.toBitVec = 0#64
    · have hz0 : (vt == BitVec.zero 64) = true := by
        rw [hvt, h0]
        rfl
      simp only [hz0, ↓reduceIte]
      exact .done _ (parsed4_die rest image isFile (die_parse_accept rest image isFile E _ _ hfo.cell))
    · have hz0 : (vt == BitVec.zero 64) = false := by
        rw [hvt]
        exact beq_eq_false_iff_ne.mpr h0
      simp only [hz0, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep
      tactic =>
      rename_i vc stc
      have hvc : vc = s.regs.rax.toBitVec - 4#64 := by
        simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      by_cases h4eq : s.regs.rax.toBitVec = 4#64
      · have hz4 : (!(vc == BitVec.zero 64)) = false := by
          rw [hvc, h4eq]
          rfl
        simp only [hz4, Bool.false_eq_true, ↓reduceIte]
        have hPw := hP h4eq
        have hPw' : P ⟨s.regs.rbx.toBitVec, f.bytes, s.regs.r12.toBitVec, s.regs.r13.toNat⟩ w := by
          rw [ebx', e12', e13']
          exact hPw
        sym =>
        kstep
        tactic =>
        refine .done _ ?_
        refine @sys_call (host rest) image E .madvise _ _ _ ?_
        refine Or.inr ⟨rfl, ?_⟩
        intro res mem hg0
        have hgp : ChangedIn (Mem.storeInt s.dmem (s.regs.rsp.toBitVec - 8#64) 8
            ((Text.Start.code ++ rest).toExecutable.addrOf 165).toBitVec.toInt) s.regs.rbx.toBitVec
            (pageUp s.regs.r13.toNat) mem := hg0
        have hg := (pageUp_whole (show s.regs.r13.toNat % 4096 = 0 by rw [e13']; exact hr.whole)) ▸ hgp
        have hcellOut : ∀ i, i < 8 →
            ¬ (s.regs.rsp.toBitVec - 8#64 + BitVec.ofNat 64 i - s.regs.rbx.toBitVec).toNat < s.regs.r13.toNat := by
          intro i hi hx
          rw [e13', ebx', ersp] at hx
          exact hr.stack _ hx (by rw [sub_add_ofNat (by omega)]; exact hi)
        refine ⟨(Text.Start.code ++ rest).toExecutable.addrOf 165,
          retAddr_agree _ hfo.cell (fun i hi => hg.2 _ (hcellOut i hi)), ?_⟩
        intro rcx r11 fl z
        refine after_give_run rest image isFile E _ f hend hname himg w hPw'
          (hsh.given image (n := s.regs.r13.toNat)
            (v := ((Text.Start.code ++ rest).toExecutable.addrOf 165).toBitVec.toInt) rfl
            ⟨BitVec.sub_add_cancel _ _, rfl, rfl, rfl, rfl⟩ hg) ?_ (by omega)
        show 1 ≤ s.regs.r15.toNat ∧ s.regs.r15.toNat ≤ 16
        rw [e15']
        exact hb.2
      · have hz4 : (!(vc == BitVec.zero 64)) = true := by
          rw [hvc, Bool.not_eq_true', beq_eq_false_iff_ne]
          intro he
          apply h4eq
          have he' : s.regs.rax.toBitVec - 4#64 = 0#64 := he
          bv_omega
        simp only [hz4, ↓reduceIte]
        exact .done _ (parsed4_die rest image isFile (answer_run rest image isFile E _ _ hfo.cell
          fun hn => absurd (h0 (BitVec.eq_of_toNat_eq hn)) id))

#guard_msgs (drop info) in
open X86WP.Heap in
/-- 174: the call of the release's `cl_fold` for the whole list, then the answer. -/
theorem fold_run (E : @OsEntries (host rest)) {code ro : Program} {k0 k1 : Nat}
    (himage : ∀ x : Nat, @V2.CodeSet (host rest) code k0 x → image x)
    {P : Strong.CallArgs → List (BitVec 8) → Prop}
    (hfold : @Strong.FoldStepAt (host rest) P (@Strong.FoldConcl (fun a c => c = ACCEPT → isFile.good a.b) code ro (host rest)) code ro
      k0 k1)
    (d : MachineData) (f : Input) (hend : f.ended = true) (hname : isFile f.name) (himg : X86WP.Heap.Heap) (w : List (BitVec 8))
    (hI : (@textImage (host rest) code ro k0 k1).holds himg)
    (hP : P ⟨d.regs.rbx.toBitVec, f.bytes, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ w)
    (hfo : Folding image himg f.bytes w d) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Text.Start.code ++ rest).toExecutable.addrOf 174⟩, some f⟩ := by
  obtain ⟨bs, hl, hf⟩ := hfo.cell.focus
  apply sys_run rest image E
  sym =>
  kstep
  tactic =>
  sym =>
  kstep
  tactic =>
  refine .done _ ?_
  have hwo : d.regs.r13.toNat ≤ 2 ^ 64 := by have := hfo.workOk; omega
  refine sys_of_checked rest image E
    (hfold ⟨d.regs.rbx.toBitVec, f.bytes, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ w X86WP.Heap.emp
      ((Text.Start.code ++ rest).toExecutable.addrOf 181) _ hP hfo.wlen ⟨?_, hfo.df, ?_⟩
      ⟨rfl, hfo.inLen, rfl, rfl, hfo.inOk, hfo.workOk, Nat.zero_le _⟩ ?_) ?_
  · show (d.regs.rsp.toBitVec - 8#64).toNat % 16 = 8
    have := hfo.aligned
    bv_omega
  · obtain ⟨h, hh, hkm, hcells⟩ := @satisfies_callPreFold (host rest) code ro k0 k1
      ⟨d.regs.rbx.toBitVec, f.bytes, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ w himg d.dmem hI hfo.tablesIn hfo.work
      hfo.wlen hwo hfo.workTables
    refine call_mem _ hfo.cell (satisfies_without hh hkm fun x hx => ?_)
    apply Classical.byContradiction
    intro hne
    rcases hcells x hne with h2 | h3
    · exact hfo.workStack x h2 hx
    · exact h3 (hfo.tablesOff x hx)
  · intro x hx hcs
    have himg' := himage x hcs
    rcases hx with hw | hs
    · exact not_image_of_inBlock image hwo hfo.workApart hw himg'
    · refine not_image_of_inBlock image (n := 8) (by omega) (fun y hy => hfo.cellApart y ?_) hs himg'
      have e : d.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 STACK_ROOM = d.regs.rsp.toBitVec - 8#64 := by
        simp [STACK_ROOM]
      rw [← e]
      exact hy
  · rintro ⟨s, pc⟩ ⟨hpc, hret, hkept, h4, hclaim⟩
    dsimp only at hpc
    subst hpc
    refine answer_run rest image isFile E s _ ?_ fun h0 => ⟨f, rfl, hend, hname, hclaim (BitVec.eq_of_toNat_eq h0)⟩
    rw [hret.1]
    show Cell s.dmem (d.regs.rsp.toBitVec - 8#64 + 8#64 - 8#64)
    rw [sub_add_sub]
    intro i hi
    exact (hkept _).mpr (mem_storeInt (hfo.cell i hi))

#print axioms ready_run
#print axioms fold_run

end Doppio.Par.Fork
