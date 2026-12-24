module

public import Doppio.Start.Setup
import all Doppio.Start.Text
import Kraken.Tactics
import Kraken.X64.Sep

open Kraken.X64

/-!
# The two calls of the checker

* `ready_run` (126): from the state `Ready` the call of `cl_parse`; when it answers PARSED (4), the memory for
  the input is given back (`os_madvise` with the advice 4), and `after_give_run` (141) and `fold_run`
  (143) make the call of `cl_fold` with the same arguments and the work region as `cl_parse` left it. At each of
  the two calls the conditions of the premise `Strong.TwoCalls` are shown to hold.
* Between the two calls the state is `Folding`: nothing is said of the input's bytes any more, because the second call
  is not handed them.
-/

public section

namespace ConLecheX86.Start

open Kraken (WellFormedLayout Labels)
open ConLecheX86.Text ConLecheX86.Check
open Std Std.ExtHashMap

variable (rest : Program) [L : WellFormedLayout (Start.code ++ rest)] (image : Nat → Prop)
  (isFile : ZeroMeans)

/-- A run of the checked step of the program, continued from its end states, is a run of the process. -/
theorem sys_of_checked (E : @OsEntries (host rest)) {Rd Wr : Nat → Prop} {Ex : Std.Rco Int64 → Prop}
    {Q : MachineState → Prop} {s : MachineState} {inp : Option Input} {post : Proc → Prop}
    (h : Eventually (V2.step1P Rd Wr Ex (@Host.exe (host rest))) Q s)
    (hQ : ∀ m, Q m → Eventually (@sysStep (host rest) image) post ⟨m, inp⟩) :
    Eventually (@sysStep (host rest) image) post ⟨s, inp⟩ :=
  @sys_of_step1 (host rest) image E _ _ _ _ (eventually_step1_of_checked h) hQ

open X86WP.Heap in
/-- **The state between the two calls and at the second** (133 to 149): the stack and the tables
(`Frame`); `rbx`, `rbp` the input's address and length; `r12`, `r13` the work region, which holds the bytes `w`
that the first call left and is apart from the eight bytes below `rsp`, from the text's image and from the program's
own image. Nothing is said of the input's bytes: the second call is not handed them. -/
structure Folding (himg : Heap) (b : ByteArray) (w : List (BitVec 8)) (d : MachineData) : Prop
    extends Frame image himg d where
  inLen : d.regs.rbp.toNat = b.size
  inOk : d.regs.rbx.toBitVec.toNat + b.size ≤ 2 ^ 64
  wlen : w.length = d.regs.r13.toNat
  work : (rwBlock d.regs.r12.toBitVec w).KMatches d.dmem
  workOk : d.regs.r12.toBitVec.toNat + d.regs.r13.toNat ≤ 2 ^ 64
  workStack : ∀ x : BitVec 64, (x - d.regs.r12.toBitVec).toNat < d.regs.r13.toNat →
    ¬ (x - (d.regs.rsp.toBitVec - 8#64)).toNat < 8
  workTables : ∀ x : BitVec 64, (x - d.regs.r12.toBitVec).toNat < d.regs.r13.toNat → himg.phys x = none
  workApart : ∀ x : BitVec 64, (x - d.regs.r12.toBitVec).toNat < d.regs.r13.toNat → ¬ image x.toNat

/-- The state's flags and vector registers do not matter. -/
theorem Folding.congr {himg : X86WP.Heap.Heap} {b : ByteArray} {w : List (BitVec 8)} {d d' : MachineData}
    (h : Folding image himg b w d) (hdf : d'.df = d.df) (hregs : d'.regs = d.regs) (hmem : d'.dmem = d.dmem) :
    Folding image himg b w d' := by
  obtain ⟨r, z, st, f, m⟩ := d
  obtain ⟨r', z', st', f', m'⟩ := d'
  dsimp only at hdf hregs hmem
  subst hdf hregs hmem
  exact ⟨⟨h.df, h.aligned, h.cell, h.cellApart, h.tablesIn, h.tablesOff⟩, h.inLen, h.inOk, h.wlen, h.work,
    h.workOk, h.workStack, h.workTables, h.workApart⟩

/-- **After the input's pages were given back** (`os_madvise` with the advice 4 over `n` bytes at `rbx`, a range
apart from the text's image and from the work region): the state is as before. -/
theorem Folding.given {himg : X86WP.Heap.Heap} {b : ByteArray} {w : List (BitVec 8)} {d d' : MachineData}
    {v : Int} {n : Nat} (h : Folding image himg b w d) (hdf : d'.df = d.df)
    (hregs : d'.regs.rsp.toBitVec = d.regs.rsp.toBitVec ∧ d'.regs.rbx = d.regs.rbx ∧ d'.regs.rbp = d.regs.rbp ∧
      d'.regs.r12 = d.regs.r12 ∧ d'.regs.r13 = d.regs.r13)
    (hg : ChangedIn (Mem.storeInt d.dmem (d.regs.rsp.toBitVec - 8#64) 8 v) d.regs.rbx.toBitVec n d'.dmem)
    (htab : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < n → himg.phys x = none)
    (hwork : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < n →
      ¬ (x - d.regs.r12.toBitVec).toNat < d.regs.r13.toNat) :
    Folding image himg b w d' := by
  obtain ⟨hsp, hbx, hbp, h12, h13⟩ := hregs
  have hmem : ∀ x : BitVec 64, ¬ (x - d.regs.rbx.toBitVec).toNat < n →
      ¬ (x - (d.regs.rsp.toBitVec - 8#64)).toNat < 8 → d'.dmem[x]? = d.dmem[x]? :=
    fun x h1 h2 => (hg.2 x h1).trans (getElem?_storeInt_out (by omega) h2)
  refine ⟨⟨hdf.trans h.df, hsp ▸ h.aligned, ?_, ?_, ?_, ?_⟩, hbp ▸ h.inLen, hbx ▸ h.inOk, h13 ▸ h.wlen, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hsp]
    exact fun i hi => (hg.1 _).mpr (mem_storeInt (h.cell i hi))
  · rw [hsp]
    exact h.cellApart
  · refine kmatches_agree h.tablesIn fun x c hc => hmem x (fun hx => ?_) fun hx => ?_
    · rw [htab x hx] at hc
      cases hc
    · rw [h.tablesOff x hx] at hc
      cases hc
  · rw [hsp]
    exact h.tablesOff
  · rw [h12]
    refine kmatches_agree h.work fun x c hc => ?_
    obtain ⟨hi, -⟩ := block_some hc
    rw [h.wlen] at hi
    exact hmem x (fun hx => hwork x hx hi) (h.workStack x hi)
  · rw [h12, h13]
    exact h.workOk
  · rw [h12, h13, hsp]
    exact h.workStack
  · rw [h12, h13]
    exact h.workTables
  · rw [h12, h13]
    exact h.workApart

#guard_msgs (drop info) in
open X86WP.Heap in
/-- 143: the call of `cl_fold`, then the answer. -/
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
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 143⟩, some f⟩ := by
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
      ((Start.code ++ rest).toExecutable.addrOf 150) _ hP hfo.wlen ⟨?_, hfo.df, ?_⟩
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

#guard_msgs (drop info) in
/-- 141: after the `os_madvise` that gives the input's pages back. A failure: the failure line. Else
`fold_run`. -/
theorem after_give_run (E : @OsEntries (host rest)) {code ro : Program} {k0 k1 : Nat}
    (himage : ∀ x : Nat, @V2.CodeSet (host rest) code k0 x → image x)
    {P : Strong.CallArgs → List (BitVec 8) → Prop}
    (hfold : @Strong.FoldStepAt (host rest) P (@Strong.FoldConcl (fun a c => c = ACCEPT → isFile.good a.b) code ro (host rest)) code ro
      k0 k1)
    (d : MachineData) (f : Input) (hend : f.ended = true) (hname : isFile f.name) (himg : X86WP.Heap.Heap) (w : List (BitVec 8))
    (hI : (@textImage (host rest) code ro k0 k1).holds himg)
    (hP : P ⟨d.regs.rbx.toBitVec, f.bytes, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ w)
    (hfo : Folding image himg f.bytes w d) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 141⟩, some f⟩ := by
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
    exact .done _ (die_no_give_back rest image isFile E _ _ hfo.cell)
  · simp only [hvt, hneg, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (fold_run rest image isFile E himage hfold _ f hend hname himg w hI hP (hfo.congr image rfl rfl rfl))

#guard_msgs (drop info) in
open X86WP.Heap in
/-- 126: the state is `Ready`: the call of `cl_parse`. Its answer 0: the failure line. Another answer than 4:
that answer. The answer 4: the memory for the input is given back, then `after_give_run`. -/
theorem ready_run (E : @OsEntries (host rest)) {code ro : Program} {k0 k1 : Nat}
    (hcode : @Code (host rest) code k0) (hro : @Code (host rest) ro k1)
    (himage : ∀ x : Nat, @V2.CodeSet (host rest) code k0 x → image x)
    (htwo : Strong.TwoStepG (fun a c => c = ACCEPT → isFile.good a.b) code ro) (h64 : System.Platform.numBits = 64) (himg : X86WP.Heap.Heap)
    (hI : (@textImage (host rest) code ro k0 k1).holds himg) : Goes rest image isFile himg := by
  intro d f hend hname hr
  letI : Host := host rest
  obtain ⟨P, hparse, hfold⟩ := htwo h64 k0 k1 hcode hro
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
      ((Start.code ++ rest).toExecutable.addrOf 133) _ ⟨?_, hr.df, ?_⟩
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
    obtain ⟨ebx, ebp, e12, e13, -, -⟩ := hret.2.2.1
    have ebx' : s.regs.rbx = d.regs.rbx := ebx
    have ebp' : s.regs.rbp = d.regs.rbp := ebp
    have e12' : s.regs.r12 = d.regs.r12 := e12
    have e13' : s.regs.r13 = d.regs.r13 := e13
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
      exact .done _ (die_parse_accept rest image isFile E _ _ hfo.cell)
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
            ((Start.code ++ rest).toExecutable.addrOf 141).toBitVec.toInt) s.regs.rbx.toBitVec
            (pageUp s.regs.r13.toNat) mem := hg0
        have hg := (pageUp_whole (show s.regs.r13.toNat % 4096 = 0 by rw [e13']; exact hr.whole)) ▸ hgp
        have hcellOut : ∀ i, i < 8 →
            ¬ (s.regs.rsp.toBitVec - 8#64 + BitVec.ofNat 64 i - s.regs.rbx.toBitVec).toNat < s.regs.r13.toNat := by
          intro i hi hx
          rw [e13', ebx', ersp] at hx
          exact hr.stack _ hx (by rw [sub_add_ofNat (by omega)]; exact hi)
        refine ⟨(Start.code ++ rest).toExecutable.addrOf 141,
          retAddr_agree _ hfo.cell (fun i hi => hg.2 _ (hcellOut i hi)), ?_⟩
        intro rcx r11 fl z
        refine after_give_run rest image isFile E himage hfold _ f hend hname himg w hI hPw'
          (hfo.given image (n := s.regs.r13.toNat)
            (v := ((Start.code ++ rest).toExecutable.addrOf 141).toBitVec.toInt) rfl
            ⟨BitVec.sub_add_cancel _ _, rfl, rfl, rfl, rfl⟩ hg ?_ ?_)
        · rw [ebx', e13']
          exact hr.tables
        · rw [ebx', e12', e13']
          exact hr.workIn
      · have hz4 : (!(vc == BitVec.zero 64)) = true := by
          rw [hvc, Bool.not_eq_true', beq_eq_false_iff_ne]
          intro he
          apply h4eq
          have he' : s.regs.rax.toBitVec - 4#64 = 0#64 := he
          bv_omega
        simp only [hz4, ↓reduceIte]
        exact .done _ (answer_run rest image isFile E _ _ hfo.cell fun hn => absurd (h0 (BitVec.eq_of_toNat_eq hn)) id)

end ConLecheX86.Start
