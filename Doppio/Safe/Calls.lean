module

public import Doppio.Start.Calls
public import Doppio.Safe.Setup
import all Doppio.Start.Text
import Doppio.Safe.Tactic
import Kraken.Tactics
import Kraken.X64.Sep

open Kraken.X64

@[expose] public section

namespace ConLecheX86.Start.Safe

open Kraken (WellFormedLayout Labels)
open ConLecheX86.Text ConLecheX86.Check
open Std Std.ExtHashMap
open Doppio (BlockIn)

variable (rest : Program) [L : WellFormedLayout (Start.code ++ rest)] (image Ow Ar Rd Wr : Nat → Prop)
  (M0 : DataMem) (isFile : ZeroMeans)

/-- A run of a call of the checker, continued from its end states, is a run of the checked process, when what the call
may read lies in `Rd` and what it may write lies in `Wr`. -/
theorem sysS_checked {image Ow Ar Rd Wr : Nat → Prop} (E : @OsEntries (host rest)) {Rd' Wr' : Nat → Prop}
    {Ex : Std.Rco Int64 → Prop} {Q : MachineState → Prop} {s : MachineState} {inp : Option Input}
    {post : Proc → Prop} (h : Eventually (V2.step1P Rd' Wr' Ex (@Host.exe (host rest))) Q s)
    (hR : ∀ x, Rd' x → Rd x) (hW : ∀ x, Wr' x → Wr x)
    (hQ : ∀ m, Q m → Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) post ⟨m, inp⟩) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) post ⟨s, inp⟩ :=
  @sysS_of_checked (host rest) image Ow Ar Rd Wr E Rd' Wr' Ex Q s inp post hR hW h hQ

/-- A block whose bytes lie in `S`, address by address. -/
theorem inBlock_in {S : Nat → Prop} {p : BitVec 64} {n : Nat} (hn : n ≤ 2 ^ 64)
    (h : ∀ x : BitVec 64, (x - p).toNat < n → S x.toNat) {x : Nat} (hx : V2.InBlock p n x) : S x := by
  obtain ⟨i, hi, rfl⟩ := hx
  have := h (p + BitVec.ofNat 64 i) (by rw [sub_add_ofNat (by omega)]; exact hi)
  rwa [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod] at this

/-- **What a call may write lies in `Wr`**: the work region is the process's own memory, and the 8 bytes of the
return address, at the stack pointer `t.regs.rsp` of the call, lie in `Wr`. -/
theorem writeSet_in {Ow Wr : Nat → Prop} (hOW : ∀ x, Ow x → Wr x) {a : Strong.CallArgs} {t : MachineData}
    (hwo : a.wlen ≤ 2 ^ 64) (hwk : ∀ x : BitVec 64, (x - a.work).toNat < a.wlen → Ow x.toNat)
    (hsl : BlockIn Wr t.regs.rsp.toBitVec 8) : ∀ x, Strong.WriteSet a t x → Wr x := by
  intro x hx
  rcases hx with hx | hx
  · exact hOW _ (inBlock_in hwo hwk hx)
  · have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 STACK_ROOM = t.regs.rsp.toBitVec := by simp [STACK_ROOM]
    rw [e] at hx
    exact inBlock_in (n := 8) (by omega) (BlockIn.lt hsl) hx

structure FoldingS (himg : X86WP.Heap.Heap) (b : ByteArray) (w : List (BitVec 8)) (d : MachineData) : Prop where
  fo : Folding image himg b w d
  inv : Inv Wr M0 d
  wk : ∀ x : BitVec 64, (x - d.regs.r12.toBitVec).toNat < d.regs.r13.toNat → Ow x.toNat

open X86WP.Heap in
/-- 143: the call of `cl_fold`, then the answer. -/
theorem fold_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) {code ro : Program}
    {k0 k1 : Nat}
    (himage : ∀ x : Nat, @V2.CodeSet (host rest) code k0 x → image x)
    (himgset : ∀ x : Nat, @V2.ImageSet (host rest) code ro k0 k1 x → image x)
    {P : Strong.CallArgs → List (BitVec 8) → Prop}
    (hfold : @Strong.FoldStepAt (host rest) P (@Strong.FoldConcl (fun a c => c = ACCEPT → isFile.good a.b) code ro (host rest)) code ro
      k0 k1)
    (d : MachineData) (f : Input) (hend : f.ended = true) (hname : isFile f.name) (himg : X86WP.Heap.Heap) (w : List (BitVec 8))
    (hI : (@textImage (host rest) code ro k0 k1).holds himg)
    (hP : P ⟨d.regs.rbx.toBitVec, f.bytes, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ w)
    (hS : FoldingS image Ow Wr M0 himg f.bytes w d) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 143⟩, some f⟩ := by
  have hfo := hS.fo
  have hw := hS.inv.slot
  obtain ⟨bs, hl, hf⟩ := hfo.cell.focus
  apply sysS_run rest E
  sym =>
  kstep
  tactic =>
  sym =>
  kstep
  tactic =>
  refine .done _ ?_
  have hwo : d.regs.r13.toNat ≤ 2 ^ 64 := by have := hfo.workOk; omega
  refine sysS_checked rest E
    (hfold ⟨d.regs.rbx.toBitVec, f.bytes, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ w X86WP.Heap.emp
      ((Start.code ++ rest).toExecutable.addrOf 150) _ hP hfo.wlen ⟨?_, hfo.df, ?_⟩
      ⟨rfl, hfo.inLen, rfl, rfl, hfo.inOk, hfo.workOk, Nat.zero_le _⟩ ?_) ?_ ?_ ?_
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
  ·
    intro x hx
    rcases hx with hx | hx
    · exact G.wr_rd _ (writeSet_in G.ow_wr hwo hS.wk hw x hx)
    · exact G.im_rd _ (himgset x hx)
  ·
    exact writeSet_in G.ow_wr hwo hS.wk hw
  · rintro ⟨s, pc⟩ ⟨hpc, hret, hkept, h4, hclaim⟩
    dsimp only at hpc
    subst hpc
    refine answer_run rest image Ow Ar Rd Wr M0 isFile G E s _ ?_ ?_
      fun h0 => ⟨f, rfl, hend, hname, hclaim (BitVec.eq_of_toNat_eq h0)⟩
    · rw [hret.1]
      show Cell s.dmem (d.regs.rsp.toBitVec - 8#64 + 8#64 - 8#64)
      rw [sub_add_sub]
      intro i hi
      exact (hkept _).mpr (mem_storeInt (hfo.cell i hi))
    · rw [hret.1]
      show BlockIn Wr (d.regs.rsp.toBitVec - 8#64 + 8#64 - 8#64) 8
      exact slot_back hw

/-- 141: after the `os_madvise` that gives the input's pages back. A failure: the failure line. Else
`fold_run`. -/
theorem after_give_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest))
    {code ro : Program} {k0 k1 : Nat}
    (himage : ∀ x : Nat, @V2.CodeSet (host rest) code k0 x → image x)
    (himgset : ∀ x : Nat, @V2.ImageSet (host rest) code ro k0 k1 x → image x)
    {P : Strong.CallArgs → List (BitVec 8) → Prop}
    (hfold : @Strong.FoldStepAt (host rest) P (@Strong.FoldConcl (fun a c => c = ACCEPT → isFile.good a.b) code ro (host rest)) code ro
      k0 k1)
    (d : MachineData) (f : Input) (hend : f.ended = true) (hname : isFile f.name) (himg : X86WP.Heap.Heap) (w : List (BitVec 8))
    (hI : (@textImage (host rest) code ro k0 k1).holds himg)
    (hP : P ⟨d.regs.rbx.toBitVec, f.bytes, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ w)
    (hS : FoldingS image Ow Wr M0 himg f.bytes w d) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 141⟩, some f⟩ := by
  have hfo := hS.fo
  apply sysS_run rest E
  sym =>
  kstep
  tactic =>
  rename_i vt _
  have hvt : vt = d.regs.rax.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  by_cases hneg : d.regs.rax.toBitVec.msb = true
  · simp only [hvt, hneg, ↓reduceIte]
    exact .done _ (die_no_give_back rest image Ow Ar Rd Wr M0 isFile G E _ _ hfo.cell hS.inv.slot)
  · simp only [hvt, hneg, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (fold_run rest image Ow Ar Rd Wr M0 isFile G E himage himgset hfold _ f hend hname himg w hI hP
      ⟨hfo.congr image rfl rfl rfl, ⟨hS.inv.slot, hS.inv.mono⟩, hS.wk⟩)

open X86WP.Heap in
/-- 126: the state is `Ready`: the call of `cl_parse`. Its answer 0: the failure line. Another answer than 4:
that answer. The answer 4: the memory for the input is given back, then `after_give_run`. -/
theorem ready_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) {code ro : Program}
    {k0 k1 : Nat}
    (hcode : @Code (host rest) code k0) (hro : @Code (host rest) ro k1)
    (himage : ∀ x : Nat, @V2.CodeSet (host rest) code k0 x → image x)
    (himgset : ∀ x : Nat, @V2.ImageSet (host rest) code ro k0 k1 x → image x)
    (htwo : Strong.TwoStepG (fun a c => c = ACCEPT → isFile.good a.b) code ro) (h64 : System.Platform.numBits = 64) (himg : X86WP.Heap.Heap)
    (hI : (@textImage (host rest) code ro k0 k1).holds himg) : Goes rest image Ow Ar Rd Wr M0 isFile himg := by
  intro d f hend hname hr hInv hIn hWk
  letI : Host := host rest
  obtain ⟨P, hparse, hfold⟩ := htwo h64 k0 k1 hcode hro
  obtain ⟨bs, hl, hf⟩ := hr.cell.focus
  have hw := hInv.slot
  have hfits := hr.fits
  have hok := hr.ok
  apply sysS_run rest E
  sym =>
  kstep
  tactic =>
  refine .done _ ?_
  have hio : f.bytes.size ≤ 2 ^ 64 := by omega
  have hio' : d.regs.rbx.toBitVec.toNat + f.bytes.size ≤ 2 ^ 64 := by omega
  have hwo : d.regs.r13.toNat ≤ 2 ^ 64 := by omega
  have hin : ∀ x : BitVec 64, (x - d.regs.rbx.toBitVec).toNat < f.bytes.size →
      (x - d.regs.rbx.toBitVec).toNat < d.regs.r13.toNat := fun x hx => Nat.lt_of_lt_of_le hx hfits
  refine sysS_checked rest E
    (hparse ⟨d.regs.rbx.toBitVec, f.bytes, d.regs.r12.toBitVec, d.regs.r13.toNat⟩ X86WP.Heap.emp
      ((Start.code ++ rest).toExecutable.addrOf 133) _ ⟨?_, hr.df, ?_⟩
      ⟨rfl, hr.inLen, rfl, rfl, hio', hr.workOk, Nat.zero_le _⟩ ?_) ?_ ?_ ?_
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
  ·
    intro x hx
    rcases hx with hx | hx | hx
    · exact G.wr_rd _ (writeSet_in G.ow_wr hwo hWk hw x hx)
    · exact G.wr_rd _ (G.ow_wr _ (inBlock_in hio (fun y hy => hIn y (hin y hy)) hx))
    · exact G.im_rd _ (himgset x hx)
  ·
    exact writeSet_in G.ow_wr hwo hWk hw
  · rintro ⟨s, pc⟩ ⟨hpc, ⟨w, hwl, hret, hP⟩, hkept, h1, h4⟩
    dsimp only at hpc hwl hret hP hkept h1 h4
    subst hpc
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
    have hInvS : Inv Wr M0 s :=
      ⟨by rw [ersp]; exact hw, fun x hx => (hkept x).mpr (mem_storeInt (hInv.mono x hx))⟩
    have hws := hInvS.slot
    have hInS : ∀ x : BitVec 64, (x - s.regs.rbx.toBitVec).toNat < s.regs.r13.toNat → Ow x.toNat := by
      rw [ebx', e13']
      exact hIn
    have hWkS : ∀ x : BitVec 64, (x - s.regs.r12.toBitVec).toNat < s.regs.r13.toNat → Ow x.toNat := by
      rw [e12', e13']
      exact hWk
    obtain ⟨bs', hl', hf'⟩ := hfo.cell.focus
    apply sysS_run rest E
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
      exact .done _ (die_parse_accept rest image Ow Ar Rd Wr M0 isFile G E _ _ hfo.cell hws)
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
        have hwhole : s.regs.r13.toNat % 4096 = 0 := by rw [e13']; exact hr.whole
        refine @sysS_call (host rest) image Ow Ar Rd Wr E .madvise _ _ _ ?_ (blockIn_mono G.wr_rd hws) ?_
        · show BlockIn Ow s.regs.rbx.toBitVec (pageUp s.regs.r13.toNat)
          rw [pageUp_whole hwhole]
          exact blockIn_of_lt (by rw [e13']; exact hwo) hInS
        refine Or.inr ⟨rfl, ?_⟩
        intro res mem hg0
        have hgp : ChangedIn (Mem.storeInt s.dmem (s.regs.rsp.toBitVec - 8#64) 8
            ((Start.code ++ rest).toExecutable.addrOf 141).toBitVec.toInt) s.regs.rbx.toBitVec
            (pageUp s.regs.r13.toNat) mem := hg0
        have hg := (pageUp_whole hwhole) ▸ hgp
        have hcellOut : ∀ i, i < 8 →
            ¬ (s.regs.rsp.toBitVec - 8#64 + BitVec.ofNat 64 i - s.regs.rbx.toBitVec).toNat < s.regs.r13.toNat := by
          intro i hi hx
          rw [e13', ebx', ersp] at hx
          exact hr.stack _ hx (by rw [sub_add_ofNat (by omega)]; exact hi)
        refine ⟨(Start.code ++ rest).toExecutable.addrOf 141,
          retAddr_agree _ hfo.cell (fun i hi => hg.2 _ (hcellOut i hi)), ?_⟩
        intro rcx r11 fl z
        have hsp : s.regs.rsp.toBitVec - 8#64 + 8#64 = s.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
        refine after_give_run rest image Ow Ar Rd Wr M0 isFile G E himage himgset hfold _ f hend hname himg w hI hPw'
          ⟨hfo.given image (n := s.regs.r13.toNat)
            (v := ((Start.code ++ rest).toExecutable.addrOf 141).toBitVec.toInt) rfl
            ⟨hsp, rfl, rfl, rfl, rfl⟩ hg ?_ ?_,
            hInvS.keeps hsp (fun x hx => (hgp.1 x).mpr (mem_storeInt hx)), hWkS⟩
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
        exact .done _ (answer_run rest image Ow Ar Rd Wr M0 isFile G E _ _ hfo.cell hws
          fun hn => absurd (h0 (BitVec.eq_of_toNat_eq hn)) id)

end ConLecheX86.Start.Safe
