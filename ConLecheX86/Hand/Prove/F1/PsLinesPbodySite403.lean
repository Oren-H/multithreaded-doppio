import ConLecheX86.Hand.Prove.F1.PsLinesPiSite
import ConLecheX86.Hand.Prove.F1.PsLinesCopy
import ConLecheX86.Hand.Prove.F1.PsLinesBodyHit

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding lineStep headStep linesM streamM
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.Hand.Prove.F1.PsLinesPbodySite403
open ConLecheX86.Prove ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PsLines (off Win kB_pb piPre bytesU_drop)
open ConLecheX86.Prove.F1.PfNat (NilRes nilAddr)
open ConLecheX86.F2.Prove.F1.PsLines (LoopRegs LoopMem D)
open ConLecheX86.Hand.Prove.F1.PsLinesPiSite (PCut pcuts GenH EndH NextH NumsF MissF JoinF aI)
open ConLecheX86.Hand.Prove.F1.PsLinesCopy (CLabs RetP NF Fr CopyH outT tailQ8 tailQ9 tailL10 xinfix_mid)
open ConLecheX86.Hand.Prove.F1.PsLinesBodyHit (RetH)

variable {V : Tables2} {W : RestView} [XHost]

/-! ## The three copies and their fields -/

/-- The labels of the copy that reads the body. -/
def l5 : CLabs := ⟨"ps_lines__m5_zero", "ps_lines__m5_nodigit", "ps_lines__m5_long", "ps_lines__m5_l8",
  "ps_lines__m5_body", "ps_lines__m5_test", "ps_lines__m5_none", "ps_lines__m5_ret", "ps_lines__m5_sep"⟩

/-- The labels of the copy that reads the name. -/
def l6 : CLabs := ⟨"ps_lines__m6_zero", "ps_lines__m6_nodigit", "ps_lines__m6_long", "ps_lines__m6_l8",
  "ps_lines__m6_body", "ps_lines__m6_test", "ps_lines__m6_none", "ps_lines__m6_ret", "ps_lines__m6_sep"⟩

/-- The labels of the copy that reads the type. -/
def l7 : CLabs := ⟨"ps_lines__m7_zero", "ps_lines__m7_nodigit", "ps_lines__m7_long", "ps_lines__m7_l8",
  "ps_lines__m7_body", "ps_lines__m7_test", "ps_lines__m7_none", "ps_lines__m7_ret", "ps_lines__m7_sep"⟩

/-- The body's field of line `j`: after `piPre bi` and `,"body":`. -/
def fB (x : LsArgs V W) (j : Nat) (bi : BinderInfoRec) : LineArgs := aI x j ((piPre bi).length + 8)

/-- The name's field: after the body's `n1` bytes and `,"name":`. -/
def fN (x : LsArgs V W) (j : Nat) (bi : BinderInfoRec) (n1 : Nat) : LineArgs :=
  aI x j ((piPre bi).length + 8 + n1 + 8)

/-- The type's field: after the name's `n2` bytes and `,"type":`. -/
def fT (x : LsArgs V W) (j : Nat) (bi : BinderInfoRec) (n1 n2 : Nat) : LineArgs :=
  aI x j ((piPre bi).length + 8 + n1 + 8 + n2 + 8)

/-! ## What holds along the path -/

/-- After `,"body":`: the loop invariant at line `j` and the line's bytes up to the body's field. -/
def P0 (room : Room) (dc : Nat) (x : LsArgs V W) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    (bi : BinderInfoRec) (s : MachineData) : Prop :=
  LoopRegs room dc x t j p q s ∧ j < x.ls.length ∧ Win (bytesU x.L) (off x.ls j) (piPre bi ++ kB_pb)

/-- After the body `v1` (`n1` bytes) and `,"name":`, `r8 = v1`. -/
def P1 (room : Room) (dc : Nat) (x : LsArgs V W) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    (bi : BinderInfoRec) (n1 v1 : Nat) (s : MachineData) : Prop :=
  P0 room dc x t j p q bi s ∧ s.regs.r8.toBitVec = BitVec.ofNat 64 v1 ∧ NF (fB x j bi) n1 v1 ∧
    Win (bytesU x.L) (off x.ls j + ((piPre bi).length + 8) + n1) kName

/-- After the name `v2` (`n2` bytes) and `,"type":`, `r9 = v2`. -/
def P2 (room : Room) (dc : Nat) (x : LsArgs V W) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    (bi : BinderInfoRec) (n1 v1 n2 v2 : Nat) (s : MachineData) : Prop :=
  P1 room dc x t j p q bi n1 v1 s ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 v2 ∧ NF (fN x j bi n1) n2 v2 ∧
    Win (bytesU x.L) (off x.ls j + ((piPre bi).length + 8 + n1 + 8) + n2) kType

/-! ## The cut table of the path -/

inductive QCut where
  | head (bi : BinderInfoRec)
  | pbm (bi : BinderInfoRec)
  | r5 (bi : BinderInfoRec)
  | s5 (bi : BinderInfoRec) (n1 v1 : Nat)
  | r6 (bi : BinderInfoRec) (n1 v1 : Nat)
  | s6 (bi : BinderInfoRec) (n1 v1 n2 v2 : Nat)
  | r7 (bi : BinderInfoRec) (n1 v1 n2 v2 : Nat)
  | s7 (bi : BinderInfoRec) (n1 v1 n2 v2 n3 v3 : Nat)
  | miss (bi : BinderInfoRec) (sB sN sT : List UInt8) (v1 v2 v3 J4 : Nat)
  | pf (bi : BinderInfoRec) (sB sN sT : List UInt8) (v1 v2 v3 J4 : Nat)
  | join (bi : BinderInfoRec) (sB sN sT : List UInt8) (v1 v2 v3 J4 : Nat)

/-- The cut table of the `forallE` path of line `j` (parse state `p`, image `q`): at the head, at the body's copy
after its first load (`pbm`), at each copy's join (`r5`: a number or the body's hit; `r6`, `r7`: what `pf_nat`
returns at the field) and separator target (`s5`, `s6`, `s7`: the number read and
the separator's first bytes seen, `rdx` at the separator), at the index's miss, at its call and at its join. Every
cut's memory is the loop's (`LoopMem` at the cut's `rsp`): the path writes only the second prediction's cells before
`pa_pi`. -/
def qcuts (room : Room) (dc : Nat) (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat)
    (p : PState) (q : PImg V W) : Cuts QCut where
  lab
    | .head .. => "ps_lines__pbody"
    | .pbm .. => "ps_lines__pbm"
    | .r5 .. => "ps_lines__m5_ret"
    | .s5 .. => "ps_lines__m5_sep"
    | .r6 .. => "ps_lines__m6_ret"
    | .s6 .. => "ps_lines__m6_sep"
    | .r7 .. => "ps_lines__m7_ret"
    | .s7 .. => "ps_lines__m7_sep"
    | .miss .. => "ps_lines__t6m_pi"
    | .pf .. => "ps_lines__t6p_pi"
    | .join .. => "ps_lines__t6j_pi"
  pre
    | .head bi => fun s => LoopRegs room dc x t j p q s ∧ j < x.ls.length ∧
        (D x j).take (piPre bi).length = piPre bi ∧
        s.regs.rdx.toBitVec = s.regs.rbx.toBitVec + BitVec.ofNat 64 (piPre bi).length
    | .pbm bi => fun s => P0 room dc x t j p q bi s ∧ s.regs.rdi.toBitVec = (fB x j bi).p ∧
        s.regs.rax.toBitVec = wordOfBytes .W64 ((fB x j bi).L.take 8)
    | .r5 bi => fun s => P0 room dc x t j p q bi s ∧ RetH (fB x j bi) s
    | .s5 bi n1 v1 => fun s => P1 room dc x t j p q bi n1 v1 s ∧
        s.regs.rdx.toBitVec = (fB x j bi).p + BitVec.ofNat 64 n1
    | .r6 bi n1 v1 => fun s => P1 room dc x t j p q bi n1 v1 s ∧ RetP (fN x j bi n1) s
    | .s6 bi n1 v1 n2 v2 => fun s => P2 room dc x t j p q bi n1 v1 n2 v2 s ∧
        s.regs.rdx.toBitVec = (fN x j bi n1).p + BitVec.ofNat 64 n2
    | .r7 bi n1 v1 n2 v2 => fun s => P2 room dc x t j p q bi n1 v1 n2 v2 s ∧ RetP (fT x j bi n1 n2) s
    | .s7 bi n1 v1 n2 v2 n3 v3 => fun s => P2 room dc x t j p q bi n1 v1 n2 v2 s ∧
        s.regs.r10.toBitVec = BitVec.ofNat 64 v3 ∧ NF (fT x j bi n1 n2) n3 v3 ∧
        Win (bytesU x.L) (off x.ls j + ((piPre bi).length + 8 + n1 + 8 + n2 + 8) + n3) (kIe.take 4) ∧
        s.regs.rdx.toBitVec = (fT x j bi n1 n2).p + BitVec.ofNat 64 n3
    | .miss bi sB sN sT v1 v2 v3 J4 => fun s => MissF room dc x t j p q bi sB sN sT v1 v2 v3 J4 s
    | .pf bi sB sN sT v1 v2 v3 J4 => fun s => MissF room dc x t j p q bi sB sN sT v1 v2 v3 J4 s
    | .join bi sB sN sT v1 v2 v3 J4 => fun s => JoinF room dc x t j p q bi sB sN sT v1 v2 v3 J4 s
  mem _ := fun s => Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec)
  meas
    | .head .. => fun _ => 10
    | .pbm .. => fun _ => 9
    | .r5 .. => fun _ => 8
    | .s5 .. => fun _ => 7
    | .r6 .. => fun _ => 6
    | .s6 .. => fun _ => 5
    | .r7 .. => fun _ => 4
    | .s7 .. => fun _ => 3
    | .miss .. => fun _ => 2
    | .pf .. => fun _ => 1
    | .join .. => fun _ => 0

/-! ## The regions of `pcuts` at the miss, the call and the join are regions of `qcuts` -/

/-- A target of `pcuts` at a measure of at most two is a target of `qcuts` at that measure. -/
theorem tgt_q {room : Room} {dc : Nat} {x : LsArgs V W} {R : SepProp} {ra : Int64} {t : MachineData} {j : Nat}
    {p : PState} {q : PImg V W} {post : MachineState → Prop} {n : Nat} (hn : n ≤ 2) (st : MachineState)
    (h : (pcuts room dc x R ra t j p q).Tgt post n st) : (qcuts room dc x R ra t j p q).Tgt post n st := by
  rcases h with hp | ⟨i, hpc, hP, hlt⟩
  · exact Or.inl hp
  · right
    cases i with
    | head bi => exact absurd hlt (by show ¬ 3 < n; omega)
    | miss bi sB sN sT v1 v2 v3 J4 => exact ⟨.miss bi sB sN sT v1 v2 v3 J4, hpc, hP, hlt⟩
    | pf bi sB sN sT v1 v2 v3 J4 => exact ⟨.pf bi sB sN sT v1 v2 v3 J4, hpc, hP, hlt⟩
    | join bi sB sN sT v1 v2 v3 J4 => exact ⟨.join bi sB sN sT v1 v2 v3 J4, hpc, hP, hlt⟩

/-- The miss's region of `pcuts` is its region of `qcuts`. -/
theorem qregion_miss {room : Room} {dc : Nat} {x : LsArgs V W} {R : SepProp} {ra : Int64} {t : MachineData}
    {j : Nat} {p : PState} {q : PImg V W} {post : MachineState → Prop} {bi : BinderInfoRec}
    {sB sN sT : List UInt8} {v1 v2 v3 J4 : Nat}
    (h : (pcuts room dc x R ra t j p q).Region post (.miss bi sB sN sT v1 v2 v3 J4)) :
    (qcuts room dc x R ra t j p q).Region post (.miss bi sB sN sT v1 v2 v3 J4) :=
  fun s hpre m hm => Runs.mono (h s hpre m hm) (tgt_q (by show 2 ≤ 2; omega))

/-- The call's region of `pcuts` is its region of `qcuts`. -/
theorem qregion_pf {room : Room} {dc : Nat} {x : LsArgs V W} {R : SepProp} {ra : Int64} {t : MachineData}
    {j : Nat} {p : PState} {q : PImg V W} {post : MachineState → Prop} {bi : BinderInfoRec}
    {sB sN sT : List UInt8} {v1 v2 v3 J4 : Nat}
    (h : (pcuts room dc x R ra t j p q).Region post (.pf bi sB sN sT v1 v2 v3 J4)) :
    (qcuts room dc x R ra t j p q).Region post (.pf bi sB sN sT v1 v2 v3 J4) :=
  fun s hpre m hm => Runs.mono (h s hpre m hm) (tgt_q (by show 1 ≤ 2; omega))

/-- The join's region of `pcuts` is its region of `qcuts`. -/
theorem qregion_join {room : Room} {dc : Nat} {x : LsArgs V W} {R : SepProp} {ra : Int64} {t : MachineData}
    {j : Nat} {p : PState} {q : PImg V W} {post : MachineState → Prop} {bi : BinderInfoRec}
    {sB sN sT : List UInt8} {v1 v2 v3 J4 : Nat}
    (h : (pcuts room dc x R ra t j p q).Region post (.join bi sB sN sT v1 v2 v3 J4)) :
    (qcuts room dc x R ra t j p q).Region post (.join bi sB sN sT v1 v2 v3 J4) :=
  fun s hpre m hm => Runs.mono (h s hpre m hm) (tgt_q (by show 0 ≤ 2; omega))

/-! ## What a copy is given at a cut of the path -/

/-- The loop's memory, all but the caller's frame given up. -/
theorem loopMem_any {dc : Nat} {x : LsArgs V W} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V W}
    {r : BitVec 64} {m : DataMem} (hm : m ⊨ LoopMem dc x R ra t q r) : m ⊨ anyHeap ∗ R := by
  simp only [LoopMem, ← sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
/-- A load of `w` bytes at offset `i` of a field `A` that lies at offset `O` of a lend `a ↦ᵣ L`. -/
theorem rd_fld {Q F : SepProp} {a : BitVec 64} {L : List (BitVec 8)} {A : LineArgs} {O : Nat}
    (hp : A.p = a + BitVec.ofNat 64 O) (hL : A.L = L.drop O) (i : Nat) (w : Width)
    (h : Q ⊢ (a ↦ᵣ L) ∗ F) (hoff : i + w.bytes ≤ A.L.length) {addr : BitVec 64}
    (haddr : addr = A.p + BitVec.ofNat 64 i) :
    X86WP.MemRd (SepProp.Satisfies Q) addr w (wordOfBytes w ((A.L.drop i).take w.bytes)) := by
  have hl : O + i + w.bytes ≤ L.length := by
    rw [hL, List.length_drop] at hoff
    cases w <;> simp only [Width.bytes] at hoff ⊢ <;> omega
  rw [hL, List.drop_drop]
  exact rd_at (O + i) w h hl (by rw [haddr, hp, BitVec.add_assoc, BitVec.ofNat_add])

omit [XHost] in
/-- A window of a field `L.drop O` at `i` is a window of the lines at `O + i`. -/
theorem win_of_fld {L : List (BitVec 8)} {O i : Nat} {c : List UInt8} (h : Win (bytesU (L.drop O)) i c) :
    Win (bytesU L) (O + i) c := by
  unfold Win at h ⊢
  rw [bytesU_drop, List.drop_drop] at h
  exact h

theorem copyH_of {room : Room} {dc : Nat} {x : LsArgs V W} {R : SepProp} {ra : Int64} {t : MachineData}
    {j : Nat} {p : PState} {q : PImg V W} {ℓ : CLabs} {A : LineArgs} {O : Nat}
    (hp : A.p = x.base + BitVec.ofNat 64 O) (hL : A.L = x.L.drop O) {B : MachineData → Prop}
    {T : MachineState → Prop} (hB : ∀ s, B s → LoopRegs room dc x t j p q s)
    (hfr : ∀ s s', B s → Fr s s' → B s')
    (hret : ∀ s, B s → RetP A s → Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec) s.dmem →
      Runs (Kraken.Labels.label! ℓ.ret) s T)
    (hend : ∀ (a : Int64) (s : MachineData), ConLecheX86.Prove.Exit.GiveUpAt t a s → s.dmem ⊨ anyHeap ∗ R →
      Runs a s T) :
    CopyH ℓ A B (fun r => LoopMem dc x R ra t q r) T where
  fr := hfr
  rd r i w addr hi ha := rd_fld hp hL i w (by simp only [LoopMem]; xent) hi ha
  ret := hret
  fin a s s' hg hBs hfr' hm := by
    have hL0 := hB s hBs
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h14, h15, hdf, -⟩ := hfr'
    exact hend a s' ⟨hg, h14.trans hL0.2.2.1, h15.trans hL0.2.2.2.1, hdf.trans hL0.2.2.2.2.1, Kept.intro⟩
      (loopMem_any hm)

/-- `LoopRegs` at a state with the registers of `Fr`. -/
theorem loopRegs_fr {room : Room} {dc : Nat} {x : LsArgs V W} {t : MachineData} {j : Nat} {p : PState}
    {q : PImg V W} {s s' : MachineData} (h : LoopRegs room dc x t j p q s) (hfr : Fr s s') :
    LoopRegs room dc x t j p q s' := by
  obtain ⟨hbx, hsp, hbp, -, -, -, -, -, -, h12, h13, h14, h15, hdf, -⟩ := hfr
  exact ConLecheX86.F2.Prove.F1.PsLines.LoopRegs.same h hsp h14 h15 (hdf.trans h.2.2.2.2.1) Kept.intro hbp hbx
    h12 h13

theorem P0.fr {room : Room} {dc : Nat} {x : LsArgs V W} {t : MachineData} {j : Nat} {p : PState}
    {q : PImg V W} {bi : BinderInfoRec} {s s' : MachineData} (h : P0 room dc x t j p q bi s) (hfr : Fr s s') :
    P0 room dc x t j p q bi s' :=
  ⟨loopRegs_fr h.1 hfr, h.2.1, h.2.2⟩

theorem P1.fr {room : Room} {dc : Nat} {x : LsArgs V W} {t : MachineData} {j : Nat} {p : PState}
    {q : PImg V W} {bi : BinderInfoRec} {n1 v1 : Nat} {s s' : MachineData} (h : P1 room dc x t j p q bi n1 v1 s)
    (hfr : Fr s s') : P1 room dc x t j p q bi n1 v1 s' :=
  ⟨P0.fr h.1 hfr, by rw [hfr.2.2.2.2.2.1]; exact h.2.1, h.2.2⟩

theorem P2.fr {room : Room} {dc : Nat} {x : LsArgs V W} {t : MachineData} {j : Nat} {p : PState}
    {q : PImg V W} {bi : BinderInfoRec} {n1 v1 n2 v2 : Nat} {s s' : MachineData}
    (h : P2 room dc x t j p q bi n1 v1 n2 v2 s) (hfr : Fr s s') : P2 room dc x t j p q bi n1 v1 n2 v2 s' :=
  ⟨P1.fr h.1 hfr, by rw [hfr.2.2.2.2.2.2.1]; exact h.2.1, h.2.2⟩

/-! ## States that keep the registers the path's facts name -/

/-- `s'` has the registers of `s` that `LoopRegs` names. -/
def SameL (s s' : MachineData) : Prop :=
  s'.regs.rsp = s.regs.rsp ∧ s'.regs.r14 = s.regs.r14 ∧ s'.regs.r15 = s.regs.r15 ∧ s'.df = s.df ∧
  s'.regs.rbp = s.regs.rbp ∧ s'.regs.rbx = s.regs.rbx ∧ s'.regs.r12 = s.regs.r12 ∧ s'.regs.r13 = s.regs.r13

omit [XHost] in
/-- `SameL` followed by a state with the registers of `Fr`. -/
theorem SameL.fr {s s0 s' : MachineData} (hfr : Fr s0 s') (e : SameL s s0) : SameL s s' := by
  obtain ⟨hbx, hsp, hbp, -, -, -, -, -, -, h12, h13, h14, h15, hdf, -⟩ := hfr
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e
  exact ⟨hsp.trans e1, h14.trans e2, h15.trans e3, hdf.trans e4, hbp.trans e5, hbx.trans e6, h12.trans e7,
    h13.trans e8⟩

theorem P0.mv {room : Room} {dc : Nat} {x : LsArgs V W} {t : MachineData} {j : Nat} {p : PState}
    {q : PImg V W} {bi : BinderInfoRec} {s s' : MachineData} (h : P0 room dc x t j p q bi s) (e : SameL s s') :
    P0 room dc x t j p q bi s' :=
  ⟨ConLecheX86.F2.Prove.F1.PsLines.LoopRegs.same h.1 e.1 e.2.1 e.2.2.1 (e.2.2.2.1.trans h.1.2.2.2.2.1)
    Kept.intro e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2, h.2.1, h.2.2⟩

theorem P1.mv {room : Room} {dc : Nat} {x : LsArgs V W} {t : MachineData} {j : Nat} {p : PState}
    {q : PImg V W} {bi : BinderInfoRec} {n1 v1 : Nat} {s s' : MachineData} (h : P1 room dc x t j p q bi n1 v1 s)
    (e : SameL s s') (e8 : s'.regs.r8 = s.regs.r8) : P1 room dc x t j p q bi n1 v1 s' :=
  ⟨P0.mv h.1 e, by rw [e8]; exact h.2.1, h.2.2⟩

theorem P2.mv {room : Room} {dc : Nat} {x : LsArgs V W} {t : MachineData} {j : Nat} {p : PState}
    {q : PImg V W} {bi : BinderInfoRec} {n1 v1 n2 v2 : Nat} {s s' : MachineData}
    (h : P2 room dc x t j p q bi n1 v1 n2 v2 s) (e : SameL s s') (e8 : s'.regs.r8 = s.regs.r8)
    (e9 : s'.regs.r9 = s.regs.r9) : P2 room dc x t j p q bi n1 v1 n2 v2 s' :=
  ⟨P1.mv h.1 e e8, by rw [e9]; exact h.2.1, h.2.2⟩

/-- The loop's memory at a state with the registers of `Fr`. -/
theorem mem_fr {dc : Nat} {x : LsArgs V W} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V W}
    {s s0 s' : MachineData} {m : DataMem} (hfr : Fr s0 s') (e : s0.regs.rsp = s.regs.rsp)
    (hm : Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec) m) :
    Satisfies (LoopMem dc x R ra t q s'.regs.rsp.toBitVec) m := by
  rw [hfr.2.1, e]; exact hm

/-- A run that is at a cut of a table, with the cut's facts and a smaller measure, is in the table's target. -/
theorem runs_cut {ι : Type} {C : Cuts ι} {post : MachineState → Prop} {n : Nat} (i : ι) {l : String}
    (hl : C.lab i = l) {s : MachineData} (hpre : C.pre i s) (hmem : C.mem i s s.dmem) (hμ : C.meas i s < n) :
    Runs (Kraken.Labels.label! l) s (C.Tgt post n) :=
  Runs.done (Or.inr ⟨i, by simp only [Cuts.addr, hl], ⟨hpre, hmem⟩, hμ⟩)

/-! ## The places of the copies' second parts -/

/-- The blocks of `ps_lines` before the second part of the body's copy. -/
def pre5 : Program :=
  ConLecheX86.F2.Prove.F1.PsLines.c_entry ++ ConLecheX86.Prove.F1.PsLines.b1 ++
  ConLecheX86.Prove.F1.PsLines.b2 ++ ConLecheX86.Prove.F1.PsLines.b3 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_app ++ ConLecheX86.F2.Prove.F1.PsLines.c_n1_ret ++
  ConLecheX86.F2.Prove.F1.PsLines.c_n1_sep ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6j_fn ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m1_sep ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6j_app ++
  ConLecheX86.F2.Prove.F1.PsLines.c_n1_zero ++ ConLecheX86.F2.Prove.F1.PsLines.c_n1_nodigit ++
  ConLecheX86.F2.Prove.F1.PsLines.c_n1_long ++ ConLecheX86.F2.Prove.F1.PsLines.c_n1_l8 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_n1_body ++ ConLecheX86.F2.Prove.F1.PsLines.c_n1_test ++
  ConLecheX86.F2.Prove.F1.PsLines.c_n1_none ++ ConLecheX86.F2.Prove.F1.PsLines.c_ie ++
  ConLecheX86.F2.Prove.F1.PsLines.c_t6j_lam ++ ConLecheX86.F2.Prove.F1.PsLines.c_lbi1 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_lbi2 ++ ConLecheX86.F2.Prove.F1.PsLines.c_lbi3 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_lbody ++ ConLecheX86.F2.Prove.F1.PsLines.c_lbm ++ ConLecheX86.F2.Prove.F1.PsLines.c_m2_ret ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m2_sep ++ ConLecheX86.F2.Prove.F1.PsLines.c_m3_ret ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m3_sep ++ ConLecheX86.F2.Prove.F1.PsLines.c_m4_ret ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m4_sep ++ ConLecheX86.F2.Prove.F1.PsLines.c_lam_mk ++ ConLecheX86.F2.Prove.F1.PsLines.c_pi ++
  ConLecheX86.F2.Prove.F1.PsLines.c_pbi1 ++ ConLecheX86.F2.Prove.F1.PsLines.c_pbi2 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_pbi3 ++ ConLecheX86.F2.Prove.F1.PsLines.c_pbody ++ ConLecheX86.F2.Prove.F1.PsLines.c_pbm ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m5_ret ++ ConLecheX86.F2.Prove.F1.PsLines.c_m5_sep ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m6_ret ++ ConLecheX86.F2.Prove.F1.PsLines.c_m6_sep ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m7_ret ++ ConLecheX86.F2.Prove.F1.PsLines.c_m7_sep ++
  ConLecheX86.F2.Prove.F1.PsLines.c_t6j_pi ++ ConLecheX86.F2.Prove.F1.PsLines.c_pi_mk ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6m_fn ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m1_ret ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6m_app ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6z_app ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6p_app ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6n_app ++
  ConLecheX86.F2.Prove.F1.PsLines.c_t6i_app ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6m_lam ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6z_lam ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6p_lam ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6n_lam ++
  ConLecheX86.F2.Prove.F1.PsLines.c_t6i_lam ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6m_pi ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6z_pi ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6p_pi ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6n_pi ++
  ConLecheX86.F2.Prove.F1.PsLines.c_t6i_pi ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6c_app ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6c_lam ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6c_pi ++ ConLecheX86.F2.Prove.F1.PsLines.c_m1_zero ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m1_nodigit ++ ConLecheX86.F2.Prove.F1.PsLines.c_m1_long ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m1_l8 ++ ConLecheX86.F2.Prove.F1.PsLines.c_m1_body ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m1_test ++ ConLecheX86.F2.Prove.F1.PsLines.c_m1_none ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m2_zero ++ ConLecheX86.F2.Prove.F1.PsLines.c_m2_nodigit ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m2_long ++ ConLecheX86.F2.Prove.F1.PsLines.c_m2_l8 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m2_body ++ ConLecheX86.F2.Prove.F1.PsLines.c_m2_test ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m2_none ++ ConLecheX86.F2.Prove.F1.PsLines.c_m3_zero ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m3_nodigit ++ ConLecheX86.F2.Prove.F1.PsLines.c_m3_long ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m3_l8 ++ ConLecheX86.F2.Prove.F1.PsLines.c_m3_body ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m3_test ++ ConLecheX86.F2.Prove.F1.PsLines.c_m3_none ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m4_zero ++ ConLecheX86.F2.Prove.F1.PsLines.c_m4_nodigit ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m4_long ++ ConLecheX86.F2.Prove.F1.PsLines.c_m4_l8 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m4_body ++ ConLecheX86.F2.Prove.F1.PsLines.c_m4_test ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m4_none

/-- The blocks of `ps_lines` after the second part of the body's copy. -/
def suf5 : Program :=
  ConLecheX86.F2.Prove.F1.PsLines.c_m6_zero ++ ConLecheX86.F2.Prove.F1.PsLines.c_m6_nodigit ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m6_long ++ ConLecheX86.F2.Prove.F1.PsLines.c_m6_l8 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m6_body ++ ConLecheX86.F2.Prove.F1.PsLines.c_m6_test ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m6_none ++ ConLecheX86.F2.Prove.F1.PsLines.c_m7_zero ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m7_nodigit ++ ConLecheX86.F2.Prove.F1.PsLines.c_m7_long ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m7_l8 ++ ConLecheX86.F2.Prove.F1.PsLines.c_m7_body ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m7_test ++ ConLecheX86.F2.Prove.F1.PsLines.c_m7_none

omit [XHost] in
/-- The out-of-line blocks of the body's copy are the copy's second part. -/
theorem m5_out :
    ConLecheX86.F2.Prove.F1.PsLines.c_m5_zero ++ ConLecheX86.F2.Prove.F1.PsLines.c_m5_nodigit ++
    ConLecheX86.F2.Prove.F1.PsLines.c_m5_long ++ ConLecheX86.F2.Prove.F1.PsLines.c_m5_l8 ++
    ConLecheX86.F2.Prove.F1.PsLines.c_m5_body ++ ConLecheX86.F2.Prove.F1.PsLines.c_m5_test ++
    ConLecheX86.F2.Prove.F1.PsLines.c_m5_none =
      outT l5 (tailQ8 l5) := rfl

omit [XHost] in
/-- The code around the second part of the body's copy. -/
theorem m5_split : ConLecheX86.F2.Prove.F1.PsLines.code = pre5 ++ (
    ConLecheX86.F2.Prove.F1.PsLines.c_m5_zero ++ ConLecheX86.F2.Prove.F1.PsLines.c_m5_nodigit ++
    ConLecheX86.F2.Prove.F1.PsLines.c_m5_long ++ ConLecheX86.F2.Prove.F1.PsLines.c_m5_l8 ++
    ConLecheX86.F2.Prove.F1.PsLines.c_m5_body ++ ConLecheX86.F2.Prove.F1.PsLines.c_m5_test ++
    ConLecheX86.F2.Prove.F1.PsLines.c_m5_none) ++ suf5 := by
  simp only [ConLecheX86.F2.Prove.F1.PsLines.code, pre5, suf5, List.append_assoc]

/-- The place of the second part of the body's copy. -/
theorem m5_at {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) :
    XInfixAt (outT l5 (tailQ8 l5)) (k + pre5.length) := by
  rw [← m5_out]
  rw [m5_split] at hk
  exact xinfix_mid hk

/-- The blocks of `ps_lines` before the second part of the name's copy. -/
def pre6 : Program :=
  ConLecheX86.F2.Prove.F1.PsLines.c_entry ++ ConLecheX86.Prove.F1.PsLines.b1 ++
  ConLecheX86.Prove.F1.PsLines.b2 ++ ConLecheX86.Prove.F1.PsLines.b3 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_app ++ ConLecheX86.F2.Prove.F1.PsLines.c_n1_ret ++
  ConLecheX86.F2.Prove.F1.PsLines.c_n1_sep ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6j_fn ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m1_sep ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6j_app ++
  ConLecheX86.F2.Prove.F1.PsLines.c_n1_zero ++ ConLecheX86.F2.Prove.F1.PsLines.c_n1_nodigit ++
  ConLecheX86.F2.Prove.F1.PsLines.c_n1_long ++ ConLecheX86.F2.Prove.F1.PsLines.c_n1_l8 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_n1_body ++ ConLecheX86.F2.Prove.F1.PsLines.c_n1_test ++
  ConLecheX86.F2.Prove.F1.PsLines.c_n1_none ++ ConLecheX86.F2.Prove.F1.PsLines.c_ie ++
  ConLecheX86.F2.Prove.F1.PsLines.c_t6j_lam ++ ConLecheX86.F2.Prove.F1.PsLines.c_lbi1 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_lbi2 ++ ConLecheX86.F2.Prove.F1.PsLines.c_lbi3 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_lbody ++ ConLecheX86.F2.Prove.F1.PsLines.c_lbm ++ ConLecheX86.F2.Prove.F1.PsLines.c_m2_ret ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m2_sep ++ ConLecheX86.F2.Prove.F1.PsLines.c_m3_ret ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m3_sep ++ ConLecheX86.F2.Prove.F1.PsLines.c_m4_ret ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m4_sep ++ ConLecheX86.F2.Prove.F1.PsLines.c_lam_mk ++ ConLecheX86.F2.Prove.F1.PsLines.c_pi ++
  ConLecheX86.F2.Prove.F1.PsLines.c_pbi1 ++ ConLecheX86.F2.Prove.F1.PsLines.c_pbi2 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_pbi3 ++ ConLecheX86.F2.Prove.F1.PsLines.c_pbody ++ ConLecheX86.F2.Prove.F1.PsLines.c_pbm ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m5_ret ++ ConLecheX86.F2.Prove.F1.PsLines.c_m5_sep ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m6_ret ++ ConLecheX86.F2.Prove.F1.PsLines.c_m6_sep ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m7_ret ++ ConLecheX86.F2.Prove.F1.PsLines.c_m7_sep ++
  ConLecheX86.F2.Prove.F1.PsLines.c_t6j_pi ++ ConLecheX86.F2.Prove.F1.PsLines.c_pi_mk ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6m_fn ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m1_ret ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6m_app ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6z_app ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6p_app ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6n_app ++
  ConLecheX86.F2.Prove.F1.PsLines.c_t6i_app ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6m_lam ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6z_lam ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6p_lam ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6n_lam ++
  ConLecheX86.F2.Prove.F1.PsLines.c_t6i_lam ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6m_pi ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6z_pi ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6p_pi ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6n_pi ++
  ConLecheX86.F2.Prove.F1.PsLines.c_t6i_pi ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6c_app ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6c_lam ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6c_pi ++ ConLecheX86.F2.Prove.F1.PsLines.c_m1_zero ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m1_nodigit ++ ConLecheX86.F2.Prove.F1.PsLines.c_m1_long ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m1_l8 ++ ConLecheX86.F2.Prove.F1.PsLines.c_m1_body ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m1_test ++ ConLecheX86.F2.Prove.F1.PsLines.c_m1_none ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m2_zero ++ ConLecheX86.F2.Prove.F1.PsLines.c_m2_nodigit ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m2_long ++ ConLecheX86.F2.Prove.F1.PsLines.c_m2_l8 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m2_body ++ ConLecheX86.F2.Prove.F1.PsLines.c_m2_test ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m2_none ++ ConLecheX86.F2.Prove.F1.PsLines.c_m3_zero ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m3_nodigit ++ ConLecheX86.F2.Prove.F1.PsLines.c_m3_long ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m3_l8 ++ ConLecheX86.F2.Prove.F1.PsLines.c_m3_body ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m3_test ++ ConLecheX86.F2.Prove.F1.PsLines.c_m3_none ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m4_zero ++ ConLecheX86.F2.Prove.F1.PsLines.c_m4_nodigit ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m4_long ++ ConLecheX86.F2.Prove.F1.PsLines.c_m4_l8 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m4_body ++ ConLecheX86.F2.Prove.F1.PsLines.c_m4_test ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m4_none ++ ConLecheX86.F2.Prove.F1.PsLines.c_m5_zero ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m5_nodigit ++ ConLecheX86.F2.Prove.F1.PsLines.c_m5_long ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m5_l8 ++ ConLecheX86.F2.Prove.F1.PsLines.c_m5_body ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m5_test ++ ConLecheX86.F2.Prove.F1.PsLines.c_m5_none

/-- The blocks of `ps_lines` after the second part of the name's copy. -/
def suf6 : Program :=
  ConLecheX86.F2.Prove.F1.PsLines.c_m7_zero ++ ConLecheX86.F2.Prove.F1.PsLines.c_m7_nodigit ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m7_long ++ ConLecheX86.F2.Prove.F1.PsLines.c_m7_l8 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m7_body ++ ConLecheX86.F2.Prove.F1.PsLines.c_m7_test ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m7_none

omit [XHost] in
/-- The out-of-line blocks of the name's copy are the copy's second part. -/
theorem m6_out :
    ConLecheX86.F2.Prove.F1.PsLines.c_m6_zero ++ ConLecheX86.F2.Prove.F1.PsLines.c_m6_nodigit ++
    ConLecheX86.F2.Prove.F1.PsLines.c_m6_long ++ ConLecheX86.F2.Prove.F1.PsLines.c_m6_l8 ++
    ConLecheX86.F2.Prove.F1.PsLines.c_m6_body ++ ConLecheX86.F2.Prove.F1.PsLines.c_m6_test ++
    ConLecheX86.F2.Prove.F1.PsLines.c_m6_none =
      outT l6 (tailQ9 l6) := rfl

omit [XHost] in
/-- The code around the second part of the name's copy. -/
theorem m6_split : ConLecheX86.F2.Prove.F1.PsLines.code = pre6 ++ (
    ConLecheX86.F2.Prove.F1.PsLines.c_m6_zero ++ ConLecheX86.F2.Prove.F1.PsLines.c_m6_nodigit ++
    ConLecheX86.F2.Prove.F1.PsLines.c_m6_long ++ ConLecheX86.F2.Prove.F1.PsLines.c_m6_l8 ++
    ConLecheX86.F2.Prove.F1.PsLines.c_m6_body ++ ConLecheX86.F2.Prove.F1.PsLines.c_m6_test ++
    ConLecheX86.F2.Prove.F1.PsLines.c_m6_none) ++ suf6 := by
  simp only [ConLecheX86.F2.Prove.F1.PsLines.code, pre6, suf6, List.append_assoc]

/-- The place of the second part of the name's copy. -/
theorem m6_at {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) :
    XInfixAt (outT l6 (tailQ9 l6)) (k + pre6.length) := by
  rw [← m6_out]
  rw [m6_split] at hk
  exact xinfix_mid hk

/-- The blocks of `ps_lines` before the second part of the type's copy. -/
def pre7 : Program :=
  ConLecheX86.F2.Prove.F1.PsLines.c_entry ++ ConLecheX86.Prove.F1.PsLines.b1 ++
  ConLecheX86.Prove.F1.PsLines.b2 ++ ConLecheX86.Prove.F1.PsLines.b3 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_app ++ ConLecheX86.F2.Prove.F1.PsLines.c_n1_ret ++
  ConLecheX86.F2.Prove.F1.PsLines.c_n1_sep ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6j_fn ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m1_sep ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6j_app ++
  ConLecheX86.F2.Prove.F1.PsLines.c_n1_zero ++ ConLecheX86.F2.Prove.F1.PsLines.c_n1_nodigit ++
  ConLecheX86.F2.Prove.F1.PsLines.c_n1_long ++ ConLecheX86.F2.Prove.F1.PsLines.c_n1_l8 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_n1_body ++ ConLecheX86.F2.Prove.F1.PsLines.c_n1_test ++
  ConLecheX86.F2.Prove.F1.PsLines.c_n1_none ++ ConLecheX86.F2.Prove.F1.PsLines.c_ie ++
  ConLecheX86.F2.Prove.F1.PsLines.c_t6j_lam ++ ConLecheX86.F2.Prove.F1.PsLines.c_lbi1 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_lbi2 ++ ConLecheX86.F2.Prove.F1.PsLines.c_lbi3 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_lbody ++ ConLecheX86.F2.Prove.F1.PsLines.c_lbm ++ ConLecheX86.F2.Prove.F1.PsLines.c_m2_ret ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m2_sep ++ ConLecheX86.F2.Prove.F1.PsLines.c_m3_ret ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m3_sep ++ ConLecheX86.F2.Prove.F1.PsLines.c_m4_ret ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m4_sep ++ ConLecheX86.F2.Prove.F1.PsLines.c_lam_mk ++ ConLecheX86.F2.Prove.F1.PsLines.c_pi ++
  ConLecheX86.F2.Prove.F1.PsLines.c_pbi1 ++ ConLecheX86.F2.Prove.F1.PsLines.c_pbi2 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_pbi3 ++ ConLecheX86.F2.Prove.F1.PsLines.c_pbody ++ ConLecheX86.F2.Prove.F1.PsLines.c_pbm ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m5_ret ++ ConLecheX86.F2.Prove.F1.PsLines.c_m5_sep ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m6_ret ++ ConLecheX86.F2.Prove.F1.PsLines.c_m6_sep ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m7_ret ++ ConLecheX86.F2.Prove.F1.PsLines.c_m7_sep ++
  ConLecheX86.F2.Prove.F1.PsLines.c_t6j_pi ++ ConLecheX86.F2.Prove.F1.PsLines.c_pi_mk ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6m_fn ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m1_ret ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6m_app ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6z_app ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6p_app ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6n_app ++
  ConLecheX86.F2.Prove.F1.PsLines.c_t6i_app ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6m_lam ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6z_lam ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6p_lam ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6n_lam ++
  ConLecheX86.F2.Prove.F1.PsLines.c_t6i_lam ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6m_pi ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6z_pi ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6p_pi ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6n_pi ++
  ConLecheX86.F2.Prove.F1.PsLines.c_t6i_pi ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6c_app ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6c_lam ++ ConLecheX86.F2.Prove.F1.PsLines.c_t6c_pi ++ ConLecheX86.F2.Prove.F1.PsLines.c_m1_zero ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m1_nodigit ++ ConLecheX86.F2.Prove.F1.PsLines.c_m1_long ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m1_l8 ++ ConLecheX86.F2.Prove.F1.PsLines.c_m1_body ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m1_test ++ ConLecheX86.F2.Prove.F1.PsLines.c_m1_none ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m2_zero ++ ConLecheX86.F2.Prove.F1.PsLines.c_m2_nodigit ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m2_long ++ ConLecheX86.F2.Prove.F1.PsLines.c_m2_l8 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m2_body ++ ConLecheX86.F2.Prove.F1.PsLines.c_m2_test ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m2_none ++ ConLecheX86.F2.Prove.F1.PsLines.c_m3_zero ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m3_nodigit ++ ConLecheX86.F2.Prove.F1.PsLines.c_m3_long ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m3_l8 ++ ConLecheX86.F2.Prove.F1.PsLines.c_m3_body ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m3_test ++ ConLecheX86.F2.Prove.F1.PsLines.c_m3_none ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m4_zero ++ ConLecheX86.F2.Prove.F1.PsLines.c_m4_nodigit ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m4_long ++ ConLecheX86.F2.Prove.F1.PsLines.c_m4_l8 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m4_body ++ ConLecheX86.F2.Prove.F1.PsLines.c_m4_test ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m4_none ++ ConLecheX86.F2.Prove.F1.PsLines.c_m5_zero ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m5_nodigit ++ ConLecheX86.F2.Prove.F1.PsLines.c_m5_long ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m5_l8 ++ ConLecheX86.F2.Prove.F1.PsLines.c_m5_body ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m5_test ++ ConLecheX86.F2.Prove.F1.PsLines.c_m5_none ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m6_zero ++ ConLecheX86.F2.Prove.F1.PsLines.c_m6_nodigit ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m6_long ++ ConLecheX86.F2.Prove.F1.PsLines.c_m6_l8 ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m6_body ++ ConLecheX86.F2.Prove.F1.PsLines.c_m6_test ++
  ConLecheX86.F2.Prove.F1.PsLines.c_m6_none

omit [XHost] in
/-- The out-of-line blocks of the type's copy are the copy's second part. -/
theorem m7_out :
    ConLecheX86.F2.Prove.F1.PsLines.c_m7_zero ++ ConLecheX86.F2.Prove.F1.PsLines.c_m7_nodigit ++
    ConLecheX86.F2.Prove.F1.PsLines.c_m7_long ++ ConLecheX86.F2.Prove.F1.PsLines.c_m7_l8 ++
    ConLecheX86.F2.Prove.F1.PsLines.c_m7_body ++ ConLecheX86.F2.Prove.F1.PsLines.c_m7_test ++
    ConLecheX86.F2.Prove.F1.PsLines.c_m7_none =
      outT l7 (tailL10 l7) := rfl

omit [XHost] in
/-- The code around the second part of the type's copy. -/
theorem m7_split : ConLecheX86.F2.Prove.F1.PsLines.code = pre7 ++ (
    ConLecheX86.F2.Prove.F1.PsLines.c_m7_zero ++ ConLecheX86.F2.Prove.F1.PsLines.c_m7_nodigit ++
    ConLecheX86.F2.Prove.F1.PsLines.c_m7_long ++ ConLecheX86.F2.Prove.F1.PsLines.c_m7_l8 ++
    ConLecheX86.F2.Prove.F1.PsLines.c_m7_body ++ ConLecheX86.F2.Prove.F1.PsLines.c_m7_test ++
    ConLecheX86.F2.Prove.F1.PsLines.c_m7_none) ++ [] := by
  simp only [ConLecheX86.F2.Prove.F1.PsLines.code, pre7, List.append_assoc, List.append_nil]

/-- The place of the second part of the type's copy. -/
theorem m7_at {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) :
    XInfixAt (outT l7 (tailL10 l7)) (k + pre7.length) := by
  rw [← m7_out]
  rw [m7_split] at hk
  exact xinfix_mid hk

end ConLecheX86.Hand.Prove.F1.PsLinesPbodySite403
