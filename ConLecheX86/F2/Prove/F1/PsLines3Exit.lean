import ConLecheX86.F2.Prove.F1.PsLines2AppIe
import ConLecheX86.F2.Prove.F1.PsLines3Mask
import ConLecheX86.F2.Prove.F1.PsLines3Cuts
import ConLecheX86.F2.Prove.F1.PsLines3Code

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

theorem LpStW.pred {kw : List UInt8} {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {n j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData} (h : LpStW kw LG room dc x t n j p q g s)
    (h3 : 3 ≤ n) (h9 : n ≤ 9) : PredSt p.exprs.size s.regs.r12.toBitVec s.regs.r13.toBitVec g.off g.ie g.fn := by
  obtain ⟨d1, d2, h1, h2, h4, -, -, h5, h6⟩ := h.due
  obtain ⟨hl, hl9⟩ := h.last
  refine .live n d1 d2 h3 h9 h1 h2 h4 h5 h6 h.r11.1 hl fun hn => ?_
  obtain ⟨d1', hi, hd⟩ := hl9 hn
  rw [ieW_inj (h2.symm.trans hi)]; exact hd

theorem LpStW.regs {kw : List UInt8} {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {n j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData} (h : LpStW kw LG room dc x t n j p q g s)
    (h3 : 3 ≤ n) (h9 : n ≤ 9) : LoopRegs LG room dc x t j p q g s :=
  ⟨h.core, h.rbx, fun _ => h.r11, h.pred h3 h9⟩

/-- The loop's words, set for `n` digits, are in order between the loops. -/
theorem lp_inv {S : BitVec 64} {n : Nat} (h6 : 6 ≤ n) (h8 : n ≤ 8) : LpCells S n ⊢ LpInv S := by
  refine entails_trans ?_ (sepExists_intro (P := fun w => ∃∗ v : BitVec 64, ⌜w = 99#32 ∨ ∃ n : Nat, 6 ≤ n ∧ n ≤ 8 ∧
    w = BitVec.ofInt 32 ((n : Int) - 8) ∧ v = tailW n⌝ ∗ LpWords S w v) (BitVec.ofInt 32 ((n : Int) - 8)))
  refine entails_trans ?_ (sepExists_intro (P := fun v => ⌜BitVec.ofInt 32 ((n : Int) - 8) = 99#32 ∨ ∃ m : Nat, 6 ≤ m ∧ m ≤ 8 ∧
    BitVec.ofInt 32 ((n : Int) - 8) = BitVec.ofInt 32 ((m : Int) - 8) ∧ v = tailW m⌝ ∗ LpWords S (BitVec.ofInt 32 ((n : Int) - 8)) v) (tailW n))
  exact pure_intro (Or.inr ⟨n, h6, h8, rfl, rfl⟩)

theorem lp_mem {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd}
    {r : BitVec 64} {m : DataMem} {n : Nat} (h6 : 6 ≤ n) (h8 : n ≤ 8)
    (hm : m ⊨ LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ R) ra t q g r) : m ⊨ LoopMem dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t q g r := by
  simp only [LoopMem, ← sepConj_assoc] at hm ⊢
  exact Satisfies.mono (sepConj_mono_left (sepConj_mono_right (lp_inv h6 h8))) hm

omit [XHost] in
/-- The arena's top as the ways out write it: three units behind the last node. -/
theorem top_w {r : BitVec 64} {n : Nat} (h : r.toNat + 3 = n) : r + 3#64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← h]

set_option maxHeartbeats 4000000 in
theorem x_gen {k : Nat} (hk : XInfixAt lcode k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    {T : MachineState → Prop}
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
    (hgen : GenH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T) :
    (xcuts LG room dc x R ra t n).Region (fun st => Runs st.pc st.data T) (.gen j p q g c0 t0) := by
  xenter hk
  have h0 := hpre
  obtain ⟨-, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, -, -, -⟩ := h0.core
  have hsz := hok.1.ex.size
  have hS := hacc.1.state
  rw [← h14] at hS
  have h9 := h0.r9
  rw [← hsz] at h9
  have htw := top_w h0.top
  simp only [LoopMem, PCells, IdCells, toW, StoreCells2]
  rw [← h14, ← h15]
  xrun hk stops ["ps_lines__gen"]
  exact exit_end fun m hm => hgen g _ ((h0.regs (by omega) (by omega)).same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl)
    (lp_mem h6 h8 (by simp only [LoopMem, PCells, IdCells, toW, StoreCells2]; rw [← h14, ← h15]; rw [h9, htw] at hm; xsep hm))

theorem LpStW.cnt0 {kw : List UInt8} {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {n j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData} (h : LpStW kw LG room dc x t n j p q g s) :
    LoopCnt x j q g :=
  CntOK.less h.cnt h.low.1 (by rw [lpCnt_toInt h.low.1 h.low.2]; omega)

/-- What the first form's parts ask inside the line. -/
theorem LpStW.ln {kw : List UInt8} {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {n j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData} (h : LpStW kw LG room dc x t n j p q g s)
    (h3 : 3 ≤ n) (h9 : n ≤ 9) {P : List UInt8} (hw : Win (bytesU x.L) (off x.ls j) P) (hn : (10 : UInt8) ∉ P) :
    Ln LG room dc x t j p q g P s := ⟨h.regs h3 h9, h.lt, hw, hn, h.r10, h.cnt0⟩

theorem win_app6 {Z : List UInt8} {o : Nat} (h : Win Z o kApp0) : Win Z o kApp6 :=
  ConLecheX86.Prove.F1.PsLines.win_sub h 0 _ (by decide) (by decide)

omit [XHost] in
theorem ArgOK.nlf {P : List UInt8} {a : Nat} (h : ArgOK P a) : (10 : UInt8) ∉ P := by
  obtain ⟨sA, rfl, h1⟩ := h
  simp only [List.mem_append, not_or]; exact ⟨by decide, h1.1⟩

omit [XHost] in
theorem FnOK.nlf {P : List UInt8} {a f : Nat} (h : FnOK P a f) : (10 : UInt8) ∉ P := by
  obtain ⟨sA, sF, rfl, h1, h2⟩ := h
  simp only [List.mem_append, not_or]; exact ⟨⟨⟨by decide, h1.1⟩, by decide⟩, h2.1⟩

omit [XHost] in
theorem _root_.BitVec.sub_add_comm_14 (N : BitVec 64) : N - 8#64 + 14#64 = N + BitVec.ofNat 64 6 := by
  rw [show (14#64) = 8#64 + BitVec.ofNat 64 6 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]

set_option maxHeartbeats 4000000 in
theorem x_slow {k : Nat} (hk : XInfixAt lcode k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    {T : MachineState → Prop}
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
    (hon : OnH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T) :
    (xcuts LG room dc x R ra t n).Region (fun st => Runs st.pc st.data T) (.slow j p q g c0 t0) := by
  xenter hk
  have h0 := hpre
  obtain ⟨-, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, -, -, -⟩ := h0.core
  have hsz := hok.1.ex.size
  have hS := hacc.1.state
  rw [← h14] at hS
  have h9 := h0.r9
  rw [← hsz] at h9
  have htw := top_w h0.top
  simp only [LoopMem, PCells, IdCells, toW, StoreCells2]
  rw [← h14, ← h15]
  xrun hk stops ["ps_lines__app_on"]
  exact exit_end fun m hm => hon g _ (h0.ln (by omega) (by omega) (win_app6 h0.win) (by decide)).same (lp_mem h6 h8 (by simp only [LoopMem, PCells, IdCells, toW, StoreCells2]; rw [← h14, ← h15]; rw [h9, htw] at hm; xsep hm))

set_option maxHeartbeats 4000000 in
theorem x_out {k : Nat} (hk : XInfixAt lcode k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    {T : MachineState → Prop}
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a f : Nat)
    (hie : IeH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T) :
    (xcuts LG room dc x R ra t n).Region (fun st => Runs st.pc st.data T) (.out j p q g c0 t0 P a f) := by
  xenter hk
  obtain ⟨h0, ⟨hFn, hw, ha, hf, hsi, hdi, hdx⟩, hca, hcf⟩ := hpre
  obtain ⟨-, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, -, -, -⟩ := h0.core
  have hsz := hok.1.ex.size
  have hS := hacc.1.state
  have hX := acc_xm hacc
  rw [← h14] at hS
  have h9 := h0.r9
  have m0 := lp_exm (dc := dc) (x := x) (R := LpCells t.regs.r14.toBitVec n ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) h0.r8 h0.xlen h9 h0.bigx
  have k0 := RdOK.of_wr (lp_exmok hX h0.r8 h0.xlen h9 h0.bigx)
  have htw := top_w h0.top
  have h10 : s.regs.r10.toBitVec = BitVec.ofNat 64 n - 8#64 := by
    obtain ⟨d1, d2, h1, -⟩ := h0.due
    rw [h0.r10, h1, sext_off (by omega) (by omega)]
  xstep 2
  clear m0 k0
  rw [← hsz] at h9
  simp only [LoopMem, RdCells, MkCells, PCells, IdCells, toW, StoreCells2]
  rw [← h14, ← h15]
  xrun hk stops ["ps_lines__app_ie"]
  refine exit_end fun m hm => ?_
  refine hie { g with macc := lpM p q } P a f _ ((h0.setAcc (lpM p q)).ln (by omega) (by omega) hw hFn.nlf).same hFn ha hf hsi hdi ⟨hca, hcf⟩ ?_ (lp_mem h6 h8 ?_)
  · show s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 14#64 = _
    refine Eq.trans ?_ hdx
    rw [h10, BitVec.ofNat_add, BitVec.add_assoc, BitVec.sub_add_comm_14]
  · simp only [LoopMem, RdCells, MkCells, PCells, IdCells, toW, StoreCells2]
    rw [← h14, ← h15]
    rw [h9, htw] at hm
    xsep hm

set_option maxHeartbeats 4000000 in
/-- The function is no loop's, the argument is the line before: its mask is the word of the line. -/
theorem x_ffar {k : Nat} (hk : XInfixAt lcode k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    {T : MachineState → Prop}
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a : Nat) :
    (xcuts LG room dc x R ra t n).Region (fun st => Runs st.pc st.data T) (.ffar j p q g c0 t0 P a) := by
  xenter hk
  obtain ⟨h0, hA, hla⟩ := hpre
  obtain ⟨-, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, -, -, -⟩ := h0.core
  have hsz := hok.1.ex.size
  have hS := hacc.1.state
  have hX := acc_xm hacc
  rw [← h14] at hS
  have h9 := h0.r9
  have m0 := lp_exmp (dc := dc) (x := x) (R := LpCells t.regs.r14.toBitVec n ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) h0.r8 h0.xlen h9 h0.r11.1 (Nat.le_of_lt h0.bigx)
  have k0 := RdOK.of_wr (lp_exmokp hX h0.r8 h0.xlen h9 h0.r11.1 (Nat.le_of_lt h0.bigx))
  have hca := h0.cov_at (a := a) hA.2.2.1
  xstep 2
  clear m0 k0
  simp only [LoopMem, RdCells, MkCells, PCells, IdCells, toW, StoreCells2]
  rw [← h14, ← h15]
  xrun hk stops ["ps_lines__x_ffar3"]
  xcut (.ffar3 j p q { g with macc := q.ids.exm.getD (p.exprs.size - 1) 0#32 } c0 t0 P a)
  · exact ⟨⟨(h0.setAcc _).core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, h0.lt, h0.win, h0.rbx, h0.r8, h0.r9, h0.r10, h0.r11, h0.top, h0.due, h0.last, h0.low, h0.cnt⟩, hA, by rw [hla] at hca ⊢; exact hca⟩
  · simp only [LoopMem, RdCells, MkCells, PCells, IdCells, toW, StoreCells2]
    rw [← h14, ← h15]
    xsep hm
  · exact Nat.add_lt_add_left (by decide) _

set_option maxHeartbeats 4000000 in
/-- The same behind an argument whose mask is laid at the next number's place. -/
theorem x_ffar2 {k : Nat} (hk : XInfixAt lcode k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    {T : MachineState → Prop}
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a : Nat) :
    (xcuts LG room dc x R ra t n).Region (fun st => Runs st.pc st.data T) (.ffar2 j p q g c0 t0 P a) := by
  xenter hk
  obtain ⟨h0, hA, hca⟩ := hpre
  obtain ⟨-, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, -, -, -⟩ := h0.core
  have hsz := hok.1.ex.size
  have hS := hacc.1.state
  have hX := acc_xm hacc
  rw [← h14] at hS
  have h9 := h0.r9
  have m0 := lp_exm (dc := dc) (x := x) (R := LpCells t.regs.r14.toBitVec n ∗ R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) h0.r8 h0.xlen h9 h0.bigx
  have k0 := RdOK.of_wr (lp_exmok hX h0.r8 h0.xlen h9 h0.bigx)
  xstep 2
  clear m0 k0
  simp only [LoopMem, RdCells, MkCells, PCells, IdCells, toW, StoreCells2]
  rw [← h14, ← h15]
  xrun hk stops ["ps_lines__x_ffar3"]
  xcut (.ffar3 j p q { g with macc := lpM p q } c0 t0 P a)
  · exact ⟨⟨(h0.setAcc _).core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, h0.lt, h0.win, h0.rbx, h0.r8, h0.r9, h0.r10, h0.r11, h0.top, h0.due, h0.last, h0.low, h0.cnt⟩, hA, hca⟩
  · simp only [LoopMem, RdCells, MkCells, PCells, IdCells, toW, StoreCells2]
    rw [← h14, ← h15]
    xsep hm
  · exact Nat.add_lt_add_left (by decide) _

set_option maxHeartbeats 4000000 in
/-- The function read by the first form; the word of the line covers the argument. -/
theorem x_ffar3 {k : Nat} (hk : XInfixAt lcode k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    {T : MachineState → Prop}
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a : Nat)
    (hfn : FnreadH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j T p q) :
    (xcuts LG room dc x R ra t n).Region (fun st => Runs st.pc st.data T) (.ffar3 j p q g c0 t0 P a) := by
  xenter hk
  obtain ⟨h0, ⟨hA, hw, ha, hsi, hdx⟩, hca⟩ := hpre
  obtain ⟨-, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, -, -, -⟩ := h0.core
  have hsz := hok.1.ex.size
  have hS := hacc.1.state
  rw [← h14] at hS
  have h9 := h0.r9
  rw [← hsz] at h9
  have htw := top_w h0.top
  have hF := h0.ln (by omega) (by omega) hw hA.nlf
  have r0 : X86WP.MemRd (Satisfies (LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ R) ra t q g s.regs.rsp.toBitVec)) s.regs.rdx.toBitVec .W64
      (win x.L (off x.ls j + P.length)) :=
    hF.rd (R := LpCells t.regs.r14.toBitVec n ∗ R) (ra := ra) (g' := g) s.regs.rsp.toBitVec 0 .W64 (by decide) hdx
  have k0 := hF.rdok 0 8 (by decide) hdx
  have hrm := hF.inb (c := 64) (by omega)
  simp only [LoopMem, PCells, IdCells, toW, StoreCells2]
  rw [← h14, ← h15]
  xstep 5
  refine X86WP.wpS_conseq (M' := Satisfies (LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ R) ra t q g s.regs.rsp.toBitVec))
    (fun m hm => by simp only [LoopMem, PCells, IdCells, toW, StoreCells2]; rw [← h14, ← h15]; rw [h9, htw] at hm; xsep hm) ?_
  xrun hk stops ["ps_lines__fnread"]
  refine exit_end fun m hm => hfn g P a _ ⟨hF.same, hA, ha, hsi, hca, hdx, ?_, fun h => Bool.noConfusion h⟩ rfl (lp_mem h6 h8 hm)
  show s.regs.rbx.toBitVec + 14#64 = _
  rw [h0.rbx, BitVec.add_assoc, show (14#64) = BitVec.ofNat 64 14 from rfl, BitVec.ofNat_add_ofNat]

set_option maxHeartbeats 4000000 in
theorem x_carry {k : Nat} (hk : XInfixAt lcode k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    {T : MachineState → Prop}
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
    (hcarry : CarryH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T) :
    (xcuts LG room dc x R ra t n).Region (fun st => Runs st.pc st.data T) (.carry j p q g c0 t0) := by
  xenter hk
  obtain ⟨⟨hcore, hj, hbx, hr8, hr9, hr10, hpos, hr11, htop⟩, hlive, h13, h57, hcnt⟩ := hpre
  obtain ⟨-, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, -, -, -⟩ := id hcore
  have hsz := hok.1.ex.size
  have hS := hacc.1.state
  rw [← h14] at hS
  have h9 := hr9
  rw [← hsz] at h9
  have htw := top_w htop
  have hsub : s.regs.r13.toBitVec - 72057594037927936#64 = s.regs.r12.toBitVec := by rw [h13]; exact BitVec.add_sub_cancel _ _
  simp only [LoopMem, PCells, IdCells, toW, StoreCells2]
  rw [← h14, ← h15]
  xrun hk stops ["ps_lines__carry"]
  rw [hsub]
  have hu : s.regs.r12.toBitVec.ult 4107282860161892352#64 = false := by
    cases hc : s.regs.r12.toBitVec.ult 4107282860161892352#64 with
    | false => rfl
    | true =>
      exfalso
      rw [ult_nat (by decide)] at hc
      unfold byteAt at h57
      rw [show 2 ^ (8 * 7) = 72057594037927936 from rfl] at h57
      omega
  refine exit_end fun m hm => hcarry g _ ⟨hcore.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hbx, ⟨hpos, hr11⟩, ?_⟩ hcnt rfl hu (lp_mem h6 h8 (by simp only [LoopMem, PCells, IdCells, toW, StoreCells2]; rw [← h14, ← h15]; rw [h9, htw] at hm; xsep hm))
  obtain ⟨d1, d2, e1, e2, e3, -, -, e4, e5⟩ := hlive
  exact MidSt.live n d1 d2 (by omega) (by omega) e1 e2 e3 e4 e5

set_option maxHeartbeats 4000000 in
theorem x_noroom {k : Nat} (hk : XInfixAt lcode k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    {T : MachineState → Prop}
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd)
    (hon : OnH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T) :
    (xcuts LG room dc x R ra t n).Region (fun st => Runs st.pc st.data T) (.noroom j p q g) := by
  xenter hk
  obtain ⟨hL, hj, hw, hr10⟩ := hpre
  obtain ⟨hsp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hstk, -, -⟩ := id hL.1
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  simp only [LoopMem]
  xrun hk stops ["ps_lines__app_on"]
  refine exit_end fun m hm => hon { g with cnt := 0#64 } _
    ⟨⟨?_, hL.2.1, hL.2.2.1, hL.2.2.2⟩, hj, win_app6 hw, by decide, hr10, CntOK.zero _ _ _ _ _ _ _⟩ (lp_mem h6 h8 (by simp only [LoopMem, rdCells_loc]; xsep hm))
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20⟩ := hL.1
  exact ⟨a1, a2, a3, a4, a5, Kept.trans' a6 ⟨rfl, rfl, rfl, rfl⟩, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    ⟨a20.name, a20.pnam, a20.num, a20.nam, a20.lst, a20.lim, a20.bare⟩⟩

end ConLecheX86.F2.Prove.F1.PsLines2
