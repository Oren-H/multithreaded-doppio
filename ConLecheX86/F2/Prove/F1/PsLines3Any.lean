import ConLecheX86.F2.Prove.F1.PsLines3Top
import ConLecheX86.F2.Prove.F1.PsLines3NOld

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

set_option maxHeartbeats 4000000 in
theorem x_any {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8n : n ≤ 8)
    {T : MachineState → Prop} (hWd : X86WP.RdOK (t.regs.r14.toBitVec + 2425088#64) 152)
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 a f : Nat) :
    (xcuts LG room dc x R ra t n).Region (fun st => Runs st.pc st.data T) (.any j p q g c0 a f) := by
  xenter hk
  obtain ⟨hL, h9, h8⟩ := hpre
  have hF := hL.lnF
  have h14 := hF.r14
  have h15 := hF.r15
  have hio := hF.img
  have hSt := hF.acc.state
  have hF32 : BitVec.setWidth 32 s.regs.rdi.toBitVec = exAt q.ids f := by
    rw [hF.rdi]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  have hA32 : BitVec.setWidth 32 s.regs.rsi.toBitVec = exAt q.ids a := by
    rw [hF.rsi]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  have htop64 : q.img.top < 2 ^ 64 := by
    have h1 := hio.st.limit
    have h2 := hio.st.wf2.cap_le
    have h3 := hF.arena
    omega
  have hWp := PLift.up hWd
  clear hWd
  have hrT : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ R) ra t (qNe q c0) g s.regs.rsp.toBitVec))
      (s.regs.r14.toBitVec + 72#64) .W64 (BitVec.ofNat 64 q.img.top) := by
    refine MemRd.of_pts64 (F := LoopFr dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ R) ra t (qNe q c0).vi (qNe q c0).ids (qNe q c0).wi g s.regs.rsp.toBitVec ∗
        (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec q.img.us) ∗ ((s.regs.r14.toBitVec + 80#64) ↦₆₄ BitVec.ofNat 64 q.img.limit) ∗
        ((s.regs.r14.toBitVec + 88#64) ↦₆₄ BitVec.ofNat 64 (q.img.limit - 3)) ∗ HotCellsApp2 s.regs.r14.toBitVec q.img.tapp ∗
        HotCellsLam2 s.regs.r14.toBitVec q.img.tlam ∗ HotCellsPi2 s.regs.r14.toBitVec q.img.tpi) ?_
    rw [loopMem_store, ← h14, ← h15]; simp only [StoreCells2]; xent
  xstep 7
  ·
    rename_i hne
    rw [hF32, hA32] at hne ⊢
    xcut (.nold j p q g c0 a f)
    · refine ⟨⟨hL.core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hL.step, hL.len, hL.next, hL.a_lt, hL.f_lt, hL.rsi, hL.rdi, hL.rbx, hL.r10, hL.due, hL.low, hL.cnt⟩, h9,
        max_eax, fun h => ?_⟩
      rw [beq_eq_false_iff_ne] at hne
      apply hne
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      have h' : (BitVec.setWidth 64 (if (exAt q.ids f).ult (exAt q.ids a) = true then exAt q.ids a else exAt q.ids f) + 3#64).toNat = q.img.top := h
      rw [h', Nat.mod_eq_of_lt htop64]
    · exact hm
    · exact Nat.lt_succ_self _
  ·
    rename_i heq
    rw [hF32, hA32] at heq ⊢
    have hWd := hWp.down
    have e8 : (t.regs.r14.toBitVec + 2425096#64 - (t.regs.r14.toBitVec + 2425088#64)).toNat = 8 := by
      rw [show t.regs.r14.toBitVec + 2425096#64 = t.regs.r14.toBitVec + 2425088#64 + 8#64 by rw [BitVec.add_assoc]; rfl, X86WP.bv_add_sub_cancel_left]; rfl
    have e16 : (t.regs.r14.toBitVec + 2425104#64 - (t.regs.r14.toBitVec + 2425088#64)).toNat = 16 := by
      rw [show t.regs.r14.toBitVec + 2425104#64 = t.regs.r14.toBitVec + 2425088#64 + 16#64 by rw [BitVec.add_assoc]; rfl, X86WP.bv_add_sub_cancel_left]; rfl
    have w1 : X86WP.RdOK (s.regs.r14.toBitVec + 2425096#64) 8 := by rw [h14]; exact hWd.within (by rw [e8]; decide)
    have w2 : X86WP.RdOK (s.regs.r14.toBitVec + 2425104#64) 8 := by rw [h14]; exact hWd.within (by rw [e16]; decide)
    have hax : (BitVec.setWidth 64 (if (exAt q.ids f).ult (exAt q.ids a) = true then exAt q.ids a else exAt q.ids f) + 3#64).toNat = q.img.top := by
      rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htop64]
    have hmx := max_eax (F := exAt q.ids f) (A := exAt q.ids a)
    rw [hax] at hmx
    refine lnode_wpS (nd := n) hLG hV (hF.same) (by omega) h8 h9 hax hmx.symm w1 ?_
    clear w1 hrT hWd e8 e16
    intro s' p' q' hrsp hr14 hon hwr
    rw [← hr14] at w2
    have hrd : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ R) ra t (qNe q' c0) g s.regs.rsp.toBitVec))
        (s'.regs.r14.toBitVec + 2425104#64) .W64 4179340454199820288#64 := by
      rw [hr14, h14]
      exact MemRd.of_pts64 (by simp only [LoopMem, LpWords]; xent)
    have hmem' : ∀ (r : BitVec 64) (m : DataMem), r = s.regs.rsp.toBitVec →
        Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ R) ra t (qNe q' c0) g s.regs.rsp.toBitVec) m →
        Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ R) ra t (qNe q' c0) g r) m := by
      intro r m e hm; subst e; exact hm
    have hjn := hL.next.1
    xrun hk stops ["ps_lines__x_on", "ps_lines__x_wrap"]
    · rename_i hu
      have hon := hon hu
      xcut (.on (j + 1) p' q' g c0)
      · exact ⟨hon.core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hon.lt, hon.win, hon.rbx, hon.r8, hon.r9, hon.r10, hon.r11, hon.due, hon.last, hon.low, hon.cnt⟩
      · exact hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hrsp]) hm
      · show (2 ^ 33 + 40) * (x.ls.length - (j + 1)) + 20 < (2 ^ 33 + 40) * (x.ls.length - j) + 12
        omega
    · rename_i hu
      obtain ⟨⟨a1, a2⟩, b1⟩ := hwr hu
      xcut (.wrap (j + 1) p' q' g c0)
      · exact ⟨⟨a1.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, a2⟩, b1⟩
      · exact hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hrsp]) hm
      · show (2 ^ 33 + 40) * (x.ls.length - (j + 1)) + 22 < (2 ^ 33 + 40) * (x.ls.length - j) + 12
        omega

set_option maxHeartbeats 4000000 in
theorem z_any {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64)
    {T : MachineState → Prop} (hWd : X86WP.RdOK (t.regs.r14.toBitVec + 2425088#64) 152)
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 a f : Nat) :
    (zcuts LG room dc x R ra t w v).Region (fun st => Runs st.pc st.data T) (.any j p q g c0 a f) := by
  xenter hk
  obtain ⟨hL, h9, h8⟩ := hpre
  have hF := hL.lnF
  have h14 := hF.r14
  have h15 := hF.r15
  have hio := hF.img
  have hSt := hF.acc.state
  have hF32 : BitVec.setWidth 32 s.regs.rdi.toBitVec = exAt q.ids f := by
    rw [hF.rdi]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  have hA32 : BitVec.setWidth 32 s.regs.rsi.toBitVec = exAt q.ids a := by
    rw [hF.rsi]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  have htop64 : q.img.top < 2 ^ 64 := by
    have h1 := hio.st.limit
    have h2 := hio.st.wf2.cap_le
    have h3 := hF.arena
    omega
  have hWp := PLift.up hWd
  clear hWd
  have hrT : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qNe q c0) g s.regs.rsp.toBitVec))
      (s.regs.r14.toBitVec + 72#64) .W64 (BitVec.ofNat 64 q.img.top) := by
    refine MemRd.of_pts64 (F := LoopFr dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qNe q c0).vi (qNe q c0).ids (qNe q c0).wi g s.regs.rsp.toBitVec ∗
        (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec q.img.us) ∗ ((s.regs.r14.toBitVec + 80#64) ↦₆₄ BitVec.ofNat 64 q.img.limit) ∗
        ((s.regs.r14.toBitVec + 88#64) ↦₆₄ BitVec.ofNat 64 (q.img.limit - 3)) ∗ HotCellsApp2 s.regs.r14.toBitVec q.img.tapp ∗
        HotCellsLam2 s.regs.r14.toBitVec q.img.tlam ∗ HotCellsPi2 s.regs.r14.toBitVec q.img.tpi) ?_
    rw [loopMem_store, ← h14, ← h15]; simp only [StoreCells2]; xent
  xstep 7
  ·
    rename_i hne
    rw [hF32, hA32] at hne ⊢
    xcut (.nold j p q g c0 a f)
    · refine ⟨⟨hL.core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hL.step, hL.len, hL.next, hL.a_lt, hL.f_lt, hL.rsi, hL.rdi, hL.rbx, hL.r10, hL.due, hL.low, hL.cnt⟩, h9,
        max_eax, fun h => ?_⟩
      rw [beq_eq_false_iff_ne] at hne
      apply hne
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      have h' : (BitVec.setWidth 64 (if (exAt q.ids f).ult (exAt q.ids a) = true then exAt q.ids a else exAt q.ids f) + 3#64).toNat = q.img.top := h
      rw [h', Nat.mod_eq_of_lt htop64]
    · exact hm
    · exact Nat.lt_succ_self _
  ·
    rename_i heq
    rw [hF32, hA32] at heq ⊢
    have hWd := hWp.down
    have e8 : (t.regs.r14.toBitVec + 2425096#64 - (t.regs.r14.toBitVec + 2425088#64)).toNat = 8 := by
      rw [show t.regs.r14.toBitVec + 2425096#64 = t.regs.r14.toBitVec + 2425088#64 + 8#64 by rw [BitVec.add_assoc]; rfl, X86WP.bv_add_sub_cancel_left]; rfl
    have e16 : (t.regs.r14.toBitVec + 2425104#64 - (t.regs.r14.toBitVec + 2425088#64)).toNat = 16 := by
      rw [show t.regs.r14.toBitVec + 2425104#64 = t.regs.r14.toBitVec + 2425088#64 + 16#64 by rw [BitVec.add_assoc]; rfl, X86WP.bv_add_sub_cancel_left]; rfl
    have w1 : X86WP.RdOK (s.regs.r14.toBitVec + 2425096#64) 8 := by rw [h14]; exact hWd.within (by rw [e8]; decide)
    have w2 : X86WP.RdOK (s.regs.r14.toBitVec + 2425104#64) 8 := by rw [h14]; exact hWd.within (by rw [e16]; decide)
    have hax : (BitVec.setWidth 64 (if (exAt q.ids f).ult (exAt q.ids a) = true then exAt q.ids a else exAt q.ids f) + 3#64).toNat = q.img.top := by
      rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htop64]
    have hmx := max_eax (F := exAt q.ids f) (A := exAt q.ids a)
    rw [hax] at hmx
    refine lnode_wpS (nd := 9) hLG hV (hF.same) (by omega) h8 h9 hax hmx.symm w1 ?_
    clear w1 hrT hWd e8 e16
    intro s' p' q' hrsp hr14 hon hwr
    rw [← hr14] at w2
    have hrd : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qNe q' c0) g s.regs.rsp.toBitVec))
        (s'.regs.r14.toBitVec + 2425104#64) .W64 4179340454199820288#64 := by
      rw [hr14, h14]
      exact MemRd.of_pts64 (by simp only [LoopMem, LpWords]; xent)
    have hmem' : ∀ (r : BitVec 64) (m : DataMem), r = s.regs.rsp.toBitVec →
        Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qNe q' c0) g s.regs.rsp.toBitVec) m →
        Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qNe q' c0) g r) m := by
      intro r m e hm; subst e; exact hm
    have hjn := hL.next.1
    xrun hk stops ["ps_lines__z_on", "ps_lines__z_wrap"]
    · rename_i hu
      have hon := hon hu
      xcut (.on (j + 1) p' q' g c0)
      · exact ⟨hon.core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hon.lt, hon.win, hon.rbx, hon.r8, hon.r9, hon.r10, hon.r11, hon.due, hon.last, hon.low, hon.cnt⟩
      · exact hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hrsp]) hm
      · show (2 ^ 33 + 40) * (x.ls.length - (j + 1)) + 20 < (2 ^ 33 + 40) * (x.ls.length - j) + 12
        omega
    · rename_i hu
      obtain ⟨⟨a1, a2⟩, b1⟩ := hwr hu
      xcut (.wrap (j + 1) p' q' g c0)
      · exact ⟨⟨a1.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, a2⟩, b1⟩
      · exact hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hrsp]) hm
      · show (2 ^ 33 + 40) * (x.ls.length - (j + 1)) + 22 < (2 ^ 33 + 40) * (x.ls.length - j) + 12
        omega

end ConLecheX86.F2.Prove.F1.PsLines2
