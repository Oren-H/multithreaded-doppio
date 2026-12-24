import ConLecheX86.Plain.F2.Prove.F1.PsLines3Top
import ConLecheX86.Plain.F2.Prove.F1.PsLines3Read

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- A word of the loops may be read. -/
theorem lp_rdok {S r : BitVec 64} {o : Nat} (hWd : X86WP.RdOK (S + 2425088#64) 152) (hr : r = S) (h1 : 2425088 ≤ o) (h2 : o + 8 ≤ 2425240) :
    X86WP.RdOK (r + BitVec.ofNat 64 o) 8 := by
  subst hr
  refine hWd.within ?_
  have e : (r + BitVec.ofNat 64 o - (r + 2425088#64)).toNat = o - 2425088 := by
    rw [show r + BitVec.ofNat 64 o - (r + 2425088#64) = BitVec.ofNat 64 o - 2425088#64 by generalize BitVec.ofNat 64 o = y; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  rw [e]; lia

set_option maxHeartbeats 4000000 in
/-- The node goes behind the arena's last one, the younger of its children. -/
theorem x_mk {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8n : n ≤ 8)
    {T : MachineState → Prop} (hWd : X86WP.RdOK (t.regs.r14.toBitVec + 2425088#64) 152)
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 a f : Nat) :
    (xcuts LG room dc x R ra t n).Region (fun st => Runs st.pc st.data T) (.mk j p q g c0 t0 a f) := by
  xenter hk
  obtain ⟨hL, hmx⟩ := hpre
  have hF := hL.lnF
  have h14 := hF.r14
  have w1 := lp_rdok (o := 2425096) hWd (congrArg _ h14) (by decide) (by decide)
  have w2 := lp_rdok (o := 2425104) hWd (congrArg _ h14) (by decide) (by decide)
  change wpS (_ :: (c_mk ++ (c_lnext ++ (_ :: _ :: [])))) _ _ _ _
  refine X86WP.wpS_label ?_
  refine lnode_wpS (nd := n) hLG hV hF.same (by lia) hL.r8 hL.r9 hL.top (by rw [hmx]; exact hL.top) w1 ?_
  clear w1
  intro s' p' q' hrsp hr14 hon hwr
  rw [← hr14] at w2
  have hrd : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ R) ra t (qSt q' c0 t0) g s.regs.rsp.toBitVec))
      (s'.regs.r14.toBitVec + 2425104#64) .W64 4179340454199820288#64 := by
    rw [hr14, h14]
    exact MemRd.of_pts64 (by simp only [LoopMem, LpWords]; xent)
  have hmem' : ∀ (r : BitVec 64) (m : DataMem), r = s.regs.rsp.toBitVec →
      Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ R) ra t (qSt q' c0 t0) g s.regs.rsp.toBitVec) m →
      Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ R) ra t (qSt q' c0 t0) g r) m := by
    intro r m e hm; subst e; exact hm
  have hjn := hL.next.1
  xrun hk stops ["ps_plain__x_on", "ps_plain__x_wrap"]
  · rename_i hu
    have hon := hon hu
    xcut (.on (j + 1) p' q' g c0 t0)
    · exact hon.same
    · exact hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hrsp]) hm
    · show (2 ^ 33 + 40) * (x.ls.length - (j + 1)) + 20 < (2 ^ 33 + 40) * (x.ls.length - j) + 10
      lia
  · rename_i hu
    obtain ⟨⟨a1, a2⟩, b1⟩ := hwr hu
    xcut (.wrap (j + 1) p' q' g c0 t0)
    · exact ⟨⟨a1.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, a2⟩, b1⟩
    · exact hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hrsp]) hm
    · show (2 ^ 33 + 40) * (x.ls.length - (j + 1)) + 22 < (2 ^ 33 + 40) * (x.ls.length - j) + 10
      lia

set_option maxHeartbeats 4000000 in
/-- The younger child by one compare: is it the arena's last node? -/
theorem x_any {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat)
    {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 a f : Nat) :
    (xcuts LG room dc x R ra t n).Region (fun st => Runs st.pc st.data T) (.any j p q g c0 t0 a f) := by
  xenter hk
  have hL := hpre
  have hF := hL.lnF
  have hF32 : BitVec.setWidth 32 s.regs.rdi.toBitVec = exAt q.ids f := by
    rw [hF.rdi]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; lia
  have hA32 : BitVec.setWidth 32 s.regs.rsi.toBitVec = exAt q.ids a := by
    rw [hF.rsi]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; lia
  have hR32 : (BitVec.setWidth 32 s.regs.r11.toBitVec).toNat = s.regs.r11.toBitVec.toNat := by
    rw [hL.r11.2]; simp only [BitVec.toNat_setWidth]; lia
  have hmx := max_eax (F := exAt q.ids f) (A := exAt q.ids a)
  generalize hE : (if (exAt q.ids f).ult (exAt q.ids a) = true then exAt q.ids a else exAt q.ids f) = E at hmx
  have hmx' : max (exAt q.ids f).toNat (exAt q.ids a).toNat = E.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hmx
    have := E.isLt; lia
  have htop := hL.top
  xrun hk stops ["ps_plain__x_mk", "ps_plain__x_nold"]
  · rename_i hz
    xcut (.mk j p q g c0 t0 a f)
    · refine ⟨⟨hL.core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hL.step, hL.len, hL.next, hL.a_lt, hL.f_lt, hL.rsi, hL.rdi, hL.rbx, hL.r8, hL.r9, hL.r10, hL.r11, hL.top,
        hL.due, hL.low, hL.cnt⟩, ?_⟩
      show max _ _ = s.regs.r11.toBitVec.toNat
      rw [hF32, hA32, hE] at hz
      rw [hmx', hz, hR32]
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  · rename_i hz
    xcut (.nold j p q g c0 t0 a f)
    · refine ⟨⟨hL.core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hL.step, hL.len, hL.next, hL.a_lt, hL.f_lt, hL.rsi, hL.rdi, hL.rbx, hL.r8, hL.r9, hL.r10, hL.r11, hL.top,
        hL.due, hL.low, hL.cnt⟩, ?_, ?_⟩
      · rw [hF32, hA32, hE]; exact hmx
      · rw [hF32, hA32, hE] at hz ⊢
        intro h
        rw [beq_eq_false_iff_ne] at hz
        apply hz
        apply BitVec.eq_of_toNat_eq
        rw [hR32, ← hmx']
        have h' : (BitVec.setWidth 64 E + 3#64).toNat = q.img.top := h
        lia
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _

set_option maxHeartbeats 4000000 in
/-- The node goes behind the arena's last one, the younger of its children. -/
theorem z_mk {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64)
    {T : MachineState → Prop} (hWd : X86WP.RdOK (t.regs.r14.toBitVec + 2425088#64) 152)
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 a f : Nat) :
    (zcuts LG room dc x R ra t w v).Region (fun st => Runs st.pc st.data T) (.mk j p q g c0 t0 a f) := by
  xenter hk
  obtain ⟨hL, hmx⟩ := hpre
  have hF := hL.lnF
  have h14 := hF.r14
  have w1 := lp_rdok (o := 2425096) hWd (congrArg _ h14) (by decide) (by decide)
  have w2 := lp_rdok (o := 2425104) hWd (congrArg _ h14) (by decide) (by decide)
  change wpS (_ :: (c_mk ++ (c_lnext ++ (_ :: _ :: [])))) _ _ _ _
  refine X86WP.wpS_label ?_
  refine lnode_wpS (nd := 9) hLG hV hF.same (by lia) hL.r8 hL.r9 hL.top (by rw [hmx]; exact hL.top) w1 ?_
  clear w1
  intro s' p' q' hrsp hr14 hon hwr
  rw [← hr14] at w2
  have hrd : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q' c0 t0) g s.regs.rsp.toBitVec))
      (s'.regs.r14.toBitVec + 2425104#64) .W64 4179340454199820288#64 := by
    rw [hr14, h14]
    exact MemRd.of_pts64 (by simp only [LoopMem, LpWords]; xent)
  have hmem' : ∀ (r : BitVec 64) (m : DataMem), r = s.regs.rsp.toBitVec →
      Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q' c0 t0) g s.regs.rsp.toBitVec) m →
      Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q' c0 t0) g r) m := by
    intro r m e hm; subst e; exact hm
  have hjn := hL.next.1
  xrun hk stops ["ps_plain__z_on", "ps_plain__z_wrap"]
  · rename_i hu
    have hon := hon hu
    xcut (.on (j + 1) p' q' g c0 t0)
    · exact hon.same
    · exact hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hrsp]) hm
    · show (2 ^ 33 + 40) * (x.ls.length - (j + 1)) + 20 < (2 ^ 33 + 40) * (x.ls.length - j) + 10
      lia
  · rename_i hu
    obtain ⟨⟨a1, a2⟩, b1⟩ := hwr hu
    xcut (.wrap (j + 1) p' q' g c0 t0)
    · exact ⟨⟨a1.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, a2⟩, b1⟩
    · exact hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hrsp]) hm
    · show (2 ^ 33 + 40) * (x.ls.length - (j + 1)) + 22 < (2 ^ 33 + 40) * (x.ls.length - j) + 10
      lia

set_option maxHeartbeats 4000000 in
/-- The younger child by one compare: is it the arena's last node? -/
theorem z_any {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64)
    {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 a f : Nat) :
    (zcuts LG room dc x R ra t w v).Region (fun st => Runs st.pc st.data T) (.any j p q g c0 t0 a f) := by
  xenter hk
  have hL := hpre
  have hF := hL.lnF
  have hF32 : BitVec.setWidth 32 s.regs.rdi.toBitVec = exAt q.ids f := by
    rw [hF.rdi]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; lia
  have hA32 : BitVec.setWidth 32 s.regs.rsi.toBitVec = exAt q.ids a := by
    rw [hF.rsi]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; lia
  have hR32 : (BitVec.setWidth 32 s.regs.r11.toBitVec).toNat = s.regs.r11.toBitVec.toNat := by
    rw [hL.r11.2]; simp only [BitVec.toNat_setWidth]; lia
  have hmx := max_eax (F := exAt q.ids f) (A := exAt q.ids a)
  generalize hE : (if (exAt q.ids f).ult (exAt q.ids a) = true then exAt q.ids a else exAt q.ids f) = E at hmx
  have hmx' : max (exAt q.ids f).toNat (exAt q.ids a).toNat = E.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hmx
    have := E.isLt; lia
  have htop := hL.top
  xrun hk stops ["ps_plain__z_mk", "ps_plain__z_nold"]
  · rename_i hz
    xcut (.mk j p q g c0 t0 a f)
    · refine ⟨⟨hL.core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hL.step, hL.len, hL.next, hL.a_lt, hL.f_lt, hL.rsi, hL.rdi, hL.rbx, hL.r8, hL.r9, hL.r10, hL.r11, hL.top,
        hL.due, hL.low, hL.cnt⟩, ?_⟩
      show max _ _ = s.regs.r11.toBitVec.toNat
      rw [hF32, hA32, hE] at hz
      rw [hmx', hz, hR32]
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  · rename_i hz
    xcut (.nold j p q g c0 t0 a f)
    · refine ⟨⟨hL.core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hL.step, hL.len, hL.next, hL.a_lt, hL.f_lt, hL.rsi, hL.rdi, hL.rbx, hL.r8, hL.r9, hL.r10, hL.r11, hL.top,
        hL.due, hL.low, hL.cnt⟩, ?_, ?_⟩
      · rw [hF32, hA32, hE]; exact hmx
      · rw [hF32, hA32, hE] at hz ⊢
        intro h
        rw [beq_eq_false_iff_ne] at hz
        apply hz
        apply BitVec.eq_of_toNat_eq
        rw [hR32, ← hmx']
        have h' : (BitVec.setWidth 64 E + 3#64).toNat = q.img.top := h
        lia
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
