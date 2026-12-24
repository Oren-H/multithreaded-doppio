import ConLecheX86.Plain.F2.Prove.F1.PsLines6Cuts
import ConLecheX86.Plain.F2.Prove.F1.PsLines6Txt
import ConLecheX86.Plain.F2.Prove.F1.PsLines6Kn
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
open ConLecheX86.Prove.F1.PsLines (off Win win_app' win_cmp win_lend win_prefix in_bytes rd_at_off bytesU_take_length)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

set_option maxHeartbeats 4000000 in
/-- The first four words of fixed bytes; the binder's kind is asked by the third. -/
theorem kp_head {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    (hA : RdLoopAcc t.regs.r14.toBitVec) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) :
    (Kpcuts LG room dc x R ra t n j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.head g) := by
  xenter hk
  dsimp only [KpCut.g]
  have h0 := hpre
  have h14 := h0.core.2.2.1
  have hLA := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrL := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hK := hA.2.1
  rw [← h14] at hK
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt (by decide) h0.win) (show 64 ≤ 64 by omega)
  have h6l : kPiW.length = 6 := rfl
  have rd := fun (a : Nat) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + 8 ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q c0 t0) g
      s.regs.rsp.toBitVec) (off x.ls j + a) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) ha
  have rk := fun (a : Nat) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + 8 ≤ 64) =>
    rd_at_off (n := 8) hrL (o := off x.ls j + a) (by omega) hLA.2.2.2 ha
  have a1 : s.regs.rbx.toBitVec + 6#64 = lpAt x j 6 := (lpAt_add h0.rbx).trans (lpAt_eq (by omega))
  have a2 : s.regs.rbx.toBitVec + 14#64 = lpAt x j 14 := (lpAt_add h0.rbx).trans (lpAt_eq (by omega))
  have a3 : s.regs.rbx.toBitVec + 22#64 = lpAt x j 22 := (lpAt_add h0.rbx).trans (lpAt_eq (by omega))
  have a4 : s.regs.rbx.toBitVec + 30#64 = lpAt x j 30 := (lpAt_add h0.rbx).trans (lpAt_eq (by omega))
  have a5 : s.regs.rbx.toBitVec + 42#64 = lpAt x j 42 := (lpAt_add h0.rbx).trans (lpAt_eq (by omega))
  have r1 := rd 6 _ a1 (by omega)
  have k1 := rk 6 _ a1 (by omega)
  xstep 2
  clear r1 k1
  have w1 := kt_rd (R := R) (dc := dc) (x := x) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n)
    (congrArg _ h14) 2425368 7071349854538394732#64
  have o1 := kt_ok hK 2425368
  xstep 2
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i e1
  clear w1 o1
  have r2 := rd 14 _ a2 (by omega)
  have k2 := rk 14 _ a2 (by omega)
  xstep 1
  clear r2 k2
  have w2 := kt_rd (R := R) (dc := dc) (x := x) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n)
    (congrArg _ h14) 2425376 7380917594983001705#64
  have o2 := kt_ok hK 2425376
  xstep 2
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i e2
  clear w2 o2
  have r3 := rd 22 _ a3 (by omega)
  have k3 := rk 22 _ a3 (by omega)
  xstep 1
  clear r3 k3
  have w3 := kt_rd (R := R) (dc := dc) (x := x) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n)
    (congrArg _ h14) 2425384 7018408550048866927#64
  have o3 := kt_ok hK 2425384
  xstep 2
  · xcut (.k2 g)
    · exact ⟨h0.same, trivial, e1, e2, rfl⟩
    · exact hm
  rename_i e3
  clear w3 o3
  have r4 := rd 30 _ a4 (by omega)
  have k4 := rk 30 _ a4 (by omega)
  xstep 1
  clear r4 k4
  have w4 := kt_rd (R := R) (dc := dc) (x := x) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n)
    (congrArg _ h14) 2425392 8026015058879605877#64
  have o4 := kt_ok hK 2425392
  xstep 2
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i e4
  clear w4 o4
  xrun hk stops ["ps_plain__kp_body"]
  xcut (.body g .default)
  · refine ⟨h0.same, trivial, ?_, a5⟩
    intro w hw
    simp only [piWs, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact e1
    · exact e2
    · exact e3
    · exact e4
  · exact hm

set_option maxHeartbeats 4000000 in
/-- `"implicit"`? -/
theorem kp_k2 {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    (hA : RdLoopAcc t.regs.r14.toBitVec) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) :
    (Kpcuts LG room dc x R ra t n j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.k2 g) := by
  xenter hk
  dsimp only [KpCut.g]
  obtain ⟨h0, -, e1, e2, hax⟩ := hpre
  have h14 := h0.core.2.2.1
  have hLA := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrL := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hK := hA.2.1
  rw [← h14] at hK
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt (by decide) h0.win) (show 64 ≤ 64 by omega)
  have h6l : kPiW.length = 6 := rfl
  have rd := fun (a : Nat) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + 8 ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q c0 t0) g
      s.regs.rsp.toBitVec) (off x.ls j + a) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) ha
  have rk := fun (a : Nat) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + 8 ≤ 64) =>
    rd_at_off (n := 8) hrL (o := off x.ls j + a) (by omega) hLA.2.2.2 ha
  have a4 : s.regs.rbx.toBitVec + 30#64 = lpAt x j 30 := (lpAt_add h0.rbx).trans (lpAt_eq (by omega))
  have a5 : s.regs.rbx.toBitVec + 43#64 = lpAt x j 43 := (lpAt_add h0.rbx).trans (lpAt_eq (by omega))
  have w3 := kt_rd (R := R) (dc := dc) (x := x) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n)
    (congrArg _ h14) 2425400 7813865651801039471#64
  have o3 := kt_ok hK 2425400
  rw [show off x.ls j + 6 + 16 = off x.ls j + 22 from rfl] at hax
  xstep 3
  · xcut (.k3 g)
    · exact ⟨h0.same, trivial, e1, e2, hax⟩
    · exact hm
  rename_i e3
  clear w3 o3
  have r4 := rd 30 _ a4 (by omega)
  have k4 := rk 30 _ a4 (by omega)
  xstep 1
  clear r4 k4
  have w4 := kt_rd (R := R) (dc := dc) (x := x) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n)
    (congrArg _ h14) 2425408 7071262891418674025#64
  have o4 := kt_ok hK 2425408
  xstep 2
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i e4
  clear w4 o4
  xrun hk stops ["ps_plain__kp_body"]
  xcut (.body g .implicit)
  · refine ⟨h0.same, trivial, ?_, a5⟩
    intro w hw
    simp only [piWs, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact e1
    · exact e2
    · exact hax.symm.trans e3
    · exact e4
  · exact hm

set_option maxHeartbeats 4000000 in
/-- `"instImplicit"`? -/
theorem kp_k3 {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    (hA : RdLoopAcc t.regs.r14.toBitVec) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) :
    (Kpcuts LG room dc x R ra t n j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.k3 g) := by
  xenter hk
  dsimp only [KpCut.g]
  obtain ⟨h0, -, e1, e2, hax⟩ := hpre
  have h14 := h0.core.2.2.1
  have hLA := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrL := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hK := hA.2.1
  rw [← h14] at hK
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt (by decide) h0.win) (show 64 ≤ 64 by omega)
  have h6l : kPiW.length = 6 := rfl
  have rd := fun (a : Nat) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + 8 ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q c0 t0) g
      s.regs.rsp.toBitVec) (off x.ls j + a) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) ha
  have rk := fun (a : Nat) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + 8 ≤ 64) =>
    rd_at_off (n := 8) hrL (o := off x.ls j + a) (by omega) hLA.2.2.2 ha
  have a4 : s.regs.rbx.toBitVec + 30#64 = lpAt x j 30 := (lpAt_add h0.rbx).trans (lpAt_eq (by omega))
  have a5 : s.regs.rbx.toBitVec + 47#64 = lpAt x j 47 := (lpAt_add h0.rbx).trans (lpAt_eq (by omega))
  have a6 : s.regs.rbx.toBitVec + 31#64 = lpAt x j 31 := (lpAt_add h0.rbx).trans (lpAt_eq (by omega))
  have w3 := kt_rd (R := R) (dc := dc) (x := x) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n)
    (congrArg _ h14) 2425416 8391171928546222703#64
  have o3 := kt_ok hK 2425416
  rw [show off x.ls j + 6 + 16 = off x.ls j + 22 from rfl] at hax
  xstep 3
  · xcut (.k4 g)
    · exact ⟨h0.same, trivial, e1, e2, hax⟩
    · exact hm
  rename_i e3
  clear w3 o3
  have r4 := rd 30 _ a4 (by omega)
  have k4 := rk 30 _ a4 (by omega)
  xstep 1
  clear r4 k4
  have w4 := kt_rd (R := R) (dc := dc) (x := x) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n)
    (congrArg _ h14) 2425424 8388345085396282697#64
  have o4 := kt_ok hK 2425424
  xstep 2
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i e4
  clear w4 o4
  have r6 := rd 31 _ a6 (by omega)
  have k6 := rk 31 _ a6 (by omega)
  xstep 1
  clear r6 k6
  have w5 := kt_rd (R := R) (dc := dc) (x := x) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n)
    (congrArg _ h14) 2425344 2482725170279379053#64
  have o5 := kt_ok hK 2425344
  xstep 2
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i e5
  clear w5 o5
  xrun hk stops ["ps_plain__kp_body"]
  xcut (.body g .instImplicit)
  · refine ⟨h0.same, trivial, ?_, a5⟩
    intro w hw
    simp only [piWs, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact e1
    · exact e2
    · exact hax.symm.trans e3
    · exact e4
    · exact e5
  · exact hm

set_option maxHeartbeats 4000000 in
/-- `"strictImplicit"`? -/
theorem kp_k4 {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    (hA : RdLoopAcc t.regs.r14.toBitVec) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) :
    (Kpcuts LG room dc x R ra t n j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.k4 g) := by
  xenter hk
  dsimp only [KpCut.g]
  obtain ⟨h0, -, e1, e2, hax⟩ := hpre
  have h14 := h0.core.2.2.1
  have hLA := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrL := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hK := hA.2.1
  rw [← h14] at hK
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt (by decide) h0.win) (show 64 ≤ 64 by omega)
  have h6l : kPiW.length = 6 := rfl
  have rd := fun (a : Nat) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + 8 ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q c0 t0) g
      s.regs.rsp.toBitVec) (off x.ls j + a) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) ha
  have rk := fun (a : Nat) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + 8 ≤ 64) =>
    rd_at_off (n := 8) hrL (o := off x.ls j + a) (by omega) hLA.2.2.2 ha
  have a4 : s.regs.rbx.toBitVec + 30#64 = lpAt x j 30 := (lpAt_add h0.rbx).trans (lpAt_eq (by omega))
  have a5 : s.regs.rbx.toBitVec + 49#64 = lpAt x j 49 := (lpAt_add h0.rbx).trans (lpAt_eq (by omega))
  have a6 : s.regs.rbx.toBitVec + 33#64 = lpAt x j 33 := (lpAt_add h0.rbx).trans (lpAt_eq (by omega))
  have w3 := kt_rd (R := R) (dc := dc) (x := x) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n)
    (congrArg _ h14) 2425432 7598263559171744367#64
  have o3 := kt_ok hK 2425432
  rw [show off x.ls j + 6 + 16 = off x.ls j + 22 from rfl] at hax
  xstep 3
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i e3
  clear w3 o3
  have r4 := rd 30 _ a4 (by omega)
  have k4 := rk 30 _ a4 (by omega)
  xstep 1
  clear r4 k4
  have w4 := kt_rd (R := R) (dc := dc) (x := x) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n)
    (congrArg _ h14) 2425440 7163375912435151971#64
  have o4 := kt_ok hK 2425440
  xstep 2
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i e4
  clear w4 o4
  have r6 := rd 33 _ a6 (by omega)
  have k6 := rk 33 _ a6 (by omega)
  xstep 1
  clear r6 k6
  have w5 := kt_rd (R := R) (dc := dc) (x := x) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n)
    (congrArg _ h14) 2425344 2482725170279379053#64
  have o5 := kt_ok hK 2425344
  xstep 2
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i e5
  clear w5 o5
  xrun hk stops ["ps_plain__kp_body"]
  xcut (.body g .strictImplicit)
  · refine ⟨h0.same, trivial, ?_, a5⟩
    intro w hw
    simp only [piWs, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact e1
    · exact e2
    · exact hax.symm.trans e3
    · exact e4
    · exact e5
  · exact hm

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
