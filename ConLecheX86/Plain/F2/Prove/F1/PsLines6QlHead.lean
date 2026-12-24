import ConLecheX86.Plain.F2.Prove.F1.PsLines6Cuts
import ConLecheX86.Plain.F2.Prove.F1.PsLines3Read
import ConLecheX86.Plain.F2.Prove.F1.PsLines4On

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off in_bytes Win win_cmp win_prefix win_lend win_app' bytesU_take_length nlf_bytesU lamPre rd_at_off)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- **The due id of nine digits stands at `o`**: the window that ends with it is `r13`, its first digit the kept one. -/
theorem LpStW.own9_at {kw : List UInt8} {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData} (h : LpStW kw LG room dc x t 9 j p q g s) :
    ∃ d1, g.ie = ieW d1 ∧ ∀ {o : Nat} (_ : 5 ≤ o) (hL : o + 9 ≤ x.L.length) (_ : x.L[o - 1]'(by omega) = 0x3A#8)
      (_ : ConLecheX86.F2.Prove.F1.PsLines2.win x.L (o + 9 - 8) = s.regs.r13.toBitVec) (_ : x.L[o]'(by omega) = d1), NumAt (x.L.drop o) 9 p.exprs.size := by
  obtain ⟨d1, d2, -, hie, -, -, -, hdue, hd9⟩ := h.due
  exact ⟨d1, hie, fun ho hL hc hw hb => (hdue.hit (by omega) (Nat.le_refl 9) ho hL hc hw (fun _ => hb.trans (hd9 rfl))).numAtPlain⟩

set_option maxHeartbeats 4000000 in
/-- **`ps_plain__ql`**: the line's own id, the fixed words; a binder of the kind `default`. -/
theorem ql_head {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (lw : BitVec 32) (lv : BitVec 64)
    (hA : RdLoopAcc t.regs.r14.toBitVec) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) :
    (Qlcuts LG room dc x R ra t lw lv j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.head g) := by
  xenter hk
  have h0 : LpStW kLamW LG room dc x t 9 j p q g s := hpre
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, hLA, hrL, -, hstk, -, -⟩ := h0.core
  have hKT := hA.2.1
  rw [← h14] at hKT
  have h10 := h0.r10n (by omega) (by omega)
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt (by decide) h0.win) (show 64 ≤ 64 by omega)
  have h6l : kLamW.length = 6 := rfl
  have ad := fun (c : Nat) (hc : 14 ≤ c) => (lpAt_r10 (x := x) (j := j) (c := c) h0.rbx h10 (by omega)).trans (lpAt_eq (x := x) (j := j) (b := 6 + 9 + (c - 14)) (by omega))
  have rd := fun (a : Nat) (w : Width) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + w.bytes ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpWords t.regs.r14.toBitVec lw lv ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)
      (off x.ls j + a) w (by simp only [LoopMem]; xent) (by omega) ha
  have rk := fun (a m : Nat) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + m ≤ 64) =>
    rd_at_off (n := m) hrL (o := off x.ls j + a) (by omega) hLA.2.2.2 ha
  have kw := fun (o : Nat) (c : BitVec 64) h => kt_rd (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (w := lw) (v := lv) (S := s.regs.r14.toBitVec) (congrArg _ h14) o c h
  have a0 : s.regs.rbx.toBitVec + s.regs.r10.toBitVec + 6#64 = lpAt x j (6 + 9 - 8) := (lpAt_r10 (c := 6) h0.rbx h10 (by omega)).trans (lpAt_eq (by omega))
  have r0 := rd (6 + 9 - 8) .W64 _ a0 (by simp only [Width.bytes]; omega)
  have k0 := rk (6 + 9 - 8) 8 _ a0 (by omega)
  xstep 3
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i hz0
  clear r0 k0
  obtain ⟨d1, hie1, hown⟩ := h0.own9_at
  have aF : s.regs.rbx.toBitVec + 6#64 = lpAt x j 6 := (lpAt_add h0.rbx).trans (lpAt_eq (by omega))
  have rF := rd 6 .W8 _ aF (by simp only [Width.bytes]; omega)
  have kF := rk 6 1 _ aF (by omega)
  xstep 1
  clear rF kF
  have m15 := lp_first (dc := dc) (x := x) (R := LpWords t.regs.r14.toBitVec lw lv ∗ (KtCells t.regs.r14.toBitVec ∗ R)) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) hie1
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  xstep 1
  clear m15
  xstep 1
  ·
    xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i hzF
  have hOwn : KOwn x j 9 p := hown (o := off x.ls j + 6) (by omega) (by omega) (win_byte (i := 5) h0.win (by decide) (by omega))
    (by rw [show off x.ls j + 6 + 9 - 8 = off x.ls j + (6 + 9 - 8) by omega]; exact hz0) (byte_of_w8 (by omega) hzF)
  have a1 := ad 14 (by decide)
  have r1 := rd (6 + 9 + (14 - 14)) .W64 _ a1 (by simp only [Width.bytes]; omega)
  have k1 := rk (6 + 9 + (14 - 14)) 8 _ a1 (by omega)
  xstep 1
  clear r1 k1
  have m1 := kw 2425256 8879447468495610412#64 (by decide)
  have u1 := kt_ok hKT 2425256
  xstep 1
  clear m1 u1
  xstep 1
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i hz1
  have a2 := ad 22 (by decide)
  have r2 := rd (6 + 9 + (22 - 14)) .W64 _ a2 (by simp only [Width.bytes]; omega)
  have k2 := rk (6 + 9 + (22 - 14)) 8 _ a2 (by omega)
  xstep 1
  clear r2 k2
  have m2 := kw 2425264 5292403994137289250#64 (by decide)
  have u2 := kt_ok hKT 2425264
  xstep 1
  clear m2 u2
  xstep 1
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i hz2
  have a3 := ad 30 (by decide)
  have r3 := rd (6 + 9 + (30 - 14)) .W64 _ a3 (by simp only [Width.bytes]; omega)
  have k3 := rk (6 + 9 + (30 - 14)) 8 _ a3 (by omega)
  xstep 1
  clear r3 k3
  have m3 := kw 2425272 7306002128582960750#64 (by decide)
  have u3 := kt_ok hKT 2425272
  xstep 1
  clear m3 u3
  xstep 1
  · xcut (.k2 g)
    · exact ⟨h0.same, hOwn, hz1, hz2, rfl⟩
    · exact hm
  rename_i hz3
  have a4 := ad 38 (by decide)
  have r4 := rd (6 + 9 + (38 - 14)) .W64 _ a4 (by simp only [Width.bytes]; omega)
  have k4 := rk (6 + 9 + (38 - 14)) 8 _ a4 (by omega)
  xstep 1
  clear r4 k4
  have m4 := kw 2425280 2462380979696001382#64 (by decide)
  have u4 := kt_ok hKT 2425280
  xstep 1
  clear m4 u4
  xstep 1
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i hz4
  have aL := ad 52 (by decide)
  xrun hk stops ["ps_plain__ql_body"]
  xcut (.body g .default)
  · refine ⟨h0.same, hOwn, ?_, ?_⟩
    · intro w hw
      simp only [lamWs, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact hz1
      · exact hz2
      · exact hz3
      · exact hz4
    · exact aL.trans (lpAt_eq (by simp only [biText, List.length_cons, List.length_nil]))
  · exact hm
set_option maxHeartbeats 4000000 in
/-- **`ps_plain__ql_k2`**: the kind `implicit`. -/
theorem ql_k2 {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (lw : BitVec 32) (lv : BitVec 64)
    (hA : RdLoopAcc t.regs.r14.toBitVec) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) :
    (Qlcuts LG room dc x R ra t lw lv j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.k2 g) := by
  xenter hk
  obtain ⟨h0, hOwn, hz1, hz2, hax⟩ : LpStW kLamW LG room dc x t 9 j p q g s ∧ KOwn x j 9 p ∧ KHd x j (6 + 9) 8879447468495610412#64 5292403994137289250#64 s := hpre
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, hLA, hrL, -, hstk, -, -⟩ := h0.core
  have hKT := hA.2.1
  rw [← h14] at hKT
  have h10 := h0.r10n (by omega) (by omega)
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt (by decide) h0.win) (show 64 ≤ 64 by omega)
  have h6l : kLamW.length = 6 := rfl
  have ad := fun (c : Nat) (hc : 14 ≤ c) => (lpAt_r10 (x := x) (j := j) (c := c) h0.rbx h10 (by omega)).trans (lpAt_eq (x := x) (j := j) (b := 6 + 9 + (c - 14)) (by omega))
  have rd := fun (a : Nat) (w : Width) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + w.bytes ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpWords t.regs.r14.toBitVec lw lv ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)
      (off x.ls j + a) w (by simp only [LoopMem]; xent) (by omega) ha
  have rk := fun (a m : Nat) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + m ≤ 64) =>
    rd_at_off (n := m) hrL (o := off x.ls j + a) (by omega) hLA.2.2.2 ha
  have kw := fun (o : Nat) (c : BitVec 64) h => kt_rd (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (w := lw) (v := lv) (S := s.regs.r14.toBitVec) (congrArg _ h14) o c h
  have m0 := kw 2425312 7883870255769937518#64 (by decide)
  have u0 := kt_ok hKT 2425312
  xstep 2
  clear m0 u0
  xstep 1
  · xcut (.k3 g)
    · exact ⟨h0.same, hOwn, hz1, hz2, hax⟩
    · exact hm
  rename_i hz3
  rw [hax] at hz3
  have a4 := ad 38 (by decide)
  have r4 := rd (6 + 9 + (38 - 14)) .W64 _ a4 (by simp only [Width.bytes]; omega)
  have k4 := rk (6 + 9 + (38 - 14)) 8 _ a4 (by omega)
  xstep 1
  clear r4 k4
  have m4 := kw 2425320 3180232282865233008#64 (by decide)
  have u4 := kt_ok hKT 2425320
  xstep 1
  clear m4 u4
  xstep 1
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i hz4
  have aL := ad 53 (by decide)
  xrun hk stops ["ps_plain__ql_body"]
  xcut (.body g .implicit)
  · refine ⟨h0.same, hOwn, ?_, ?_⟩
    · intro w hw
      simp only [lamWs, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact hz1
      · exact hz2
      · exact hz3
      · exact hz4
    · exact aL.trans (lpAt_eq (by simp only [biText, List.length_cons, List.length_nil]))
  · exact hm
set_option maxHeartbeats 4000000 in
/-- **`ps_plain__ql_k3`**: the kind `instImplicit`. -/
theorem ql_k3 {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (lw : BitVec 32) (lv : BitVec 64)
    (hA : RdLoopAcc t.regs.r14.toBitVec) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) :
    (Qlcuts LG room dc x R ra t lw lv j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.k3 g) := by
  xenter hk
  obtain ⟨h0, hOwn, hz1, hz2, hax⟩ : LpStW kLamW LG room dc x t 9 j p q g s ∧ KOwn x j 9 p ∧ KHd x j (6 + 9) 8879447468495610412#64 5292403994137289250#64 s := hpre
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, hLA, hrL, -, hstk, -, -⟩ := h0.core
  have hKT := hA.2.1
  rw [← h14] at hKT
  have h10 := h0.r10n (by omega) (by omega)
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt (by decide) h0.win) (show 64 ≤ 64 by omega)
  have h6l : kLamW.length = 6 := rfl
  have ad := fun (c : Nat) (hc : 14 ≤ c) => (lpAt_r10 (x := x) (j := j) (c := c) h0.rbx h10 (by omega)).trans (lpAt_eq (x := x) (j := j) (b := 6 + 9 + (c - 14)) (by omega))
  have rd := fun (a : Nat) (w : Width) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + w.bytes ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpWords t.regs.r14.toBitVec lw lv ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)
      (off x.ls j + a) w (by simp only [LoopMem]; xent) (by omega) ha
  have rk := fun (a m : Nat) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + m ≤ 64) =>
    rd_at_off (n := m) hrL (o := off x.ls j + a) (by omega) hLA.2.2.2 ha
  have kw := fun (o : Nat) (c : BitVec 64) h => kt_rd (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (w := lw) (v := lv) (S := s.regs.r14.toBitVec) (congrArg _ h14) o c h
  have m0 := kw 2425328 7955927849807865454#64 (by decide)
  have u0 := kt_ok hKT 2425328
  xstep 2
  clear m0 u0
  xstep 1
  · xcut (.k4 g)
    · exact ⟨h0.same, hOwn, hz1, hz2, hax⟩
    · exact hm
  rename_i hz3
  rw [hax] at hz3
  have a4 := ad 38 (by decide)
  have r4 := rd (6 + 9 + (38 - 14)) .W64 _ a4 (by simp only [Width.bytes]; omega)
  have k4 := rk (6 + 9 + (38 - 14)) 8 _ a4 (by omega)
  xstep 1
  clear r4 k4
  have m4 := kw 2425336 7163375912435151987#64 (by decide)
  have u4 := kt_ok hKT 2425336
  xstep 1
  clear m4 u4
  xstep 1
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i hz4
  have a5 := ad 41 (by decide)
  have r5 := rd (6 + 9 + (41 - 14)) .W64 _ a5 (by simp only [Width.bytes]; omega)
  have k5 := rk (6 + 9 + (41 - 14)) 8 _ a5 (by omega)
  xstep 1
  clear r5 k5
  have m5 := kw 2425344 2482725170279379053#64 (by decide)
  have u5 := kt_ok hKT 2425344
  xstep 1
  clear m5 u5
  xstep 1
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i hz5
  have aL := ad 57 (by decide)
  xrun hk stops ["ps_plain__ql_body"]
  xcut (.body g .instImplicit)
  · refine ⟨h0.same, hOwn, ?_, ?_⟩
    · intro w hw
      simp only [lamWs, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact hz1
      · exact hz2
      · exact hz3
      · exact hz4
      · exact hz5
    · exact aL.trans (lpAt_eq (by simp only [biText, List.length_cons, List.length_nil]))
  · exact hm
set_option maxHeartbeats 4000000 in
/-- **`ps_plain__ql_k4`**: the kind `strictImplicit`. -/
theorem ql_k4 {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (lw : BitVec 32) (lv : BitVec 64)
    (hA : RdLoopAcc t.regs.r14.toBitVec) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) :
    (Qlcuts LG room dc x R ra t lw lv j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.k4 g) := by
  xenter hk
  obtain ⟨h0, hOwn, hz1, hz2, hax⟩ : LpStW kLamW LG room dc x t 9 j p q g s ∧ KOwn x j 9 p ∧ KHd x j (6 + 9) 8879447468495610412#64 5292403994137289250#64 s := hpre
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, hLA, hrL, -, hstk, -, -⟩ := h0.core
  have hKT := hA.2.1
  rw [← h14] at hKT
  have h10 := h0.r10n (by omega) (by omega)
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt (by decide) h0.win) (show 64 ≤ 64 by omega)
  have h6l : kLamW.length = 6 := rfl
  have ad := fun (c : Nat) (hc : 14 ≤ c) => (lpAt_r10 (x := x) (j := j) (c := c) h0.rbx h10 (by omega)).trans (lpAt_eq (x := x) (j := j) (b := 6 + 9 + (c - 14)) (by omega))
  have rd := fun (a : Nat) (w : Width) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + w.bytes ≤ 64) =>
    rd_at (Q := LoopMem dc x (LpWords t.regs.r14.toBitVec lw lv ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)
      (off x.ls j + a) w (by simp only [LoopMem]; xent) (by omega) ha
  have rk := fun (a m : Nat) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : a + m ≤ 64) =>
    rd_at_off (n := m) hrL (o := off x.ls j + a) (by omega) hLA.2.2.2 ha
  have kw := fun (o : Nat) (c : BitVec 64) h => kt_rd (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (w := lw) (v := lv) (S := s.regs.r14.toBitVec) (congrArg _ h14) o c h
  have m0 := kw 2425352 8391088163802539630#64 (by decide)
  have u0 := kt_ok hKT 2425352
  xstep 2
  clear m0 u0
  xstep 1
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i hz3
  rw [hax] at hz3
  have a4 := ad 38 (by decide)
  have r4 := rd (6 + 9 + (38 - 14)) .W64 _ a4 (by simp only [Width.bytes]; omega)
  have k4 := rk (6 + 9 + (38 - 14)) 8 _ a4 (by omega)
  xstep 1
  clear r4 k4
  have m4 := kw 2425360 7813865515740522866#64 (by decide)
  have u4 := kt_ok hKT 2425360
  xstep 1
  clear m4 u4
  xstep 1
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i hz4
  have a5 := ad 43 (by decide)
  have r5 := rd (6 + 9 + (43 - 14)) .W64 _ a5 (by simp only [Width.bytes]; omega)
  have k5 := rk (6 + 9 + (43 - 14)) 8 _ a5 (by omega)
  xstep 1
  clear r5 k5
  have m5 := kw 2425344 2482725170279379053#64 (by decide)
  have u5 := kt_ok hKT 2425344
  xstep 1
  clear m5 u5
  xstep 1
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i hz5
  have aL := ad 59 (by decide)
  xrun hk stops ["ps_plain__ql_body"]
  xcut (.body g .strictImplicit)
  · refine ⟨h0.same, hOwn, ?_, ?_⟩
    · intro w hw
      simp only [lamWs, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact hz1
      · exact hz2
      · exact hz3
      · exact hz4
      · exact hz5
    · exact aL.trans (lpAt_eq (by simp only [biText, List.length_cons, List.length_nil]))
  · exact hm

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
