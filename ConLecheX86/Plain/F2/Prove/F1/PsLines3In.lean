import ConLecheX86.Plain.F2.Prove.F1.PsLines3Wrap
import ConLecheX86.Plain.F2.Prove.F1.PsLines3Short
import ConLecheX86.Plain.F2.Prove.F1.PsLines3ExitZ

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsLines (off Win win_cmp)
open ConLecheX86.Prove.F1.Canon

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

/-- What a live image says of the image before it. -/
theorem PredSt.last_of {n N : Nat} {r12 r13 : BitVec 64} {g : Rd} (h : PredSt N r12 r13 g.off g.ie g.fn) (hl : LiveN n N r13 g) (h3 : 3 ≤ n) (h9 : n ≤ 9) :
    1 ≤ N ∧ Due n (N - 1) r12 ∧ (n = 9 → ∃ d1, g.ie = ieW d1 ∧ d1 = first9 (N - 1)) := by
  obtain ⟨e1, e2, b1, b2, b3, b4, -, -, -⟩ := hl
  cases h with
  | none h12 h13 ho hi hf => exact absurd (ieW_inj (b2.symm.trans hi)) b4
  | live m d1 d2 m3 m9 ho hi hf hd h1 hN hl h1' =>
    have e : m = n := by
      have h := congrArg BitVec.toInt (ho.symm.trans b1)
      rw [BitVec.toInt_ofInt, BitVec.toInt_ofInt, Int.bmod_eq_of_le, Int.bmod_eq_of_le] at h <;> omega
    subst e
    exact ⟨hN, hl, fun hn => ⟨d1, hi, h1' hn⟩⟩

variable {V : Tables2} {W : RestView} [XHost]

/-- The loop's words between the loops, opened. -/
theorem lp_open {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd}
    {r : BitVec 64} {m : DataMem} (hm : m ⊨ LoopMem dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t q g r) :
    ∃ w v, LpSet w v ∧ m ⊨ LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g r := by
  have e : ∀ F : SepProp, LoopMem dc x (F ∗ R) ra t q g r = F ∗ LoopMem dc x R ra t q g r := fun F => by
    simp only [LoopMem]; ac_rfl
  rw [e] at hm
  unfold LpInv at hm
  rw [sepExists_sepConj] at hm
  obtain ⟨m1, ⟨w, h2⟩, h1⟩ := hm
  dsimp only at h2
  rw [sepExists_sepConj] at h2
  obtain ⟨v, h2⟩ := h2
  dsimp only at h2
  rw [sepConj_assoc, pure_sepConj] at h2
  exact ⟨w, v, h2.1, by rw [e]; exact ⟨m1, h2.2, h1⟩⟩

omit [XHost] in
/-- The compare with the arena's top: the line before is its last node. -/
theorem top_of_cmp {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {r : BitVec 64} {e : BitVec 32} (h : r = e.setWidth 64) (hc : r + 3#64 = BitVec.ofNat 64 img.top) :
    r.toNat + 3 = img.top := by
  have h1 := hok.top
  have h2 := hok.wf2.top_le
  have h3 := hok.wf2.cap_le
  have h4 := e.isLt
  have h5 := congrArg BitVec.toNat hc
  rw [h] at h5 ⊢
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h5 ⊢
  omega

theorem lpAt_zero {x : LsArgs V (withTab W)} {j : Nat} {b : BitVec 64} (h : b = x.base + BitVec.ofNat 64 (off x.ls j)) : b = lpAt x j 0 := h

inductive RICut where
  /-- `ps_plain__app_re` -/
  | re (g : Rd) (w : BitVec 32) (v : BitVec 64)
  /-- the words are not set for the ids' number of digits -/
  | set (g : Rd) (w : BitVec 32) (v : BitVec 64)
  /-- they are -/
  | go (g : Rd) (n : Nat)
  | zgo (g : Rd) (w : BitVec 32) (v : BitVec 64)

/-- The cuts of the way in. -/
def ricuts (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) : Cuts RICut where
  lab
    | .re .. => "ps_plain__app_re"
    | .set .. => "ps_plain__x_set"
    | .go .. => "ps_plain__x_go"
    | .zgo .. => "ps_plain__z_go"
  pre
    | .re g w v | .set g w v => fun s => Ln LG room dc x t j p q g kApp6 s ∧ LpSet w v ∧ ∃ n, 3 ≤ n ∧ n ≤ 9 ∧ LiveN n p.exprs.size s.regs.r13.toBitVec g
    | .go g n => fun s => Ln LG room dc x t j p q g kApp6 s ∧ 6 ≤ n ∧ n ≤ 8 ∧ LiveN n p.exprs.size s.regs.r13.toBitVec g
    | .zgo g w v => fun s => Ln LG room dc x t j p q g kApp6 s ∧ LpSet w v ∧ LiveN 9 p.exprs.size s.regs.r13.toBitVec g
  mem
    | .re g w v | .set g w v | .zgo g w v => fun s => Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g s.regs.rsp.toBitVec)
    | .go g n => fun s => Satisfies (LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ R) ra t q g s.regs.rsp.toBitVec)
  meas
    | .re .. => fun _ => 3
    | .set .. => fun _ => 2
    | .go .. | .zgo .. => fun _ => 1

section
variable {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat)
  (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) {T : MachineState → Prop}
include hk

set_option maxHeartbeats 4000000 in
/-- The rest of the line's head, the arena's top behind the line before, room for ten lines, the map and its count. -/
theorem ri_go (g : Rd) (n : Nat) (hgen : GenH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T)
    (hon : OnH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T)
    (hx : 6 ≤ n → n ≤ 8 → ∀ g c0 t0 s, (xcuts LG room dc x R ra t n).P (.on j p q g c0 t0) s → Runs (Kraken.Labels.label! "ps_plain__x_on") s T)
    (hn : 6 ≤ n → n ≤ 8 → ∀ g s, (xcuts LG room dc x R ra t n).P (.noroom j p q g) s → Runs (Kraken.Labels.label! "ps_plain__x_noroom") s T) :
    (ricuts LG room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.go g n) := by
  xenter hk
  obtain ⟨hF, h6, h8, hlive⟩ := hpre
  have hC := hF.regs.1
  have hbx := hF.regs.2.1
  obtain ⟨hpos, hdue, hdue9⟩ := PredSt.last_of hF.regs.2.2.2 hlive (by omega) (by omega)
  have hr11 := hF.regs.2.2.1 (fun h => by have h1 := ((Due.top hdue) (by omega)).1; rw [h] at h1; exact absurd h1 (by decide))
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, hstk, -, -⟩ := id hC
  have hsz := hok.1.ex.size
  have hS := hacc.1.state
  rw [← h14] at hS
  have hrm := hF.inb (c := 64) (by omega)
  have hB : s.regs.rbx.toBitVec + 6#64 = x.base + BitVec.ofNat 64 (off x.ls j + kApp6.length) := by
    rw [hbx, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; rfl
  have r0 := hF.rd (R := LpCells t.regs.r14.toBitVec n ∗ R) (ra := ra) (g' := g) s.regs.rsp.toBitVec 0 .W64 (by decide) hB
  have k0 := hF.rdok 0 8 (by decide) hB
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have wB : wordOfBytes Width.W64 (List.take 8 (List.drop (off x.ls j + kApp6.length + 0) x.L)) = 4189024344361564986#64 →
      Win (bytesU x.L) (off x.ls j + kApp6.length) (kApp0.drop 6) := fun h =>
    win_cmp (w := .W64) (n := 8) (by omega) rfl rfl h (by decide)
  have hF0 : Win (bytesU x.L) (off x.ls j + kApp6.length) (kApp0.drop 6) → Ln LG room dc x t j p q g kApp0 s := fun h =>
    hF.app h (by decide)
  have htop := top_of_cmp hok.1.st hr11.2
  clear hacc
  simp only [LoopMem, PCells, IdCells, toW, StoreCells2] at r0 ⊢
  rw [← h14, ← h15] at r0 ⊢
  xrun hk stops ["ps_plain__gen", "ps_plain__app_on", "ps_plain__x_on", "ps_plain__x_noroom"]
  · refine exit_end fun m hm => hgen g _ (hF.same).regs (lp_mem h6 h8 ?_)
    simp only [LoopMem, PCells, IdCells, toW, StoreCells2]
    rw [← h14, ← h15]; exact hm
  ·
    refine exit_end fun m hm => hon g _ hF.same (lp_mem h6 h8 ?_)
    simp only [LoopMem, PCells, IdCells, toW, StoreCells2]
    rw [← h14, ← h15]; exact hm
  ·
    rename_i hc _ _
    refine exit_end fun m hm => hn h6 h8 { g with cnt := g.cnt - 20#64 } _ ⟨⟨⟨hC.cnt _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hbx, hF.regs.2.2.1,
      hF.regs.2.2.2⟩, hF.lt, (hF0 (wB hc)).win, hF.r10⟩, ?_⟩
    simp only [xcuts, LoopMem, PCells, IdCells, toW, StoreCells2, rdCells_loc]
    rw [← h14, ← h15]; xsep hm
  · rename_i hc c1 c2
    have h20 : 20 ≤ g.cnt.toInt := by
      have h : ¬ g.cnt.toInt < (20#64 : BitVec 64).toInt := by
        intro hc; rw [BitVec.slt_iff_toInt_lt.2 hc] at c2; exact Bool.noConfusion c2
      rw [show (20#64 : BitVec 64).toInt = 20 from rfl] at h; omega
    refine exit_end fun m hm => hx h6 h8 { g with cnt := g.cnt - 20#64 } q.ids.ne q.img.top _ ⟨LpStW.enter (hC.cnt _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl) hF.lt
      (hF0 (wB hc)).win (lpAt_zero hbx) rfl (congrArg (BitVec.ofNat 64) hsz) hF.r10 ⟨hpos, hr11.2⟩ (htop c1) hlive hdue hdue9 hF.cnt h20, ?_⟩
    simp only [xcuts, LoopMem, PCells, IdCells, toW, StoreCells2, rdCells_loc]
    rw [← h14, ← h15]; xsep hm

set_option maxHeartbeats 4000000 in
/-- The same at nine digits. -/
theorem ri_zgo (g : Rd) (w : BitVec 32) (v : BitVec 64) (hgen : GenH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T)
    (hon : OnH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T)
    (hx : LpSet w v → ∀ g c0 t0 s, (zcuts LG room dc x R ra t w v).P (.on j p q g c0 t0) s → Runs (Kraken.Labels.label! "ps_plain__z_on") s T)
    (hn : LpSet w v → ∀ g s, (zcuts LG room dc x R ra t w v).P (.noroom j p q g) s → Runs (Kraken.Labels.label! "ps_plain__z_noroom") s T) :
    (ricuts LG room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.zgo g w v) := by
  xenter hk
  obtain ⟨hF, hwv, hlive⟩ := hpre
  have hC := hF.regs.1
  have hbx := hF.regs.2.1
  obtain ⟨hpos, hdue, hdue9⟩ := PredSt.last_of hF.regs.2.2.2 hlive (by omega) (by omega)
  have hr11 := hF.regs.2.2.1 (fun h => by have h1 := ((Due.top hdue) (by omega)).1; rw [h] at h1; exact absurd h1 (by decide))
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, hstk, -, -⟩ := id hC
  have hsz := hok.1.ex.size
  have hS := hacc.1.state
  rw [← h14] at hS
  have hrm := hF.inb (c := 64) (by omega)
  have hB : s.regs.rbx.toBitVec + 6#64 = x.base + BitVec.ofNat 64 (off x.ls j + kApp6.length) := by
    rw [hbx, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; rfl
  have r0 := hF.rd (R := LpWords t.regs.r14.toBitVec w v ∗ R) (ra := ra) (g' := g) s.regs.rsp.toBitVec 0 .W64 (by decide) hB
  have k0 := hF.rdok 0 8 (by decide) hB
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have wB : wordOfBytes Width.W64 (List.take 8 (List.drop (off x.ls j + kApp6.length + 0) x.L)) = 4189024344361564986#64 →
      Win (bytesU x.L) (off x.ls j + kApp6.length) (kApp0.drop 6) := fun h =>
    win_cmp (w := .W64) (n := 8) (by omega) rfl rfl h (by decide)
  have hF0 : Win (bytesU x.L) (off x.ls j + kApp6.length) (kApp0.drop 6) → Ln LG room dc x t j p q g kApp0 s := fun h =>
    hF.app h (by decide)
  have htop := top_of_cmp hok.1.st hr11.2
  clear hacc
  simp only [LoopMem, PCells, IdCells, toW, StoreCells2] at r0 ⊢
  rw [← h14, ← h15] at r0 ⊢
  xrun hk stops ["ps_plain__gen", "ps_plain__app_on", "ps_plain__z_on", "ps_plain__z_noroom"]
  · refine exit_end fun m hm => hgen g _ (hF.same).regs (lp_memw hwv ?_)
    simp only [LoopMem, PCells, IdCells, toW, StoreCells2]
    rw [← h14, ← h15]; exact hm
  ·
    refine exit_end fun m hm => hon g _ hF.same (lp_memw hwv ?_)
    simp only [LoopMem, PCells, IdCells, toW, StoreCells2]
    rw [← h14, ← h15]; exact hm
  ·
    rename_i hc _ _
    refine exit_end fun m hm => hn hwv { g with cnt := g.cnt - 20#64 } _ ⟨⟨⟨hC.cnt _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hbx, hF.regs.2.2.1,
      hF.regs.2.2.2⟩, hF.lt, (hF0 (wB hc)).win, hF.r10⟩, ?_⟩
    simp only [zcuts, LoopMem, PCells, IdCells, toW, StoreCells2, rdCells_loc]
    rw [← h14, ← h15]; xsep hm
  · rename_i hc c1 c2
    have h20 : 20 ≤ g.cnt.toInt := by
      have h : ¬ g.cnt.toInt < (20#64 : BitVec 64).toInt := by
        intro hc; rw [BitVec.slt_iff_toInt_lt.2 hc] at c2; exact Bool.noConfusion c2
      rw [show (20#64 : BitVec 64).toInt = 20 from rfl] at h; omega
    refine exit_end fun m hm => hx hwv { g with cnt := g.cnt - 20#64 } q.ids.ne q.img.top _ ⟨LpStW.enter (hC.cnt _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl) hF.lt
      (hF0 (wB hc)).win (lpAt_zero hbx) rfl (congrArg (BitVec.ofNat 64) hsz) hF.r10 ⟨hpos, hr11.2⟩ (htop c1) hlive hdue hdue9 hF.cnt h20, ?_⟩
    simp only [zcuts, LoopMem, PCells, IdCells, toW, StoreCells2, rdCells_loc]
    rw [← h14, ← h15]; xsep hm

set_option maxHeartbeats 4000000 in
/-- How many digits the due id has, and whether the words are set for them. -/
theorem ri_re (g : Rd) (w : BitVec 32) (v : BitVec 64) (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) :
    (ricuts LG room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.re g w v) := by
  xenter hk
  obtain ⟨hF, hwv, n, h3, h9, hlive⟩ := hpre
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, hstk, -, -⟩ := id hF.regs.1
  rw [← h14] at hLP
  have h10 : s.regs.r10.toBitVec = BitVec.ofNat 64 n - 8#64 := by
    obtain ⟨d1, d2, h1, -⟩ := hlive
    rw [hF.r10, h1, sext_off h3 h9]
  have k1 : WrOK (s.regs.r14.toBitVec + 2425088#64) 4 := lp_wr hLP 2425088 4 (by decide) (by decide)
  have k2 : WrOK (s.regs.r14.toBitVec + 2425120#64) 8 := lp_wr hLP 2425120 8 (by decide) (by decide)
  clear hacc
  have hw32 : BitVec.setWidth 32 s.regs.r10.toBitVec = BitVec.ofInt 32 ((n : Int) - 8) := by
    rw [h10]
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
    all_goals decide
  simp only [LoopMem, LpWords]
  rw [← h14]
  xrun hk
  ·
    rename_i hw0
    have hw : w = BitVec.ofInt 32 ((n : Int) - 8) := hw0.symm.trans hw32
    have hn : 6 ≤ n ∧ n ≤ 8 ∧ v = tailW n := by
      rcases hwv with h | ⟨m, m6, m8, hm, hv⟩
      · exfalso
        rw [h] at hw
        obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
        all_goals exact absurd hw (by decide)
      · have e : m = n := by
          have h := congrArg BitVec.toInt (hm.symm.trans hw)
          rw [BitVec.toInt_ofInt, BitVec.toInt_ofInt, Int.bmod_eq_of_le, Int.bmod_eq_of_le] at h <;> omega
        subst e; exact ⟨m6, m8, hv⟩
    xcut (.go g n)
    · exact ⟨hF.same, hn.1, hn.2.1, hlive⟩
    · show _ ⊨ LoopMem dc x (LpWords _ (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ R) ra t q g _
      rw [← hw, ← hn.2.2]
      simp only [LoopMem, LpWords]
      rw [← h14]; exact hm
  ·
    xcut (.set g w v)
    · exact ⟨hF.same, hwv, n, h3, h9, hlive⟩
    · simp only [LoopMem, LpWords]
      rw [← h14]; exact hm

set_option maxHeartbeats 4000000 in
/-- The words set for six to eight digits; nine have a loop of their own; fewer go by the first form. -/
theorem ri_set (g : Rd) (w : BitVec 32) (v : BitVec 64) (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152)
    (hon : OnH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T) :
    (ricuts LG room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.set g w v) := by
  xenter hk
  obtain ⟨hF, hwv, n, h3, h9, hlive⟩ := hpre
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, hstk, -, -⟩ := id hF.regs.1
  rw [← h14] at hLP
  have h10 : s.regs.r10.toBitVec = BitVec.ofNat 64 n - 8#64 := by
    obtain ⟨d1, d2, h1, -⟩ := hlive
    rw [hF.r10, h1, sext_off h3 h9]
  have k1 : WrOK (s.regs.r14.toBitVec + 2425088#64) 4 := lp_wr hLP 2425088 4 (by decide) (by decide)
  have k2 : WrOK (s.regs.r14.toBitVec + 2425120#64) 8 := lp_wr hLP 2425120 8 (by decide) (by decide)
  have hn7 : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  have hw32 : BitVec.setWidth 32 s.regs.r10.toBitVec = BitVec.ofInt 32 ((n : Int) - 8) := by
    rw [h10]
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := hn7
    all_goals decide
  have eT : s.regs.r14.toBitVec + s.regs.r10.toBitVec * 8#64 + 2425232#64 = s.regs.r14.toBitVec + BitVec.ofNat 64 n * 8#64 + 2425168#64 := by
    rw [h10]; generalize s.regs.r14.toBitVec = S
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := hn7
    all_goals (simp only [BitVec.add_assoc]; exact congrArg _ (by decide))
  clear hacc
  simp only [LoopMem, LpWords]
  rw [← h14]
  xstep 3
  · xrun hk stops ["ps_plain__app_on"]
    ·
      exfalso
      rename_i c1 c2
      rw [hw32] at c1 c2
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := hn7
      all_goals first | exact absurd c1 (by decide) | exact absurd c2 (by decide)
    · rename_i c1 c2
      have hn : n = 9 := by
        rw [hw32] at c1
        obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := hn7
        all_goals first | rfl | exact absurd c1 (by decide)
      subst hn
      xcut (.zgo g w v)
      · exact ⟨hF.same, hwv, hlive⟩
      · simp only [LoopMem, LpWords]
        rw [← h14]; exact hm
  rename_i c1
  xstep 2
  · refine exit_end fun m hm => hon g _ hF.same (lp_memw hwv ?_)
    simp only [LoopMem, LpWords]
    rw [← h14]; exact hm
  rename_i c2
  have hn : 6 ≤ n ∧ n ≤ 8 := by
    rw [hw32] at c1 c2
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := hn7
    all_goals first | exact ⟨by decide, by decide⟩ | exact absurd c1 (by decide) | exact absurd c2 (by decide)
  have k3 : RdOK (s.regs.r14.toBitVec + s.regs.r10.toBitVec * 8#64 + 2425232#64) 8 := by rw [eT]; exact lp_tailok hLP hn.2
  have r3 := lp_tails (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := q) (g := g) (r := s.regs.rsp.toBitVec)
    (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := v) (congrArg _ h14) (show 2 ≤ n by omega) hn.2
  rw [← eT] at r3
  xstep 1
  rw [hw32]
  refine X86WP.wpS_conseq (M' := Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) v ∗ R) ra t q g s.regs.rsp.toBitVec))
    (fun m hm => by simp only [LoopMem, LpWords]; rw [← h14]; xsep hm) ?_
  xstep 1
  clear r3 k3
  simp only [LoopMem, LpWords]
  rw [← h14]
  xrun hk
  xcut (.go g n)
  · exact ⟨hF.same, hn.1, hn.2, hlive⟩
  · simp only [LoopMem, LpWords]
    rw [← h14]; xsep hm

/-- **The way in.** -/
theorem re_runs (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) (hgen : GenH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T)
    (hon : OnH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T)
    (hx : ∀ n, 6 ≤ n → n ≤ 8 → ∀ g c0 t0 s, (xcuts LG room dc x R ra t n).P (.on j p q g c0 t0) s → Runs (Kraken.Labels.label! "ps_plain__x_on") s T)
    (hxn : ∀ n, 6 ≤ n → n ≤ 8 → ∀ g s, (xcuts LG room dc x R ra t n).P (.noroom j p q g) s → Runs (Kraken.Labels.label! "ps_plain__x_noroom") s T)
    (hz : ∀ w v, LpSet w v → ∀ g c0 t0 s, (zcuts LG room dc x R ra t w v).P (.on j p q g c0 t0) s → Runs (Kraken.Labels.label! "ps_plain__z_on") s T)
    (hzn : ∀ w v, LpSet w v → ∀ g s, (zcuts LG room dc x R ra t w v).P (.noroom j p q g) s → Runs (Kraken.Labels.label! "ps_plain__z_noroom") s T) :
    ReH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T := by
  intro g s hF hlive hm
  obtain ⟨w, v, hwv, hm⟩ := lp_open hm
  have hR : ∀ i, (ricuts LG room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) i := fun
    | .re g w v => ri_re hk LG room dc x R ra t j p q g w v hLP
    | .set g w v => ri_set hk LG room dc x R ra t j p q g w v hLP hon
    | .go g n => ri_go hk LG room dc x R ra t j p q g n hgen hon (hx n) (hxn n)
    | .zgo g w v => ri_zgo hk LG room dc x R ra t j p q g w v hgen hon (hz w v) (hzn w v)
  exact runs_trans ((ricuts LG room dc x R ra t j p q).runs_label hR (.re g w v) rfl ⟨hF, hwv, hlive⟩ hm) fun _ h => h

end

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
