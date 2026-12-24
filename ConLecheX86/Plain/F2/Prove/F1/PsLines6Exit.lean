import ConLecheX86.Plain.F2.Prove.F1.PsLines3Wrap
import ConLecheX86.Plain.F2.Prove.F1.PsLines3ExitZ
import ConLecheX86.Plain.F2.Prove.F1.PsLines6Cuts

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- A run from a loop's carry `lab` before line `j`: two nines at the end of the image. -/
def LpCarH (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64)
    (t : MachineData) (j : Nat) (T : MachineState → Prop) (lab : String) (n : Nat) (w : BitVec 32) (v : BitVec 64) : Prop :=
  ∀ (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (s : MachineData), (LpStep LG room dc x t j p q g s ∧ LiveN n (p.exprs.size - 1) s.regs.r12.toBitVec g ∧
      s.regs.r13.toBitVec = s.regs.r12.toBitVec + cOne ∧ byteAt s.regs.r12.toBitVec 7 = 57 ∧ LoopCnt x j q g) →
    Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! lab) s T

/-- The loops' words in the frame of the first form. -/
theorem lp_memi {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd}
    {r : BitVec 64} {m : DataMem} {w : BitVec 32} {v : BitVec 64} (hwv : LpSet w v)
    (hm : m ⊨ LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g r) : m ⊨ LoopMem dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t q g r := by
  simp only [LoopMem, ← sepConj_assoc] at hm ⊢
  exact Satisfies.mono (sepConj_mono_left (sepConj_mono_right (lp_invw hwv))) hm

inductive WpCut where
  | wrap

/-- The one cut of `ps_plain__kl_wrap`, from one state. -/
def klwcuts (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64) (q : PImg V (withTab W)) (g : Rd)
    (c0 t0 : Nat) (s0 : MachineData) : Cuts WpCut where
  lab _ := "ps_plain__kl_wrap"
  pre _ := fun s => s = s0
  mem _ := fun s => Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)
  meas _ := fun _ => 1

set_option maxHeartbeats 4000000 in
theorem kl_wrap_r {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h3 : 3 ≤ n) (h9n : n ≤ 9)
    (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v) (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat)
    (hon : LpH LG room dc x R ra t j T kLamW "ps_plain__kl" n w v) (hcar : LpCarH LG room dc x R ra t j T "ps_plain__x_carry" n w v)
    (p : PState) (q : PImg V (withTab W)) (hnext : NxtH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j T p q)
    (g : Rd) (c0 t0 : Nat) (s0 : MachineData) (hs0 : LpWrapW kLamW LG room dc x t n j p q g s0) :
    (klwcuts dc x R ra t w v q g c0 t0 s0).Region (fun st => Runs st.pc st.data T) .wrap := by
  xenter hk
  have hs : s = s0 := hpre
  subst hs
  obtain ⟨⟨hcore, hj, hbx, hr8, hr9, hr10, hpos, hr11, htop⟩, hw, hlive, h13, h57, hl0, hl1, hcnt⟩ := hs0
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, hstk, -, -⟩ := id hcore
  have hsz := hok.1.ex.size
  have hS := hacc.1.state
  rw [← h14] at hS hLP
  have h9 := hr9
  rw [← hsz] at h9
  have htw := top_w htop
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have k1 : WrOK (s.regs.r14.toBitVec + 2425112#64) 8 := lp_wr hLP 2425112 8 (by decide) (by decide)
  have h6b := byte6_one s.regs.r12.toBitVec
  rw [← h13] at h6b
  obtain ⟨N, hN⟩ : ∃ N, p.exprs.size = N + 1 := ⟨p.exprs.size - 1, by omega⟩
  clear hLP hacc
  simp only [LoopMem, PCells, IdCells, toW, LpWords, StoreCells2]
  rw [← h14, ← h15]
  xrun hk stops ["ps_plain__x_carry", "ps_plain__kl", "ps_plain__next"]
  ·
    refine exit_end fun m hm => hcar p q g c0 t0 _
      ⟨⟨hcore.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hj, hbx, hr8, hr9, hr10, hpos, hr11, htop⟩, hlive, h13, h57, hcnt⟩ ?_
    simp only [LoopMem, PCells, IdCells, toW, LpWords, StoreCells2]
    rw [← h14, ← h15]; xsep hm
  ·
    rename_i c1 c2
    have h6' : byteAt s.regs.r12.toBitVec 6 ≠ 57 := by rw [← h6b]; exact byte_ne57 (k := 6) rfl c1
    have hlv := hlive.next (by omega) (nextImg_wrap h57 h6')
    rw [← h13, Nat.sub_add_cancel hpos] at hlv
    have h10 : 20 ≤ g.cnt.toInt := by
      have h : ¬ g.cnt.toInt < (20#64 : BitVec 64).toInt := by
        intro hc; rw [BitVec.slt_iff_toInt_lt.2 hc] at c2; exact Bool.noConfusion c2
      rw [show (20#64 : BitVec 64).toInt = 20 from rfl] at h; omega
    refine exit_end fun m hm => hon p q { g with cnt := g.cnt - 20#64 } c0 t0 _ ?_ ?_
    · refine LpStW.enter (hcore.cnt _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl) hj hw hbx hr8 hr9 hr10 ⟨hpos, hr11⟩ htop ?_ ?_ ?_ hcnt h10
      · exact hlv
      · obtain ⟨d1, d2, -, -, -, -, -, h, -⟩ := hlive; exact h
      · obtain ⟨d1, d2, -, h, -, -, -, -, h'⟩ := hlive; exact fun hn => ⟨d1, h, h' hn⟩
    · simp only [LoopMem, PCells, IdCells, toW, LpWords, StoreCells2, rdCells_loc]
      rw [← h14, ← h15]; xsep hm
  ·
    rename_i c1 c2
    have h6' : byteAt s.regs.r12.toBitVec 6 ≠ 57 := by rw [← h6b]; exact byte_ne57 (k := 6) rfl c1
    have hlv := hlive.next (by omega) (nextImg_wrap h57 h6')
    rw [← h13, Nat.sub_add_cancel hpos] at hlv
    refine exit_end fun m hm => hnext { g with cnt := 0#64 } _
      ⟨hcore.cnt _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hbx, fun _ => ⟨hpos, hr11⟩, hlv.pred (by omega) (by omega) hpos hlive⟩ (CntOK.zero ..) (lp_memi hwv ?_)
    rw [h9, htw] at hm
    simp only [LoopMem, PCells, IdCells, toW, LpWords, StoreCells2, rdCells_loc]
    rw [← h14, ← h15]; xsep hm

/-- **The wrap**: every run from it reaches `T` when those from the loop's head at the same line do. -/
theorem kl_wrap {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h3 : 3 ≤ n) (h9n : n ≤ 9)
    (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v) (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat)
    (hon : LpH LG room dc x R ra t j T kLamW "ps_plain__kl" n w v) (hcar : LpCarH LG room dc x R ra t j T "ps_plain__x_carry" n w v)
    (hnext : ∀ p q, NxtH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j T p q) :
    LpWrapH LG room dc x R ra t j T kLamW "ps_plain__kl_wrap" n w v := by
  intro p q g c0 t0 s hs hm
  exact runs_trans ((klwcuts dc x R ra t w v q g c0 t0 s).runs_label (fun | .wrap => kl_wrap_r hk LG room dc x R ra t n h3 h9n w v hwv hLP j hon hcar p q (hnext p q) g c0 t0 s hs)
    .wrap rfl rfl hm) fun _ h => h

set_option maxHeartbeats 4000000 in
theorem kl_slow {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat)
    (hold : LnOldH LG room dc x (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t j T kLam0 "ps_plain__lam_old" p q) (g : Rd) :
    (Klcuts LG room dc x R ra t n j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.slow g) := by
  xenter hk
  have h0 := hpre
  obtain ⟨-, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, -, -, -⟩ := h0.core
  have hsz := hok.1.ex.size
  have hS := hacc.1.state
  rw [← h14] at hS
  have h9 := h0.r9
  rw [← hsz] at h9
  have htw := top_w h0.top
  have hln := h0.ln (by omega) (by omega) h0.win (by decide)
  simp only [LoopMem, PCells, IdCells, toW, StoreCells2, KlCut.g]
  rw [← h14, ← h15]
  xrun hk stops ["ps_plain__lam_old"]
  exact exit_end fun m hm => hold _ _ (hln.same) (lp_memi (Or.inr ⟨n, h6, h8, rfl, rfl⟩) (by simp only [LoopMem, PCells, IdCells, toW, StoreCells2]; rw [← h14, ← h15]; rw [h9, htw] at hm; xsep hm))

/-- The one cut of `ps_plain__ql_wrap`, from one state. -/
def qlwcuts (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64) (q : PImg V (withTab W)) (g : Rd)
    (c0 t0 : Nat) (s0 : MachineData) : Cuts WpCut where
  lab _ := "ps_plain__ql_wrap"
  pre _ := fun s => s = s0
  mem _ := fun s => Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)
  meas _ := fun _ => 1

set_option maxHeartbeats 4000000 in
theorem ql_wrap_r {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h3 : 3 ≤ n) (h9n : n ≤ 9)
    (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v) (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat)
    (hon : LpH LG room dc x R ra t j T kLamW "ps_plain__ql" n w v) (hcar : LpCarH LG room dc x R ra t j T "ps_plain__z_carry" n w v)
    (p : PState) (q : PImg V (withTab W)) (hnext : NxtH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j T p q)
    (g : Rd) (c0 t0 : Nat) (s0 : MachineData) (hs0 : LpWrapW kLamW LG room dc x t n j p q g s0) :
    (qlwcuts dc x R ra t w v q g c0 t0 s0).Region (fun st => Runs st.pc st.data T) .wrap := by
  xenter hk
  have hs : s = s0 := hpre
  subst hs
  obtain ⟨⟨hcore, hj, hbx, hr8, hr9, hr10, hpos, hr11, htop⟩, hw, hlive, h13, h57, hl0, hl1, hcnt⟩ := hs0
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, hstk, -, -⟩ := id hcore
  have hsz := hok.1.ex.size
  have hS := hacc.1.state
  rw [← h14] at hS hLP
  have h9 := hr9
  rw [← hsz] at h9
  have htw := top_w htop
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have k1 : WrOK (s.regs.r14.toBitVec + 2425112#64) 8 := lp_wr hLP 2425112 8 (by decide) (by decide)
  have h6b := byte6_one s.regs.r12.toBitVec
  rw [← h13] at h6b
  obtain ⟨N, hN⟩ : ∃ N, p.exprs.size = N + 1 := ⟨p.exprs.size - 1, by omega⟩
  clear hLP hacc
  simp only [LoopMem, PCells, IdCells, toW, LpWords, StoreCells2]
  rw [← h14, ← h15]
  xrun hk stops ["ps_plain__z_carry", "ps_plain__ql", "ps_plain__next"]
  ·
    refine exit_end fun m hm => hcar p q g c0 t0 _
      ⟨⟨hcore.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hj, hbx, hr8, hr9, hr10, hpos, hr11, htop⟩, hlive, h13, h57, hcnt⟩ ?_
    simp only [LoopMem, PCells, IdCells, toW, LpWords, StoreCells2]
    rw [← h14, ← h15]; xsep hm
  ·
    rename_i c1 c2
    have h6' : byteAt s.regs.r12.toBitVec 6 ≠ 57 := by rw [← h6b]; exact byte_ne57 (k := 6) rfl c1
    have hlv := hlive.next (by omega) (nextImg_wrap h57 h6')
    rw [← h13, Nat.sub_add_cancel hpos] at hlv
    have h10 : 20 ≤ g.cnt.toInt := by
      have h : ¬ g.cnt.toInt < (20#64 : BitVec 64).toInt := by
        intro hc; rw [BitVec.slt_iff_toInt_lt.2 hc] at c2; exact Bool.noConfusion c2
      rw [show (20#64 : BitVec 64).toInt = 20 from rfl] at h; omega
    refine exit_end fun m hm => hon p q { g with cnt := g.cnt - 20#64 } c0 t0 _ ?_ ?_
    · refine LpStW.enter (hcore.cnt _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl) hj hw hbx hr8 hr9 hr10 ⟨hpos, hr11⟩ htop ?_ ?_ ?_ hcnt h10
      · exact hlv
      · obtain ⟨d1, d2, -, -, -, -, -, h, -⟩ := hlive; exact h
      · obtain ⟨d1, d2, -, h, -, -, -, -, h'⟩ := hlive; exact fun hn => ⟨d1, h, h' hn⟩
    · simp only [LoopMem, PCells, IdCells, toW, LpWords, StoreCells2, rdCells_loc]
      rw [← h14, ← h15]; xsep hm
  ·
    rename_i c1 c2
    have h6' : byteAt s.regs.r12.toBitVec 6 ≠ 57 := by rw [← h6b]; exact byte_ne57 (k := 6) rfl c1
    have hlv := hlive.next (by omega) (nextImg_wrap h57 h6')
    rw [← h13, Nat.sub_add_cancel hpos] at hlv
    refine exit_end fun m hm => hnext { g with cnt := 0#64 } _
      ⟨hcore.cnt _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hbx, fun _ => ⟨hpos, hr11⟩, hlv.pred (by omega) (by omega) hpos hlive⟩ (CntOK.zero ..) (lp_memi hwv ?_)
    rw [h9, htw] at hm
    simp only [LoopMem, PCells, IdCells, toW, LpWords, StoreCells2, rdCells_loc]
    rw [← h14, ← h15]; xsep hm

/-- **The wrap**: every run from it reaches `T` when those from the loop's head at the same line do. -/
theorem ql_wrap {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h3 : 3 ≤ n) (h9n : n ≤ 9)
    (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v) (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat)
    (hon : LpH LG room dc x R ra t j T kLamW "ps_plain__ql" n w v) (hcar : LpCarH LG room dc x R ra t j T "ps_plain__z_carry" n w v)
    (hnext : ∀ p q, NxtH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j T p q) :
    LpWrapH LG room dc x R ra t j T kLamW "ps_plain__ql_wrap" n w v := by
  intro p q g c0 t0 s hs hm
  exact runs_trans ((qlwcuts dc x R ra t w v q g c0 t0 s).runs_label (fun | .wrap => ql_wrap_r hk LG room dc x R ra t n h3 h9n w v hwv hLP j hon hcar p q (hnext p q) g c0 t0 s hs)
    .wrap rfl rfl hm) fun _ h => h

set_option maxHeartbeats 4000000 in
theorem ql_slow {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v)
    {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat)
    (hold : LnOldH LG room dc x (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t j T kLam0 "ps_plain__lam_old" p q) (g : Rd) :
    (Qlcuts LG room dc x R ra t w v j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.slow g) := by
  xenter hk
  have h0 := hpre
  obtain ⟨-, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, -, -, -⟩ := h0.core
  have hsz := hok.1.ex.size
  have hS := hacc.1.state
  rw [← h14] at hS
  have h9 := h0.r9
  rw [← hsz] at h9
  have htw := top_w h0.top
  have hln := h0.ln (by omega) (by omega) h0.win (by decide)
  simp only [LoopMem, PCells, IdCells, toW, StoreCells2, QlCut.g]
  rw [← h14, ← h15]
  xrun hk stops ["ps_plain__lam_old"]
  exact exit_end fun m hm => hold _ _ (hln.same) (lp_memi hwv (by simp only [LoopMem, PCells, IdCells, toW, StoreCells2]; rw [← h14, ← h15]; rw [h9, htw] at hm; xsep hm))

/-- The one cut of `ps_plain__kp_wrap`, from one state. -/
def kpwcuts (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64) (q : PImg V (withTab W)) (g : Rd)
    (c0 t0 : Nat) (s0 : MachineData) : Cuts WpCut where
  lab _ := "ps_plain__kp_wrap"
  pre _ := fun s => s = s0
  mem _ := fun s => Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)
  meas _ := fun _ => 1

set_option maxHeartbeats 4000000 in
theorem kp_wrap_r {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h3 : 3 ≤ n) (h9n : n ≤ 9)
    (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v) (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat)
    (hon : LpH LG room dc x R ra t j T kPiW "ps_plain__kp" n w v) (hcar : LpCarH LG room dc x R ra t j T "ps_plain__x_carry" n w v)
    (p : PState) (q : PImg V (withTab W)) (hnext : NxtH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j T p q)
    (g : Rd) (c0 t0 : Nat) (s0 : MachineData) (hs0 : LpWrapW kPiW LG room dc x t n j p q g s0) :
    (kpwcuts dc x R ra t w v q g c0 t0 s0).Region (fun st => Runs st.pc st.data T) .wrap := by
  xenter hk
  have hs : s = s0 := hpre
  subst hs
  obtain ⟨⟨hcore, hj, hbx, hr8, hr9, hr10, hpos, hr11, htop⟩, hw, hlive, h13, h57, hl0, hl1, hcnt⟩ := hs0
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, hstk, -, -⟩ := id hcore
  have hsz := hok.1.ex.size
  have hS := hacc.1.state
  rw [← h14] at hS hLP
  have h9 := hr9
  rw [← hsz] at h9
  have htw := top_w htop
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have k1 : WrOK (s.regs.r14.toBitVec + 2425112#64) 8 := lp_wr hLP 2425112 8 (by decide) (by decide)
  have h6b := byte6_one s.regs.r12.toBitVec
  rw [← h13] at h6b
  obtain ⟨N, hN⟩ : ∃ N, p.exprs.size = N + 1 := ⟨p.exprs.size - 1, by omega⟩
  clear hLP hacc
  simp only [LoopMem, PCells, IdCells, toW, LpWords, StoreCells2]
  rw [← h14, ← h15]
  xrun hk stops ["ps_plain__x_carry", "ps_plain__kp", "ps_plain__next"]
  ·
    refine exit_end fun m hm => hcar p q g c0 t0 _
      ⟨⟨hcore.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hj, hbx, hr8, hr9, hr10, hpos, hr11, htop⟩, hlive, h13, h57, hcnt⟩ ?_
    simp only [LoopMem, PCells, IdCells, toW, LpWords, StoreCells2]
    rw [← h14, ← h15]; xsep hm
  ·
    rename_i c1 c2
    have h6' : byteAt s.regs.r12.toBitVec 6 ≠ 57 := by rw [← h6b]; exact byte_ne57 (k := 6) rfl c1
    have hlv := hlive.next (by omega) (nextImg_wrap h57 h6')
    rw [← h13, Nat.sub_add_cancel hpos] at hlv
    have h10 : 20 ≤ g.cnt.toInt := by
      have h : ¬ g.cnt.toInt < (20#64 : BitVec 64).toInt := by
        intro hc; rw [BitVec.slt_iff_toInt_lt.2 hc] at c2; exact Bool.noConfusion c2
      rw [show (20#64 : BitVec 64).toInt = 20 from rfl] at h; omega
    refine exit_end fun m hm => hon p q { g with cnt := g.cnt - 20#64 } c0 t0 _ ?_ ?_
    · refine LpStW.enter (hcore.cnt _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl) hj hw hbx hr8 hr9 hr10 ⟨hpos, hr11⟩ htop ?_ ?_ ?_ hcnt h10
      · exact hlv
      · obtain ⟨d1, d2, -, -, -, -, -, h, -⟩ := hlive; exact h
      · obtain ⟨d1, d2, -, h, -, -, -, -, h'⟩ := hlive; exact fun hn => ⟨d1, h, h' hn⟩
    · simp only [LoopMem, PCells, IdCells, toW, LpWords, StoreCells2, rdCells_loc]
      rw [← h14, ← h15]; xsep hm
  ·
    rename_i c1 c2
    have h6' : byteAt s.regs.r12.toBitVec 6 ≠ 57 := by rw [← h6b]; exact byte_ne57 (k := 6) rfl c1
    have hlv := hlive.next (by omega) (nextImg_wrap h57 h6')
    rw [← h13, Nat.sub_add_cancel hpos] at hlv
    refine exit_end fun m hm => hnext { g with cnt := 0#64 } _
      ⟨hcore.cnt _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hbx, fun _ => ⟨hpos, hr11⟩, hlv.pred (by omega) (by omega) hpos hlive⟩ (CntOK.zero ..) (lp_memi hwv ?_)
    rw [h9, htw] at hm
    simp only [LoopMem, PCells, IdCells, toW, LpWords, StoreCells2, rdCells_loc]
    rw [← h14, ← h15]; xsep hm

/-- **The wrap**: every run from it reaches `T` when those from the loop's head at the same line do. -/
theorem kp_wrap {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h3 : 3 ≤ n) (h9n : n ≤ 9)
    (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v) (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat)
    (hon : LpH LG room dc x R ra t j T kPiW "ps_plain__kp" n w v) (hcar : LpCarH LG room dc x R ra t j T "ps_plain__x_carry" n w v)
    (hnext : ∀ p q, NxtH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j T p q) :
    LpWrapH LG room dc x R ra t j T kPiW "ps_plain__kp_wrap" n w v := by
  intro p q g c0 t0 s hs hm
  exact runs_trans ((kpwcuts dc x R ra t w v q g c0 t0 s).runs_label (fun | .wrap => kp_wrap_r hk LG room dc x R ra t n h3 h9n w v hwv hLP j hon hcar p q (hnext p q) g c0 t0 s hs)
    .wrap rfl rfl hm) fun _ h => h

set_option maxHeartbeats 4000000 in
theorem kp_slow {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat)
    (hold : LnOldH LG room dc x (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t j T kPiW "ps_plain__pi_old" p q) (g : Rd) :
    (Kpcuts LG room dc x R ra t n j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.slow g) := by
  xenter hk
  have h0 := hpre
  obtain ⟨-, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, -, -, -⟩ := h0.core
  have hsz := hok.1.ex.size
  have hS := hacc.1.state
  rw [← h14] at hS
  have h9 := h0.r9
  rw [← hsz] at h9
  have htw := top_w h0.top
  have hln := h0.ln (by omega) (by omega) h0.win (by decide)
  simp only [LoopMem, PCells, IdCells, toW, StoreCells2, KpCut.g]
  rw [← h14, ← h15]
  xrun hk stops ["ps_plain__pi_old"]
  exact exit_end fun m hm => hold _ _ (hln.same) (lp_memi (Or.inr ⟨n, h6, h8, rfl, rfl⟩) (by simp only [LoopMem, PCells, IdCells, toW, StoreCells2]; rw [← h14, ← h15]; rw [h9, htw] at hm; xsep hm))

/-- The one cut of `ps_plain__qp_wrap`, from one state. -/
def qpwcuts (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64) (q : PImg V (withTab W)) (g : Rd)
    (c0 t0 : Nat) (s0 : MachineData) : Cuts WpCut where
  lab _ := "ps_plain__qp_wrap"
  pre _ := fun s => s = s0
  mem _ := fun s => Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)
  meas _ := fun _ => 1

set_option maxHeartbeats 4000000 in
theorem qp_wrap_r {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h3 : 3 ≤ n) (h9n : n ≤ 9)
    (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v) (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat)
    (hon : LpH LG room dc x R ra t j T kPiW "ps_plain__qp" n w v) (hcar : LpCarH LG room dc x R ra t j T "ps_plain__z_carry" n w v)
    (p : PState) (q : PImg V (withTab W)) (hnext : NxtH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j T p q)
    (g : Rd) (c0 t0 : Nat) (s0 : MachineData) (hs0 : LpWrapW kPiW LG room dc x t n j p q g s0) :
    (qpwcuts dc x R ra t w v q g c0 t0 s0).Region (fun st => Runs st.pc st.data T) .wrap := by
  xenter hk
  have hs : s = s0 := hpre
  subst hs
  obtain ⟨⟨hcore, hj, hbx, hr8, hr9, hr10, hpos, hr11, htop⟩, hw, hlive, h13, h57, hl0, hl1, hcnt⟩ := hs0
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, hstk, -, -⟩ := id hcore
  have hsz := hok.1.ex.size
  have hS := hacc.1.state
  rw [← h14] at hS hLP
  have h9 := hr9
  rw [← hsz] at h9
  have htw := top_w htop
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have k1 : WrOK (s.regs.r14.toBitVec + 2425112#64) 8 := lp_wr hLP 2425112 8 (by decide) (by decide)
  have h6b := byte6_one s.regs.r12.toBitVec
  rw [← h13] at h6b
  obtain ⟨N, hN⟩ : ∃ N, p.exprs.size = N + 1 := ⟨p.exprs.size - 1, by omega⟩
  clear hLP hacc
  simp only [LoopMem, PCells, IdCells, toW, LpWords, StoreCells2]
  rw [← h14, ← h15]
  xrun hk stops ["ps_plain__z_carry", "ps_plain__qp", "ps_plain__next"]
  ·
    refine exit_end fun m hm => hcar p q g c0 t0 _
      ⟨⟨hcore.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hj, hbx, hr8, hr9, hr10, hpos, hr11, htop⟩, hlive, h13, h57, hcnt⟩ ?_
    simp only [LoopMem, PCells, IdCells, toW, LpWords, StoreCells2]
    rw [← h14, ← h15]; xsep hm
  ·
    rename_i c1 c2
    have h6' : byteAt s.regs.r12.toBitVec 6 ≠ 57 := by rw [← h6b]; exact byte_ne57 (k := 6) rfl c1
    have hlv := hlive.next (by omega) (nextImg_wrap h57 h6')
    rw [← h13, Nat.sub_add_cancel hpos] at hlv
    have h10 : 20 ≤ g.cnt.toInt := by
      have h : ¬ g.cnt.toInt < (20#64 : BitVec 64).toInt := by
        intro hc; rw [BitVec.slt_iff_toInt_lt.2 hc] at c2; exact Bool.noConfusion c2
      rw [show (20#64 : BitVec 64).toInt = 20 from rfl] at h; omega
    refine exit_end fun m hm => hon p q { g with cnt := g.cnt - 20#64 } c0 t0 _ ?_ ?_
    · refine LpStW.enter (hcore.cnt _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl) hj hw hbx hr8 hr9 hr10 ⟨hpos, hr11⟩ htop ?_ ?_ ?_ hcnt h10
      · exact hlv
      · obtain ⟨d1, d2, -, -, -, -, -, h, -⟩ := hlive; exact h
      · obtain ⟨d1, d2, -, h, -, -, -, -, h'⟩ := hlive; exact fun hn => ⟨d1, h, h' hn⟩
    · simp only [LoopMem, PCells, IdCells, toW, LpWords, StoreCells2, rdCells_loc]
      rw [← h14, ← h15]; xsep hm
  ·
    rename_i c1 c2
    have h6' : byteAt s.regs.r12.toBitVec 6 ≠ 57 := by rw [← h6b]; exact byte_ne57 (k := 6) rfl c1
    have hlv := hlive.next (by omega) (nextImg_wrap h57 h6')
    rw [← h13, Nat.sub_add_cancel hpos] at hlv
    refine exit_end fun m hm => hnext { g with cnt := 0#64 } _
      ⟨hcore.cnt _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hbx, fun _ => ⟨hpos, hr11⟩, hlv.pred (by omega) (by omega) hpos hlive⟩ (CntOK.zero ..) (lp_memi hwv ?_)
    rw [h9, htw] at hm
    simp only [LoopMem, PCells, IdCells, toW, LpWords, StoreCells2, rdCells_loc]
    rw [← h14, ← h15]; xsep hm

/-- **The wrap**: every run from it reaches `T` when those from the loop's head at the same line do. -/
theorem qp_wrap {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h3 : 3 ≤ n) (h9n : n ≤ 9)
    (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v) (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat)
    (hon : LpH LG room dc x R ra t j T kPiW "ps_plain__qp" n w v) (hcar : LpCarH LG room dc x R ra t j T "ps_plain__z_carry" n w v)
    (hnext : ∀ p q, NxtH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j T p q) :
    LpWrapH LG room dc x R ra t j T kPiW "ps_plain__qp_wrap" n w v := by
  intro p q g c0 t0 s hs hm
  exact runs_trans ((qpwcuts dc x R ra t w v q g c0 t0 s).runs_label (fun | .wrap => qp_wrap_r hk LG room dc x R ra t n h3 h9n w v hwv hLP j hon hcar p q (hnext p q) g c0 t0 s hs)
    .wrap rfl rfl hm) fun _ h => h

set_option maxHeartbeats 4000000 in
theorem qp_slow {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v)
    {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat)
    (hold : LnOldH LG room dc x (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t j T kPiW "ps_plain__pi_old" p q) (g : Rd) :
    (Qpcuts LG room dc x R ra t w v j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.slow g) := by
  xenter hk
  have h0 := hpre
  obtain ⟨-, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, -, -, -⟩ := h0.core
  have hsz := hok.1.ex.size
  have hS := hacc.1.state
  rw [← h14] at hS
  have h9 := h0.r9
  rw [← hsz] at h9
  have htw := top_w h0.top
  have hln := h0.ln (by omega) (by omega) h0.win (by decide)
  simp only [LoopMem, PCells, IdCells, toW, StoreCells2, QpCut.g]
  rw [← h14, ← h15]
  xrun hk stops ["ps_plain__pi_old"]
  exact exit_end fun m hm => hold _ _ (hln.same) (lp_memi hwv (by simp only [LoopMem, PCells, IdCells, toW, StoreCells2]; rw [← h14, ← h15]; rw [h9, htw] at hm; xsep hm))

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
