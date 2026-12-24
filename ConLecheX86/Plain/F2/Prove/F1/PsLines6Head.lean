import ConLecheX86.Plain.F2.Prove.F1.PsLines6Exit
import ConLecheX86.Plain.F2.Prove.F1.PsLines2LamAll
import ConLecheX86.Plain.F2.Prove.F1.PsLines2PiAll
import ConLecheX86.Plain.F2.Prove.F1.PsLines3In

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsLines (off off_lt in_bytes Win win_head win_sub adr)
open ConLecheX86.Prove.F1.Canon

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

omit [XHost] in
/-- With the sign of `},"ie":` and its digit not set the prediction is live. -/
theorem PredSt.live_msb {N : Nat} {r12 r13 : BitVec 64} {g : Rd} (hP : PredSt N r12 r13 g.off g.ie g.fn) (hs : g.ie.msb = false) :
    ∃ n, 3 ≤ n ∧ n ≤ 9 ∧ LiveN n N r13 g := by
  have h255 : (ieW 255#8).msb = true := by decide
  cases hP with
  | none h1 h2 h3 h4 h5 => rw [h4, h255] at hs; exact Bool.noConfusion hs
  | live n d1 d2 h3 h9 ho hi hf hd h1 hN hl h1' =>
    refine ⟨n, h3, h9, d1, d2, ho, hi, hf, fun e => ?_, fun h4 => ?_, hd, h1⟩
    · rw [hi, e, h255] at hs; exact Bool.noConfusion hs
    · cases hd with
      | img pre hpre a1 a2 a3 => exact a1
      | dead a1 => omega

omit [XHost] in
/-- The loops' words set for the ids' digits: six to eight of them. -/
theorem LiveN.words {n N : Nat} {r13 : BitVec 64} {g : Rd} {w : BitVec 32} {v : BitVec 64} (h : LiveN n N r13 g) (h3 : 3 ≤ n) (h9 : n ≤ 9) (hwv : LpSet w v)
    (hw : g.off = w) : 6 ≤ n ∧ n ≤ 8 ∧ w = BitVec.ofInt 32 ((n : Int) - 8) ∧ v = tailW n := by
  obtain ⟨d1, d2, a1, -⟩ := h
  have key : ∀ a b : Fin 10, 3 ≤ a.1 → 3 ≤ b.1 → BitVec.ofInt 32 ((a.1 : Int) - 8) = BitVec.ofInt 32 ((b.1 : Int) - 8) → a = b := by decide
  have key2 : ∀ a : Fin 10, 3 ≤ a.1 → BitVec.ofInt 32 ((a.1 : Int) - 8) ≠ 99#32 := by decide
  rcases hwv with h | ⟨m, h6, h8, e1, e2⟩
  · exact absurd ((a1.symm.trans hw).trans h) (key2 ⟨n, by omega⟩ h3)
  · have e := congrArg Fin.val (key ⟨n, by omega⟩ ⟨m, by omega⟩ h3 (by show 3 ≤ m; omega) ((a1.symm.trans hw).trans e1))
    have e' : n = m := e
    subst e'
    exact ⟨h6, h8, e1, e2⟩

omit [XHost] in
theorem LiveN.nine_of {n N : Nat} {r13 : BitVec 64} {g : Rd} (h : LiveN n N r13 g) (h3 : 3 ≤ n) (h9 : n ≤ 9) (hw : g.off = 1#32) : n = 9 := by
  obtain ⟨d1, d2, a1, -⟩ := h
  have key : ∀ a : Fin 10, 3 ≤ a.1 → BitVec.ofInt 32 ((a.1 : Int) - 8) = 1#32 → a.1 = 9 := by decide
  exact key ⟨n, by omega⟩ h3 (a1.symm.trans hw)

omit [XHost] in
theorem sext32 (b : BitVec 32) : BitVec.setWidth 32 (BitVec.signExtend 64 b) = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi]; omega

omit [XHost] in
theorem ge20 {c : BitVec 64} (h : c.slt 20#64 = false) : 20 ≤ c.toInt := by
  have h' : ¬ c.toInt < (20#64 : BitVec 64).toInt := by
    intro hc; rw [BitVec.slt_iff_toInt_lt.2 hc] at h; exact Bool.noConfusion h
  rw [show (20#64 : BitVec 64).toInt = 20 from rfl] at h'; omega

/-- The counter's bound with twenty owed. -/
theorem CntOK.keep20 {ls : List (List UInt8)} {k top limit room ne cap : Nat} {c : BitVec 64} (h : CntOK ls k top limit room ne cap c) :
    CntOK ls k top limit room ne cap c 20 := ⟨by have := h.low; omega, h.bytes, h.arena, h.slots, h.ids⟩

/-- Twenty taken, not enough or enough: owed until the line's end. -/
theorem CntOK.take20 {ls : List (List UInt8)} {k top limit room ne cap : Nat} {c : BitVec 64} (h : CntOK ls k top limit room ne cap c) (hk : off ls k < 2 ^ 64) :
    CntOK ls k top limit room ne cap (c - 20#64) 20 := by
  have hlow := h.low
  have hlt := c.toInt_lt
  have e : (c - 20#64).toInt = c.toInt - 20 := by
    rw [BitVec.toInt_sub, show (20#64 : BitVec 64).toInt = 20 from rfl, Int.bmod_eq_of_le] <;> omega
  refine ⟨by rw [e]; omega, ?_, ?_, ?_, ?_⟩ <;> rw [e] <;> intro h0
  · have := h.bytes (by omega); omega
  · have := h.arena (by omega); omega
  · have := h.slots (by omega); omega
  · have := h.ids (by omega); omega

omit [XHost] in
theorem exlt {b : BitVec 32} : (BitVec.setWidth 64 b).toNat < 2 ^ 32 := by
  rw [BitVec.toNat_setWidth]; have := b.isLt; omega

omit [XHost] in
/-- The compare with the top's word. -/
theorem top_n {r : BitVec 64} {n : Nat} (hr : r.toNat < 2 ^ 32) (h : r + 3#64 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) : r.toNat + 3 = n := by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h1
  omega

inductive HdCut where
  | head
  | nine

/-- The two cuts of the head: `ps_plain__lam`, `ps_plain__lam_nine`; the loops' words are `w`, `v`. -/
def lamhcuts (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (w : BitVec 32) (v : BitVec 64) : Cuts HdCut where
  lab
    | .head => "ps_plain__lam"
    | .nine => "ps_plain__lam_nine"
  pre
    | .head => fun s => LoopRegs LG room dc x t j p q g s ∧ j < x.ls.length ∧ (D x j).take 4 = lamHead ∧ LoopCnt x j q g
    | .nine => Ln LG room dc x t j p q g kLamW
  mem _ := fun s => Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g s.regs.rsp.toBitVec)
  meas
    | .head => fun _ => 2
    | .nine => fun _ => 1

set_option maxHeartbeats 4000000 in
theorem lamh_nine {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat)
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (w : BitVec 32) (v : BitVec 64)
    (hwv : LpSet w v) {T : MachineState → Prop}
    (hold : ∀ g s, LoopRegs LG room dc x t j p q g s → LoopCnt x j q g 20 → j < x.ls.length → Win (bytesU x.L) (off x.ls j) kLamW → s.regs.r10.toBitVec = g.off.signExtend 64 →
      Satisfies (LoopMem dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_plain__lam_old") s T)
    (hq : LpH LG room dc x R ra t j T kLamW "ps_plain__ql" 9 w v) :
    (lamhcuts LG room dc x R ra t j p q g w v).Region (fun st => Runs st.pc st.data T) .nine := by
  xenter hk
  have hF := hpre
  have hC := hF.regs.1
  have hbx := hF.regs.2.1
  obtain ⟨hsp, -, h14, h15, -, -, hbp, -, -, hok, hacc, -, -, -, -, -, -, hstk, -, -⟩ := id hC
  have hsz := hok.1.ex.size
  have hS := hacc.1.state
  rw [← h14] at hS
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have hr10 := hF.r10
  have htop64 : q.img.top < 2 ^ 64 := by have := hok.1.st.wf2.cap_le; have := hok.1.st.wf2.top_le; have := hok.1.st.top; omega
  have hoe : ∀ m, m ⊨ LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g s.regs.rsp.toBitVec → m ⊨ LoopMem dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t q g s.regs.rsp.toBitVec :=
    fun m hm => lp_memi hwv hm
  have hoff64 : off x.ls j < 2 ^ 64 := by
    have hLA : ConLecheX86.Prove.F1.PsView.LinesAt x.ls x.L := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have := in_bytes hLA hF.lt (Nat.zero_le _) (show 64 ≤ 64 by omega); have := hLA.2.2.2; omega
  clear hacc
  simp only [LoopMem, PCells, IdCells, toW, StoreCells2, LpWords]
  rw [← h14, ← h15]
  xrun hk stops ["ps_plain__lam_old", "ps_plain__ql"]
  · refine exit_end fun m hm => hold g _ hF.same.regs hF.cnt.keep20 hF.lt hF.win hr10 (hoe _ ?_)
    simp only [LoopMem, PCells, IdCells, toW, StoreCells2, LpWords]; rw [← h14, ← h15]; exact hm
  · refine exit_end fun m hm => hold g _ hF.same.regs hF.cnt.keep20 hF.lt hF.win hr10 (hoe _ ?_)
    simp only [LoopMem, PCells, IdCells, toW, StoreCells2, LpWords]; rw [← h14, ← h15]; exact hm
  · refine exit_end fun m hm => hold g _ hF.same.regs hF.cnt.keep20 hF.lt hF.win hr10 (hoe _ ?_)
    simp only [LoopMem, PCells, IdCells, toW, StoreCells2, LpWords]; rw [← h14, ← h15]; exact hm
  ·
    refine exit_end fun m hm => hold { g with cnt := g.cnt - 20#64 } _ ⟨hC.cnt _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hbx, hF.regs.2.2.1, hF.regs.2.2.2⟩
      (hF.cnt.take20 hoff64) hF.lt hF.win hr10 (lp_memi hwv ?_)
    simp only [LoopMem, PCells, IdCells, toW, StoreCells2, LpWords]; simp only [rdCells_loc]; rw [← h14, ← h15]; xsep hm
  · rename_i c1 _ c2 c3 c4
    have hof : g.off = 1#32 := by rw [hr10, sext32] at c1; exact c1
    obtain ⟨n, n3, n9, hlive⟩ := PredSt.live_msb hF.regs.2.2.2 (by rw [← hbp]; exact c2)
    obtain rfl := hlive.nine_of n3 n9 hof
    obtain ⟨hpos, hdue, hdue9⟩ := PredSt.last_of hF.regs.2.2.2 hlive n3 n9
    have hr11 := hF.regs.2.2.1 (fun h => by have h1 := ((Due.top hdue) (by omega)).1; rw [h] at h1; exact absurd h1 (by decide))
    refine exit_end fun m hm => hq p q { g with cnt := g.cnt - 20#64 } q.ids.ne q.img.top _
      (LpStW.enter (hC.cnt _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl) hF.lt hF.win hbx rfl (congrArg (BitVec.ofNat 64) hsz) hr10 hr11 (top_n (hr11.2 ▸ exlt) c3 htop64) hlive hdue hdue9 hF.cnt (ge20 c4)) ?_
    simp only [LoopMem, PCells, IdCells, toW, StoreCells2, LpWords]; simp only [rdCells_loc]; rw [← h14, ← h15]; xsep hm

set_option maxHeartbeats 4000000 in
theorem lamh_head {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat)
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v) {T : MachineState → Prop} (hgen : GenH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T)
    (hold : ∀ g s, LoopRegs LG room dc x t j p q g s → LoopCnt x j q g 20 → j < x.ls.length → Win (bytesU x.L) (off x.ls j) kLamW → s.regs.r10.toBitVec = g.off.signExtend 64 →
      Satisfies (LoopMem dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_plain__lam_old") s T)
    (hx : ∀ n, 6 ≤ n → n ≤ 8 → LpH LG room dc x R ra t j T kLamW "ps_plain__kl" n (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n)) :
    (lamhcuts LG room dc x R ra t j p q g w v).Region (fun st => Runs st.pc st.data T) .head := by
  xenter hk
  obtain ⟨hL, hj, hhead, hcnt⟩ := hpre
  have hC := hL.1
  have hbx := hL.2.1
  obtain ⟨hsp, -, h14, h15, -, -, hbp, -, -, hok, hacc, -, -, -, hLA, hrL, -, hstk, -, -⟩ := id hC
  have hsz := hok.1.ex.size
  have hS := hacc.1.state
  rw [← h14] at hS hLP
  have hrd : RdOK (s.regs.r14.toBitVec + 2425088#64) 4 := lp_rd hLP 2425088 4 (by decide) (by decide)
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have hLlt := hLA.2.2.2
  have ho64 : off x.ls j + 64 ≤ x.L.length := by
    have := in_bytes hLA hj (Nat.zero_le _) (show 64 ≤ 64 by omega); omega
  have hoe : ∀ m, m ⊨ LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g s.regs.rsp.toBitVec → m ⊨ LoopMem dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t q g s.regs.rsp.toBitVec :=
    fun m hm => lp_memi hwv hm
  have r4 := rd_cur2 (dc := dc) (R := LpWords t.regs.r14.toBitVec w v ∗ R) (ra := ra) (t := t) (q := q) (g := g) (r := s.regs.rsp.toBitVec) hLA hj 4 .W16
    (by decide) (adr hbx 4)
  have k4 := rdok_cur2 hLA hj hrL 4 2 (by decide) (adr hbx 4)

  have hoff64 : off x.ls j < 2 ^ 64 := by omega
  have htop64 : q.img.top < 2 ^ 64 := by have := hok.1.st.wf2.cap_le; have := hok.1.st.wf2.top_le; have := hok.1.st.top; omega
  clear hacc hLP
  simp only [LoopMem, PCells, IdCells, toW, StoreCells2, LpWords] at r4 ⊢
  rw [← h14, ← h15] at r4 ⊢
  xrun hk stops ["ps_plain__gen", "ps_plain__lam_old", "ps_plain__kl"]
  · refine exit_end fun m hm => hgen g _ (LoopRegs.same hL rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) (hoe _ ?_)
    simp only [LoopMem, PCells, IdCells, toW, StoreCells2, LpWords]; rw [← h14, ← h15]; exact hm
  · rename_i c0 _
    xcut .nine
    · exact ⟨LoopRegs.same hL rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hj, (wK_lam hhead c0 (by omega)), by decide, rfl, hcnt⟩
    · simp only [LoopMem, PCells, IdCells, toW, StoreCells2, LpWords]; rw [← h14, ← h15]; exact hm
  · rename_i c0 _ _ _
    refine exit_end fun m hm => hold g _ (LoopRegs.same hL rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) hcnt.keep20 hj (wK_lam hhead c0 (by omega)) rfl (hoe _ ?_)
    simp only [LoopMem, PCells, IdCells, toW, StoreCells2, LpWords]; rw [← h14, ← h15]; exact hm
  · rename_i c0 _ _ _ _
    refine exit_end fun m hm => hold g _ (LoopRegs.same hL rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) hcnt.keep20 hj (wK_lam hhead c0 (by omega)) rfl (hoe _ ?_)
    simp only [LoopMem, PCells, IdCells, toW, StoreCells2, LpWords]; rw [← h14, ← h15]; exact hm
  ·
    rename_i c0 _ _ _ _ _
    refine exit_end fun m hm => hold { g with cnt := g.cnt - 20#64 } _ ⟨hC.cnt _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hbx, hL.2.2.1, hL.2.2.2⟩
      (hcnt.take20 hoff64) hj (wK_lam hhead c0 (by omega)) rfl (lp_memi hwv ?_)
    simp only [LoopMem, PCells, IdCells, toW, StoreCells2, LpWords]; simp only [rdCells_loc]; rw [← h14, ← h15]; xsep hm
  · rename_i c0 c1 _ c2 c3 c4
    have hof : g.off = w := by rw [sext32] at c1; exact c1
    obtain ⟨n, n3, n9, hlive⟩ := PredSt.live_msb hL.2.2.2 (by rw [← hbp]; exact c2)
    obtain ⟨n6, n8, rfl, rfl⟩ := hlive.words n3 n9 hwv hof
    obtain ⟨hpos, hdue, hdue9⟩ := PredSt.last_of hL.2.2.2 hlive n3 n9
    have hr11 := hL.2.2.1 (fun h => by have h1 := ((Due.top hdue) (by omega)).1; rw [h] at h1; exact absurd h1 (by decide))
    refine exit_end fun m hm => hx n n6 n8 p q { g with cnt := g.cnt - 20#64 } q.ids.ne q.img.top _
      (LpStW.enter (hC.cnt _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl) hj (wK_lam hhead c0 (by omega)) hbx rfl (congrArg (BitVec.ofNat 64) hsz) rfl hr11 (top_n (hr11.2 ▸ exlt) c3 htop64) hlive hdue hdue9 hcnt (ge20 c4)) ?_
    simp only [LoopMem, PCells, IdCells, toW, StoreCells2, LpWords]; simp only [rdCells_loc]; rw [← h14, ← h15]; xsep hm

theorem lamhead_runs {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat)
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T)
    (hold : ∀ g s, LoopRegs LG room dc x t j p q g s → LoopCnt x j q g 20 → j < x.ls.length → Win (bytesU x.L) (off x.ls j) kLamW → s.regs.r10.toBitVec = g.off.signExtend 64 →
      Satisfies (LoopMem dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_plain__lam_old") s T)
    (hx : ∀ n, 6 ≤ n → n ≤ 8 → LpH LG room dc x R ra t j T kLamW "ps_plain__kl" n (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n))
    (hq : ∀ w v, LpSet w v → LpH LG room dc x R ra t j T kLamW "ps_plain__ql" 9 w v)
    {s : MachineData} (hL : LoopRegs LG room dc x t j p q g s) (hj : j < x.ls.length) (hh : (D x j).take 4 = lamHead) (hcnt : LoopCnt x j q g)
    (hm : Satisfies (LoopMem dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t q g s.regs.rsp.toBitVec) s.dmem) :
    Runs (Kraken.Labels.label! "ps_plain__lam") s T := by
  obtain ⟨w, v, hwv, hm⟩ := lp_open hm
  exact runs_trans ((lamhcuts LG room dc x R ra t j p q g w v).runs_label (fun
    | .head => lamh_head hk LG room dc x R ra t hLP j p q g w v hwv hgen hold hx
    | .nine => lamh_nine hk LG room dc x R ra t j p q g w v hwv hold (hq w v hwv)) .head rfl ⟨hL, hj, hh, hcnt⟩ hm) fun _ h => h

/-- The two cuts of the head: `ps_plain__pi`, `ps_plain__pi_nine`; the loops' words are `w`, `v`. -/
def pihcuts (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (w : BitVec 32) (v : BitVec 64) : Cuts HdCut where
  lab
    | .head => "ps_plain__pi"
    | .nine => "ps_plain__pi_nine"
  pre
    | .head => fun s => LoopRegs LG room dc x t j p q g s ∧ j < x.ls.length ∧ (D x j).take 8 = piHead ∧ LoopCnt x j q g
    | .nine => Ln LG room dc x t j p q g kPiW
  mem _ := fun s => Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g s.regs.rsp.toBitVec)
  meas
    | .head => fun _ => 2
    | .nine => fun _ => 1

set_option maxHeartbeats 4000000 in
theorem pih_nine {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat)
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (w : BitVec 32) (v : BitVec 64)
    (hwv : LpSet w v) {T : MachineState → Prop}
    (hold : ∀ g s, LoopRegs LG room dc x t j p q g s → LoopCnt x j q g 20 → j < x.ls.length → Win (bytesU x.L) (off x.ls j) kPiW → s.regs.r10.toBitVec = g.off.signExtend 64 →
      Satisfies (LoopMem dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_plain__pi_old") s T)
    (hq : LpH LG room dc x R ra t j T kPiW "ps_plain__qp" 9 w v) :
    (pihcuts LG room dc x R ra t j p q g w v).Region (fun st => Runs st.pc st.data T) .nine := by
  xenter hk
  have hF := hpre
  have hC := hF.regs.1
  have hbx := hF.regs.2.1
  obtain ⟨hsp, -, h14, h15, -, -, hbp, -, -, hok, hacc, -, -, -, -, -, -, hstk, -, -⟩ := id hC
  have hsz := hok.1.ex.size
  have hS := hacc.1.state
  rw [← h14] at hS
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have hr10 := hF.r10
  have htop64 : q.img.top < 2 ^ 64 := by have := hok.1.st.wf2.cap_le; have := hok.1.st.wf2.top_le; have := hok.1.st.top; omega
  have hoe : ∀ m, m ⊨ LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g s.regs.rsp.toBitVec → m ⊨ LoopMem dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t q g s.regs.rsp.toBitVec :=
    fun m hm => lp_memi hwv hm
  have hoff64 : off x.ls j < 2 ^ 64 := by
    have hLA : ConLecheX86.Prove.F1.PsView.LinesAt x.ls x.L := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have := in_bytes hLA hF.lt (Nat.zero_le _) (show 64 ≤ 64 by omega); have := hLA.2.2.2; omega
  clear hacc
  simp only [LoopMem, PCells, IdCells, toW, StoreCells2, LpWords]
  rw [← h14, ← h15]
  xrun hk stops ["ps_plain__pi_old", "ps_plain__qp"]
  · refine exit_end fun m hm => hold g _ hF.same.regs hF.cnt.keep20 hF.lt hF.win hr10 (hoe _ ?_)
    simp only [LoopMem, PCells, IdCells, toW, StoreCells2, LpWords]; rw [← h14, ← h15]; exact hm
  · refine exit_end fun m hm => hold g _ hF.same.regs hF.cnt.keep20 hF.lt hF.win hr10 (hoe _ ?_)
    simp only [LoopMem, PCells, IdCells, toW, StoreCells2, LpWords]; rw [← h14, ← h15]; exact hm
  · refine exit_end fun m hm => hold g _ hF.same.regs hF.cnt.keep20 hF.lt hF.win hr10 (hoe _ ?_)
    simp only [LoopMem, PCells, IdCells, toW, StoreCells2, LpWords]; rw [← h14, ← h15]; exact hm
  ·
    refine exit_end fun m hm => hold { g with cnt := g.cnt - 20#64 } _ ⟨hC.cnt _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hbx, hF.regs.2.2.1, hF.regs.2.2.2⟩
      (hF.cnt.take20 hoff64) hF.lt hF.win hr10 (lp_memi hwv ?_)
    simp only [LoopMem, PCells, IdCells, toW, StoreCells2, LpWords]; simp only [rdCells_loc]; rw [← h14, ← h15]; xsep hm
  · rename_i c1 _ c2 c3 c4
    have hof : g.off = 1#32 := by rw [hr10, sext32] at c1; exact c1
    obtain ⟨n, n3, n9, hlive⟩ := PredSt.live_msb hF.regs.2.2.2 (by rw [← hbp]; exact c2)
    obtain rfl := hlive.nine_of n3 n9 hof
    obtain ⟨hpos, hdue, hdue9⟩ := PredSt.last_of hF.regs.2.2.2 hlive n3 n9
    have hr11 := hF.regs.2.2.1 (fun h => by have h1 := ((Due.top hdue) (by omega)).1; rw [h] at h1; exact absurd h1 (by decide))
    refine exit_end fun m hm => hq p q { g with cnt := g.cnt - 20#64 } q.ids.ne q.img.top _
      (LpStW.enter (hC.cnt _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl) hF.lt hF.win hbx rfl (congrArg (BitVec.ofNat 64) hsz) hr10 hr11 (top_n (hr11.2 ▸ exlt) c3 htop64) hlive hdue hdue9 hF.cnt (ge20 c4)) ?_
    simp only [LoopMem, PCells, IdCells, toW, StoreCells2, LpWords]; simp only [rdCells_loc]; rw [← h14, ← h15]; xsep hm

set_option maxHeartbeats 4000000 in
theorem pih_head {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat)
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v) {T : MachineState → Prop} 
    (hold : ∀ g s, LoopRegs LG room dc x t j p q g s → LoopCnt x j q g 20 → j < x.ls.length → Win (bytesU x.L) (off x.ls j) kPiW → s.regs.r10.toBitVec = g.off.signExtend 64 →
      Satisfies (LoopMem dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_plain__pi_old") s T)
    (hx : ∀ n, 6 ≤ n → n ≤ 8 → LpH LG room dc x R ra t j T kPiW "ps_plain__kp" n (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n)) :
    (pihcuts LG room dc x R ra t j p q g w v).Region (fun st => Runs st.pc st.data T) .head := by
  xenter hk
  obtain ⟨hL, hj, hhead, hcnt⟩ := hpre
  have hC := hL.1
  have hbx := hL.2.1
  obtain ⟨hsp, -, h14, h15, -, -, hbp, -, -, hok, hacc, -, -, -, hLA, hrL, -, hstk, -, -⟩ := id hC
  have hsz := hok.1.ex.size
  have hS := hacc.1.state
  rw [← h14] at hS hLP
  have hrd : RdOK (s.regs.r14.toBitVec + 2425088#64) 4 := lp_rd hLP 2425088 4 (by decide) (by decide)
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have hLlt := hLA.2.2.2
  have ho64 : off x.ls j + 64 ≤ x.L.length := by
    have := in_bytes hLA hj (Nat.zero_le _) (show 64 ≤ 64 by omega); omega
  have hoe : ∀ m, m ⊨ LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g s.regs.rsp.toBitVec → m ⊨ LoopMem dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t q g s.regs.rsp.toBitVec :=
    fun m hm => lp_memi hwv hm
  have w0 : Win (bytesU x.L) (off x.ls j) kPiW := win_sub (win_head (c := piHead) hhead) 0 _ (by decide) (by decide)

  have hoff64 : off x.ls j < 2 ^ 64 := by omega
  have htop64 : q.img.top < 2 ^ 64 := by have := hok.1.st.wf2.cap_le; have := hok.1.st.wf2.top_le; have := hok.1.st.top; omega
  clear hacc hLP
  simp only [LoopMem, PCells, IdCells, toW, StoreCells2, LpWords] 
  rw [← h14, ← h15] 
  xrun hk stops ["ps_plain__pi_old", "ps_plain__kp"]
  · skip
    xcut .nine
    · exact ⟨LoopRegs.same hL rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hj, w0, by decide, rfl, hcnt⟩
    · simp only [LoopMem, PCells, IdCells, toW, StoreCells2, LpWords]; rw [← h14, ← h15]; exact hm
  · skip
    refine exit_end fun m hm => hold g _ (LoopRegs.same hL rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) hcnt.keep20 hj w0 rfl (hoe _ ?_)
    simp only [LoopMem, PCells, IdCells, toW, StoreCells2, LpWords]; rw [← h14, ← h15]; exact hm
  · skip
    refine exit_end fun m hm => hold g _ (LoopRegs.same hL rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) hcnt.keep20 hj w0 rfl (hoe _ ?_)
    simp only [LoopMem, PCells, IdCells, toW, StoreCells2, LpWords]; rw [← h14, ← h15]; exact hm
  ·
    skip
    refine exit_end fun m hm => hold { g with cnt := g.cnt - 20#64 } _ ⟨hC.cnt _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hbx, hL.2.2.1, hL.2.2.2⟩
      (hcnt.take20 hoff64) hj w0 rfl (lp_memi hwv ?_)
    simp only [LoopMem, PCells, IdCells, toW, StoreCells2, LpWords]; simp only [rdCells_loc]; rw [← h14, ← h15]; xsep hm
  · rename_i c1 _ c2 c3 c4
    have hof : g.off = w := by rw [sext32] at c1; exact c1
    obtain ⟨n, n3, n9, hlive⟩ := PredSt.live_msb hL.2.2.2 (by rw [← hbp]; exact c2)
    obtain ⟨n6, n8, rfl, rfl⟩ := hlive.words n3 n9 hwv hof
    obtain ⟨hpos, hdue, hdue9⟩ := PredSt.last_of hL.2.2.2 hlive n3 n9
    have hr11 := hL.2.2.1 (fun h => by have h1 := ((Due.top hdue) (by omega)).1; rw [h] at h1; exact absurd h1 (by decide))
    refine exit_end fun m hm => hx n n6 n8 p q { g with cnt := g.cnt - 20#64 } q.ids.ne q.img.top _
      (LpStW.enter (hC.cnt _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl) hj w0 hbx rfl (congrArg (BitVec.ofNat 64) hsz) rfl hr11 (top_n (hr11.2 ▸ exlt) c3 htop64) hlive hdue hdue9 hcnt (ge20 c4)) ?_
    simp only [LoopMem, PCells, IdCells, toW, StoreCells2, LpWords]; simp only [rdCells_loc]; rw [← h14, ← h15]; xsep hm

theorem pihead_runs {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat)
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} 
    (hold : ∀ g s, LoopRegs LG room dc x t j p q g s → LoopCnt x j q g 20 → j < x.ls.length → Win (bytesU x.L) (off x.ls j) kPiW → s.regs.r10.toBitVec = g.off.signExtend 64 →
      Satisfies (LoopMem dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_plain__pi_old") s T)
    (hx : ∀ n, 6 ≤ n → n ≤ 8 → LpH LG room dc x R ra t j T kPiW "ps_plain__kp" n (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n))
    (hq : ∀ w v, LpSet w v → LpH LG room dc x R ra t j T kPiW "ps_plain__qp" 9 w v)
    {s : MachineData} (hL : LoopRegs LG room dc x t j p q g s) (hj : j < x.ls.length) (hh : (D x j).take 8 = piHead) (hcnt : LoopCnt x j q g)
    (hm : Satisfies (LoopMem dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t q g s.regs.rsp.toBitVec) s.dmem) :
    Runs (Kraken.Labels.label! "ps_plain__pi") s T := by
  obtain ⟨w, v, hwv, hm⟩ := lp_open hm
  exact runs_trans ((pihcuts LG room dc x R ra t j p q g w v).runs_label (fun
    | .head => pih_head hk LG room dc x R ra t hLP j p q g w v hwv hold hx
    | .nine => pih_nine hk LG room dc x R ra t j p q g w v hwv hold (hq w v hwv)) .head rfl ⟨hL, hj, hh, hcnt⟩ hm) fun _ h => h

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
