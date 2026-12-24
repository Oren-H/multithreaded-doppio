import ConLecheX86.Plain.F2.Prove.F1.PsLines3Exit

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

omit [XHost] in
theorem lp_invw {S : BitVec 64} {w : BitVec 32} {v : BitVec 64} (h : LpSet w v) : LpWords S w v ⊢ LpInv S := by
  refine entails_trans ?_ (sepExists_intro (P := fun w => ∃∗ v : BitVec 64, ⌜w = 99#32 ∨ ∃ n : Nat, 6 ≤ n ∧ n ≤ 8 ∧
    w = BitVec.ofInt 32 ((n : Int) - 8) ∧ v = tailW n⌝ ∗ LpWords S w v) w)
  refine entails_trans ?_ (sepExists_intro (P := fun v => ⌜w = 99#32 ∨ ∃ n : Nat, 6 ≤ n ∧ n ≤ 8 ∧
    w = BitVec.ofInt 32 ((n : Int) - 8) ∧ v = tailW n⌝ ∗ LpWords S w v) v)
  exact pure_intro h

theorem lp_memw {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd}
    {r : BitVec 64} {m : DataMem} {w : BitVec 32} {v : BitVec 64} (h : LpSet w v)
    (hm : m ⊨ LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g r) : m ⊨ LoopMem dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t q g r := by
  simp only [LoopMem, ← sepConj_assoc] at hm ⊢
  exact Satisfies.mono (sepConj_mono_left (sepConj_mono_right (lp_invw h))) hm

set_option maxHeartbeats 4000000 in
theorem z_gen {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v)
    {T : MachineState → Prop}
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
    (hgen : GenH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T) :
    (zcuts LG room dc x R ra t w v).Region (fun st => Runs st.pc st.data T) (.gen j p q g c0 t0) := by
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
  xrun hk stops ["ps_plain__gen"]
  exact exit_end fun m hm => hgen g _ ((h0.regs (by omega) (by omega)).same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl)
    (lp_memw hwv (by simp only [LoopMem, PCells, IdCells, toW, StoreCells2]; rw [← h14, ← h15]; rw [h9, htw] at hm; xsep hm))

set_option maxHeartbeats 4000000 in
theorem z_slow {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v)
    {T : MachineState → Prop}
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
    (hon : OnH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T) :
    (zcuts LG room dc x R ra t w v).Region (fun st => Runs st.pc st.data T) (.slow j p q g c0 t0) := by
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
  xrun hk stops ["ps_plain__app_on"]
  exact exit_end fun m hm => hon g _ (h0.ln (by omega) (by omega) (win_app6 h0.win) (by decide)).same (lp_memw hwv (by simp only [LoopMem, PCells, IdCells, toW, StoreCells2]; rw [← h14, ← h15]; rw [h9, htw] at hm; xsep hm))

set_option maxHeartbeats 4000000 in
theorem z_out {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v)
    {T : MachineState → Prop}
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a f : Nat)
    (hie : IeH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T) :
    (zcuts LG room dc x R ra t w v).Region (fun st => Runs st.pc st.data T) (.out j p q g c0 t0 P a f) := by
  xenter hk
  have h0 := hpre.1
  obtain ⟨-, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, -, -, -⟩ := h0.core
  have hsz := hok.1.ex.size
  have hS := hacc.1.state
  rw [← h14] at hS
  have h9 := h0.r9
  rw [← hsz] at h9
  have htw := top_w h0.top
  obtain ⟨hFn, hw, ha, hf, hsi, hdi, hdx⟩ := hpre.2
  have h10 : s.regs.r10.toBitVec = BitVec.ofNat 64 9 - 8#64 := by
    obtain ⟨d1, d2, h1, -⟩ := h0.due
    rw [h0.r10, h1, sext_off (by omega) (by omega)]
  simp only [LoopMem, PCells, IdCells, toW, StoreCells2]
  rw [← h14, ← h15]
  xrun hk stops ["ps_plain__app_ie"]
  refine exit_end fun m hm => hie g P a f _ (h0.ln (by omega) (by omega) hw hFn.nlf).same hFn ha hf hsi hdi ?_ (lp_memw hwv (by simp only [LoopMem, PCells, IdCells, toW, StoreCells2]; rw [← h14, ← h15]; rw [h9, htw] at hm; xsep hm))
  show s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 14#64 = _
  refine Eq.trans ?_ hdx
  rw [h10, BitVec.ofNat_add, BitVec.add_assoc, sub_add_comm_14]

set_option maxHeartbeats 4000000 in
theorem z_ffar {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v)
    {T : MachineState → Prop}
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a : Nat)
    (hfn : FnreadH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j T p q) :
    (zcuts LG room dc x R ra t w v).Region (fun st => Runs st.pc st.data T) (.ffar j p q g c0 t0 P a) := by
  xenter hk
  have h0 := hpre.1
  obtain ⟨-, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, -, -, -⟩ := h0.core
  have hsz := hok.1.ex.size
  have hS := hacc.1.state
  rw [← h14] at hS
  have h9 := h0.r9
  rw [← hsz] at h9
  have htw := top_w h0.top
  obtain ⟨hA, hw, ha, hsi, hdx⟩ := hpre.2
  have hF := h0.ln (by omega) (by omega) hw hA.nlf
  have r0 : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g s.regs.rsp.toBitVec)) s.regs.rdx.toBitVec .W64
      (win x.L (off x.ls j + P.length)) :=
    hF.rd (R := LpWords t.regs.r14.toBitVec w v ∗ R) (ra := ra) (g' := g) s.regs.rsp.toBitVec 0 .W64 (by decide) hdx
  have k0 := hF.rdok 0 8 (by decide) hdx
  have hrm := hF.inb (c := 64) (by omega)
  simp only [LoopMem, PCells, IdCells, toW, StoreCells2]
  rw [← h14, ← h15]
  xstep 5
  refine X86WP.wpS_conseq (M' := Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g s.regs.rsp.toBitVec))
    (fun m hm => by simp only [LoopMem, PCells, IdCells, toW, StoreCells2]; rw [← h14, ← h15]; rw [h9, htw] at hm; xsep hm) ?_
  xrun hk stops ["ps_plain__fnread"]
  refine exit_end fun m hm => hfn g P a _ ⟨hF.same, hA, ha, hsi, hdx, ?_, fun h => Bool.noConfusion h⟩ rfl (lp_memw hwv hm)
  show s.regs.rbx.toBitVec + 14#64 = _
  rw [h0.rbx, BitVec.add_assoc, show (14#64) = BitVec.ofNat 64 14 from rfl, BitVec.ofNat_add_ofNat]

set_option maxHeartbeats 4000000 in
theorem z_carry {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v)
    {T : MachineState → Prop}
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
    (hcarry : CarryH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T) :
    (zcuts LG room dc x R ra t w v).Region (fun st => Runs st.pc st.data T) (.carry j p q g c0 t0) := by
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
  xrun hk stops ["ps_plain__carry"]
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
  refine exit_end fun m hm => hcarry g _ ⟨hcore.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hbx, ⟨hpos, hr11⟩, ?_⟩ hcnt rfl hu (lp_memw hwv (by simp only [LoopMem, PCells, IdCells, toW, StoreCells2]; rw [← h14, ← h15]; rw [h9, htw] at hm; xsep hm))
  obtain ⟨d1, d2, e1, e2, e3, -, -, e4, e5⟩ := hlive
  exact MidSt.live 9 d1 d2 (by omega) (by omega) e1 e2 e3 e4 e5

set_option maxHeartbeats 4000000 in
theorem z_noroom {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v)
    {T : MachineState → Prop}
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd)
    (hon : OnH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T) :
    (zcuts LG room dc x R ra t w v).Region (fun st => Runs st.pc st.data T) (.noroom j p q g) := by
  xenter hk
  obtain ⟨hL, hj, hw, hr10⟩ := hpre
  obtain ⟨hsp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hstk, -, -⟩ := id hL.1
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  simp only [LoopMem]
  xrun hk stops ["ps_plain__app_on"]
  refine exit_end fun m hm => hon { g with cnt := 0#64 } _
    ⟨⟨?_, hL.2.1, hL.2.2.1, hL.2.2.2⟩, hj, win_app6 hw, by decide, hr10, CntOK.zero _ _ _ _ _ _ _⟩ (lp_memw hwv (by simp only [LoopMem, rdCells_loc]; xsep hm))
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20⟩ := hL.1
  exact ⟨a1, a2, a3, a4, a5, Kept.trans' a6 ⟨rfl, rfl, rfl, rfl⟩, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    ⟨a20.name, a20.pnam, a20.num, a20.nam, a20.lst, a20.lim, a20.bare⟩⟩

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
