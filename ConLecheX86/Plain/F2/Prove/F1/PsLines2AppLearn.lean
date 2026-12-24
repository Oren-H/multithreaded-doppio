import ConLecheX86.Plain.F2.Prove.F1.PsLines2AppStep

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
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in win_prefix win_ovl_ie
  win_lend win_app' bytesU_take_length nlf_bytesU nat_text lamPre lamPre_length_ie nat_in_line rd_at_off win_line)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)
open ConLecheX86.Prove.F1.Swar

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

set_option maxHeartbeats 4000000 in
theorem ai_ierdv {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T)
    (g' : Rd) (P : List UInt8) (a f : Nat) :
    (aicuts LG room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.ierdv g' P a f) := by
  xenter hk
  obtain ⟨hF, hT, hv1, hv3, hsi, h8, hdi, n, v, hdx, hax, hv, hnl, hN⟩ := hpre
  obtain ⟨n0, d1, d2, hn3, hn9, hoff, hie, hfn, -⟩ := hF.regs.2.2.2.sound
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, hstk, -, hstt⟩ := hF.regs.1
  have hio := hok.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hcap := hio.cap
  have hsa : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec q.img := by rw [h14, h15]; exact hacc.1
  have hS := hsa.state
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  clear hsa hacc
  have hids : (toW q).ids = q.ids := rfl
  have h7 : (P ++ kIe).length = P.length + 7 := by rw [List.length_append]; rfl
  have h8P : 8 ≤ P.length := by
    obtain ⟨sA, sF, rfl, -⟩ := hT
    simp only [List.length_append, show kApp0.length = 14 from rfl]; lia
  obtain ⟨sI, hl, hI, hF2⟩ := hF.num hN (hN.le19 hv)
  have hrm := hF.inb (c := 64) (by lia)
  have hrm2 := hF2.inb (c := 64) (by lia)
  have hL5 : off x.ls j + (P ++ kIe ++ sI).length = off x.ls j + (P ++ kIe).length + n := by rw [List.length_append (bs := sI), hl]; lia
  have hA : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + (P ++ kIe ++ sI).length) := by
    rw [hdx]; simp only [fldA, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; rw [hL5]
  have hrc : s.regs.rdx.toBitVec - s.regs.rdi.toBitVec = BitVec.ofNat 64 n := by
    rw [hdx, hdi]; exact X86WP.bv_add_sub_cancel_left _ _
  have hn64 : n < 2 ^ 64 := by
    have := hF.lines.2.2.2; simp only [fldA, List.length_drop] at hnl; lia
  have hW : s.regs.rdi.toBitVec + (s.regs.rdx.toBitVec - s.regs.rdi.toBitVec - 8#64) =
      x.base + BitVec.ofNat 64 (off x.ls j + (P ++ kIe).length + n - 8) := by
    rw [hrc, hdi]
    have e1 : ∀ y : BitVec 64, y + (BitVec.ofNat 64 n - 8#64) = y + BitVec.ofNat 64 n - 8#64 := by
      intro y; generalize BitVec.ofNat 64 n = N; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    simp only [fldA]
    rw [e1, BitVec.add_assoc, BitVec.ofNat_add_ofNat, ofNat_sub8 (by lia)]
  have q0 := hF2.rd (R := R) (ra := ra) (g' := g') s.regs.rsp.toBitVec 0 .W16 (by decide) hA
  have qk0 := hF2.rdok 0 2 (by decide) hA
  have q1 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g' s.regs.rsp.toBitVec)) (s.regs.rdi.toBitVec + (s.regs.rdx.toBitVec - s.regs.rdi.toBitVec - 8#64)) .W64
      (win x.L (off x.ls j + (P ++ kIe).length + n - 8)) :=
    rd_at (off x.ls j + (P ++ kIe).length + n - 8) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; lia) hW
  have qk1 : X86WP.RdOK (s.regs.rdi.toBitVec + (s.regs.rdx.toBitVec - s.regs.rdi.toBitVec - 8#64)) 8 :=
    rd_at_off hF.rdL (o := off x.ls j + (P ++ kIe).length + n - 8) (by lia) hF.lines.2.2.2 hW
  have q2 := hF.rd (R := R) (ra := ra) (g' := g') s.regs.rsp.toBitVec 0 .W16 (by decide) hdi
  have qk2 := hF.rdok 0 2 (by decide) hdi
  simp only [LoopMem, hie, ie_cells8, hfn, fn_cells16, PCells, IdCells, hids, hsz] at q0 q1 q2 ⊢
  rw [← h14, ← h15] at q0 q1 q2 ⊢
  xrun hk stops ["ps_plain__gen"]
  · exact exit_end fun m hm => hgen g' _ (hF.same).regs
      (by simp only [LoopMem, hie, ie_cells8, hfn, fn_cells16, PCells, IdCells, hids, hsz]; rw [← h14, ← h15]; exact hm)
  · exact exit_end fun m hm => hgen g' _ (hF.same).regs
      (by simp only [LoopMem, hie, ie_cells8, hfn, fn_cells16, PCells, IdCells, hids, hsz]; rw [← h14, ← h15]; exact hm)
  all_goals
    rename_i hsize hcE hrange
    rw [hrc] at hrange
    have hvv : v = p.exprs.size := by
      have h := congrArg BitVec.toNat (hax.symm.trans hsize)
      simp only [BitVec.toNat_ofNat] at h
      have h1 : v < 10000000000000000000 := hv
      lia
    subst hvv
    have h2' : kEnd1.length = 1 := rfl
    have hwE : Win (bytesU x.L) (off x.ls j + (P ++ kIe ++ sI).length) (kEnd1 ++ [10]) :=
      win_cmp (w := .W16) (n := 2) (by lia) rfl rfl hcE (by decide)
    have hnlP : (10 : UInt8) ∉ P := by
      have := hF.nlf; simp only [List.mem_append, not_or] at this; exact this.1
    obtain ⟨hst, hoffn, hlen1, hlen2, -⟩ := appStep (room := room) hF.lines hF.lt hT hnlP (by lia) (by lia) hI (by
      rw [List.append_assoc (P ++ kIe ++ sI)]; exact win_app' hF2.win hwE rfl)
    have hbx : s.regs.rdx.toBitVec + 2#64 = x.base + BitVec.ofNat 64 (off x.ls (j + 1)) := by
      rw [hA, hoffn, hL5, h7, hl, BitVec.add_assoc, show (2#64) = BitVec.ofNat 64 2 from rfl, BitVec.ofNat_add_ofNat]
      congr 2
  ·
    xcut (.dead g' a f)
    · exact ⟨⟨hF.regs.1.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hF.cnt, ⟨hF.lt, hst, hlen1, hlen2⟩, hv1, hv3, hsi, h8, hbx⟩, d1, d2, hie, hfn⟩
    · simp only [LoopMem, hie, ie_cells8, hfn, fn_cells16, PCells, IdCells, hids, hsz]; rw [← h14, ← h15]; exact hm
  ·
    have h39 : 3 ≤ n ∧ n ≤ 9 := by
      simp only [BitVec.ult, BitVec.toNat_sub, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt] at hrange
      lia
    have ho5 : off x.ls j + (P ++ kIe).length + n - 8 = off x.ls j + (P ++ kIe).length + n - 8 := rfl
    obtain ⟨hdue, hfirst⟩ := hN.due (L := x.L) (o := off x.ls j + (P ++ kIe).length) h39.1 h39.2 (by lia) (by lia)
    have hw16 := word16_two (L := x.L) (o := off x.ls j + (P ++ kIe).length) (by lia)
    generalize hc1 : x.L[off x.ls j + (P ++ kIe).length]'(by lia) = c1 at hw16 hfirst
    generalize hc2 : x.L[off x.ls j + (P ++ kIe).length + 1]'(by lia) = c2 at hw16
    rw [hrc]
    refine X86WP.wpS_conseq (M' := Satisfies (LoopMem dc x R ra t q { g' with off := BitVec.ofInt 32 ((n : Int) - 8) } s.regs.rsp.toBitVec))
      (fun m hm => by
        rw [off_of n h39.1 h39.2] at hm
        simp only [LoopMem, rdCells_loc, hie, ie_cells8, hfn, fn_cells16, PCells, IdCells, hids, hsz]; rw [← h14, ← h15]; xsep hm) ?_
    have q3 := hF.rd (R := R) (ra := ra) (g' := { g' with off := BitVec.ofInt 32 ((n : Int) - 8) }) s.regs.rsp.toBitVec 0 .W16 (by decide) hdi
    simp only [LoopMem, rdCells_loc, hie, ie_cells8, hfn, fn_cells16] at q3 ⊢
    xrun hk
    have hb8 : BitVec.setWidth 8 (BitVec.ofNat 16 (c1.toNat + 256 * c2.toNat)) = c1 := by
      apply BitVec.eq_of_toNat_eq
      have h1 := c1.isLt
      have h2 := c2.isLt
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
    rw [hw16, hb8]
    refine X86WP.wpS_conseq (M' := Satisfies (LoopMem dc x R ra t q { g' with ie := ieW c1, off := BitVec.ofInt 32 ((n : Int) - 8) } s.regs.rsp.toBitVec))
      (fun m hm => by simp only [LoopMem, rdCells_loc, ie_cells8, hfn, fn_cells16]; xsep hm) ?_
    simp only [LoopMem, rdCells_loc, hfn, fn_cells16]
    xrun hk
    xcut (.learnt { g' with fn := fnW c1 c2, ie := ieW c1, off := BitVec.ofInt 32 ((n : Int) - 8) } a f)
    · refine ⟨⟨hF.regs.1.setIds _ _ _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hF.cnt, ⟨hF.lt, hst, hlen1, hlen2⟩, hv1, hv3, hsi, h8, hbx⟩, ?_⟩
      have hM : MidSt p.exprs.size (win x.L (off x.ls j + (P ++ kIe).length + n - 8)) (BitVec.ofInt 32 ((n : Int) - 8)) (ieW c1) (fnW c1 c2) :=
        MidSt.live n c1 c2 h39.1 h39.2 rfl rfl rfl hdue hfirst
      exact hM
    · simp only [LoopMem, rdCells_loc, fn_cells16]; xsep hm

set_option maxHeartbeats 4000000 in
theorem ai_dead {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) {T : MachineState → Prop} (g' : Rd) (a f : Nat) :
    (aicuts LG room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.dead g' a f) := by
  xenter hk
  obtain ⟨⟨hL, hcnt, hj, hv1, hv3, hsi, h8, hbx⟩, d1, d2, hie, hfn⟩ := hpre
  obtain ⟨hsp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hstk, -, -⟩ := id hL
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  simp only [LoopMem, hie, ie_cells8, hfn, fn_cells16]
  xrun hk
  refine X86WP.wpS_conseq (M' := Satisfies (LoopMem dc x R ra t q { g' with ie := ieW 255#8, off := 0#32 } s.regs.rsp.toBitVec))
    (fun m hm => by simp only [LoopMem, rdCells_loc, hfn, fn_cells16, ie_cells8]; xsep hm) ?_
  simp only [LoopMem, rdCells_loc, hfn, fn_cells16]
  xrun hk
  xcut (.learnt { g' with fn := fnW 255#8 255#8, ie := ieW 255#8, off := 0#32 } a f)
  · exact ⟨⟨hL.setIds _ _ _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hcnt, hj, hv1, hv3, hsi, h8, hbx⟩, .none (by decide) rfl rfl rfl⟩
  · simp only [LoopMem, rdCells_loc, fn_none]; xsep hm

set_option maxHeartbeats 4000000 in
theorem ai_learnt {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) {T : MachineState → Prop} (hend : AppMkH LG room dc x R ra t j p q T)
    (g' : Rd) (a f : Nat) :
    (aicuts LG room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.learnt g' a f) := by
  xenter hk
  obtain ⟨⟨hL, hcnt, hj, hv1, hv3, hsi, h8, hbx⟩, hmid⟩ := hpre
  xrun hk stops ["ps_plain__app_mk"]
  obtain ⟨hj0, hst, hl1, hl2⟩ := hj
  refine exit_end fun m hm => hend g' a f _ (hL.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl) hj0 hst ⟨hl1, hl2⟩ hv1 hv3 hsi ?_ hbx hmid hcnt hm
  show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec) = _
  rw [h8]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; lia

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
