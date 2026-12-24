import ConLecheX86.Plain.F2.Prove.F1.PsLines2PiRd
import ConLecheX86.Plain.F2.Prove.F1.PsLines2PiFld

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in win_prefix win_ovl_ie win_lend win_app' bytesU_take_length nlf_bytesU nat_text lamPre lamPre_length_ie nat_in_line rd_at_off)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)
open ConLecheX86.Prove.F1.Swar

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

omit [XHost] in
theorem ofNat_sub8 {b : BitVec 64} {K : Nat} (h : 8 ≤ K) : b + BitVec.ofNat 64 K - 8#64 = b + BitVec.ofNat 64 (K - 8) := by
  obtain ⟨c, rfl⟩ : ∃ c, K = c + 8 := ⟨K - 8, by lia⟩
  rw [Nat.add_sub_cancel, ← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc]; exact BitVec.add_sub_cancel _ _

omit [XHost] in
theorem off_of (n : Nat) (h3 : 3 ≤ n) (h9 : n ≤ 9) :
    BitVec.setWidth 32 (BitVec.ofNat 64 n - 8#64) = BitVec.ofInt 32 ((n : Int) - 8) := by
  have h : ∀ n : Nat, n < 10 → 3 ≤ n → BitVec.setWidth 32 (BitVec.ofNat 64 n - 8#64) = BitVec.ofInt 32 ((n : Int) - 8) := by decide
  exact h n (by lia) h3

omit [XHost] in
theorem word16_two {L : List (BitVec 8)} {o : Nat} (h : o + 1 < L.length) :
    wordOfBytes Width.W16 (List.take 2 (List.drop o L)) =
      BitVec.ofNat 16 ((L[o]'(by lia)).toNat + 256 * (L[o + 1]'h).toNat) := by
  have e : List.take 2 (List.drop o L) = [L[o]'(by lia), L[o + 1]'h] := by
    rw [List.drop_eq_getElem_cons (by lia : o < L.length), List.take_succ_cons, List.drop_eq_getElem_cons h, List.take_succ_cons, List.take_zero]
  have hu : bytesW .W16 (BitVec.ofNat 16 ((L[o]'(by lia)).toNat + 256 * (L[o + 1]'h).toNat)) = [L[o]'(by lia), L[o + 1]'h] := by
    rw [bytesW_W16]
    have h1 := (L[o]'(by lia)).isLt
    have h2 := (L[o + 1]'h).isLt
    simp only [List.cons.injEq, and_true]
    constructor <;> apply BitVec.eq_of_toNat_eq <;>
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] <;> lia
  rw [e, ← hu, wordOfBytes_bytesW]

/-- New images of the ids: the frame of the loop stays. -/
theorem LoopCore.setIds {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {k : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s s' : MachineData}
    (h : LoopCore LG room dc x t k p q g s) (fn ie : BitVec 64) (off : BitVec 32) (hrsp : s'.regs.rsp = s.regs.rsp)
    (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df) (hk : Kept s s')
    (hbp : s'.regs.rbp.toBitVec = ie) : LoopCore LG room dc x t k p q { g with fn := fn, ie := ie, off := off } s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20⟩ := h
  exact ⟨by rw [hrsp]; exact a1, by rw [hrsp]; exact a2, h14.trans a3, h15.trans a4, hdf.trans a5, Kept.trans' a6 hk, hbp,
    a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, ⟨a20.name, a20.pnam, a20.num, a20.nam, a20.lst, a20.lim, a20.bare⟩⟩

set_option maxHeartbeats 4000000 in
theorem pt_ierdv {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T)
    (g' : Rd) (P : List UInt8) (bi : BinderInfoRec) (v1 v3 : Nat) :
    (ptcuts LG room dc x tk R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.ierdv g' P bi v1 v3) := by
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
    obtain ⟨P2, sT, ⟨P1, sN, v2, -, rfl, -⟩, rfl, -⟩ := hT
    simp only [List.length_append, show kType.length = 8 from rfl]; lia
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
    obtain ⟨⟨nn, hst⟩, hoffn, hlen⟩ := piStep (room := room) hF.lines hF.lt hT hnlP hI (by
      rw [List.append_assoc (P ++ kIe ++ sI)]; exact win_app' hF2.win hwE rfl)
    have hbx : s.regs.rdx.toBitVec + 2#64 = x.base + BitVec.ofNat 64 (off x.ls (j + 1)) := by
      rw [hA, hoffn, hL5, h7, hl, BitVec.add_assoc, show (2#64) = BitVec.ofNat 64 2 from rfl, BitVec.ofNat_add_ofNat]
      congr 2
  ·
    xcut (.dead g' nn bi v1 v3)
    · exact ⟨⟨hF.regs.1.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hF.cnt, hlen, hst, hv1, hv3, hsi, h8, hbx⟩, d1, d2, hie, hfn⟩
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
    xcut (.learnt { g' with fn := fnW c1 c2, ie := ieW c1, off := BitVec.ofInt 32 ((n : Int) - 8) } nn bi v1 v3)
    · refine ⟨⟨hF.regs.1.setIds _ _ _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hF.cnt, hlen, hst, hv1, hv3, hsi, h8, hbx⟩, ?_⟩
      have hM : MidSt p.exprs.size (win x.L (off x.ls j + (P ++ kIe).length + n - 8)) (BitVec.ofInt 32 ((n : Int) - 8)) (ieW c1) (fnW c1 c2) :=
        MidSt.live n c1 c2 h39.1 h39.2 rfl rfl rfl hdue hfirst
      exact hM
    · simp only [LoopMem, rdCells_loc, fn_cells16]; xsep hm

set_option maxHeartbeats 4000000 in
theorem pt_dead {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (g' : Rd) (n : Nat) (bi : BinderInfoRec) (v1 v3 : Nat) :
    (ptcuts LG room dc x tk R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.dead g' n bi v1 v3) := by
  xenter hk
  obtain ⟨⟨hL, hcnt, hj, hst, hv1, hv3, hsi, h8, hbx⟩, d1, d2, hie, hfn⟩ := hpre
  obtain ⟨hsp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hstk, -, -⟩ := id hL
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  simp only [LoopMem, hie, ie_cells8, hfn, fn_cells16]
  xrun hk
  refine X86WP.wpS_conseq (M' := Satisfies (LoopMem dc x R ra t q { g' with ie := ieW 255#8, off := 0#32 } s.regs.rsp.toBitVec))
    (fun m hm => by simp only [LoopMem, rdCells_loc, hfn, fn_cells16, ie_cells8]; xsep hm) ?_
  simp only [LoopMem, rdCells_loc, hfn, fn_cells16]
  xrun hk
  xcut (.learnt { g' with fn := fnW 255#8 255#8, ie := ieW 255#8, off := 0#32 } n bi v1 v3)
  · exact ⟨⟨hL.setIds _ _ _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hcnt, hj, hst, hv1, hv3, hsi, h8, hbx⟩, .none (by decide) rfl rfl rfl⟩
  · simp only [LoopMem, rdCells_loc, fn_none]; xsep hm

set_option maxHeartbeats 4000000 in
theorem pt_learnt {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hend : PiEndH LG room dc x tk R ra t j p q T)
    (g' : Rd) (n : Nat) (bi : BinderInfoRec) (v1 v3 : Nat) :
    (ptcuts LG room dc x tk R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.learnt g' n bi v1 v3) := by
  xenter hk
  obtain ⟨⟨hL, hcnt, hj, hst, hv1, hv3, hsi, h8, hbx⟩, hmid⟩ := hpre
  xrun hk stops ["ps_plain__pi_mk"]
  refine exit_end fun m hm => hend g' n bi v1 v3 _ (hL.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl) hmid hcnt hj hst hv1 hv3 hsi ?_ hbx hm
  show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec) = _
  rw [h8]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; lia

/-- **From the type's field to the maker's call.** -/
theorem piTy_runs {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T)
    (hend : PiEndH LG room dc x tk R ra t j p q T) : TyH "ps_plain__pi_ty_tab" HdPi LG room dc x tk R ra t j p q g T := by
  intro P bi v1 s hF hN hv1 hsi hdi hm
  have hR : ∀ i, (ptcuts LG room dc x tk R ra t j p q g).Region (fun st => Runs st.pc st.data T) i := fun
    | .tab P bi v1 => pt_tab hk LG room dc x tk R ra t j p q g P bi v1
    | .miss P bi v1 o => pt_miss hk LG room dc x tk R ra t j p q g hgen P bi v1 o
    | .trdv P bi v1 => pt_trdv hk LG room dc x tk R ra t j p q g hgen P bi v1
    | .put g' P bi v1 v3 => pt_put hk LG room dc x tk R ra t j p q g g' P bi v1 v3
    | .redo P bi v1 d => pt_redo hk LG room dc x tk R ra t j p q g P bi v1 d
    | .ie b g' P bi v1 v3 => pt_ie hk LG room dc x tk R ra t j p q g hgen hend b g' P bi v1 v3
    | .ieread b g' P bi v1 v3 => pt_ieread hk LG room dc x tk R ra t j p q g hgen b g' P bi v1 v3
    | .ierdv g' P bi v1 v3 => pt_ierdv hk LG room dc x tk R ra t j p q g hgen g' P bi v1 v3
    | .learnt g' n bi v1 v3 => pt_learnt hk LG room dc x tk R ra t j p q g hend g' n bi v1 v3
    | .dead g' n bi v1 v3 => pt_dead hk LG room dc x tk R ra t j p q g g' n bi v1 v3
  exact runs_trans ((ptcuts LG room dc x tk R ra t j p q g).runs_label hR (.tab P bi v1) rfl ⟨⟨hF, hN, hv1, hsi⟩, hdi⟩ hm) fun _ h => h

/-- **The arrow line whole**: from `ps_plain__pi_old` every run reaches the general reader (`GenH`), a give-up of the maker
(`GiveH`) or `ps_plain__made` (`MadeH`). -/
theorem pi_runs {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (hmk : ConLecheX86.F2.Prove.Store.mkPiRC.Meets dc (Kraken.Labels.label! "st_mk_pi"))
    (x : LsArgs V (withTab W)) (tk : Nat) (htk : tk ≤ 20) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T) (hE : GiveH R t T)
    (hmade : MadeH LG room dc x R ra t j p q T) {s : MachineData} (hF : Ln LG room dc x t j p q g (kPi0.take 6) s tk)
    (hm : Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem) :
    Runs (Kraken.Labels.label! "ps_plain__pi_old") s T := by
  refine piHead_runs hk LG room dc x tk R ra t j p q g hgen ?_ hF hm
  intro P bi s' hF hP hdx hm'
  exact piFld_runs hk HdPi LG room dc x tk R ra t j p q g hgen
    (piTy_runs hk LG room dc x tk R ra t j p q g hgen (piEnd_runs hk LG hLG room dc hV hmk x tk htk R ra t j p q hE hmade)) hF hP hdx hm'

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
