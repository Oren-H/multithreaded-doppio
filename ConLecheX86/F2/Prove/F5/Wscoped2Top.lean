import ConLecheX86.F2.Prove.F5.Wscoped2Cuts
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5.Wscoped
import ConLecheX86.F2.Prove.F5.Wscoped2C
import ConLecheX86.F2.Prove.F5.Wscoped2Code
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F5.Wscoped2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5 ConLecheX86.Prove.F5.Wscoped2

variable [XHost]

/-- The cuts of `wscoped`. -/
inductive TCut
  | entry
  | run (g : BitVec 32) (ws : List (BitVec 64))

/-- The facts of the entry `t` (register-free in the current state). -/
def TEnt (x : WsArgs) (t : MachineData) : Prop :=
  wscoped2C.args x t ∧ WsAcc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8

/-- The memory at a cut: the return cell, the walk's cells at the generation `g` and the area `ws`, the table
`wsc`, the frame. -/
abbrev TMem (x : WsArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : BitVec 32) (ws : List (BitVec 64))
    (wsc : List (BitVec 64)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
    ((WsCells x g ws t ∗ WscCells t.regs.r14.toBitVec wsc) ∗ R)

def tcuts (x : WsArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts TCut where
  lab
    | .entry => "wscoped" | .run .. => "wscoped__run"
  pre
    | .entry => fun s => Top t s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ TEnt x t ∧
        RdOK s.regs.rsp.toBitVec 8
    | .run g ws => fun s => Top t s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ TEnt x t ∧
        RdOK s.regs.rsp.toBitVec 8 ∧ x.st.hasFV t.regs.rsi.toBitVec.toNat = true ∧ ws.length = aWords ∧
        StampsLe g ws
  mem
    | .entry => fun _ => SepProp.Satisfies (TMem x R ra t x.gen x.ws x.wsc)
    | .run g ws => fun _ => SepProp.Satisfies (TMem x R ra t g ws x.wsc)
  meas
    | .entry => fun _ => 1 | .run .. => fun _ => 0

/-! ## Helpers -/

omit [XHost] in
/-- The top 16 bytes of the stack area as two cells (the frame of `frame_split`, two cells). -/
theorem split16 {lo T : BitVec 64} (h : lo.toNat + 16 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion lo ((T - 16#64).toNat - lo.toNat) := by
  rw [Wscoped.below8 (by lia), Wscoped.below8 (T := T - 8#64) (by rw [Wscoped.toNat_subk (a := 8) (by lia)]; lia),
    Wscoped.sub_sub8 (a := 8) (b := 16) rfl (by decide) (by lia)]

/-- A callee's stack 16 bytes below the entry's: its area and its return cell. -/
theorem callee_area {lo T : BitVec 64} (h : StackArea lo T) (h16 : lo.toNat + 16 ≤ T.toNat) :
    StackArea lo (T - BitVec.ofNat 64 16) ∧ StackAt 0 (T - BitVec.ofNat 64 16) := by
  have ha := h.below (n := 16) h16
  refine ⟨ha, ha.guard (slack := 0) ?_⟩
  rw [Wscoped.toNat_subk (a := 16) (by lia)]; lia

omit [XHost] in
/-- The carry of `addl $1` not taken. -/
theorem nc_of {g : BitVec 32} (h : decide (4294967296 ≤ 1 + g.toNat) = false) : g.toNat + 1 < 2 ^ 32 := by
  simp only [decide_eq_false_iff_not] at h
  lia

omit [XHost] in
/-- Opening a callee's post inside `wpS`. -/
theorem t_sat_openE {α : Type} {A B F : SepProp} {P : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, P a) ∗ F)) : ∃ a, m ⊨ A ∗ B ∗ (P a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists B, sepConj_sepExists A] at hh
  obtain ⟨a, hh⟩ := hh
  exact ⟨a, h, hh, hk⟩

theorem t_openE {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ B ∗ (P a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, P a) ∗ F))) :=
  fun m hm => let ⟨a, hm'⟩ := t_sat_openE hm; h a m hm'

omit [XHost] in
theorem t_sat_pure {φ : Prop} {A B C F : SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F)) : φ ∧ m ⊨ A ∗ B ∗ (C ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

theorem t_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) :=
  fun m hm => let ⟨hφ, hm'⟩ := t_sat_pure hm; h hφ m hm'

/-- **A return of `wscoped`**: the return cell back, the area `ws'` at the generation `gen'`, the table `wsc'`, the
answer `b`. -/
theorem t_ret {x : WsArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (gen' : BitVec 32)
    (ws' wsc' : List (BitVec 64)) (b : Bool)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hlen : ws'.length = aWords) (hst : StampsLe gen' ws') (hwl : wsc'.length = wscWords)
    (hwok : ConLecheX86.Hand.WscTab.WscOK x.st wsc')
    (hres : wscopedBW x.st t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat = some b)
    (hrax : st.regs.rax.toBitVec.toNat = b.toNat)
    (hm : st.dmem ⊨ TMem x R ra t gen' ws' wsc') :
    wscoped2C.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨b, hres, hrax⟩⟩
  apply sysv_ret_mem (by lia)
  simp only [TMem, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj] at hm
  simp only [wscoped2C, MachineData.noMem, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right gen' (Entails.sepExists_right ws' (Entails.sepExists_right wsc'
    (SepProp.pure_intro ⟨hlen, hst, hwl, hwok⟩)))

/-- **A give-up of `wscoped`** (a callee's `cl_exhausted`). -/
theorem t_end {x : WsArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (h : GiveUpAt t a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    wscoped2C.Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨h, hm⟩

/-! ## The two regions -/

set_option maxHeartbeats 4000000 in
/-- **The region of the entry**: F_FVAR clear returns 1; the bump without carry goes on to `wscoped__run` at
`gen + 1` (`memo_bump`); the carry calls `walk_wrap` and goes on at the generation 1 and the area
`clearStamps ws` (`memo_wrap`). -/
theorem t_entry {k : Nat} (hk : XInfixAt code k) (hwrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (x : WsArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (tcuts x R ra t).Region (wscoped2C.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept⟩, hdi, hsi, hE, hrS⟩ := hpre
  obtain ⟨⟨hok, hlim, hlo16, hdec, hlen, hnw, hst, hwl, hwok⟩, hacc, hal⟩ := id hE
  obtain ⟨hr15, hr56, hw532, hr928, hwA, harea, hwT⟩ := id hacc
  rw [← hsaved.2.2.2.2.1] at hr56 hw532 hr928 hwT
  rw [← hsaved.2.2.2.2.2] at hr15
  obtain ⟨v, hv⟩ := Wscoped.viewE_of_dE hdec
  obtain ⟨-, -, -, hlenc, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  have hn := ConLecheX86.F2.Prove.F5.Spine.node_of_viewE hv
  have hsi' : s.regs.rsi.toBitVec.toNat = t.regs.rsi.toBitVec.toNat := by rw [hsi]
  have hi0 : x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32 = BitVec.setWidth 32
      (hdrAt x.img.us t.regs.rsi.toBitVec.toNat) := by
    rw [ConLecheX86.F2.Prove.F5.Wscoped.lo32_hdrAt, hsi']
  have hsi32 : s.regs.rsi.toBitVec.toNat < 2 ^ 32 := by lia
  have hsil : s.regs.rsi.toBitVec.toNat + 3 ≤ x.img.us.length := by lia
  obtain ⟨harea', hstk'⟩ := callee_area harea hlo16
  simp only [TMem, WsCells, WscCells, LiftCells, MachineData.noMem, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  rw [← hsaved.2.2.2.2.2, ← hsaved.2.2.2.2.1, ← hsp,
    split16 (lo := x.lo) (T := s.regs.rsp.toBitVec) (by rw [hsp]; lia)]
  as_aux_lemma =>
    xrun hk
    ·
      have hb : (x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&& 256#32 == 0#32) = false := by
        assumption
      rw [hi0] at hb
      have hfv := ConLecheX86.F2.Prove.F5.Wscoped.fv_on hok.arena hn hb
      have hnc := nc_of ‹_›
      have hbm := memo_bump hst hnc
      as_aux_lemma =>
        xcut (.run (x.gen + 1#32) x.ws)
        case pre =>
          exact ⟨⟨hsp, hsaved, hdf, hkept⟩, hdi, hsi, hE, hrS, hfv, hlen, hbm.2.1⟩
        case mem =>
          simp only [TMem, WsCells, WscCells, LiftCells, MachineData.noMem, BitVec.sub_zero, memRegion_zero,
            SepProp.emp_sepConj]
          rw [← hsaved.2.2.2.2.2, ← hsaved.2.2.2.2.1, ← hsp,
            split16 (lo := x.lo) (T := s.regs.rsp.toBitVec) (by rw [hsp]; lia)]
          xsep hm
    ·
      have hb : x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&& 256#32 = 0#32 := by
        assumption
      rw [hi0] at hb
      have hnf := (ConLecheX86.F2.Prove.F5.Wscoped.rd_fv hok.arena hn).1 hb
      as_aux_lemma =>
        xend
        refine t_ret x.gen x.ws x.wsc true (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hlen
          hst hwl hwok (Wscoped.ws_nofv hnf) rfl ?_
        simp only [TMem, WsCells, WscCells, LiftCells, MachineData.noMem, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
        rw [← hsaved.2.2.2.2.2, ← hsaved.2.2.2.2.1, ← hsp,
          split16 (lo := x.lo) (T := s.regs.rsp.toBitVec) (by rw [hsp]; lia)]
        xsep hm
    ·
      have hb : (x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&& 256#32 == 0#32) = false := by
        assumption
      rw [hi0] at hb
      have hfv := ConLecheX86.F2.Prove.F5.Wscoped.fv_on hok.arena hn hb
      have hwr := memo_wrap hlen
      xcallHe hwrap with (⟨x.ws, x.wbase, x.gen + 1#32⟩ : Wrap.WrapArgs) (frame := Fw)
      case Fw =>
        exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
          memRegion x.lo ((s.regs.rsp.toBitVec - 16#64).toNat - x.lo.toNat) ∗
          (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          ((s.regs.r14.toBitVec + 37748736#64) ↦₆₄* x.wsc) ∗ R
      case hd => lia
      case hmem =>
        simp only [Wrap.wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
          emp_sepConj]
        rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        xent
      case hal =>
        show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs => exact ⟨hlen, hnw⟩
      case hacc => exact ⟨hwA, hw532, hr928⟩
      case hstk =>
        show StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8)
        rw [hsp, show t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact hstk'
      case hend => intro _ _ _ h; exact h.elim
      case hret =>
        intro s' hres
        obtain ⟨-, hdi', hsi', -, -, -, -⟩ := hres
        simp only [Wrap.wrapC, memRegion_zero, emp_sepConj]
        xrun hk
        as_aux_lemma =>
          xcut (.run 1#32 (clearStamps x.ws))
          case pre =>
            exact ⟨⟨hsp, hsaved, rfl, hkept⟩, hdi'.trans hdi, hsi'.trans hsi, hE, hrS, hfv,
              (length_clearStamps _).trans hlen, hwr.2.1⟩
          case mem =>
            simp only [TMem, WsCells, WscCells, LiftCells, MachineData.noMem, BitVec.sub_zero, memRegion_zero,
              SepProp.emp_sepConj]
            rw [← hsaved.2.2.2.2.2, ← hsaved.2.2.2.2.1, ← hsp,
              split16 (lo := x.lo) (T := s.regs.rsp.toBitVec) (by rw [hsp]; lia)]
            xsep hm

set_option maxHeartbeats 4000000 in
/-- **The region of `wscoped__run`**: `rdi` = e (zero-extended `esi`), `rsi` = d, the call of `wscoped_go` at the
generation `g` and the area `ws` (`wscopedGoC` at reservation 0), the return with its answer. A give-up of
`wscoped_go` ends the region. -/
theorem t_run {k : Nat} (hk : XInfixAt code k) (hgo : wscopedGoC.Meets 0 (Kraken.Labels.label! "wscoped_go"))
    (x : WsArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : BitVec 32) (ws : List (BitVec 64)) :
    (tcuts x R ra t).Region (wscoped2C.Outcome 0 x R ra t) (.run g ws) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept⟩, hdi, hsi, hE, hrS, hfv, hwsl, hst⟩ := hpre
  obtain ⟨⟨hok, hlim, hlo16, hdec, hlen, hnw, -, hwl, hwok⟩, hacc, hal⟩ := id hE
  obtain ⟨hr15, hr56, hw532, hr928, hwA, harea, hwT⟩ := id hacc
  rw [← hsaved.2.2.2.2.1] at hr56 hw532 hr928 hwT
  rw [← hsaved.2.2.2.2.2] at hr15
  have h32 := Wscoped.dE_lt32 hok.wf hdec
  have hz : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = t.regs.rsi.toBitVec.toNat := by
    rw [hsi]; exact Wscoped.zx32 rfl h32
  obtain ⟨harea', hstk'⟩ := callee_area harea hlo16
  simp only [TMem, WsCells, WscCells, LiftCells, MachineData.noMem, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  rw [← hsaved.2.2.2.2.2, ← hsaved.2.2.2.2.1, ← hsp,
    split16 (lo := x.lo) (T := s.regs.rsp.toBitVec) (by rw [hsp]; lia)]
  as_aux_lemma =>
    xrun hk
    xcallHe hgo with ({ x with gen := g, ws := ws } : WsArgs) (frame := F)
    case F =>
      exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ R
    case hd => lia
    case hmem =>
      simp only [wscopedGoC, WsCells, WscCells, LiftCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        memRegion_zero, emp_sepConj]
      rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      simp only [wscopedGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hok, hlim, by rw [hz]; exact hdec, by rw [hz]; exact hfv, hwsl, hnw, hwl, hwok⟩
    case hacc =>
      simp only [wscopedGoC, WsAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hr15, hr56, hw532, hr928, hwA, ?_, hwT⟩
      rw [hsp, show t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact harea'
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [hsp, show t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact hstk'
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (t_end (GiveUpAt.trans hends hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept)
        (Wscoped.any_absorb (Wscoped.any_absorb hm'))))
    case hret =>
      intro s' hres
      obtain ⟨b, hb, hrax⟩ := hres
      simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hb
      rw [hz, hdi] at hb
      refine t_openE fun wsc' => t_pure fun hφ => ?_
      obtain ⟨hwl', hwok'⟩ := hφ
      simp only [WsCells, WscCells, LiftCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xrun hk
      as_aux_lemma =>
        xend
        refine t_ret g ws wsc' b (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept hwsl hst hwl'
          hwok' hb hrax ?_
        simp only [TMem, WsCells, WscCells, LiftCells, MachineData.noMem, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
        rw [← hsaved.2.2.2.2.2, ← hsaved.2.2.2.2.1, ← hsp,
          split16 (lo := x.lo) (T := s.regs.rsp.toBitVec) (by rw [hsp]; lia)]
        xsep hm

/-! ## The contract is met, given the callees -/

/-- **`wscoped` meets `wscoped2C`** at reservation 0, on the block form of the code, when `wscoped_go` meets
`wscopedGoC` at 0 and `walk_wrap` meets `wrapC` at 0. -/
theorem wscoped2_meets_of {k : Nat} (hk : XInfixAt code k)
    (hgo : wscopedGoC.Meets 0 (Kraken.Labels.label! "wscoped_go"))
    (hwrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    wscoped2C.Meets 0 (Kraken.Labels.label! "wscoped") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (tcuts x R ra t).runs_label
    (fun
      | .entry => t_entry hk hwrap x R ra t
      | .run g ws => t_run hk hgo x R ra t g ws)
    .entry rfl ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, rfl, rfl, ⟨hargs, hacc, hal⟩,
      hstk.ret (by decide)⟩ hmem

end ConLecheX86.F2.Prove.F5.Wscoped2
