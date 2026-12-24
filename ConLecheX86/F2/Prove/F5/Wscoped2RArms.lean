import ConLecheX86.F2.Prove.F5.Wscoped2Cuts
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5.Wscoped
import ConLecheX86.F2.Prove.F5.Wscoped2C
import ConLecheX86.F2.Prove.F5.Wscoped2Code
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Store.WordRd

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F5.Wscoped2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5 ConLecheX86.Prove.F5.Wscoped2

open ConLecheX86.F2.Prove.Store.WordRd (rd_u32 rd_u32_0 acc_unitR acc_unitR0)
open ConLecheX86.F2.Prove.Store.FixRun (wpS_rdU)

variable [XHost]

/-! ## The caller's frame past the arm frame's cells -/

omit [XHost] in
/-- `R ⊢ anyHeap ∗ R`. -/
theorem wa_af_base (R : SepProp) : R ⊢ anyHeap ∗ R := by
  intro h hr; exact ⟨Heap.empty, h, Heap.empty_disjoint h, (Heap.empty_union h).symm, trivial, hr⟩

omit [XHost] in
theorem wa_af_cons {A B R : SepProp} (h : B ⊢ anyHeap ∗ R) : A ∗ B ⊢ anyHeap ∗ R := by
  refine SepProp.entails_trans (SepProp.sepConj_mono_right h) ?_
  rw [← SepProp.sepConj_assoc]
  exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

/-- `A₁ ∗ (A₂ ∗ (… ∗ R)) ⊢ anyHeap ∗ R`. -/
macro "xwaaf" : tactic => `(tactic| (repeat (first | exact wa_af_base _ | refine wa_af_cons ?_)))

/-- **A give-up below the arm frame**: the contract's end, the caller's frame kept. -/
theorem arm_end {N : Nat} {x : WsArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (h : GiveUpAt t a st) {P : SepProp} (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) :
    (goCn N).Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨h, SepProp.Satisfies.mono hP hm⟩

/-! ## The ghost values of a recursive visit and the area it leaves -/

def subArgs (x : WsArgs) (ws1 : List (BitVec 64)) : WsArgs :=
  ⟨x.st, x.img, x.lim, x.lo, x.gen, x.wbase, x.ws, ws1⟩

omit [XHost] in @[simp] theorem subArgs_st (x : WsArgs) (w : List (BitVec 64)) : (subArgs x w).st = x.st := rfl
omit [XHost] in @[simp] theorem subArgs_img (x : WsArgs) (w : List (BitVec 64)) : (subArgs x w).img = x.img := rfl
omit [XHost] in @[simp] theorem subArgs_lim (x : WsArgs) (w : List (BitVec 64)) : (subArgs x w).lim = x.lim := rfl
omit [XHost] in @[simp] theorem subArgs_lo (x : WsArgs) (w : List (BitVec 64)) : (subArgs x w).lo = x.lo := rfl
omit [XHost] in @[simp] theorem subArgs_gen (x : WsArgs) (w : List (BitVec 64)) : (subArgs x w).gen = x.gen := rfl
omit [XHost] in @[simp] theorem subArgs_wbase (x : WsArgs) (w : List (BitVec 64)) : (subArgs x w).wbase = x.wbase := rfl
omit [XHost] in @[simp] theorem subArgs_ws (x : WsArgs) (w : List (BitVec 64)) : (subArgs x w).ws = x.ws := rfl
omit [XHost] in @[simp] theorem subArgs_wsc (x : WsArgs) (w : List (BitVec 64)) : (subArgs x w).wsc = w := rfl

/-! ## Opening the callee's post (an existential over the area, then a pure conjunction) -/

omit [XHost] in
theorem arm_sat_openE {α : Type} {A B F : SepProp} {P : α → SepProp} {m : DataMem}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ y : α, P y) ∗ F)) : ∃ y : α, m ⊨ A ∗ B ∗ (P y ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists B, sepConj_sepExists A] at hh
  obtain ⟨y, hh⟩ := hh
  exact ⟨y, h, hh, hk⟩

/-- Opening the area of a callee's post under a WP judgement. -/
theorem arm_openE {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {P : α → SepProp}
    (h : ∀ y : α, wpS p Q E s (Satisfies (A ∗ B ∗ (P y ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ y : α, P y) ∗ F))) :=
  fun m hm => let ⟨y, hm'⟩ := arm_sat_openE hm; h y m hm'

omit [XHost] in
theorem arm_sat_pure {φ : Prop} {A B C F : SepProp} {m : DataMem}
    (hm : m ⊨ A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F)) : φ ∧ m ⊨ A ∗ B ∗ (C ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

/-- The pure facts of a callee's post under a WP judgement. -/
theorem arm_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C F : SepProp} (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) :=
  fun m hm => let ⟨hφ, hm'⟩ := arm_sat_pure hm; h hφ m hm'

omit [XHost] in
/-- As `arm_sat_openE`, for the shape with the zero reservation dropped. -/
theorem arm_sat_openE2 {α : Type} {A F : SepProp} {P : α → SepProp} {m : DataMem}
    (hm : m ⊨ A ∗ ((∃∗ y : α, P y) ∗ F)) : ∃ y : α, m ⊨ A ∗ (P y ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists A] at hh
  obtain ⟨y, hh⟩ := hh
  exact ⟨y, h, hh, hk⟩

theorem arm_openE2 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {P : α → SepProp}
    (h : ∀ y : α, wpS p Q E s (Satisfies (A ∗ (P y ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ ((∃∗ y : α, P y) ∗ F))) :=
  fun m hm => let ⟨y, hm'⟩ := arm_sat_openE2 hm; h y m hm'

omit [XHost] in
theorem arm_sat_pure2 {φ : Prop} {A C F : SepProp} {m : DataMem}
    (hm : m ⊨ A ∗ ((⌜φ⌝ ∗ C) ∗ F)) : φ ∧ m ⊨ A ∗ (C ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

theorem arm_pure2 {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A C F : SepProp} (h : φ → wpS p Q E s (Satisfies (A ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ ((⌜φ⌝ ∗ C) ∗ F))) :=
  fun m hm => let ⟨hφ, hm'⟩ := arm_sat_pure2 hm; h hφ m hm'

/-- Open the callee's post (an area, then its pure facts), whichever of the two shapes the reservation left. -/
macro "xarmpost " ws:ident hp:ident : tactic =>
  `(tactic| first
      | refine arm_openE fun $ws => arm_pure fun $hp => ?_
      | refine arm_openE2 fun $ws => arm_pure2 fun $hp => ?_)

/-- **The 48 bytes the memo miss takes from the stack area**: the four pushed words, the pad word, the callee's
return slot. -/
theorem frame_split48 {lo T : BitVec 64} (h : lo.toNat + 48 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion (T - 24#64) 8 ∗ memRegion (T - 32#64) 8 ∗ memRegion (T - 40#64) 8 ∗
      memRegion (T - 48#64) 8 ∗ memRegion lo ((T - 48#64).toNat - lo.toNat) := by
  rw [Wscoped.below8 (by lia),
    Wscoped.below8 (T := T - 8#64) (by rw [Wscoped.toNat_subk (a := 8) (by lia)]; lia),
    Wscoped.sub_sub8 (a := 8) (b := 16) rfl (by decide) (by lia),
    Wscoped.below8 (T := T - 16#64) (by rw [Wscoped.toNat_subk (a := 16) (by lia)]; lia),
    Wscoped.sub_sub8 (a := 16) (b := 24) rfl (by decide) (by lia),
    Wscoped.below8 (T := T - 24#64) (by rw [Wscoped.toNat_subk (a := 24) (by lia)]; lia),
    Wscoped.sub_sub8 (a := 24) (b := 32) rfl (by decide) (by lia),
    Wscoped.below8 (T := T - 32#64) (by rw [Wscoped.toNat_subk (a := 32) (by lia)]; lia),
    Wscoped.sub_sub8 (a := 32) (b := 40) rfl (by decide) (by lia),
    Wscoped.below8 (T := T - 40#64) (by rw [Wscoped.toNat_subk (a := 40) (by lia)]; lia),
    Wscoped.sub_sub8 (a := 40) (b := 48) rfl (by decide) (by lia)]

/-- **The callee's stack at a recursive visit from the arm frame**: the whole area below its return slot is
still above `lo`, so the callee's guard passes with the reservation 0. -/
theorem arm_stk {lo q r : BitVec 64} (h : StackArea lo r) (hg : lo.toNat ≤ r.toNat) (hq : q = r) :
    StackAt 0 q := by
  subst hq; exact h.guard (slack := 0) (by lia)

omit [XHost] in
/-- The stepper writes a byte offset of 8 as the plain literal, `FM` as `8#64`: one term for both. -/
theorem wa_e8 : (8#64 : BitVec 64) = 8 := rfl

/-! ## The facts every arm region opens with -/

omit [XHost] in
theorem arm_unit {us : List (BitVec 32)} {r : BitVec 64} {h j p : Nat} (hr : r.toNat = h)
    (hw : us.getD (h + j) 0 = BitVec.ofNat 32 p) (hp : p < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (r.toNat + j) 0#32)).toNat = p := by
  rw [hr, show (0#32 : BitVec 32) = 0 from rfl, hw]
  exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hp

omit [XHost] in
theorem arm_u64At_pack {us : List (BitVec 32)} {j a b : Nat} (h : u64At us j = pack a b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : us.getD j 0 = BitVec.ofNat 32 a ∧ us.getD (j + 1) 0 = BitVec.ofNat 32 b := by
  have hn := congrArg BitVec.toNat h
  rw [pack_toNat ha hb] at hn
  unfold u64At at hn
  rw [BitVec.toNat_append_eq_mul_add] at hn
  have h0 := (us.getD j 0).isLt
  have h1 := (us.getD (j + 1) 0).isLt
  constructor
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; lia
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; lia

omit [XHost] in
theorem arm_fv0 {us : List (BitVec 32)} {r : BitVec 64} {h : Nat} (hr : r.toNat = h)
    (hb : us.getD r.toNat 0#32 &&& 256#32 = 0#32) : BitVec.setWidth 32 (hdrAt us h) &&& 256#32 = 0#32 := by
  rw [ConLecheX86.F2.Prove.F5.Wscoped.lo32_hdrAt, ← hr]; exact hb

omit [XHost] in
theorem arm_fv1 {us : List (BitVec 32)} {r : BitVec 64} {h : Nat} (hr : r.toNat = h)
    (hb : (us.getD r.toNat 0#32 &&& 256#32 == 0#32) = false) :
    (BitVec.setWidth 32 (hdrAt us h) &&& 256#32 == 0#32) = false := by
  rw [ConLecheX86.F2.Prove.F5.Wscoped.lo32_hdrAt, ← hr]; exact hb

/-! ## The regions -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The region of `wscoped_go__last`**: the last child of the visited node, already in `rdi`. Its F_FVAR bit
clear, it answers `true` with no call and the walk goes to `out1`; set, it is visited at the smaller depth and a
`false` ends the walk at `out0`. -/
theorem r_last {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (ih : (goCn n).Meets 0 (Kraken.Labels.label! "wscoped_go"))
    (x : WsArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c cur lc : Nat) (ws1 : List (BitVec 64)) :
    (cuts n x R ra t).Region ((goCn (n + 1)).Outcome 0 x R ra t) (.last c cur lc ws1) := by
  xenter hk
  obtain ⟨harm, hdi, hlcc, hdlc, hWl⟩ := hpre
  obtain ⟨hsp, h12, h13, h14, h15, hdf, hkept, hbx, hbp, hinv, hE, hge, hws⟩ := id harm
  obtain ⟨hdc, hfvc, hcn, hW⟩ := id hinv
  obtain ⟨⟨⟨hok, hlim, hdec, hfv, hlen0, hnw, hwl0, hwok0⟩, hlt⟩, hacc, hal⟩ := id hE
  obtain ⟨hr15, hr56, hw532, hr928, hwA, harea, hwT⟩ := id hacc
  rw [← h14] at hr56 hw532 hr928 hwT
  rw [← h15] at hr15
  have hspN : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h := congrArg BitVec.toNat hsp
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h
    have h1 := s.regs.rsp.toBitVec.isLt
    lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hq : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have harea48 : StackArea x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 48) := harea.below (by lia)
  have hsub48 : (t.regs.rsp.toBitVec - BitVec.ofNat 64 48).toNat = t.regs.rsp.toBitVec.toNat - 48 :=
    Wscoped.toNat_subk (by lia)
  have hlcl : lc + 3 ≤ x.img.us.length := ConLecheX86.F2.Prove.F5.Wscoped.kid_len hok hdlc
  have hdil : s.regs.rdi.toBitVec.toNat < x.img.us.length := by lia
  obtain ⟨vl, hvl⟩ := Wscoped.viewE_of_dE hdlc
  have hnl := ConLecheX86.F2.Prove.F5.Spine.node_of_viewE hvl
  simp only [ArmMem, FM, LiftCells, WscCells]
  xnormt
  refine wpS_rdU (rd_u32_0 (a := s.regs.r15.toBitVec) (idx := s.regs.rdi.toBitVec) (us := x.img.us) (by xent) hdil) fun hU1 => ?_
  have hA1 : RdOK (s.regs.r15.toBitVec + s.regs.rdi.toBitVec * 4#64) 4 := acc_unitR0 hr15 (by lia)
  xrun hk
  all_goals clear hU1 hA1
  ·
    as_aux_lemma =>
      have hb : x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 256#32 = 0#32 := by assumption
      have hnf := (ConLecheX86.F2.Prove.F5.Wscoped.rd_fv hok.arena hnl).1 (arm_fv0 hdi hb)
      xcut (.out1 c cur ws1)
      case pre => exact ⟨harm, hWl.trans (Wscoped.ws_nofv hnf)⟩
      case mem =>
        simp only [ArmMem, FM, LiftCells, WscCells]
        xnormt
        xsep hm
      all_goals lia
  ·
    as_aux_lemma =>
      have hb : (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 256#32 == 0#32) = false := by assumption
      have hfl := ConLecheX86.F2.Prove.F5.Wscoped.fv_on hok.arena hnl (arm_fv1 hdi hb)
      xcallHe ih with (subArgs x ws1) (frame := Fr)
      case Fr =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 cur) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr t.regs.r14.toBitVec cur) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗ R
      case hd => lia
      case hmem =>
        simp only [goCn, wscopedGoC, subArgs, WsCells, WscCells, LiftCells, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64, wa_e8, memRegion_zero, SepProp.emp_sepConj]
        xent
      case hal => exact hal0
      case hdf => exact hdf
      case hargs =>
        simp only [goCn, wscopedGoC, subArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨⟨hok, hlim, by rw [hdi]; exact hdlc, by rw [hdi]; exact hfl, hlen0, hnw, hws.len, hws.ok⟩,
          by rw [hdi]; lia⟩
      case hacc =>
        simp only [goCn, wscopedGoC, subArgs, WsAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hr15, hr56, hw532, hr928, hwA, by rw [hq]; exact harea48, hwT⟩
      case hstk => exact arm_stk harea48 (by rw [hsub48]; lia) hq
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (arm_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xwaaf)))
      case hret =>
        intro s' hres
        obtain ⟨b, hb', hrax⟩ := hres
        simp only [goCn, wscopedGoC, subArgs, callEntry, afterCall, MachineData.noMem, Reg64s.get64,
          Reg64s.set64] at hb' hrax ⊢
        rw [hbp, hdi] at hb'
        xarmpost ws2 hφ
        obtain ⟨hlen2, hok2⟩ := hφ
        have hws2 : WsOK x ws2 := ⟨hlen2, hok2⟩
        have harm2 : Arm n x t c cur ws2 (afterCall s s') :=
          ⟨hsp, h12, h13, h14, h15, rfl, hkept, hbx, hbp, hinv, hE, hge, hws2⟩
        simp only [WsCells, WscCells, LiftCells]
        xnormt
        xrun hk
        ·
          have hbf := Wscoped.resB_false hrax (by assumption)
          subst hbf
          xcut (.out0 c cur ws2)
          case pre => exact ⟨harm2, hWl.trans hb'⟩
          case mem =>
            simp only [ArmMem, FM, LiftCells, WscCells]
            xnormt
            xsep hm
          all_goals lia
        ·
          have hbt := Wscoped.resB_true hrax (by assumption)
          subst hbt
          xcut (.out1 c cur ws2)
          case pre => exact ⟨harm2, hWl.trans hb'⟩
          case mem =>
            simp only [ArmMem, FM, LiftCells, WscCells]
            xnormt
            xsep hm
          all_goals lia

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The region of `wscoped_go__two`**: the first child of an `app`, `lam` or `forallE`
node, then the arm `last` at the second child (unit `cur+2`). -/
theorem r_two {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (ih : (goCn n).Meets 0 (Kraken.Labels.label! "wscoped_go"))
    (x : WsArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c cur f a : Nat) (ws1 : List (BitVec 64)) :
    (cuts n x R ra t).Region ((goCn (n + 1)).Outcome 0 x R ra t) (.two c cur f a ws1) := by
  xenter hk
  obtain ⟨harm, ⟨hw1, hw2⟩, hfc, hac, hdfk, hda, hstep, hlenc, -⟩ := hpre
  obtain ⟨hsp, h12, h13, h14, h15, hdf, hkept, hbx, hbp, hinv, hE, hge, hws⟩ := id harm
  obtain ⟨hdc, hfvc, hcn, hW⟩ := id hinv
  obtain ⟨⟨⟨hok, hlim, hdec, hfv, hlen0, hnw, hwl0, hwok0⟩, hlt⟩, hacc, hal⟩ := id hE
  obtain ⟨hr15, hr56, hw532, hr928, hwA, harea, hwT⟩ := id hacc
  rw [← h14] at hr56 hw532 hr928 hwT
  rw [← h15] at hr15
  have hspN : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h := congrArg BitVec.toNat hsp
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h
    have h1 := s.regs.rsp.toBitVec.isLt
    lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hq : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have harea48 : StackArea x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 48) := harea.below (by lia)
  have hsub48 : (t.regs.rsp.toBitVec - BitVec.ofNat 64 48).toNat = t.regs.rsp.toBitVec.toNat - 48 :=
    Wscoped.toNat_subk (by lia)
  have hcur32 : cur < 2 ^ 32 := Wscoped.dE_lt32 hok.wf hdc
  have hf32 : f < 2 ^ 32 := by lia
  have ha32 : a < 2 ^ 32 := by lia
  have hfl2 : f + 3 ≤ x.img.us.length := ConLecheX86.F2.Prove.F5.Wscoped.kid_len hok hdfk
  obtain ⟨vf, hvf⟩ := Wscoped.viewE_of_dE hdfk
  have hnf := ConLecheX86.F2.Prove.F5.Spine.node_of_viewE hvf
  have hw1' : x.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f := hw1
  have hb1l : s.regs.rbx.toBitVec.toNat + 1 < x.img.us.length := by lia
  have hb2l : s.regs.rbx.toBitVec.toNat + 2 < x.img.us.length := by lia
  have hra : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = a :=
    arm_unit hbx hw2 ha32
  simp only [ArmMem, FM, LiftCells, WscCells]
  xnormt
  refine wpS_rdU (rd_u32 (a := s.regs.r15.toBitVec) (idx := s.regs.rbx.toBitVec) (us := x.img.us) (c := 4) (by xent) rfl rfl hb1l) fun hU1 => ?_
  have hA1 : RdOK (s.regs.r15.toBitVec + s.regs.rbx.toBitVec * 4#64 + 4#64) 4 := acc_unitR (c := 4) hr15 (by lia) (by decide)
  xstep 2
  clear hU1 hA1
  as_aux_lemma =>
    rw [hbx, hw1']
    generalize hg : BitVec.setWidth 64 (BitVec.ofNat 32 f) = rf
    have hrf : rf.toNat = f := by rw [← hg]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hf32
    have hrfl : rf.toNat < x.img.us.length := by lia
    as_aux_lemma =>
      refine wpS_rdU (rd_u32_0 (a := s.regs.r15.toBitVec) (idx := rf) (us := x.img.us) (by xent) hrfl) fun hU2 => ?_
      have hA2 : RdOK (s.regs.r15.toBitVec + rf * 4#64) 4 := acc_unitR0 hr15 (by lia)
      refine wpS_rdU (rd_u32 (a := s.regs.r15.toBitVec) (idx := s.regs.rbx.toBitVec) (us := x.img.us) (c := 8) (by xent) rfl rfl hb2l) fun hU3 => ?_
      have hA3 : RdOK (s.regs.r15.toBitVec + s.regs.rbx.toBitVec * 4#64 + 8#64) 4 := acc_unitR (c := 8) hr15 (by lia) (by decide)
      xrun hk
      all_goals clear hU2 hA2 hU3 hA3
      ·
        as_aux_lemma =>
          have hfvf : x.st.hasFV f = true :=
            ConLecheX86.F2.Prove.F5.Wscoped.fv_on hok.arena hnf (arm_fv1 hrf (by assumption))
          xcallHe ih with (subArgs x ws1) (frame := Fr)
          case Fr =>
            exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 cur) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr t.regs.r14.toBitVec cur) ∗
              ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗ R
          case hd => lia
          case hmem =>
            simp only [goCn, wscopedGoC, subArgs, WsCells, WscCells, LiftCells, callEntry, MachineData.noMem, Reg64s.get64,
              Reg64s.set64, wa_e8, memRegion_zero, SepProp.emp_sepConj]
            xent
          case hal => exact hal0
          case hdf => exact hdf
          case hargs =>
            simp only [goCn, wscopedGoC, subArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            exact ⟨⟨hok, hlim, by rw [hrf]; exact hdfk, by rw [hrf]; exact hfvf, hlen0, hnw, hws.len, hws.ok⟩,
              by rw [hrf]; lia⟩
          case hacc =>
            simp only [goCn, wscopedGoC, subArgs, WsAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            exact ⟨hr15, hr56, hw532, hr928, hwA, by rw [hq]; exact harea48, hwT⟩
          case hstk => exact arm_stk harea48 (by rw [hsub48]; lia) hq
          case hend =>
            intro ra' a' s' hends hm'
            exact Runs.done (Or.inl (arm_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xwaaf)))
          case hret =>
            intro s' hres
            obtain ⟨bb, hb', hrax⟩ := hres
            simp only [goCn, wscopedGoC, subArgs, callEntry, afterCall, MachineData.noMem, Reg64s.get64,
              Reg64s.set64] at hb' hrax ⊢
            rw [hbp, hrf] at hb'
            xarmpost ws2 hφ
            obtain ⟨hlen2, hok2⟩ := hφ
            have hws2 : WsOK x ws2 := ⟨hlen2, hok2⟩
            have harm2 : Arm n x t c cur ws2 (afterCall s s') :=
              ⟨hsp, h12, h13, h14, h15, rfl, hkept, hbx, hbp, hinv, hE, hge, hws2⟩
            simp only [WsCells, WscCells, LiftCells]
            xnormt
            xrun hk
            ·
              have hbf := Wscoped.resB_false hrax (by assumption)
              subst hbf
              xcut (.out0 c cur ws2)
              case pre => exact ⟨harm2, hstep.trans (by rw [hb']; exact Wscoped.andO_some_false)⟩
              case mem =>
                simp only [ArmMem, FM, LiftCells, WscCells]
                xnormt
                xsep hm
              all_goals lia
            ·
              have hbt := Wscoped.resB_true hrax (by assumption)
              subst hbt
              xcut (.last c cur a ws2)
              case pre =>
                exact ⟨harm2, hra, hac, hda, hstep.trans (by rw [hb']; exact Wscoped.andO_some_true)⟩
              case mem =>
                simp only [ArmMem, FM, LiftCells, WscCells]
                xnormt
                xsep hm
              all_goals lia
      ·
        as_aux_lemma =>
          have hnfv : x.st.hasFV f = false :=
            (ConLecheX86.F2.Prove.F5.Wscoped.rd_fv hok.arena hnf).1 (arm_fv0 hrf (by assumption))
          xcut (.last c cur a ws1)
          case pre =>
            exact ⟨harm, hra, hac, hda,
              hstep.trans (by rw [Wscoped.ws_nofv hnfv]; exact Wscoped.andO_some_true)⟩
          case mem =>
            simp only [ArmMem, FM, LiftCells, WscCells]
            xnormt
            xsep hm
          all_goals lia

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The region of `wscoped_go__let`**: the `letE` arm's type, then `let_v`. -/
theorem r_lett {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (ih : (goCn n).Meets 0 (Kraken.Labels.label! "wscoped_go"))
    (x : WsArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c cur ty v b : Nat)
    (ws1 : List (BitVec 64)) :
    (cuts n x R ra t).Region ((goCn (n + 1)).Outcome 0 x R ra t) (.lett c cur ty v b ws1) := by
  xenter hk
  obtain ⟨harm, hlet, hstep⟩ := hpre
  obtain ⟨⟨hw1, hw2⟩, hw6, htyc, hvc, hbc, hdty, hdv, hdb, hlen4⟩ := id hlet
  obtain ⟨hsp, h12, h13, h14, h15, hdf, hkept, hbx, hbp, hinv, hE, hge, hws⟩ := id harm
  obtain ⟨hdc, hfvc, hcn, hW⟩ := id hinv
  obtain ⟨⟨⟨hok, hlim, hdec, hfv, hlen0, hnw, hwl0, hwok0⟩, hlt⟩, hacc, hal⟩ := id hE
  obtain ⟨hr15, hr56, hw532, hr928, hwA, harea, hwT⟩ := id hacc
  rw [← h14] at hr56 hw532 hr928 hwT
  rw [← h15] at hr15
  have hspN : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h := congrArg BitVec.toNat hsp
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h
    have h1 := s.regs.rsp.toBitVec.isLt
    lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hq : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have harea48 : StackArea x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 48) := harea.below (by lia)
  have hsub48 : (t.regs.rsp.toBitVec - BitVec.ofNat 64 48).toNat = t.regs.rsp.toBitVec.toNat - 48 :=
    Wscoped.toNat_subk (by lia)
  have hcur32 : cur < 2 ^ 32 := Wscoped.dE_lt32 hok.wf hdc
  have hty32 : ty < 2 ^ 32 := by lia
  have hv32 : v < 2 ^ 32 := by lia
  have htyl : ty + 3 ≤ x.img.us.length := ConLecheX86.F2.Prove.F5.Wscoped.kid_len hok hdty
  obtain ⟨vt, hvt⟩ := Wscoped.viewE_of_dE hdty
  have hnt := ConLecheX86.F2.Prove.F5.Spine.node_of_viewE hvt
  have hw1' : x.img.us.getD (cur + 2) 0#32 = BitVec.ofNat 32 ty := hw1
  have hb2l : s.regs.rbx.toBitVec.toNat + 2 < x.img.us.length := by lia
  simp only [ArmMem, FM, LiftCells, WscCells]
  xnormt
  refine wpS_rdU (rd_u32 (a := s.regs.r15.toBitVec) (idx := s.regs.rbx.toBitVec) (us := x.img.us) (c := 8) (by xent) rfl rfl hb2l) fun hU1 => ?_
  have hA1 : RdOK (s.regs.r15.toBitVec + s.regs.rbx.toBitVec * 4#64 + 8#64) 4 := acc_unitR (c := 8) hr15 (by lia) (by decide)
  xstep 2
  clear hU1 hA1
  as_aux_lemma =>
    rw [hbx, hw1']
    generalize hg : BitVec.setWidth 64 (BitVec.ofNat 32 ty) = rt
    have hrt : rt.toNat = ty := by rw [← hg]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hty32
    have hrtl : rt.toNat < x.img.us.length := by lia
    as_aux_lemma =>
      refine wpS_rdU (rd_u32_0 (a := s.regs.r15.toBitVec) (idx := rt) (us := x.img.us) (by xent) hrtl) fun hU2 => ?_
      have hA2 : RdOK (s.regs.r15.toBitVec + rt * 4#64) 4 := acc_unitR0 hr15 (by lia)
      xrun hk
      all_goals clear hU2 hA2
      ·
        as_aux_lemma =>
          have hnfv : x.st.hasFV ty = false :=
            (ConLecheX86.F2.Prove.F5.Wscoped.rd_fv hok.arena hnt).1 (arm_fv0 hrt (by assumption))
          xcut (.letV c cur ty v b ws1)
          case pre =>
            exact ⟨harm, hlet, hstep.trans (by rw [Wscoped.ws_nofv hnfv]; exact Wscoped.andO_some_true)⟩
          case mem =>
            simp only [ArmMem, FM, LiftCells, WscCells]
            xnormt
            xsep hm
          all_goals lia
      ·
        as_aux_lemma =>
          have hfvt : x.st.hasFV ty = true :=
            ConLecheX86.F2.Prove.F5.Wscoped.fv_on hok.arena hnt (arm_fv1 hrt (by assumption))
          xcallHe ih with (subArgs x ws1) (frame := Fr)
          case Fr =>
            exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 cur) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr t.regs.r14.toBitVec cur) ∗
              ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗ R
          case hd => lia
          case hmem =>
            simp only [goCn, wscopedGoC, subArgs, WsCells, WscCells, LiftCells, callEntry, MachineData.noMem, Reg64s.get64,
              Reg64s.set64, wa_e8, memRegion_zero, SepProp.emp_sepConj]
            xent
          case hal => exact hal0
          case hdf => exact hdf
          case hargs =>
            simp only [goCn, wscopedGoC, subArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            exact ⟨⟨hok, hlim, by rw [hrt]; exact hdty, by rw [hrt]; exact hfvt, hlen0, hnw, hws.len, hws.ok⟩,
              by rw [hrt]; lia⟩
          case hacc =>
            simp only [goCn, wscopedGoC, subArgs, WsAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            exact ⟨hr15, hr56, hw532, hr928, hwA, by rw [hq]; exact harea48, hwT⟩
          case hstk => exact arm_stk harea48 (by rw [hsub48]; lia) hq
          case hend =>
            intro ra' a' s' hends hm'
            exact Runs.done (Or.inl (arm_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xwaaf)))
          case hret =>
            intro s' hres
            obtain ⟨bb, hb', hrax⟩ := hres
            simp only [goCn, wscopedGoC, subArgs, callEntry, afterCall, MachineData.noMem, Reg64s.get64,
              Reg64s.set64] at hb' hrax ⊢
            rw [hbp, hrt] at hb'
            xarmpost ws2 hφ
            obtain ⟨hlen2, hok2⟩ := hφ
            have hws2 : WsOK x ws2 := ⟨hlen2, hok2⟩
            have harm2 : Arm n x t c cur ws2 (afterCall s s') :=
              ⟨hsp, h12, h13, h14, h15, rfl, hkept, hbx, hbp, hinv, hE, hge, hws2⟩
            simp only [WsCells, WscCells, LiftCells]
            xnormt
            xrun hk
            ·
              have hbf := Wscoped.resB_false hrax (by assumption)
              subst hbf
              xcut (.out0 c cur ws2)
              case pre => exact ⟨harm2, hstep.trans (by rw [hb']; exact Wscoped.andO_some_false)⟩
              case mem =>
                simp only [ArmMem, FM, LiftCells, WscCells]
                xnormt
                xsep hm
              all_goals lia
            ·
              have hbt := Wscoped.resB_true hrax (by assumption)
              subst hbt
              xcut (.letV c cur ty v b ws2)
              case pre =>
                exact ⟨harm2, hlet, hstep.trans (by rw [hb']; exact Wscoped.andO_some_true)⟩
              case mem =>
                simp only [ArmMem, FM, LiftCells, WscCells]
                xnormt
                xsep hm
              all_goals lia

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The region of `wscoped_go__let_v`**: the `letE` arm's value; `let_b` reads the body
(unit `cur+6`) and falls into the arm `last`. -/
theorem r_letV {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (ih : (goCn n).Meets 0 (Kraken.Labels.label! "wscoped_go"))
    (x : WsArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c cur ty v b : Nat)
    (ws1 : List (BitVec 64)) :
    (cuts n x R ra t).Region ((goCn (n + 1)).Outcome 0 x R ra t) (.letV c cur ty v b ws1) := by
  xenter hk
  obtain ⟨harm, hlet, hstep⟩ := hpre
  obtain ⟨⟨hw1, hw2⟩, hw6, htyc, hvc, hbc, hdty, hdv, hdb, hlen4⟩ := id hlet
  obtain ⟨hsp, h12, h13, h14, h15, hdf, hkept, hbx, hbp, hinv, hE, hge, hws⟩ := id harm
  obtain ⟨hdc, hfvc, hcn, hW⟩ := id hinv
  obtain ⟨⟨⟨hok, hlim, hdec, hfv, hlen0, hnw, hwl0, hwok0⟩, hlt⟩, hacc, hal⟩ := id hE
  obtain ⟨hr15, hr56, hw532, hr928, hwA, harea, hwT⟩ := id hacc
  rw [← h14] at hr56 hw532 hr928 hwT
  rw [← h15] at hr15
  have hspN : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h := congrArg BitVec.toNat hsp
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h
    have h1 := s.regs.rsp.toBitVec.isLt
    lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hq : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have harea48 : StackArea x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 48) := harea.below (by lia)
  have hsub48 : (t.regs.rsp.toBitVec - BitVec.ofNat 64 48).toNat = t.regs.rsp.toBitVec.toNat - 48 :=
    Wscoped.toNat_subk (by lia)
  have hcur32 : cur < 2 ^ 32 := Wscoped.dE_lt32 hok.wf hdc
  have hty32 : ty < 2 ^ 32 := by lia
  have hv32 : v < 2 ^ 32 := by lia
  have hb32 : b < 2 ^ 32 := by lia
  have hvl : v + 3 ≤ x.img.us.length := ConLecheX86.F2.Prove.F5.Wscoped.kid_len hok hdv
  obtain ⟨vv, hvv⟩ := Wscoped.viewE_of_dE hdv
  have hnv := ConLecheX86.F2.Prove.F5.Spine.node_of_viewE hvv
  have hw2' : x.img.us.getD (cur + 3) 0#32 = BitVec.ofNat 32 v := hw2
  have hb3l : s.regs.rbx.toBitVec.toNat + 3 < x.img.us.length := by lia
  have hb6l : s.regs.rbx.toBitVec.toNat + 6 < x.img.us.length := by lia
  have hrb : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat = b :=
    arm_unit hbx hw6 hb32
  simp only [ArmMem, FM, LiftCells, WscCells]
  xnormt
  refine wpS_rdU (rd_u32 (a := s.regs.r15.toBitVec) (idx := s.regs.rbx.toBitVec) (us := x.img.us) (c := 12) (by xent) rfl rfl hb3l) fun hU1 => ?_
  have hA1 : RdOK (s.regs.r15.toBitVec + s.regs.rbx.toBitVec * 4#64 + 12#64) 4 := acc_unitR (c := 12) hr15 (by lia) (by decide)
  xstep 2
  clear hU1 hA1
  as_aux_lemma =>
    rw [hbx, hw2']
    generalize hg : BitVec.setWidth 64 (BitVec.ofNat 32 v) = rv
    have hrv : rv.toNat = v := by rw [← hg]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hv32
    have hrvl : rv.toNat < x.img.us.length := by lia
    as_aux_lemma =>
      refine wpS_rdU (rd_u32_0 (a := s.regs.r15.toBitVec) (idx := rv) (us := x.img.us) (by xent) hrvl) fun hU2 => ?_
      have hA2 : RdOK (s.regs.r15.toBitVec + rv * 4#64) 4 := acc_unitR0 hr15 (by lia)
      refine wpS_rdU (rd_u32 (a := s.regs.r15.toBitVec) (idx := s.regs.rbx.toBitVec) (us := x.img.us) (c := 24) (by xent) rfl rfl hb6l) fun hU3 => ?_
      have hA3 : RdOK (s.regs.r15.toBitVec + s.regs.rbx.toBitVec * 4#64 + 24#64) 4 := acc_unitR (c := 24) hr15 (by lia) (by decide)
      xrun hk
      all_goals clear hU2 hA2 hU3 hA3
      ·
        as_aux_lemma =>
          have hfvv : x.st.hasFV v = true :=
            ConLecheX86.F2.Prove.F5.Wscoped.fv_on hok.arena hnv (arm_fv1 hrv (by assumption))
          xcallHe ih with (subArgs x ws1) (frame := Fr)
          case Fr =>
            exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 cur) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr t.regs.r14.toBitVec cur) ∗
              ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗ R
          case hd => lia
          case hmem =>
            simp only [goCn, wscopedGoC, subArgs, WsCells, WscCells, LiftCells, callEntry, MachineData.noMem, Reg64s.get64,
              Reg64s.set64, wa_e8, memRegion_zero, SepProp.emp_sepConj]
            xent
          case hal => exact hal0
          case hdf => exact hdf
          case hargs =>
            simp only [goCn, wscopedGoC, subArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            exact ⟨⟨hok, hlim, by rw [hrv]; exact hdv, by rw [hrv]; exact hfvv, hlen0, hnw, hws.len, hws.ok⟩,
              by rw [hrv]; lia⟩
          case hacc =>
            simp only [goCn, wscopedGoC, subArgs, WsAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            exact ⟨hr15, hr56, hw532, hr928, hwA, by rw [hq]; exact harea48, hwT⟩
          case hstk => exact arm_stk harea48 (by rw [hsub48]; lia) hq
          case hend =>
            intro ra' a' s' hends hm'
            exact Runs.done (Or.inl (arm_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xwaaf)))
          case hret =>
            intro s' hres
            obtain ⟨bb, hb', hrax⟩ := hres
            simp only [goCn, wscopedGoC, subArgs, callEntry, afterCall, MachineData.noMem, Reg64s.get64,
              Reg64s.set64] at hb' hrax ⊢
            rw [hbp, hrv] at hb'
            xarmpost ws2 hφ
            obtain ⟨hlen2, hok2⟩ := hφ
            have hws2 : WsOK x ws2 := ⟨hlen2, hok2⟩
            have harm2 : Arm n x t c cur ws2 (afterCall s s') :=
              ⟨hsp, h12, h13, h14, h15, rfl, hkept, hbx, hbp, hinv, hE, hge, hws2⟩
            simp only [WsCells, WscCells, LiftCells]
            xnormt
            xrun hk
            ·
              have hbf := Wscoped.resB_false hrax (by assumption)
              subst hbf
              xcut (.out0 c cur ws2)
              case pre => exact ⟨harm2, hstep.trans (by rw [hb']; exact Wscoped.andO_some_false)⟩
              case mem =>
                simp only [ArmMem, FM, LiftCells, WscCells]
                xnormt
                xsep hm
              all_goals lia
            ·
              have hbt := Wscoped.resB_true hrax (by assumption)
              subst hbt
              xcut (.last c cur b ws2)
              case pre =>
                exact ⟨harm2, hrb, hbc, hdb, hstep.trans (by rw [hb']; exact Wscoped.andO_some_true)⟩
              case mem =>
                simp only [ArmMem, FM, LiftCells, WscCells]
                xnormt
                xsep hm
              all_goals lia
      ·
        as_aux_lemma =>
          have hnfv : x.st.hasFV v = false :=
            (ConLecheX86.F2.Prove.F5.Wscoped.rd_fv hok.arena hnv).1 (arm_fv0 hrv (by assumption))
          xcut (.last c cur b ws1)
          case pre =>
            exact ⟨harm, hrb, hbc, hdb,
              hstep.trans (by rw [Wscoped.ws_nofv hnfv]; exact Wscoped.andO_some_true)⟩
          case mem =>
            simp only [ArmMem, FM, LiftCells, WscCells]
            xnormt
            xsep hm
          all_goals lia

/-- **The four pushes of the memo miss**, over a memory that is a name but for the four words. -/
theorem wpS_push4 {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    (h : P ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
      memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗ F)
    (hw : WrOK (s.regs.rsp.toBitVec - 48#64) (48 + 8))
    (k : wpS rest Q E { s with regs := { s.regs with rsp := ⟨s.regs.rsp.toBitVec - 32#64⟩ } }
      (Satisfies (((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rcx.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.rbp.toBitVec) ∗ F))) :
    wpS (⸨prog|
      pushq %rdi
      pushq %rcx
      pushq %rbx
      pushq %rbp⸩ ++ rest) Q E s (Satisfies P) := by
  refine wpS_conseq (fun _ hm => Satisfies.mono h hm) ?_
  simp only [List.cons_append, List.nil_append]
  xstep 4
  exact wpS_conseq (fun _ hm => Satisfies.mono (by xent) hm) k

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The region of `wscoped_go__miss`**: the memo probe missed, so the frame of 40 bytes is pushed (the key,
the slot address, the caller's `rbx` and `rbp`, a pad word), `rbx := cur`, `rbp := c`, and the tag decides the
arm — `letE` to `lett`, `app`/`lam`/`forallE` to `two`, every other tag to `out1` (the model's leaf arm). The
area at the arm is the entry's, untouched. -/
theorem r_miss {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : WsArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (c cur : Nat) :
    (cuts n x R ra t).Region ((goCn (n + 1)).Outcome 0 x R ra t) (.miss c cur) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept⟩, hdi, hsi, hinv, hE, hge, hrS, hrax, hrcx, htags⟩ := hpre
  obtain ⟨hdc, hfvc, hcn, hW⟩ := id hinv
  obtain ⟨⟨⟨hok, hlim, hdec, hfv, hlen0, hnw, hwl0, hwok0⟩, hlt⟩, hacc, hal⟩ := id hE
  obtain ⟨hr15, hr56, hw532, hr928, hwA, harea, hwT⟩ := id hacc
  rw [← hsaved.2.2.2.2.1] at hr56 hw532 hr928 hwT
  rw [← hsaved.2.2.2.2.2] at hr15
  have hcur32 : cur < 2 ^ 32 := Wscoped.dE_lt32 hok.wf hdc
  obtain ⟨vw, hv⟩ := Wscoped.viewE_of_dE hdc
  have hn := ConLecheX86.F2.Prove.F5.Spine.node_of_viewE hv
  have htag := ConLecheX86.F2.Prove.F5.Wscoped.rd_tag hok.arena hn
  have hfld := ConLecheX86.F2.Prove.F5.Wscoped.rd_fields hok.arena hn
  have hlen2 : cur + 3 ≤ x.img.us.length := ConLecheX86.F2.Prove.F5.Wscoped.kid_len hok hdc
  have hwsOK : WsOK x x.wsc := ⟨hwl0, hwok0⟩
  have hrdiB : s.regs.rdi.toBitVec = BitVec.ofNat 64 cur := by
    apply BitVec.eq_of_toNat_eq; rw [hdi, BitVec.toNat_ofNat]; lia
  have hspT : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hlo48 : x.lo.toNat + 48 ≤ s.regs.rsp.toBitVec.toNat := by rw [hspT]; lia
  have hareaS : StackArea x.lo s.regs.rsp.toBitVec := by rw [hspT]; exact harea
  obtain ⟨hsr, hsw⟩ := hareaS.guard (slack := 48) (by lia)
  have hframe : ∀ (s' : MachineData), s'.regs.rsp.toBitVec + 40#64 = t.regs.rsp.toBitVec →
      s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 →
      s'.regs.r15 = s.regs.r15 → s'.df = false → Kept t s' →
      s'.regs.rbx.toBitVec.toNat = cur → s'.regs.rbp.toBitVec.toNat = c →
      Arm n x t c cur x.wsc s' :=
    fun s' e1 e2 e3 e4 e5 e6 e7 e8 e9 =>
      ⟨e1, e2.trans hsaved.2.2.1, e3.trans hsaved.2.2.2.1, e4.trans hsaved.2.2.2.2.1,
        e5.trans hsaved.2.2.2.2.2, e6, e7, e8, e9, hinv, hE, hge, hwsOK⟩
  simp only [TopMem, wscopedGoC, WsCells, WscCells, LiftCells, MachineData.noMem, BitVec.sub_zero, memRegion_zero,
    SepProp.emp_sepConj]
  rw [← hsaved.2.2.2.2.2, ← hsaved.2.2.2.2.1, ← hsp, frame_split48 hlo48]
  xnormt
  xstep 1
  refine wpS_push4 (by xent) hsw ?_
  xrun hk
  ·
    as_aux_lemma =>
      obtain ⟨ty, vv, bb, rfl⟩ : ∃ ty vv bb, vw = .letE ty vv bb := by
        have ht := Wscoped.tag_eq_of htag (by rw [← hrax]; assumption) (by decide)
        cases vw <;> simp [tagOf] at ht ⊢
      obtain ⟨hty, hvv, hbb, dty, dvv, dbb⟩ := Wscoped.kids_let hdc hv
      obtain ⟨hu2, hu6⟩ : u64At x.img.us (cur + 2) = pack ty vv ∧ u64At x.img.us (cur + 6) = pack bb 0 := hfld
      have hty32 : @LT.lt Nat instLTNat ty (2 ^ 32) := Nat.lt_trans hty hcur32
      have hvv32 : @LT.lt Nat instLTNat vv (2 ^ 32) := Nat.lt_trans hvv hcur32
      have hbb32 : @LT.lt Nat instLTNat bb (2 ^ 32) := Nat.lt_trans hbb hcur32
      obtain ⟨hw2, hw3⟩ := arm_u64At_pack hu2 hty32 hvv32
      have hw6 := (arm_u64At_pack hu6 hbb32 (by decide)).1
      have hlen8 : cur + 8 ≤ x.img.us.length := by
        have h8 := ConLecheX86.F2.Prove.F5.Wscoped.node_len hok hn
        simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at h8
        exact h8
      xcut (.lett c cur ty vv bb x.wsc)
      case pre =>
        exact ⟨hframe _ (by rw [← hspT]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl rfl rfl rfl hdf hkept hdi hsi,
          ⟨⟨hw2, hw3⟩, hw6, hty, hvv, hbb, dty, dvv, dbb, hlen8⟩, Wscoped.ws_let hfvc hv hty hvv hbb⟩
      case mem =>
        simp only [ArmMem, FM, LiftCells, WscCells]
        xnormt
        rw [hrdiB, hrcx, hsaved.1, hsaved.2.1] at hm
        xsep hm
      all_goals lia
  ·
    as_aux_lemma =>
      obtain ⟨ff, aa, rfl⟩ := (ConLecheX86.F2.Prove.F5.Spine.tag_app_iff vw).mp
        (Wscoped.tag_eq_of htag (by rw [← hrax]; assumption) (by decide))
      obtain ⟨hff, haa, dff, daa⟩ := Wscoped.kids_app hdc hv
      have hw1 : x.img.us.getD (cur + 1) 0 = BitVec.ofNat 32 ff ∧ x.img.us.getD (cur + 2) 0 = BitVec.ofNat 32 aa :=
        hfld
      xcut (.two c cur ff aa x.wsc)
      case pre =>
        exact ⟨hframe _ (by rw [← hspT]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl rfl rfl rfl hdf hkept hdi hsi,
          hw1, hff, haa, dff, daa, Wscoped.ws_app hfvc hv hff haa, hlen2, rfl⟩
      case mem =>
        simp only [ArmMem, FM, LiftCells, WscCells]
        xnormt
        rw [hrdiB, hrcx, hsaved.1, hsaved.2.1] at hm
        xsep hm
      all_goals lia
  ·
    as_aux_lemma =>
      obtain ⟨ty, bb, rfl⟩ : ∃ ty bb, vw = .lam ty bb := by
        have ht := Wscoped.tag_eq_of htag (by rw [← hrax]; assumption) (by decide)
        cases vw <;> simp [tagOf] at ht ⊢
      obtain ⟨hty, hbb, dty, dbb⟩ := Wscoped.kids_lam hdc hv
      have hw1 : x.img.us.getD (cur + 1) 0 = BitVec.ofNat 32 ty ∧ x.img.us.getD (cur + 2) 0 = BitVec.ofNat 32 bb :=
        hfld
      xcut (.two c cur ty bb x.wsc)
      case pre =>
        exact ⟨hframe _ (by rw [← hspT]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl rfl rfl rfl hdf hkept hdi hsi,
          hw1, hty, hbb, dty, dbb, Wscoped.ws_lam hfvc hv hty hbb, hlen2, rfl⟩
      case mem =>
        simp only [ArmMem, FM, LiftCells, WscCells]
        xnormt
        rw [hrdiB, hrcx, hsaved.1, hsaved.2.1] at hm
        xsep hm
      all_goals lia
  ·
    as_aux_lemma =>
      have hleaf : wscopedBW x.st c cur = some true :=
        Wscoped.ws_leaf hv (Wscoped.tag_ne_of htag (by rw [← hrax]; assumption))
          (htags vw hv).1 (Wscoped.tag_ne_of htag (by rw [← hrax]; assumption))
          (Wscoped.tag_ne_of htag (by rw [← hrax]; assumption))
          (Wscoped.tag_ne_of htag (by rw [← hrax]; assumption)) (htags vw hv).2
      xcut (.out1 c cur x.wsc)
      case pre =>
        exact ⟨hframe _ (by rw [← hspT]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl rfl rfl rfl hdf hkept hdi hsi, hleaf⟩
      case mem =>
        simp only [ArmMem, FM, LiftCells, WscCells]
        xnormt
        rw [hrdiB, hrcx, hsaved.1, hsaved.2.1] at hm
        xsep hm
      all_goals lia
  ·
    as_aux_lemma =>
      obtain ⟨ty, bb, rfl⟩ : ∃ ty bb, vw = .forallE ty bb := by
        have ht := Wscoped.tag_eq_of htag (by rw [← hrax]; assumption) (by decide)
        cases vw <;> simp [tagOf] at ht ⊢
      obtain ⟨hty, hbb, dty, dbb⟩ := Wscoped.kids_pi hdc hv
      have hw1 : x.img.us.getD (cur + 1) 0 = BitVec.ofNat 32 ty ∧ x.img.us.getD (cur + 2) 0 = BitVec.ofNat 32 bb :=
        hfld
      xcut (.two c cur ty bb x.wsc)
      case pre =>
        exact ⟨hframe _ (by rw [← hspT]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl rfl rfl rfl hdf hkept hdi hsi,
          hw1, hty, hbb, dty, dbb, Wscoped.ws_pi hfvc hv hty hbb, hlen2, rfl⟩
      case mem =>
        simp only [ArmMem, FM, LiftCells, WscCells]
        xnormt
        rw [hrdiB, hrcx, hsaved.1, hsaved.2.1] at hm
        xsep hm
      all_goals lia

end ConLecheX86.F2.Prove.F5.Wscoped2
