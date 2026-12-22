import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleRK
import ConLecheX86.F2.Prove.F11.Leaf.CloseTele
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleCode
import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleModel
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F5.HasLooseBVarLemmas2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F11
open ConLecheX86.Prove.F7 hiding KAcc KArgs KAt KCells KGeom KImg KRep KView rmC inferC defeqC
open ConLecheX86.Prove.F11.Leaf hiding mkLZeroK mkLParamK mkLListK mkPiK mkFVarIK inst1IK abs1IK absRangeK lvlLeqK
  lpsHasK paramLevelsG ctorResidG structDomsG fieldSortsG closeTeleG whnfTeleK
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Store (StoreImg2 StoreImgOK2)
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)
open ConLecheX86.F2.Prove.F11.Leaf.CloseTele (bytesW_W32_surj memRegion_four pts32_region region_words32 words32_region cOf cOf_ge cOf_le cOf_mod carve uncarve wpS_carve wpS_ent area_split40 live_facts frame5 ret_mem FrameCells end_any u32s_getD zx32 take_set_succ FrameS frame_rel ret_mem_b zext32 uncarve_at
  piAll piAll_nil piAll_cons piAll_snoc go_nil go_cons go_nil_bind go_cons_bind close_eq piAll_take_succ)
open ConLecheX86.F2.Prove.F11.Leaf.CloseTeleRK (closeTeleRK wpS_hsRO hsRO_eq getD_of_map)

namespace ConLecheX86.F2.Prove.F11.Leaf.CloseTeleRO
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F11.Leaf.CloseTeleCode (code)

/-! ## The model's runs at the tier -/

section Regions

variable (T : TierI)

/-- The model's whole run. -/
noncomputable abbrev MS (x : KArgs T.V G4.CtA) : RM Handle := @closeTelescopeF2 RState T.I x.a.bs x.a.i x.a.body

noncomputable abbrev goR (x : KArgs T.V G4.CtA) (j : Nat) (pre : List Handle) : RM Handle :=
  @closeTelescopeGoF2 RState T.I x.a.i j (x.a.bs.drop j) x.a.body >>= @piAll RState T.I pre

noncomputable abbrev piR (pre : List Handle) (b : Handle) : RM Handle := @piAll RState T.I pre b

/-! ## The cut table -/

inductive Cut (V : KView) where
  | entry
  | room
  | dom (j : Nat) (σc : RState) (xc : KImg V) (φc : Nat) (pre : List Handle) (ws : List (BitVec 32))
  | pis (j : Nat) (σc : RState) (xc : KImg V) (φc : Nat) (ds' : List Handle) (inner : Handle)
      (ws : List (BitVec 32))

variable [XHost]

def Base (x : KArgs T.V G4.CtA) (t s : MachineData) : Prop :=
  s.df = false ∧ Kept t s ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec = x.a.lA ∧ s.regs.rbp.toBitVec.toNat = x.a.bs.length ∧ s.regs.r12.toBitVec.toNat = x.a.i ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ fuelTop ∧ x.a.bs.length < 2 ^ 32 ∧
  (∀ h ∈ x.a.bs, LiveE x.σ.store h) ∧ LiveE x.σ.store x.a.body

def RoomPre (x : KArgs T.V G4.CtA) (t s : MachineData) : Prop :=
  Base T x t s ∧ s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧
  s.regs.rcx.toBitVec.toNat = cOf x.a.bs.length ∧ s.regs.r13.toBitVec.toNat = x.a.body ∧
  KRep T.V x.fe x.x x.σ ∧ KAcc T.V x.S x.B x.x

def DomPre (x : KArgs T.V G4.CtA) (t : MachineData) (j : Nat) (σc : RState) (xc : KImg T.V) (φc : Nat)
    (pre : List Handle) (ws : List (BitVec 32)) (s : MachineData) : Prop :=
  Base T x t s ∧ s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (cOf x.a.bs.length) ∧
  x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ x.lim.toNat + cOf x.a.bs.length + 40 ≤ t.regs.rsp.toBitVec.toNat ∧
  s.regs.r13.toBitVec.toNat = j ∧ j ≤ x.a.bs.length ∧
  pre.length = j ∧ ws.length = x.a.bs.length + 1 ∧ ws.take j = u32s pre ∧
  ws.getD x.a.bs.length 0#32 = BitVec.ofNat 32 x.a.body ∧ (∀ h ∈ pre, LiveE σc.store h) ∧
  MS T x x.σ = goR T x j pre σc ∧ KRep T.V x.fe xc σc ∧ KGeom T.V x.x xc ∧ x.σ.store.Ext σc.store ∧
  φc ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σc.store x.x.img xc.img ∧ KAcc T.V x.S x.B xc

def PisPre (x : KArgs T.V G4.CtA) (t : MachineData) (j : Nat) (σc : RState) (xc : KImg T.V) (φc : Nat)
    (ds' : List Handle) (inner : Handle) (ws : List (BitVec 32)) (s : MachineData) : Prop :=
  Base T x t s ∧ s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (cOf x.a.bs.length) ∧
  x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ x.lim.toNat + cOf x.a.bs.length + 40 ≤ t.regs.rsp.toBitVec.toNat ∧
  s.regs.r13.toBitVec.toNat = j ∧ j ≤ x.a.bs.length ∧
  ds'.length = x.a.bs.length ∧ ws.length = x.a.bs.length + 1 ∧ ws.take x.a.bs.length = u32s ds' ∧
  s.regs.rax.toBitVec.toNat = inner ∧ LiveE σc.store inner ∧ (∀ h ∈ ds', LiveE σc.store h) ∧
  MS T x x.σ = piR T (ds'.take j) inner σc ∧ KRep T.V x.fe xc σc ∧ KGeom T.V x.x xc ∧
  x.σ.store.Ext σc.store ∧ φc ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σc.store x.x.img xc.img ∧ KAcc T.V x.S x.B xc

def cuts (nd : Nat) (x : KArgs T.V G4.CtA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T.V) where
  lab
    | .entry => "ib_close_tele"
    | .room => "ib_close_tele__room"
    | .dom .. => "ib_close_tele__dom"
    | .pis .. => "ib_close_tele__pis"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (closeTeleRK T nd).args x s ∧ (closeTeleRK T nd).acc x s ∧
        RdOK s.regs.rsp.toBitVec 8
    | .room => RoomPre T x t
    | .dom j σc xc φc pre ws => DomPre T x t j σc xc φc pre ws
    | .pis j σc xc φc ds' inner ws => PisPre T x t j σc xc φc ds' inner ws
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((closeTeleRK T nd).pre x t.noMem ∗ R))
    | .room => fun _ => SepProp.Satisfies (FrameCells ra t ∗
        ((KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ HsRO x.a.lA x.a.bs ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat)) ∗ R))
    | .dom _ _ xc φc _ ws => fun s => SepProp.Satisfies (FrameCells ra t ∗
        ((KCells T.V x.S x.B xc ∗ KnotWords x.S x.lim φc x.e ∗ HsRO x.a.lA x.a.bs ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
        (IbList s.regs.rsp.toBitVec ws ∗ memRegion (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * (x.a.bs.length + 1)))
          (cOf x.a.bs.length - 4 * (x.a.bs.length + 1))) ∗ R))
    | .pis _ _ xc φc _ _ ws => fun s => SepProp.Satisfies (FrameCells ra t ∗
        ((KCells T.V x.S x.B xc ∗ KnotWords x.S x.lim φc x.e ∗ HsRO x.a.lA x.a.bs ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
        (IbList s.regs.rsp.toBitVec ws ∗ memRegion (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * (x.a.bs.length + 1)))
          (cOf x.a.bs.length - 4 * (x.a.bs.length + 1))) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 66
    | .room => fun _ => 2 ^ 65
    | .dom j .. => fun _ => 2 ^ 64 - j
    | .pis j .. => fun _ => j

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 40 ≤ nd) (x : KArgs T.V G4.CtA) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts T nd x R ra t).Region ((closeTeleRK T nd).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hn32, hlb, hlds⟩, hrep, hφn, hφt, hlim,
    hneed⟩, ⟨hacc, -, harea⟩, hrs⟩ := hpre
  have hneed' : x.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have hlo40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by omega
  refine wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 40) 40 ∗
    ((KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ HsRO x.a.lA x.a.bs ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat)) ∗ R)) ?_ ?_
  · simp only [closeTeleRK, rmC, hsp]
    rw [← hsp, area_split40 hlo40]
    xent
  obtain ⟨hsr, hsw⟩ : StackAt 40 s.regs.rsp.toBitVec := harea.guard (by omega)
  xrun hk
  xcut .room
  · unfold RoomPre Base
    have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
    have h4 : (s.regs.rsi.toBitVec * 4#64 + 19#64).toNat = 4 * x.a.bs.length + 19 := by
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hsi]; omega
    refine ⟨⟨hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdi, hsi, hdx, ?_, ?_, by rw [hrt]; exact hal,
      by rw [hrt]; exact hlo40, by rw [hrt]; exact harea, hlim, hφt, hn32, hlds, hlb⟩, by rw [hrt], ?_, ?_, hrep, hacc⟩
    · rw [← hsaved.2.2.2.2.1]; exact h14
    · rw [← hsaved.2.2.2.2.2]; exact h15
    · show (s.regs.rsi.toBitVec * 4#64 + 19#64 &&& 18446744073709551600#64).toNat = _
      rw [and_m16_toNat', h4]; rfl
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = _
      have hb32 : @LT.lt Nat instLTNat x.a.body (2 ^ 32) := hlb.lt32 hrep.1.wf
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hcx]
      omega
  · simp only [FrameCells]
    have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
    rw [hrt, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
    xsep hm

set_option maxHeartbeats 4000000 in
theorem r_room {k : Nat} (hk : XInfixAt code k) (nd : Nat) (x : KArgs T.V G4.CtA) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts T nd x R ra t).Region ((closeTeleRK T nd).Outcome 0 x R ra t) .room := by
  xenter hk
  obtain ⟨⟨hdf, hkept, h14, h15, hbx, hbp, h12, hS, hB, hal, hlo40, harea, hlim, hφt, hn32, hlds, hlb⟩,
    hsp, hcx, h13, hrep, hacc⟩ := hpre
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hSw : WrOK s.regs.r14.toBitVec 4096 := hS' ▸ hacc.1.1
  refine wpS_ent (P' := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗
    ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
    ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗ KCells T.V x.S x.B x.x ∗ HsRO x.a.lA x.a.bs ∗
    memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ R) ?_ ?_
  · simp only [FrameCells, KnotWords, LimitCell, FuelCell, TowerCell, hS', hsp]
    xent
  have hrep32 := hlb.lt32 hrep.1.wf
  xstep 20
  · xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end T.V GiveUp.exhausted h14 h15 hdf hkept (end_any hm (by xent))
  · xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end T.V GiveUp.exhausted h14 h15 hdf hkept (end_any hm (by xent))
  have hlt1 : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
  have hlt2 : BitVec.ult (s.regs.rsp.toBitVec - x.lim) s.regs.rcx.toBitVec = false := by assumption
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hlt1 hlt2
  have hsub : (s.regs.rsp.toBitVec - x.lim).toNat = s.regs.rsp.toBitVec.toNat - x.lim.toNat := by
    simp only [BitVec.toNat_sub]; have := x.lim.isLt; omega
  have hroom : x.lim.toNat + cOf x.a.bs.length ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hcl := cOf_le x.a.bs.length
  have hcg := cOf_ge x.a.bs.length
  have hcb : s.regs.rcx.toBitVec = BitVec.ofNat 64 (cOf x.a.bs.length) := by
    apply BitVec.eq_of_toNat_eq; rw [hcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hP : (s.regs.rsp.toBitVec - s.regs.rcx.toBitVec).toNat = s.regs.rsp.toBitVec.toNat - cOf x.a.bs.length := by
    rw [hcb]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hrsp40 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hbw : WrOK (s.regs.rsp.toBitVec - s.regs.rcx.toBitVec) (4 * (x.a.bs.length + 1)) := by
    refine harea.2.2.within ?_
    rw [BitVec.toNat_sub, hP]; have := x.lo.isLt; omega
  refine wpS_carve (lo := x.lo) (r := s.regs.rsp.toBitVec) (c := s.regs.rcx.toBitVec) (n := x.a.bs.length)
    (F := ?F1) (by omega) hcb (by xent) fun ws hwl => ?_
  xrun hk
  xcut (.dom 0 x.σ x.x x.φ [] (ws.set s.regs.rbp.toBitVec.toNat (BitVec.setWidth 32 s.regs.r13.toBitVec)))
  · unfold DomPre Base
    refine ⟨⟨hdf, hkept, h14, h15, hbx, hbp, h12, hS, hB, hal, hlo40, harea, hlim, hφt, hn32, hlds, hlb⟩,
      by rw [hcb, hsp], by rw [hP]; omega, by omega, rfl, Nat.zero_le _, rfl, by rw [List.length_set, hwl], rfl, ?_,
      by simp, ?_, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, hacc⟩
    · rw [hbp, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h13]
    · simp only [goR, MS, List.drop_zero]
      exact congrFun (@close_eq RState T.I x.a.bs x.a.i x.a.body) x.σ
  · simp only [FrameCells, KnotWords, LimitCell, FuelCell, TowerCell]
    rw [hS'] at hm
    xsep hm

set_option maxHeartbeats 4000000 in
theorem r_dom {k : Nat} (hk : XInfixAt code k) (nd : Nat) {na : Nat} (hna : na + 8 ≤ cStackSlack)
    (habs : (absRangeK T na).Meets 0 (Kraken.Labels.label! "abs_range")) (x : KArgs T.V G4.CtA) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (σc : RState) (xc : KImg T.V) (φc : Nat) (pre : List Handle)
    (ws : List (BitVec 32)) :
    (cuts T nd x R ra t).Region ((closeTeleRK T nd).Outcome 0 x R ra t) (.dom j σc xc φc pre ws) := by
  xenter hk
  obtain ⟨⟨hdf, hkept, h14, h15, hbx, hbp, h12, hS, hB, hal, hlo40, harea, hlim, hφt, hn32, hlds, hlb⟩,
    hsp, hlsp, hlt, h13, hjn, hpl, hwl, hwt, hwn, hlp, hrun, hrep, hgeo, hext, hφ, hext_pk, hacc⟩ := hpre
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hcl := cOf_le x.a.bs.length
  have hcg := cOf_ge x.a.bs.length
  have hcm := cOf_mod x.a.bs.length
  have htl := t.regs.rsp.toBitVec.isLt
  have hrspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 - cOf x.a.bs.length := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hbw : WrOK s.regs.rsp.toBitVec (4 * (x.a.bs.length + 1)) := by
    refine harea.2.2.within ?_
    rw [BitVec.toNat_sub, hrspN]; have := x.lo.isLt; omega
  refine wpS_ent (P' := FrameCells ra t ∗
        ((KCells T.V x.S x.B xc ∗ KnotWords x.S x.lim φc x.e ∗ HsRO s.regs.rbx.toBitVec x.a.bs ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
        (IbList s.regs.rsp.toBitVec ws ∗ memRegion (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * (x.a.bs.length + 1)))
          (cOf x.a.bs.length - 4 * (x.a.bs.length + 1))) ∗ R)) ?_ ?_
  · rw [hbx]; exact SepProp.entails_refl _
  simp only [FrameCells]
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h1 := harea.below (n := 48 + cOf x.a.bs.length) (by unfold cStackSlack at hlim; omega)
    have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 (48 + cOf x.a.bs.length) = s.regs.rsp.toBitVec - 8#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hrspN]
      unfold cStackSlack at hlim; omega
    rwa [e] at h1
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hneed' : x.lo.toNat + na + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  rcases Nat.lt_or_ge j x.a.bs.length with hj | hj
  · refine wpS_hsRO (L := s.regs.rbx.toBitVec) (hs := x.a.bs) (F := ?FR) (by xent) fun vs hvm hLr => ?_
    have hvlen : vs.length = x.a.bs.length := by rw [← hvm, List.length_map]
    have hj1 : s.regs.r13.toBitVec.toNat < vs.length := by omega
    have hj2 : s.regs.r13.toBitVec.toNat < ws.length := by omega
    have hdl : LiveE σc.store x.a.bs[j] := (hlds _ (List.getElem_mem hj)).ext hext
    have hd32 := hdl.lt32 hrep.1.wf
    rw [words32RO_splitB s.regs.rbx.toBitVec s.regs.r13.toBitVec vs hj1]
    xrun hk
    rotate_left
    · rename_i he _
      exfalso
      have := congrArg BitVec.toNat he
      omega
    xcallK habs with (⟨x.S, x.B, x.fe, xc, σc, φc, x.e, x.lo, x.lim, ⟨x.a.bs[j], x.a.i, j, 0⟩⟩ : KArgs T.V HNNN)
      (frame := F1)
    case hmem =>
      simp only [KAt]
      xent
    case h14 => exact hS'
    case h15 => exact hB'
    case hregs =>
      refine ⟨?_, h12, h13, rfl, hdl⟩
      show (BitVec.setWidth 64 (vs.getD s.regs.r13.toBitVec.toNat 0#32)).toNat = _
      rw [h13, getD_of_map hvm hj]
    case hrep => exact hrep
    case hn => show φc ≤ fuelTop; omega
    case htop => show φc ≤ fuelTop; omega
    case hlo => exact hlim
    case hneed => exact hneed'
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of T.V hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s1 v σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hv, hvl⟩ := hres1
      have hv' : s1.regs.rax.toBitVec.toNat = v := hv
      simp only [KAt]
      xrun hk
      xcut (.dom (j + 1) σ1 x1 φ1 (pre ++ [v])
        (ws.set s.regs.r13.toBitVec.toNat (BitVec.setWidth 32 s1.regs.rax.toBitVec)))
      · unfold DomPre Base
        refine ⟨⟨rfl, hkept, h14, h15, hbx, hbp, h12, hS, hB, hal, hlo40, harea, hlim, hφt, hn32, hlds, hlb⟩,
          hsp, hlsp, hlt, ?_, by omega, by simp [hpl], by rw [List.length_set, hwl], ?_, ?_, ?_, ?_, hrep1,
          hgeo.trans hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hacc.of_geom hgeo1⟩
        · show (s.regs.r13.toBitVec + 1#64).toNat = j + 1
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h13]; omega
        · rw [h13, take_set_succ _ _ (by omega), hwt]
          simp only [u32s, List.map_append, List.map_cons, List.map_nil]
          congr 2
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hv']
        · rw [h13, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
          exact hwn
        · intro h hh
          rcases List.mem_append.1 hh with hh | hh
          · exact (hlp h hh).ext hext1
          · rw [List.mem_singleton.1 hh]; exact hvl
        · rw [hrun]
          simp only [goR]
          rw [List.drop_eq_getElem_cons hj, @go_cons_bind RState T.I]
          exact RM.bind_ok hm1
      · simp only [FrameCells]
        rw [← words32RO_splitB s.regs.rbx.toBitVec s.regs.r13.toBitVec vs hj1] at hm
        rw [← hbx, hsRO_eq hvm hLr]
        xsep hm
      all_goals omega
  · have hjeq : j = x.a.bs.length := by omega
    subst hjeq
    have hj2 : s.regs.rbp.toBitVec.toNat < ws.length := by omega
    have hbl : LiveE σc.store x.a.body := hlb.ext hext
    have hb32 := hbl.lt32 hrep.1.wf
    xrun hk
    · rename_i he
      exfalso
      have : s.regs.r13.toBitVec = s.regs.rbp.toBitVec := BitVec.eq_of_toNat_eq (by omega)
      simp [this] at he
    xcallK habs with (⟨x.S, x.B, x.fe, xc, σc, φc, x.e, x.lo, x.lim, ⟨x.a.body, x.a.i, x.a.bs.length, 0⟩⟩ :
      KArgs T.V HNNN) (frame := F2)
    case hmem =>
      simp only [KAt]
      xent
    case h14 => exact hS'
    case h15 => exact hB'
    case hregs =>
      refine ⟨?_, h12, hbp, rfl, hbl⟩
      show (BitVec.setWidth 64 (ws.getD s.regs.rbp.toBitVec.toNat 0#32)).toNat = _
      rw [hbp, hwn, zx32 hb32]
    case hrep => exact hrep
    case hn => show φc ≤ fuelTop; omega
    case htop => show φc ≤ fuelTop; omega
    case hlo => exact hlim
    case hneed => exact hneed'
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of T.V hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s1 v σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hv, hvl⟩ := hres1
      have hv' : s1.regs.rax.toBitVec.toNat = v := hv
      simp only [KAt]
      xrun hk
      xcut (.pis x.a.bs.length σ1 x1 φ1 pre v ws)
      · unfold PisPre Base
        refine ⟨⟨rfl, hkept, h14, h15, hbx, hbp, h12, hS, hB, hal, hlo40, harea, hlim, hφt, hn32, hlds, hlb⟩,
          hsp, hlsp, hlt, h13, Nat.le_refl _, hpl, hwl, hwt, hv', hvl, fun h hh => (hlp h hh).ext hext1, ?_, hrep1,
          hgeo.trans hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hacc.of_geom hgeo1⟩
        rw [hrun]
        simp only [goR, piR]
        rw [List.drop_of_length_le (Nat.le_refl _), @go_nil_bind RState T.I, List.take_of_length_le (by omega)]
        exact RM.bind_ok hm1
      · simp only [FrameCells]
        rw [hbx] at hm
        xsep hm
      all_goals omega

set_option maxHeartbeats 4000000 in
theorem r_pis {k : Nat} (hk : XInfixAt code k) (nd : Nat) {np : Nat} (hnp : np + 8 ≤ cStackSlack)
    (hpi : (mkPiK T np).Meets 0 (Kraken.Labels.label! "st_mk_pi")) (x : KArgs T.V G4.CtA) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (σc : RState) (xc : KImg T.V) (φc : Nat) (ds' : List Handle)
    (inner : Handle) (ws : List (BitVec 32)) :
    (cuts T nd x R ra t).Region ((closeTeleRK T nd).Outcome 0 x R ra t) (.pis j σc xc φc ds' inner ws) := by
  xenter hk
  obtain ⟨⟨hdf, hkept, h14, h15, hbx, hbp, h12, hS, hB, hal, hlo40, harea, hlim, hφt, hn32, hlds, hlb⟩,
    hsp, hlsp, hlt, h13, hjn, hdl, hwl, hwt, hax, hil, hdsl, hrun, hrep, hgeo, hext, hφ, hext_pk, hacc⟩ := hpre
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hcl := cOf_le x.a.bs.length
  have hcg := cOf_ge x.a.bs.length
  have hcm := cOf_mod x.a.bs.length
  have htl := t.regs.rsp.toBitVec.isLt
  have hrspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 - cOf x.a.bs.length := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hbw : WrOK s.regs.rsp.toBitVec (4 * (x.a.bs.length + 1)) := by
    refine harea.2.2.within ?_
    rw [BitVec.toNat_sub, hrspN]; have := x.lo.isLt; omega
  have hi32 := hil.lt32 hrep.1.wf
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    xrun hk
    · exfalso
      have : s.regs.r13.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [h13]; rfl)
      have he := ‹(s.regs.r13.toBitVec == 0#64) = false›
      simp [this] at he
    have hRC : (s.regs.rbp.toBitVec * 4#64 + 19#64 &&& 18446744073709551600#64) =
        BitVec.ofNat 64 (cOf x.a.bs.length) := by
      apply BitVec.eq_of_toNat_eq
      have h4 : (s.regs.rbp.toBitVec * 4#64 + 19#64).toNat = 4 * x.a.bs.length + 19 := by
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hbp]; omega
      rw [and_m16_toNat', h4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
    rw [hRC]
    have hb : t.regs.rsp.toBitVec = (BitVec.ofNat 64 (cOf x.a.bs.length) + s.regs.rsp.toBitVec) + 40#64 := by
      rw [hsp]; bv_omega
    rw [frame_rel hb]
    simp only [FrameS]
    have hbN : (BitVec.ofNat 64 (cOf x.a.bs.length) + s.regs.rsp.toBitVec).toNat =
        s.regs.rsp.toBitVec.toNat + cOf x.a.bs.length := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨hsr, -⟩ : StackAt 40 t.regs.rsp.toBitVec := harea.guard (by omega)
    rw [hb, show BitVec.ofNat 64 (cOf x.a.bs.length) + s.regs.rsp.toBitVec + 40#64 - BitVec.ofNat 64 40 =
      BitVec.ofNat 64 (cOf x.a.bs.length) + s.regs.rsp.toBitVec by bv_omega] at hsr
    xrun hk
    xend
    refine ConLecheX86.F2.Prove.F7.rmC.out_ret T.V inner σc xc φc ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨?_, ⟨hax, hil⟩, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
    · show BitVec.ofNat 64 (cOf x.a.bs.length) + s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
      rw [hb]; bv_omega
    · show MS T x x.σ = _
      rw [hrun]; rfl
    · rw [hb]
      refine ret_mem_b (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
        (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec)
        (A := KCells T.V x.S x.B xc) (B := KnotWords x.S x.lim φc x.e)
        (C := HsRO x.a.lA x.a.bs) (by rw [← hb]; omega) (SepProp.Satisfies.mono ?_ hm)
      have hu := uncarve_at (lo := x.lo) (a := s.regs.rsp.toBitVec) (n := x.a.bs.length) (ws := ws)
        (by unfold cStackSlack at hlim; omega) (by omega) hwl
      refine SepProp.entails_trans (Q := (X86WP.Heap.pointsToWords32 s.regs.rsp.toBitVec ws ∗
          memRegion (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * (x.a.bs.length + 1)))
            (cOf x.a.bs.length - 4 * (x.a.bs.length + 1)) ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
        (((BitVec.ofNat 64 (cOf x.a.bs.length) + s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
          ((BitVec.ofNat 64 (cOf x.a.bs.length) + s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((BitVec.ofNat 64 (cOf x.a.bs.length) + s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          ((BitVec.ofNat 64 (cOf x.a.bs.length) + s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
          ((BitVec.ofNat 64 (cOf x.a.bs.length) + s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
          memRegion (BitVec.ofNat 64 (cOf x.a.bs.length) + s.regs.rsp.toBitVec) 8 ∗
          KCells T.V x.S x.B xc ∗ KnotWords x.S x.lim φc x.e ∗ HsRO x.a.lA x.a.bs ∗ R)) (by xent) ?_
      refine SepProp.entails_trans (sepConj_mono_left hu) ?_
      xent
  · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hr13 : (s.regs.r13.toBitVec - 1#64).toNat = j := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h13]; omega
    have hj2 : (s.regs.r13.toBitVec - 1#64).toNat < ws.length := by omega
    xrun hk
    rotate_left
    · exfalso
      have := congrArg BitVec.toNat ‹s.regs.r13.toBitVec = 0#64›
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hdj : j < ds'.length := by omega
    have hdl' : LiveE σc.store ds'[j] := hdsl _ (List.getElem_mem hdj)
    have hd32 := hdl'.lt32 hrep.1.wf
    have hwj : ws.getD j 0#32 = BitVec.ofNat 32 ds'[j] := by
      have e : (ws.take x.a.bs.length).getD j 0#32 = ws.getD j 0#32 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show j < x.a.bs.length by omega)]
      rw [← e, hwt, u32s_getD _ _ hdj]
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      have h1 := harea.below (n := 48 + cOf x.a.bs.length) (by unfold cStackSlack at hlim; omega)
      have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 (48 + cOf x.a.bs.length) = s.regs.rsp.toBitVec - 8#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hrspN]
        unfold cStackSlack at hlim; omega
      rwa [e] at h1
    have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
    xcallK hpi with (⟨x.S, x.B, x.fe, xc, σc, φc, x.e, x.lo, x.lim, ⟨ds'[j], inner⟩⟩ : KArgs T.V HH) (frame := F1)
    case hmem =>
      simp only [KAt]
      xent
    case h14 => exact hS'
    case h15 => exact hB'
    case hregs =>
      refine ⟨?_, zext32 hax hi32, hdl', hil⟩
      show (BitVec.setWidth 64 (ws.getD (BitVec.toNat (s.regs.r13.toBitVec - 1#64)) 0#32)).toNat = _
      rw [hr13, hwj, zx32 hd32]
    case hrep => exact hrep
    case hn => show φc ≤ fuelTop; omega
    case htop => show φc ≤ fuelTop; omega
    case hlo => exact hlim
    case hneed => show x.lo.toNat + np + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of T.V hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s1 v σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hv, hvl⟩ := hres1
      have hv' : s1.regs.rax.toBitVec.toNat = v := hv
      simp only [KAt]
      xrun hk
      xcut (.pis j σ1 x1 φ1 ds' v ws)
      · unfold PisPre Base
        refine ⟨⟨rfl, hkept, h14, h15, hbx, hbp, h12, hS, hB, hal, hlo40, harea, hlim, hφt, hn32, hlds, hlb⟩,
          hsp, hlsp, hlt, hr13, by omega, hdl, hwl, hwt, hv', hvl, fun h hh => (hdsl h hh).ext hext1, ?_, hrep1,
          hgeo.trans hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hacc.of_geom hgeo1⟩
        rw [hrun]
        simp only [piR]
        rw [@piAll_take_succ RState T.I ds' j hdj]
        exact RM.bind_ok hm1
      · xsep hm
      all_goals omega

end Regions

/-- **`ib_close_tele` meets its contract.** The code the reader reads from the pinned text of `ib_close_tele`, placed anywhere in any host program, meets `closeTeleRK T nd` for every own need `nd ≥ 40`, whenever the code at
`abs_range` and `st_mk_pi` meets theirs at a need `c` with `c + 64 ≤ cStackSlack`: the call returns `rax` = the
value of `closeTelescope ds i body` with the new state's image in memory, or ends at a give-up (a callee's, or
`cl_exhausted` when the buffer of `n + 1` u32 below the frame would go below the limit word). -/
theorem ib_close_tele_meetsRK [XHost] (T : TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_close_tele k)
    (c nd : Nat) (hnd : 40 ≤ nd) (hc : c + 64 ≤ cStackSlack)
    (har : (absRangeK T c).Meets 0 (Kraken.Labels.label! "abs_range"))
    (hpi : (mkPiK T c).Meets 0 (Kraken.Labels.label! "st_mk_pi")) :
    (closeTeleRK T nd).Meets 0 (Kraken.Labels.label! "ib_close_tele") := by
  rw [← ConLecheX86.F2.Prove.F11.Leaf.CloseTeleCode.code_eq_text] at hk
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label (fun
      | .entry => r_entry T hk nd hnd x R ra t
      | .room => r_room T hk nd x R ra t
      | .dom j σc xc φc pre ws => r_dom T hk nd (by omega) har x R ra t j σc xc φc pre ws
      | .pis j σc xc φc ds' inner ws => r_pis T hk nd (by omega) hpi x R ra t j σc xc φc ds' inner ws) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, StackOK.ret hstk (by decide)⟩
    hmem

/-- **`ib_close_tele` meets the G4 callers' contract** `G4.closeTeleIC T nd` (the domains read-only), through B70. -/
theorem ib_close_tele_meetsIC [XHost] (T : TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_close_tele k)
    (c nd : Nat) (hnd : 40 ≤ nd) (hc : c + 64 ≤ cStackSlack)
    (har : (absRangeK T c).Meets 0 (Kraken.Labels.label! "abs_range"))
    (hpi : (mkPiK T c).Meets 0 (Kraken.Labels.label! "st_mk_pi")) :
    (ConLecheX86.F2.Prove.F11.G4.closeTeleIC T nd).Meets 0 (Kraken.Labels.label! "ib_close_tele") :=
  ConLecheX86.F2.Prove.F11.Leaf.CloseTeleRK.closeTeleIC_of_RK T (ib_close_tele_meetsRK T hk c nd hnd hc har hpi)

end ConLecheX86.F2.Prove.F11.Leaf.CloseTeleRO
