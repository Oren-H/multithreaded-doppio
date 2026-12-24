import ConLecheX86.F2.Compose.Supply.AsksSupply
import ConLecheX86.F2.Compose.Bridge.RangeTabK
import ConLecheX86.F2.Prove.F7.AsksK
import ConLecheX86.F2.Prove.F7.AsksJump
import ConLecheX86.F2.Prove.F7.AsksShared
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.RangeCK
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.Head.AsksK
import ConLecheX86.F2.Prove.Head.Fns
import ConLecheX86.F2.Prove.Head.InstLR
import ConLecheX86.F2.Prove.Head.LvC
import ConLecheX86.F2.Prove.View.StkWhole
import ConLecheX86.Hand.Kept.WnStep

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Asks
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View (WholeLaws KeptW)
open ConLecheX86.F2.Prove.View.WholeM (wholeKView wholeStk setXs)
open ConLecheX86.F2.Prove.Head
open ConLecheX86.Hand.Kept
open ConLecheX86.F2.Compose.Bridge.RangeTabK (wmW)
open ConLecheX86.F2.Prove.F7.AsksForm (CntW count_Q count_F count_Sh cells_cnt HRest jump_range_big jump_inst_lr jump_wm_lv wm_lv_at)

namespace ConLecheX86.F2.Compose.Supply.AsksWhole

local notation "CODE" => ConLecheX86.Text.Version37.code
local notation "RO" => ConLecheX86.Text.Version37.rodata

section Doors
variable [XHost]

theorem stay_range : ∀ (σ : RState) (a : ConLecheX86.Prove.F7.RangeA) (t t' : MachineData), t'.regs = t.regs → ConLecheX86.Prove.F7.RangeA.regs σ a t →
    ConLecheX86.Prove.F7.RangeA.regs σ.asked a t' := by
  intro σ a t t' e h
  unfold ConLecheX86.Prove.F7.RangeA.regs at h ⊢; rw [e]; exact h

theorem stay_range0 (σ : RState) (a : ConLecheX86.Prove.F7.RangeA) (t t' : MachineData) (e : t'.regs = t.regs) (h : ConLecheX86.Prove.F7.RangeA.regs σ a t) :
    ConLecheX86.Prove.F7.RangeA.regs σ a t' := by
  unfold ConLecheX86.Prove.F7.RangeA.regs at h ⊢; rw [e]; exact h

theorem range_tm (σ : RState) (a : ConLecheX86.Prove.F7.RangeA) (t : MachineData) (h : ConLecheX86.Prove.F7.RangeA.regs σ a t) :
    t.regs.rdi.toBitVec.toNat = a.e ∧ (σ.store.decodeE a.e).isSome := by
  unfold ConLecheX86.Prove.F7.RangeA.regs at h
  obtain ⟨h1, -, -, -, -, h6, -⟩ := h
  exact ⟨h1, h6⟩

abbrev rangeSg (rg : RState → ConLecheX86.Prove.F7.RangeA → MachineData → Prop) (nd : Nat) : ConLecheX86.Prove.F7.KSig ConLecheX86.Prove.F7.RangeA Handle :=
  { regs := rg, res := ConLecheX86.Prove.F7.resH, xcells := ConLecheX86.Prove.F7.RangeA.xcells, xacc := ConLecheX86.Prove.F7.RangeA.xacc, need := nd }

noncomputable abbrev rangeM (x : ConLecheX86.Prove.F7.RangeA) (_ : EnvV) (_ : Bool) : RM Handle := Red.instRevRangeF2 x.e x.args 0 x.cs.length x.d

variable [HostOf CODE RO] {W : KView} (hs : W.Stk)
include hs

theorem unfold_at (nu : Nat) (h : (Whnf.udC (KView.withEnv W) nu).Meets 0 (Kraken.Labels.label! "unfold_def")) :
    (asksUnfoldC (KView.withEnv W) nu).Meets 0 (Kraken.Labels.label! "asks_unfold") := by
  obtain ⟨_, p⟩ := AsksSupply.at_unfold
  refine rmG_iff.mp (asks_unfold_of hs (xa := fun _ => True) (fun σ a t t' e h => ?_) (fun _ h => h) (Nat.zero_le _) p (rmG_iff.mpr h))
  show ConLecheX86.Prove.F7.Whnf.eRegs σ.asked a t'
  unfold ConLecheX86.Prove.F7.Whnf.eRegs; rw [e]; exact h

theorem rangeM_at (nd : Nat) (h : (instRevRangeK (KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_m")) :
    (asksRangeK (KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "asks_range_m") := by
  obtain ⟨_, p⟩ := AsksSupply.at_rangeM
  exact rmG_iff.mp (asks_range_m_of hs (xa := fun _ => True) stay_range (fun _ h => h) (Nat.zero_le _) p (rmG_iff.mpr h))

theorem rangeMc_at (nd : Nat) (h : (instRevRangeK (KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_m")) :
    (ConLecheX86.Hand.Prove.F7.AsksC.asksRangeMcK (KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "asks_range_mc") := by
  obtain ⟨_, p⟩ := AsksSupply.at_rangeMc
  have h1 : (rmG (KView.withEnv W) (rangeSg ConLecheX86.Prove.F7.RangeA.regs nd) (fun _ => True) rangeM ConLecheX86.Prove.F7.fuelTop).Meets 0 (Kraken.Labels.label! "inst_rev_range_m") :=
    rmG_iff.mpr h
  have h2 := asks_range_mc_of hs (sg := rangeSg ConLecheX86.Prove.F7.RangeA.regs nd) (xa := fun _ => True) (xa' := fun _ => True) (f := rangeM) (tm := fun a => a.e)
    stay_range stay_range0 range_tm (fun _ h => h) (fun _ h => h) (Nat.zero_le _) p h1
  exact rmG_iff.mp h2

theorem rangeC_at (nd : Nat) (h : (instRevRangeCK (KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_c")) :
    (asksRangeCK (KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "asks_range_c") := by
  obtain ⟨_, p⟩ := AsksSupply.at_rangeC
  have h1 : (rmG (KView.withEnv W) (rangeSg ConLecheX86.F2.Prove.F7.RangeA.regsC nd) (fun _ => True) rangeM ConLecheX86.Prove.F7.fuelTop).Meets 0 (Kraken.Labels.label! "inst_rev_range_c") :=
    rmG_iff.mpr h
  have h2 := asks_range_c_of hs (sg := rangeSg ConLecheX86.F2.Prove.F7.RangeA.regsC nd) (xa := fun _ => True) (xa' := fun _ => True) (f := rangeM) (tm := fun a => a.e)
    (fun σ a t t' e h => ⟨stay_range σ a t t' e h.1, h.2⟩) (fun σ a t t' e h => ⟨stay_range0 σ a t t' e h.1, h.2⟩) (fun σ a t h => range_tm σ a t h.1)
    (fun _ h => h) (fun _ h => h) (Nat.zero_le _) p h1
  exact rmG_iff.mp h2

theorem inst1_at (nd : Nat) (h : (inst1K (KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (asksInst1K (KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "asks_inst1_m") := by
  obtain ⟨_, p⟩ := AsksSupply.at_inst1M
  refine rmG_iff.mp (asks_inst1_m_of hs (xa := fun _ => True) (fun σ a t t' e h => ?_) (fun _ h => h) (Nat.zero_le _) p (rmG_iff.mpr h))
  show ConLecheX86.Prove.F7.HHN.regs σ.asked a t'
  unfold ConLecheX86.Prove.F7.HHN.regs; rw [e]; exact h

end Doors

variable [XHost] (M : LMap) {L2 : Lim2} (L : WholeLaws L2)

theorem rest_words (S B : BitVec 64) (k : KeptW) (w : HmWords) : ∃ F : SepProp, ∀ w' : HmWords, HRest S w' = HRest S w →
    (wmW M L).rest0 S B (setXs k { k.mem.fr.xs with w := w' }) = (((S + 3768#64) ↦₆₄ w'.deepSeen) ∗ F) := by
  refine ⟨ConLecheX86.F2.Compose.Bridge.RangeTabK.keptOthersW M S k ∗ (((S + 640#64) ↦₆₄ k.mem.zmask) ∗
        FrLpu.cells S k.mem.fr.lpu ∗ FrLx.cells S k.mem.fr.lx ∗ FrWsc.cells S k.mem.fr.wsc ∗ FrLlq.cells S k.mem.fr.llq ∗ FrPwm.cells S k.mem.fr.pwm ∗
          ((FrXs.cntCells S k.mem.fr.xs ∗ FrXs.maskCells S k.mem.fr.xs ∗ HRest S w) ∗ FrXs.stkCells S k.mem.fr.xs) ∗
            FrCtx.cells S k.mem.fr.ctx ∗ FrAsk.cells S k.mem.fr.ask ∗ FrHome.cells S k.mem.fr.home ∗
              FrLater.cells S k.mem.fr.later ∗ ((S + 3888#64) ↦₃₂ k.mem.fr.len)) ∗
        (ConLecheX86.Hand.Kept.WkTab.doorReg S ∗ ConLecheX86.F2.Prove.Kept.MemoTable.tblCellsD S k.mem) ∗ ConLecheX86.F2.Compose.Bridge.RangeTabK.walkW S k ∗
          ((S + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗ ((S + ConLecheX86.F2.Prove.Walk.Wn.oWn) ↦₆₄* k.mem.num.1.wn) ∗ ConLecheX86.Hand.Kept.WkTab.WkCells S k.mem.num.1.wk, fun w' h => ?_⟩
  have e1 : ConLecheX86.F2.Compose.Bridge.RangeTabK.keptOthersW M S (setXs k { k.mem.fr.xs with w := w' }) = ConLecheX86.F2.Compose.Bridge.RangeTabK.keptOthersW M S k := rfl
  have e2 : ConLecheX86.F2.Prove.Kept.MemoTable.tblCellsD S (setXs k { k.mem.fr.xs with w := w' }).mem = ConLecheX86.F2.Prove.Kept.MemoTable.tblCellsD S k.mem := rfl
  have e3 : ConLecheX86.F2.Compose.Bridge.RangeTabK.walkW S (setXs k { k.mem.fr.xs with w := w' }) = ConLecheX86.F2.Compose.Bridge.RangeTabK.walkW S k := rfl
  have e4 : ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest S (setXs k { k.mem.fr.xs with w := w' }).mem = (((S + 640#64) ↦₆₄ k.mem.zmask) ∗
        FrLpu.cells S k.mem.fr.lpu ∗ FrLx.cells S k.mem.fr.lx ∗ FrWsc.cells S k.mem.fr.wsc ∗ FrLlq.cells S k.mem.fr.llq ∗ FrPwm.cells S k.mem.fr.pwm ∗
          ((FrXs.cntCells S k.mem.fr.xs ∗ FrXs.maskCells S k.mem.fr.xs ∗ HmW.cells S w') ∗ FrXs.stkCells S k.mem.fr.xs) ∗
            FrCtx.cells S k.mem.fr.ctx ∗ FrAsk.cells S k.mem.fr.ask ∗ FrHome.cells S k.mem.fr.home ∗
              FrLater.cells S k.mem.fr.later ∗ ((S + 3888#64) ↦₃₂ k.mem.fr.len)) := rfl
  have e5 : (wmW M L).rest0 S B (setXs k { k.mem.fr.xs with w := w' }) = (ConLecheX86.F2.Compose.Bridge.RangeTabK.keptOthersW M S (setXs k { k.mem.fr.xs with w := w' }) ∗
      ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest S (setXs k { k.mem.fr.xs with w := w' }).mem ∗
        (ConLecheX86.Hand.Kept.WkTab.doorReg S ∗ ConLecheX86.F2.Prove.Kept.MemoTable.tblCellsD S (setXs k { k.mem.fr.xs with w := w' }).mem) ∗ ConLecheX86.F2.Compose.Bridge.RangeTabK.walkW S (setXs k { k.mem.fr.xs with w := w' }) ∗
          ((S + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗ ((S + ConLecheX86.F2.Prove.Walk.Wn.oWn) ↦₆₄* k.mem.num.1.wn) ∗ ConLecheX86.Hand.Kept.WkTab.WkCells S k.mem.num.1.wk) := rfl
  rw [e5, e1, e2, e3, e4, cells_cnt, h]
  ac_rfl

theorem wmW_cnt : CntW (wholeStk M L) (wmW M L) where
  rest S B x := by
    obtain ⟨F, h⟩ := rest_words M L S B x.kept (KeptW.mem x.kept).fr.xs.w
    exact ⟨F, h _ rfl, h (AsksForm.up (KeptW.mem x.kept).fr.xs.w) rfl⟩
  gen _ := rfl
  walk _ := rfl

variable [HostOf CODE RO]

theorem rangeBig_of (nd : Nat) (h : (rangeNK (KView.withEnv (wholeKView M L)) (wmW M L) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_c")) :
    (asksRangeNK (KView.withEnv (wholeKView M L)) (wmW M L) nd).Meets 0 (Kraken.Labels.label! "asks_range_big") := by
  obtain ⟨_, p⟩ := AsksSupply.at_rangeBig
  exact count_Q (wholeStk M L) (jump_range_big p) stay_range (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h) (by decide) h

theorem rangeSh_of (nd : Nat) (h : (rangeShK (KView.withEnv (wholeKView M L)) (wmW M L) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_c")) :
    (asksRangeShK (KView.withEnv (wholeKView M L)) (wmW M L) nd).Meets 0 (Kraken.Labels.label! "asks_range_big") := by
  obtain ⟨_, p⟩ := AsksSupply.at_rangeBig
  exact count_Sh (wholeStk M L) (wmW_cnt M L) (jump_range_big p) (by decide) h

theorem lrK_of (nd : Nat) (h : (lrK ConLecheX86.Link.Head.LvS ConLecheX86.F2.Prove.F7.InstLr.lrH (KView.withEnv (wholeKView M L)) nd).Meets 0 (Kraken.Labels.label! "inst_lr")) :
    (lrK ConLecheX86.Link.Head.LvS (fun fe K e hs => asks (ConLecheX86.F2.Prove.F7.InstLr.lrH fe K e hs)) (KView.withEnv (wholeKView M L)) nd).Meets 0
      (Kraken.Labels.label! "asks_inst_lr") := by
  obtain ⟨_, p⟩ := AsksSupply.at_instLr
  refine count_Q (wholeStk M L) (jump_inst_lr p) (fun σ a t t' e h => ?_) (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h) (by decide) h
  show ConLecheX86.F2.Prove.Head.LrA.regs σ.asked a t'
  unfold ConLecheX86.F2.Prove.Head.LrA.regs; rw [e]; exact h

theorem lv_of (lv : EnvV → Handle → Handle → RM Handle) (n : Nat)
    (h : ∀ k, XInfixAt ConLecheX86.F2.Prove.F7.Asks.codeWmLvB k → (lvC (KView.withEnv (wholeKView M L)) lv n).Meets 0 (Kraken.X64.Host.addrOf k)) :
    (lvC (KView.withEnv (wholeKView M L)) (fun fe t K => asks (lv fe t K)) n).Meets 0 (Kraken.Labels.label! "asks_wm_lv") := by
  obtain ⟨_, p⟩ := AsksSupply.at_wmLv
  refine count_F (wholeStk M L) (jump_wm_lv p) (fun σ a t t' e h => ?_) (fun _ _ h => h) (fun _ _ _ h => h) (by decide) (h _ (wm_lv_at p))
  show t'.regs.rdi.toBitVec.toNat = a.t ∧ t'.regs.rsi.toBitVec.toNat = a.L
  rw [e]; exact h

theorem unfold_of (nu : Nat) (h : (Whnf.udC (KView.withEnv (wholeKView M L)) nu).Meets 0 (Kraken.Labels.label! "unfold_def")) :
    (asksUnfoldC (KView.withEnv (wholeKView M L)) nu).Meets 0 (Kraken.Labels.label! "asks_unfold") := unfold_at (wholeStk M L) nu h

theorem rangeM_of (nd : Nat) (h : (instRevRangeK (KView.withEnv (wholeKView M L)) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_m")) :
    (asksRangeK (KView.withEnv (wholeKView M L)) nd).Meets 0 (Kraken.Labels.label! "asks_range_m") := rangeM_at (wholeStk M L) nd h

theorem rangeMc_of (nd : Nat) (h : (instRevRangeK (KView.withEnv (wholeKView M L)) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_m")) :
    (ConLecheX86.Hand.Prove.F7.AsksC.asksRangeMcK (KView.withEnv (wholeKView M L)) nd).Meets 0 (Kraken.Labels.label! "asks_range_mc") := rangeMc_at (wholeStk M L) nd h

theorem rangeC_of (nd : Nat) (h : (instRevRangeCK (KView.withEnv (wholeKView M L)) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_c")) :
    (asksRangeCK (KView.withEnv (wholeKView M L)) nd).Meets 0 (Kraken.Labels.label! "asks_range_c") := rangeC_at (wholeStk M L) nd h

theorem inst1_of (nd : Nat) (h : (inst1K (KView.withEnv (wholeKView M L)) nd).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (asksInst1K (KView.withEnv (wholeKView M L)) nd).Meets 0 (Kraken.Labels.label! "asks_inst1_m") := inst1_at (wholeStk M L) nd h

end ConLecheX86.F2.Compose.Supply.AsksWhole
