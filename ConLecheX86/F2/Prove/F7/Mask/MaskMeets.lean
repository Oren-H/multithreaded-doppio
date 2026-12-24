import ConLecheX86.F2.Prove.F7.Mask.MaskFacts
import ConLecheX86.F2.Prove.Head.CountsC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link ConLecheX86.Link.Head
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC

namespace ConLecheX86.F2.Prove.F7.MaskTop
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.Mask (YBelow walkM walkC walkNeed WA RowOK maskC WAt wpS_callW MaskMeets AreaSt)

variable [XHost] {W : KView} (hs : W.Stk)

section Regions

variable {nk M : Nat} {k : Nat} (hk : XInfixAt code k) (x : KArgs (KView.withEnv W) Handle) (R : SepProp) (ra : Int64) (t : MachineData) (hS : Stat nk M x t)
include hk hS

set_option maxHeartbeats 4000000 in
/-- The table's word: the answer, or the way on. -/
theorem r_entry : (cuts hs M x R ra t).Region ((maskC (KView.withEnv W) nk M).Outcome 0 x R ra t) .entry := by
  xenter hk
  have hp := hpre
  obtain ⟨hsp, hsv, hdf, hkept, h14, h15, hdi, hsi⟩ := hpre
  obtain ⟨hmk, hml, hmb⟩ := hs.krep_masks hS.rep
  have hW32 : x.a < 2 ^ 32 := hS.live.lt32 hS.rep.1.wf
  simp only [Handle] at hW32
  obtain ⟨hpl, hix⟩ := mask_place hsi hdi hW32 hS.m16
  have hret : RdOK s.regs.rsp.toBitVec 8 := by
    rw [hsp]
    have := (StackArea.guard hS.area (slack := 0) (by have := hS.area.1; lia)).1
    rwa [BitVec.sub_zero] at this
  obtain ⟨-, hwt⟩ := hs.kacc_setMasks (S := x.S) (B := x.B) (x := x.x) (ws := hs.masks x.x) rfl hS.acc
  rw [hml] at hwt
  obtain ⟨c, hc⟩ : ∃ c, c = cellAt M x := ⟨_, rfl⟩
  have hrc : RdOK c 8 := by
    rw [hc]
    refine RdOK.within_wr hwt ?_
    unfold cellAt
    generalize maskAt x.S = a
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
    clear hwt
    lia
  have hcell : ∀ F : SepProp, (KCells (KView.withEnv W) x.S x.B x.x ∗ F) =
      ((c ↦₆₄ wordAt x.σ x.a M) ∗ ((((maskAt x.S ↦₆₄* (hs.masks x.x).take (maskIx x.a M)) ∗ ((c + 8#64) ↦₆₄* (hs.masks x.x).drop (maskIx x.a M + 1))) ∗ hs.kRestM x.S x.B x.x) ∗ F)) := by
    intro F
    rw [hs.kcells_mask, ConLecheX86.F2.Prove.Head.words64_cell (maskAt x.S) (hs.masks x.x) (maskIx x.a M) (by rw [hml]; exact hix), hc]
    unfold cellAt wordAt
    rw [hmk]
    exact sep_move _ _ _ _ _
  have hto : ∀ s' : MachineData, Pre0 M x t s' → ¬ Hit x.σ x.a M → s'.regs.r9.toBitVec = cellAt M x → (s'.dmem ⊨ Mem0 x R ra s'.regs.rsp.toBitVec) →
      Runs (Kraken.Labels.label! "proj_mask__make") s' ((cuts hs M x R ra t).Tgt ((maskC (KView.withEnv W) nk M).Outcome 0 x R ra t) 5) := by
    intro s' hp' hn h9 hm
    by_cases hr : Room hs x
    · obtain ⟨ws, hl, hm'⟩ := mem_open hs hr hm
      exact Runs.done (Or.inr ⟨.makeY ws, rfl, ⟨⟨hp', hn, hr, hl, h9⟩, hm'⟩, (by decide : 4 < 5)⟩)
    · exact Runs.done (Or.inr ⟨.makeN, rfl, ⟨⟨hp', hn, hr⟩, hm⟩, (by decide : 4 < 5)⟩)
  simp only [Mem0]
  rw [sepConj_assoc (KCells (KView.withEnv W) x.S x.B x.x), hcell]
  have haddr : s.regs.r14.toBitVec + BitVec.ofNat 64 (maskIx x.a M) * 8#64 + 2850816#64 = c := by
    rw [hc, h14]
    unfold cellAt
    rw [maskAt_eq]
    exact place_add _ _ _
  xstep 8
  rw [hpl, haddr]
  have hbel : ConLecheX86.Hand.Kept.FrXs.RowBelow (wordAt x.σ x.a M) := by
    unfold wordAt
    rw [hmk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hml]; exact hix)]
    exact hmb _ (List.getElem_mem _)
  obtain ⟨w, hw⟩ : ∃ w, wordAt x.σ x.a M = w := ⟨_, rfl⟩
  have hHit : Hit x.σ x.a M ↔ w.toNat % 2 ^ 32 = x.a ∧ w.toNat / 2 ^ 59 = M := by unfold Hit; rw [hw]
  rw [hw] at hbel ⊢
  have hlo : ∀ {c' : Bool}, (BitVec.setWidth 32 w == BitVec.setWidth 32 s.regs.rdi.toBitVec) = c' → (c' = true ↔ w.toNat % 2 ^ 32 = x.a) := by
    intro c' h
    rw [← h, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi, Nat.mod_eq_of_lt hW32]
  have hM32 : (BitVec.setWidth 32 s.regs.rsi.toBitVec).toNat = M := by
    have := hS.m16
    rw [BitVec.toNat_setWidth, hsi]; lia
  have hhi : ∀ {c' : Bool}, (BitVec.setWidth 32 (w >>> 32) >>> 27 == BitVec.setWidth 32 s.regs.rsi.toBitVec) = c' → (c' = true ↔ w.toNat / 2 ^ 59 = M) := by
    intro c' h
    rw [← h, beq_iff_eq, ← BitVec.toNat_inj, five_bits, hM32]
  xrun hk
  ·
    rename_i h1
    refine exit_runs fun m' hm' => hto _ ⟨hsp, hsv, (by first | rfl | exact hdf), hkept, h14, h15, hdi, hsi⟩ (fun h => by have := (hlo h1).2 (hHit.1 h).1; cases this) hc ?_
    show m' ⊨ Mem0 x R ra s.regs.rsp.toBitVec
    simp only [Mem0]
    rw [sepConj_assoc (KCells (KView.withEnv W) x.S x.B x.x), hcell, hw]
    xsep hm'
  ·
    rename_i h1 _ h2
    refine exit_runs fun m' hm' => hto _ ⟨hsp, hsv, (by first | rfl | exact hdf), hkept, h14, h15, hdi, hsi⟩ (fun h => by have := (hhi h2).2 (hHit.1 h).2; cases this) hc ?_
    show m' ⊨ Mem0 x R ra s.regs.rsp.toBitVec
    simp only [Mem0]
    rw [sepConj_assoc (KCells (KView.withEnv W) x.S x.B x.x), hcell, hw]
    xsep hm'
  ·
    have h1 := ‹BitVec.setWidth 32 w = BitVec.setWidth 32 s.regs.rdi.toBitVec›
    have h2 := ‹BitVec.setWidth 32 (w >>> 32) >>> 27 = BitVec.setWidth 32 s.regs.rsi.toBitVec›
    have hH : Hit x.σ x.a M := hHit.2 ⟨(hlo (beq_iff_eq.mpr h1)).1 rfl, (hhi (beq_iff_eq.mpr h2)).1 rfl⟩
    have hwl := w.isLt
    refine exit_end fun m' hm' => ret0 hS hp (y := w.toNat / 2 ^ 32) (by rw [← hw]; exact m_hit hH) (by lia) (word_below hbel (hHit.1 hH).2) rfl
      (by first | rfl | exact hdf) hsv hkept ?_ ?_
    · show (w >>> 32).toNat = _
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    · show m' ⊨ Mem0 x R ra s.regs.rsp.toBitVec
      simp only [Mem0]
      rw [sepConj_assoc (KCells (KView.withEnv W) x.S x.B x.x), hcell, hw]
      xsep hm'

set_option maxHeartbeats 4000000 in
/-- No mask: seven in the number's place. -/
theorem r_none : (cuts hs M x R ra t).Region ((maskC (KView.withEnv W) nk M).Outcome 0 x R ra t) .none := by
  xenter hk
  obtain ⟨hp, hM⟩ := hpre
  have hp0 := hp
  obtain ⟨hsp, hsv, hdf, hkept, h14, h15, hdi, hsi⟩ := hp0
  have hret : RdOK s.regs.rsp.toBitVec 8 := by
    rw [hsp]
    have := (StackArea.guard hS.area (slack := 0) (by have := hS.area.1; lia)).1
    rwa [BitVec.sub_zero] at this
  simp only [Mem0]
  xrun hk
  refine exit_end fun m' hm' => ret0 hS hp hM (by unfold maskNone; decide) (yBelow_none M 0) rfl (by first | rfl | exact hdf) hsv hkept (by unfold maskNone; rfl) hm'

/-- A return behind the frame. -/
theorem r_out (hnk : 40 ≤ nk) (g : G (KView.withEnv W)) (y : Nat) : (cuts hs M x R ra t).Region ((maskC (KView.withEnv W) nk M).Outcome 0 x R ra t) (.out g y) := by
  xenter hk
  obtain ⟨⟨hrsp, hdf, hkept, hr14, hr15⟩, hD, hrax⟩ := hpre
  have hn := hS.need
  have hal := hS.al
  have hle : x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat := Nat.le_trans (Nat.add_le_add_left hnk _) hn
  have htr := t.regs.rsp.toBitVec.isLt
  obtain ⟨hsr, hsw⟩ := hS.area.guard (slack := 40) hle
  have hr40 : RdOK s.regs.rsp.toBitVec 48 := by rw [hrsp]; exact hsr
  have eT : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have eN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by rw [hrsp, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  simp only [MemF]
  xrun hk
  refine exit_end fun m' hm' => ?_
  have hm2 : m' ⊨ MemF x R ra t g emp s.regs.rsp.toBitVec := by simp only [MemF]; xsep hm'
  refine rmC.out_ret (KView.withEnv W) y g.σ g.xi g.φ (by rw [eT]; show s.regs.rsp.toBitVec + 48#64 = _; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by first | rfl | exact hdf)
    ⟨rfl, rfl, rfl, rfl, hr14, hr15⟩ hkept ⟨hD.run, ⟨hrax, hD.lt, hD.below⟩, hD.rep, hD.geom, hD.ext, hD.fuel, hD.pads⟩ ?_
  rw [eT]
  exact frame_back (by lia) (by lia) hm2

set_option maxHeartbeats 8000000 in
/-- No room for the area. -/
theorem r_makeN : (cuts hs M x R ra t).Region ((maskC (KView.withEnv W) nk M).Outcome 0 x R ra t) .makeN := by
  xenter hk
  obtain ⟨hp, hmiss, hroom⟩ := hpre
  have hp0 := hp
  obtain ⟨hsp, hsv, hdf, hkept, h14, h15, hdi, hsi⟩ := hp0
  obtain ⟨hB, hix, hcap⟩ := arena_at hS h15 hdi
  obtain ⟨hle, hend, hrm⟩ := stk_facts hs hS
  have hWr : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hS.acc.1.1
  have hA : (areaAt hs x + 16384#64).toNat = (areaAt hs x).toNat + 16384 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hback : ∀ {m' : DataMem}, (m' ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((((StoreCells2 x.B x.S x.x.img ∗ W.T.cells x.S x.x.tv ∗ ConLecheX86.Prove.Env.EnvCells x.S x.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.x.hs ∗ hs.rest x.S x.B x.x.kept) ∗ ((x.S + 680#64) ↦₆₄ (hs.stk x.x).top) ∗ ((x.S + 688#64) ↦₆₄ (hs.stk x.x).lim) ∗
      memRegion (hs.stk x.x).top ((hs.stk x.x).lim.toNat - (hs.stk x.x).top.toNat)) ∗ KnotWords x.S x.lim x.φ x.e ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) →
      (m' ⊨ Mem0 x R ra s.regs.rsp.toBitVec) := by
    intro m' h
    simp only [Mem0]
    rw [hs.kcells_eq]
    exact h
  simp only [Mem0]
  rw [hs.kcells_eq]
  simp only [KView.Stk.kRest, XStk.cells]
  simp only [StoreCells2] at hback ⊢
  rw [← h14, ← h15] at hback ⊢
  xstep 3
  ·
    rename_i h1
    xcut .none
    · exact ⟨⟨hsp, hsv, (by first | rfl | exact hdf), hkept, h14, h15, hdi, hsi⟩, m_open hmiss fun h => by have := (range_test hS hdi h1).2 h; cases this⟩
    · refine hback ?_
      xsep hm
  rename_i h1
  have h0 := (range_test hS hdi (beq_iff_eq.mpr h1)).1 rfl
  xstep 4
  · xcut .none
    · refine ⟨⟨hsp, hsv, (by first | rfl | exact hdf), hkept, h14, h15, hdi, hsi⟩, m_room hmiss h0 ?_⟩
      unfold Room at hroom
      unfold maskArea
      lia
    · refine hback ?_
      xsep hm
  exfalso
  rename_i h2
  rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, show ((hs.stk x.x).top + 16384#64).toNat = (areaAt hs x).toNat + 16384 from hA] at h2
  exact hroom (by unfold Room; lia)

set_option maxHeartbeats 16000000 in
/-- **The area is taken, the walk is asked**; its answer decides between the two ways on. -/
theorem r_makeY {np : Nat} (hnk : 304 + np ≤ nk) (hwalk : (walkC (KView.withEnv W) walkM np maskLevels).Meets 0 (Kraken.Labels.label! "proj_mask_walk")) (ws : List (BitVec 64)) :
    (cuts hs M x R ra t).Region ((maskC (KView.withEnv W) nk M).Outcome 0 x R ra t) (.makeY ws) := by
  xenter hk
  obtain ⟨hp, hmiss, hroom, hwl, h9⟩ := hpre
  have hp0 := hp
  obtain ⟨hsp, hsv, hdf, hkept, h14, h15, hdi, hsi⟩ := hp0
  obtain ⟨hB, hix, hcap⟩ := arena_at hS h15 hdi
  obtain ⟨hle, hend, hrm⟩ := stk_facts hs hS
  have hroom' := hroom
  unfold Room at hroom'
  have hWr : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hS.acc.1.1
  have hA : (areaAt hs x + 16384#64).toNat = (areaAt hs x).toNat + 16384 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  obtain ⟨hacc1, hwA⟩ : KAcc (KView.withEnv W) x.S x.B (hs.setTop x.x (areaAt hs x + 16384#64)) ∧ WrOK (areaAt hs x) 16384 :=
    hs.kacc_setTop (n := 16384) hroom' (by decide) hS.acc
  have hrA := RdOK.of_wr hwA
  have hsl : cStackSlack = 331776 := rfl
  have hn := hS.need
  have hal := hS.al
  have har := hS.area
  rw [← hsp] at hn hal har
  have hle40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have htr := s.regs.rsp.toBitVec.isLt
  obtain ⟨hsr, hsw⟩ := har.guard (slack := 40) hle40
  have eN : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hult : (hs.stk x.x).lim.ult (areaAt hs x + 16384#64) = false := by
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hA]; lia
  obtain ⟨b, hb⟩ : ∃ b, areaAt hs x = b := ⟨_, rfl⟩
  simp only [MemY, KView.Stk.kRest, StoreCells2]
  rw [← h14, ← h15, frame40 hle40]
  rw [hb] at hwA hrA hult ⊢
  xstep 3
  ·
    rename_i h1
    xcut .none
    · exact ⟨⟨hsp, hsv, (by first | rfl | exact hdf), hkept, h14, h15, hdi, hsi⟩, m_open hmiss fun h => by have := (range_test hS hdi h1).2 h; cases this⟩
    · refine mem_close hs hroom hwl ?_
      simp only [MemY, KView.Stk.kRest, StoreCells2]
      rw [← h14, ← h15, hb, frame40 hle40]
      xsep hm
  rename_i h1
  have h0 := (range_test hS hdi (beq_iff_eq.mpr h1)).1 rfl
  xstep 4
  · rename_i h2; rw [hult] at h2; cases h2
  xrun hk
  have e14 : s.regs.r14 = t.regs.r14 := hsv.2.2.2.2.1
  have e15 : s.regs.r15 = t.regs.r15 := hsv.2.2.2.2.2
  have hst := area_start (b := b) (ws := ws) hwl hS.m16
  obtain ⟨W1, hW1⟩ : ∃ W1, (((ws.set 0 40#64).set 4 (b + 16128#64)).set 1 0#64 |>.set 2 1024#64).set 3 0#64 = W1 := ⟨_, rfl⟩
  rw [hW1] at hst ⊢
  have er : x.σ.hm.room - maskArea = (hs.stk x.x).lim.toNat - (b + 16384#64).toNat := by
    rw [hrm, ← hb, hA]; unfold maskArea; lia
  obtain ⟨r, hr⟩ : ∃ r, x.σ.hm.room - maskArea = r := ⟨_, rfl⟩
  rw [hr] at er
  have hacc2 : KAcc (KView.withEnv W) x.S x.B (hs.setTop x.x (b + 16384#64)) := by rw [← hb]; exact hacc1
  have hrep1 : KRep (KView.withEnv W) x.fe (hs.setTop x.x (b + 16384#64)) (roomed x.σ r) := by
    unfold roomed
    rw [er]
    exact hs.krep_setTop (b + 16384#64) hS.rep
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 40#64 - 8#64) := by
    have := har.below (n := 48) (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  let y : KArgs (KView.withEnv W) WA :=
    { S := x.S, B := x.B, fe := x.fe, x := hs.setTop x.x (b + 16384#64), σ := roomed x.σ r, φ := x.φ, e := x.e, lo := x.lo, lim := x.lim,
      a := ⟨b, W1, M, ⟨0, [], maskSteps, false⟩, x.a, [], M⟩ }
  refine wpS_callW (KView.withEnv W) (F := ?F) (by xtgt) hwalk y ?hmem h14 h15 ?hregs hrep1 hS.top hS.slack ?hneed hacc2 ⟨hrA, hwA⟩ harea' ?hal ?hdf ?hret ?hend
  case hmem =>
    simp only [WAt, y]
    rw [hs.kcells_raised]
    simp only [KView.Stk.kRest, StoreCells2]
    rw [← h14, ← h15]
    xent
  case hregs =>
    exact ⟨hdi, hsi, rfl, hS.live, Nat.le_of_eq h0, Nat.le_refl _, .inl rfl, hst⟩
  case hneed =>
    show x.lo.toNat + walkNeed np maskLevels + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat
    unfold walkNeed maskLevels
    lia
  case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (rmC.out_end_of (KView.withEnv W) hg' ?_ ?_ ?_ (by xanyL hm')))
    · exact (entry_r14 _ _).trans e14
    · exact (entry_r15 _ _).trans e15
    · exact hkept
  case hret =>
  intro s1 bb w1 ws1 σ1 x1 φ1 hm1 hrax hends hrep2 hgeo hext hφ hpk
  have hrax' : s1.regs.rax.toBitVec = (if bb then 1#64 else 0#64) := hrax
  obtain ⟨hl1, hyes, hno⟩ := hends
  have hm1' : walkM maskLevels x.fe ⟨b, W1, M, ⟨0, [], maskSteps, false⟩, x.a, [], M⟩ (roomed x.σ r) = .ok ((bb, w1), σ1) := by
    have h := hm1
    dsimp only [y] at h
    exact h
  have hwd : Walked hs M x ⟨σ1, x1, φ1, ws1⟩ bb w1 :=
    ⟨hmiss, h0, hroom, by rw [hr, walk_eq (A := b) (ws := W1) hS.m1]; exact hm1', fun h => (hyes h).1.row.2.1, hrep2, by rw [hb]; exact hgeo, hext, hφ, hpk, hl1⟩
  have hkr : ∀ q : MachineData, q.regs.rbp.toBitVec = b → q.regs.rbx.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) →
      q.regs.r12.toBitVec = s.regs.rsi.toBitVec <<< 27 → q.regs.r13 = s.regs.r9 → KeptR hs M x q := by
    intro q q1 q2 q3 q4
    refine ⟨q1.trans hb.symm, by rw [q2]; exact zx hdi (hS.live.lt32 hS.rep.1.wf), ?_, by rw [q4]; exact h9⟩
    rw [q3]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, hsi, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have eF : ∀ {m' : DataMem} {g : G (KView.withEnv W)}, (m' ⊨ (KCells (KView.withEnv W) x.S x.B g.xi ∗ KnotWords x.S x.lim g.φ x.e ∗ (b ↦₆₄* g.ws) ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat) ∗ ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗ R)) →
      (m' ⊨ MemF x R ra t g (areaAt hs x ↦₆₄* g.ws) (s.regs.rsp.toBitVec - 40#64)) := by
    intro m' g h
    unfold MemF
    rw [show s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hb, ← hsv.1, ← hsv.2.1, ← hsv.2.2.1, ← hsv.2.2.2.1]
    xsep h
  simp only [WAt, y]
  xrun hk
  ·
    rename_i h1
    have hbb : bb = true := by
      cases bb with
      | true => rfl
      | false => rw [hrax'] at h1; exact absurd h1 (by decide)
    subst hbb
    have hA1 := (hyes rfl).1
    have hlow := low_lt (b := true) (w := w1) hS.m16 (fun _ => hA1.row.2.1)
    rw [ite_eq_left rfl] at hlow
    xcut (.keep ⟨σ1, x1, φ1, ws1⟩ true w1)
    · refine ⟨⟨by show s.regs.rsp.toBitVec - 40#64 = _; rw [hsp], by first | rfl | exact hdf, hkept, hsv.2.2.2.2.1, hsv.2.2.2.2.2⟩, hkr _ rfl rfl rfl rfl, hwd, rfl, ?_⟩
      show BitVec.setWidth 64 (BitVec.setWidth 32 (ws1.getD 1 0#64)) = _
      rw [hA1.row.1, ite_eq_left rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      lia
    · refine eF (g := ⟨σ1, x1, φ1, ws1⟩) ?_
      xsep hm
  ·
    rename_i h1 h2
    have hbb : bb = false := by
      cases bb with
      | false => rfl
      | true => rw [hrax'] at h1; exact absurd h1 (by decide)
    subst hbb
    have hw : w1.wait = true := (hno rfl).1 (beq_eq_false_iff_ne.mp h2)
    xcut (.wait ⟨σ1, x1, φ1, ws1⟩ w1)
    · exact ⟨⟨by show s.regs.rsp.toBitVec - 40#64 = _; rw [hsp], by first | rfl | exact hdf, hkept, hsv.2.2.2.2.1, hsv.2.2.2.2.2⟩, hkr _ rfl rfl rfl rfl, hwd, hw, by unfold maskNone; rfl⟩
    · refine eF (g := ⟨σ1, x1, φ1, ws1⟩) ?_
      xsep hm
  ·
    rename_i h1 h2
    have hbb : bb = false := by
      cases bb with
      | false => rfl
      | true => rw [hrax'] at h1; exact absurd h1 (by decide)
    subst hbb
    have hw : w1.wait = false := by
      cases h : w1.wait with
      | false => rfl
      | true => exact absurd h2 ((hno rfl).2 h)
    xcut (.keep ⟨σ1, x1, φ1, ws1⟩ false w1)
    · exact ⟨⟨by show s.regs.rsp.toBitVec - 40#64 = _; rw [hsp], by first | rfl | exact hdf, hkept, hsv.2.2.2.2.1, hsv.2.2.2.2.2⟩, hkr _ rfl rfl rfl rfl, hwd, by rw [hw]; rfl,
        by unfold maskNone; rfl⟩
    · refine eF (g := ⟨σ1, x1, φ1, ws1⟩) ?_
      xsep hm

set_option maxHeartbeats 8000000 in
/-- A walk that wants a kept answer: the top is put back, nothing is kept. -/
theorem r_wait (g : G (KView.withEnv W)) (w : MW) : (cuts hs M x R ra t).Region ((maskC (KView.withEnv W) nk M).Outcome 0 x R ra t) (.wait g w) := by
  xenter hk
  obtain ⟨⟨hrsp, hdf, hkept, hr14, hr15⟩, ⟨hbp, -, -, -⟩, hwd, hw, hcx⟩ := hpre
  obtain ⟨hrep2, hgeo2, hst2⟩ := lowered hs hS.rep hwd
  obtain ⟨hle, hend, hrm⟩ := stk_facts hs hS
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hr14]; exact hS.h14
  have hWr : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hS.acc.1.1
  have hroom : ¬ x.σ.hm.room < maskArea := by
    have := hwd.room
    unfold Room at this
    unfold maskArea
    lia
  have hMd := m_wait hwd.miss hwd.closed hroom hwd.run hw
  refine wk_mem (P' := (((s.regs.r14.toBitVec + 680#64) ↦₆₄ (areaAt hs x + 16384#64)) ∗ ((s.regs.r14.toBitVec + 688#64) ↦₆₄ (hs.stk x.x).lim) ∗
      hs.kRest x.S x.B g.xi ∗ memRegion (areaAt hs x) ((hs.stk x.x).lim.toNat - (areaAt hs x).toNat) ∗ KnotWords x.S x.lim g.φ x.e ∗
      memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ R ∗ ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8)) ?_ ?_
  · rw [h14]
    have h1 := raised_cells hs g hwd.len hst2 hwd.room
    refine entails_trans (?_ : _ ⊢ (KCells (KView.withEnv W) x.S x.B g.xi ∗ (areaAt hs x ↦₆₄* g.ws)) ∗ (KnotWords x.S x.lim g.φ x.e ∗
      memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ R ∗ ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8)) (entails_trans (sepConj_mono_left h1) ?_)
    · simp only [MemF]
      xent
    · xent
  xrun hk
  xcut (.out ⟨roomed g.σ (g.σ.hm.room + maskArea), hs.setTop g.xi (areaAt hs x), g.φ, g.ws⟩ maskNone)
  · refine ⟨⟨hrsp, by first | rfl | exact hdf, hkept, hr14, hr15⟩, ⟨hMd, by unfold maskNone; decide, yBelow_none M 0, hrep2, hgeo2, hwd.ext, hwd.fuel, hwd.pads⟩, ?_⟩
    show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = maskNone
    rw [hcx]
    unfold maskNone
    rfl
  · simp only [MemF]
    rw [hs.kcells_raised, hst2]
    dsimp only
    have hm2 := hm
    rw [h14, hbp] at hm2
    xsep hm2

end Regions

/-- **`proj_mask` meets its contract** where the walk meets its own. -/
theorem mask_meets {k : Nat} (hk : XInfixAt code k) {np nk : Nat} (hnk : 304 + np ≤ nk)
    (hwalk : (walkC (KView.withEnv W) walkM np maskLevels).Meets 0 (Kraken.Labels.label! "proj_mask_walk"))
    (hkeep : ∀ (M : Nat) (x : KArgs (KView.withEnv W) Handle) (R : SepProp) (ra : Int64) (t : MachineData), Stat nk M x t → ∀ (g : G (KView.withEnv W)) (b : Bool) (w : MW),
      (cuts hs M x R ra t).Region ((maskC (KView.withEnv W) nk M).Outcome 0 x R ra t) (.keep g b w)) :
    MaskMeets (KView.withEnv W) nk := by
  intro M h1 h16 x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨h14, h15, ⟨hdi, hsi, hl⟩, hrep, -, hφt, hlim, hneed⟩ := hargs
  obtain ⟨hka, -, harea⟩ := hacc
  have hS : Stat nk M x t := ⟨h14, h15, hl, hrep, hφt, hlim, hneed, hka, harea, hal, h1, h16⟩
  refine (cuts hs M x R ra t).runs_label (fun
    | .entry => r_entry hs hk x R ra t hS
    | .makeN => r_makeN hs hk x R ra t hS
    | .makeY ws => r_makeY hs hk x R ra t hS hnk hwalk ws
    | .none => r_none hs hk x R ra t hS
    | .keep g b w => hkeep M x R ra t hS g b w
    | .wait g w => r_wait hs hk x R ra t hS g w
    | .out g y => r_out hs hk x R ra t hS (by lia) g y) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, h14, h15, hdi, hsi⟩ ?_
  simp only [maskC, rmC, BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  exact hmem

end ConLecheX86.F2.Prove.F7.MaskTop
