import ConLecheX86.Hand.Prove.Lpu.Call
import ConLecheX86.F2.Prove.F9.LpShape
import ConLecheX86.F2.Prove.F9.LpMark
import ConLecheX86.F2.Prove.F9.LpMiss

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Lp
open ConLecheX86.Prove.F9.Lp (LpKind kid1 kid2 kid1_kind kid2_kind)
open ConLecheX86.F2.Prove.F9.Lp (Compound3 rd_live2 rd_lp2 kid1_read3 kid2_read3 k1_of_c3 k2_of_c3 MarkRest
  slot_split2 anyAbs)

namespace ConLecheX86.Hand.Prove.Lpu

open ConLecheX86.Hand.Prove.Lpu.Code

/-- The code of the three entries, block by block (`codeL` unfolded to its blocks). -/
private abbrev codeLB : Program :=
  k0 ++ k1 ++ k2 ++ k3 ++ k4 ++ k5 ++ k6 ++ k7 ++ k8 ++ k9 ++ k10 ++ k11 ++ k12 ++ k13 ++ k14 ++ k15 ++ k16 ++
    k22 ++ k23 ++ k9a ++ k9b ++ k17 ++ k18 ++ k19 ++ k20 ++ k21 ++ k21a

/-- The slot's key word address of the handle `h`, as the probe `tOff(%rbx,%rcx,8)` computes it (`rcx = uidx h`). -/
theorem slot_addr (b h : BitVec 64) : b + tOff + BitVec.ofNat 64 (16 * uslot h) = b + uidx h * 8#64 + tOff := by
  have hof : BitVec.ofNat 64 (16 * uslot h) = uidx h * 8#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [show (uidx h * 8#64).toNat = (uoff h).toNat from rfl, uoff_toNat, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := uslot_lt h; omega)
  rw [hof, BitVec.add_assoc, BitVec.add_comm tOff, ← BitVec.add_assoc]

/-- The slot's mask word address of the handle `h`, as `tOff8(%rbx,%rcx,8)` computes it. -/
theorem slot_addr8 (b h : BitVec 64) : b + tOff + BitVec.ofNat 64 (16 * uslot h) + 8#64 = b + uidx h * 8#64 + tOff8 := by
  rw [slot_addr, tOff8_eq]; exact BitVec.add_assoc _ _ _

/-- The table's slot of the handle `h` as two cells, at the addresses `tOff(%rbx,%rcx,8)` and `tOff8(%rbx,%rcx,8)`
with `rbx = b` and `rcx = uidx h`, and the rest of the table. -/
theorem slot_cells (b : BitVec 64) (ws : List (BitVec 64)) (h : BitVec 64) (hws : ws.length = tWords) :
    ((b + tOff) ↦₆₄* ws) = ((b + uidx h * 8#64 + tOff) ↦₆₄ ws.getD (2 * uslot h) 0#64) ∗
      (((b + uidx h * 8#64 + tOff8) ↦₆₄ ws.getD (2 * uslot h + 1) 0#64) ∗ MarkRest (b + tOff) ws (16 * uslot h)) := by
  have hu := uslot_words h
  have hl : 16 * uslot h / 8 + 1 < ws.length := by rw [hws]; omega
  rw [slot_split2 (b + tOff) ws (J := 16 * uslot h) (by omega) hl, slot_addr8, slot_addr,
    show 16 * uslot h / 8 = 2 * uslot h by omega]

/-- The slot's two words may be read. -/
theorem slot_rd [XHost] {b : BitVec 64} (h : BitVec 64) (hw : WrOK (b + tOff) (8 * tWords)) :
    RdOK (b + uidx h * 8#64 + tOff) 8 ∧ RdOK (b + uidx h * 8#64 + tOff8) 8 := by
  have hu := uslot_words h
  have hl := uslot_lt h
  have hTr : RdOK ((b + tOff) + BitVec.ofNat 64 (16 * uslot h)) 16 :=
    RdOK.within_wr hw (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  refine ⟨?_, ?_⟩
  · rw [← slot_addr]
    exact hTr.within (by rw [BitVec.sub_self]; decide)
  · rw [← slot_addr8]
    exact hTr.within (by rw [X86WP.bv_add_sub_cancel_left]; decide)

/-- A 12-byte node's used names: the union of its two children's. -/
theorem stepU_c3 (U : Handle → Option (List Handle)) {v : Node} (hc : ArmC3 v) :
    stepU U v = cat2 (U (kid1 v)) (U (kid2 v)) := by
  obtain ⟨hc3, hk⟩ := hc
  have e : stepU U v = uAll U (kidsU v) := by
    rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
    all_goals first | exact False.elim hc3 | rfl
  rw [e, hk, uAll, uAll_single]

/-- The key word of a hit: the slot's claim for the handle `c` (a node of the store, so not 0). -/
theorem hit_claim {st : Store} {U : Handle → Option (List Handle)} {D : List Handle} {ws : List (BitVec 64)}
    (hinv : LpInvU st U D ws) (hws : ws.length = tWords) {c : BitVec 64} (hc : c ≠ 0)
    (hkey : ws.getD (2 * uslot c) 0#64 = c) : Claim D (U c.toNat) (ws.getD (2 * uslot c + 1) 0#64) := by
  have hi : 2 * uslot c + 1 < ws.length := by rw [hws]; exact uslot_words c
  have hk : ws[2 * uslot c] = c := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hkey
    exact hkey
  have := hinv.hit hi (by rw [hk]; exact hc)
  rw [hk] at this
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact this

/-- A handle read from a 32-bit unit, of a node of the store, is not 0. -/
theorem kid_ne_zero {st : Store} (hwf : st.WF) {c : BitVec 64} {w : Node} (hw : st.node? c.toNat = some w) :
    c ≠ 0 := by
  intro h0
  have := (ConLecheX86.Prove.Store.handle_bounds hwf hw).1
  rw [h0] at this
  simp at this

variable [XHost]

set_option maxHeartbeats 1000000 in
/-- **`lpu_go_m__c3`'s region**: the first child of a 12-byte node, probed in place, then `lpu_go_m__k1`. -/
theorem r_c3 {k : Nat} (hk : XInfixAt codeL k) (x : UArgs)
    (hbm : (lpuMQ fun y _ => y.h < x.h).Meets 0 (Kraken.Labels.label! "lpu_go_m"))
    (R : SepProp) (ra : Int64) (t : MachineData) (v : Node) :
    (ucuts x R ra t).Region (lpuC.Outcome 0 x R ra t) (.c3 v) := by
  have hkG : XInfixAt codeLB k := hk
  xenter hkG
  obtain ⟨⟨hrs, hbx3, h143, h153, hbp, hdf, hkept⟩, hent, hv, hlp, harm, h12⟩ := hpre
  obtain ⟨hc3, hkids⟩ := id harm
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, hdi, hwf, har, ⟨v', hv', hkd'⟩, hspec, hinv, hdict, hwsl, hlo, hRw⟩,
    ⟨hrB, hrL, hwR, hwT, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h143]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h153]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.R := by rw [hbx3]; exact hbx
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hlo32 : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hrs]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hrs]; bv_omega
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hrs]; bv_omega
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; bv_omega
  have e3 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hrs.symm
  have hneed : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hsa.below (n := 32) (by omega)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hrs]; bv_omega] at this
    exact this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hlive := rd_live2 hwf har hv
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; omega
  have hh1 : s.regs.rbp.toBitVec.toNat + 1 < x.us.length := by rw [hbp]; simp only [Handle] at *; omega
  obtain ⟨hk1r, hk1lt⟩ := kid1_read3 hwf.toWF har hv hc3
  obtain ⟨w1, hw1, hkd1⟩ := kid1_kind hwf.toWF hv (k1_of_c3 hc3)
  have hix1 : (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 1) 0#32)).toNat = kid1 v := by
    rw [hbp, hk1r]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; simp only [Handle] at *; omega
  have hb1 : (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 1) 0#32)).toNat < x.us.length := by
    rw [hix1]; simp only [Handle] at *; omega
  have hw1' : x.st.node? (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 1) 0#32)).toNat = some w1 := by
    rw [hix1]; exact hw1
  have hrB0 := hrB
  have hrL0 := hrL
  have hwR0 := hwR
  have hwT0 := hwT
  have hmem3 : ∀ (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64)) m,
      m ⊨ UCells x D dw ws s.regs.rsp.toBitVec ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R → m ⊨ Mem3 x R ra t D dw ws := by
    intro D dw ws m hm
    simp only [Mem3]
    rw [e1, e2, e3, e0]
    xsep hm
  have hfr : ∀ s2 : MachineData, s2.regs.rsp = s.regs.rsp → s2.regs.rbx = s.regs.rbx →
      s2.regs.r14 = s.regs.r14 → s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rbp →
      s2.df = false → Fr3 x t s2 := by
    intro s2 h1 h2 h4 h5 h6 h7
    exact ⟨by rw [h1, hrs], h2.trans hbx3, h4.trans h143, h5.trans h153, by rw [h6]; exact hbp, h7, Kept.intro⟩
  simp only [Mem3, UCells, RCells]
  rw [e1, e2, e3, e0, ← h14s, ← h15s, ← hbxs]
  rw [← h15s] at hrB
  rw [← h14s] at hrL
  rw [← hbxs] at hwR hwT
  xrun hkG
  rotate_left
  · have hlp1 : x.st.hasLP (kid1 v) = false := by rw [← hix1]; exact (rd_lp2 har hw1').1 ‹_›
    xcut (.k1 v x.D x.dw x.ws)
    · refine ⟨hfr _ rfl rfl rfl rfl rfl hdf, hent, hv, hlp, harm, h12, ⟨List.prefix_refl _, hdict, hwsl, hinv⟩, ?_⟩
      rw [UsedSpec.cut hspec hw1 hkd1 hlp1]
      exact Claim.nil x.D
    · refine hmem3 _ _ _ m ?_
      simp only [UCells, RCells]
      rw [← h14s, ← h15s, ← hbxs]
      xsep hm
  · have hb := ‹(_ == _) = false›
    have hlp1 : x.st.hasLP (kid1 v) = true := by
      cases hc : x.st.hasLP (kid1 v)
      · rw [← hix1] at hc
        exact absurd ((rd_lp2 har hw1').2 hc) (by simpa using hb)
      · rfl
    rw [idx_eq32]
    generalize hcd : BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 1) 0#32) = c at hix1 hb1 hw1' ⊢
    obtain ⟨hKr, hMr⟩ := slot_rd (b := s.regs.rbx.toBitVec) c hwT
    generalize hH : uidx c = H at hKr hMr ⊢
    rw [slot_cells s.regs.rbx.toBitVec x.ws c hwsl, hH]
    xrun hkG
    · have hkey : x.ws.getD (2 * uslot c) 0#64 = c := by assumption
      xcut (.k1 v x.D x.dw x.ws)
      · refine ⟨hfr _ rfl rfl rfl rfl rfl hdf, hent, hv, hlp, harm, h12, ⟨List.prefix_refl _, hdict, hwsl, hinv⟩, ?_⟩
        have := hit_claim hinv hwsl (kid_ne_zero hwf.toWF hw1') hkey
        rw [hix1] at this
        exact this
      · refine hmem3 _ _ _ m ?_
        simp only [UCells, RCells]
        rw [← h14s, ← h15s, ← hbxs, slot_cells s.regs.rbx.toBitVec x.ws c hwsl, hH]
        xsep hm
    · refine wpS_callU (F := ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R)
        (by xtgt) hbm { x with h := kid1 v } ?_ ?_ ⟨hlp1, hH.symm, hk1lt⟩ hrB0 hrL0 hwR0 hwT0 hneed harea hal0 hdf ?_ ?_
      · simp only [UCells, RCells]
        rw [← h14s, ← h15s, ← hbxs, slot_cells s.regs.rbx.toBitVec x.ws c hwsl, hH]
        xent
      · refine ⟨?_, ?_, ?_, ?_, hwf, har, ⟨w1, hw1, hkd1⟩, hspec, hinv, hdict, hwsl, hlo, hRw⟩
        · simpa [callEntry, Reg64s.get64, Reg64s.set64] using h14s
        · simpa [callEntry, Reg64s.get64, Reg64s.set64] using h15s
        · simpa [callEntry, Reg64s.get64, Reg64s.set64] using hbxs
        · simpa [callEntry, Reg64s.get64, Reg64s.set64] using hix1
      · intro s' D' dw' ws' hpost
        obtain ⟨hpre', hdict', hwsl', hinv', hcl'⟩ := hpost
        xrun hkG
        xcut (.k1 v D' dw' ws')
        · exact ⟨hfr _ rfl rfl rfl rfl rfl rfl, hent, hv, hlp, harm, h12, ⟨hpre', hdict', hwsl', hinv'⟩, hcl'⟩
        · refine hmem3 _ _ _ m ?_
          simp only [UCells, RCells] at hm ⊢
          xsep hm
      · intro ra' a' s' hg ha hm'
        exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h143 h153 hkept, ha⟩,
          anyAbs (anyAbs (anyAbs (anyAbs hm')))⟩))

set_option maxHeartbeats 1000000 in
/-- **`lpu_go_m__k1`'s region**: the second child of a 12-byte node, probed in place, its mask OR-ed into `r13`, then
`lpu_go_m__mark`. -/
theorem r_k1 {k : Nat} (hk : XInfixAt codeL k) (x : UArgs)
    (hbm : (lpuMQ fun y _ => y.h < x.h).Meets 0 (Kraken.Labels.label! "lpu_go_m"))
    (R : SepProp) (ra : Int64) (t : MachineData) (v : Node) (D : List Handle) (dw : List (BitVec 32))
    (ws : List (BitVec 64)) :
    (ucuts x R ra t).Region (lpuC.Outcome 0 x R ra t) (.k1 v D dw ws) := by
  have hkG : XInfixAt codeLB k := hk
  xenter hkG
  obtain ⟨⟨hrs, hbx3, h143, h153, hbp, hdf, hkept⟩, hent, hv, hlp, harm, h12, hUS, hcl⟩ := hpre
  obtain ⟨hc3, hkids⟩ := id harm
  obtain ⟨hpreD, hdictD, hwslD, hinvD⟩ := id hUS
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, hdi, hwf, har, ⟨v', hv', hkd'⟩, hspec, hinv, hdict, hwsl, hlo, hRw⟩,
    ⟨hrB, hrL, hwR, hwT, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have hkd : LpKind v := (Option.some.inj (hv'.symm.trans hv)) ▸ hkd'
  have hstep : x.U x.h = cat2 (x.U (kid1 v)) (x.U (kid2 v)) := by
    rw [UsedSpec.step hspec hv hkd hlp, stepU_c3 _ harm]
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h143]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h153]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.R := by rw [hbx3]; exact hbx
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hlo32 : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hrs]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hrs]; bv_omega
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hrs]; bv_omega
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; bv_omega
  have e3 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hrs.symm
  have hneed : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hsa.below (n := 32) (by omega)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hrs]; bv_omega] at this
    exact this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hlive := rd_live2 hwf har hv
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; omega
  have hh2 : s.regs.rbp.toBitVec.toNat + 2 < x.us.length := by rw [hbp]; simp only [Handle] at *; omega
  obtain ⟨hk2r, hk2lt⟩ := kid2_read3 hwf.toWF har hv hc3
  obtain ⟨w2, hw2, hkd2⟩ := kid2_kind hwf.toWF hv (k2_of_c3 hc3)
  have hix2 : (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat = kid2 v := by
    rw [hbp, hk2r]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; simp only [Handle] at *; omega
  have hb2 : (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat < x.us.length := by
    rw [hix2]; simp only [Handle] at *; omega
  have hw2' : x.st.node? (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat = some w2 := by
    rw [hix2]; exact hw2
  have hrB0 := hrB
  have hrL0 := hrL
  have hwR0 := hwR
  have hwT0 := hwT
  have hmem3 : ∀ (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64)) m,
      m ⊨ UCells x D dw ws s.regs.rsp.toBitVec ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R → m ⊨ Mem3 x R ra t D dw ws := by
    intro D dw ws m hm
    simp only [Mem3]
    rw [e1, e2, e3, e0]
    xsep hm
  have hfr : ∀ s2 : MachineData, s2.regs.rsp = s.regs.rsp → s2.regs.rbx = s.regs.rbx →
      s2.regs.r14 = s.regs.r14 → s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rbp →
      s2.df = false → Fr3 x t s2 := by
    intro s2 h1 h2 h4 h5 h6 h7
    exact ⟨by rw [h1, hrs], h2.trans hbx3, h4.trans h143, h5.trans h153, by rw [h6]; exact hbp, h7, Kept.intro⟩
  simp only [Mem3, UCells, RCells]
  rw [e1, e2, e3, e0, ← h14s, ← h15s, ← hbxs]
  rw [← h15s] at hrB
  rw [← h14s] at hrL
  rw [← hbxs] at hwR hwT
  xrun hkG
  · have hlp2 : x.st.hasLP (kid2 v) = false := by rw [← hix2]; exact (rd_lp2 har hw2').1 ‹_›
    xcut (.mark v D dw ws)
    · refine ⟨hfr _ rfl rfl rfl rfl rfl hdf, hent, hv, h12, hUS, ?_⟩
      rw [hstep, UsedSpec.cut hspec hw2 hkd2 hlp2, cat2_nil_right]
      exact hcl
    · refine hmem3 _ _ _ m ?_
      simp only [UCells, RCells]
      rw [← h14s, ← h15s, ← hbxs]
      xsep hm
  · have hb := ‹(_ == _) = false›
    have hlp2 : x.st.hasLP (kid2 v) = true := by
      cases hc : x.st.hasLP (kid2 v)
      · rw [← hix2] at hc
        exact absurd ((rd_lp2 har hw2').2 hc) (by simpa using hb)
      · rfl
    rw [idx_eq32]
    generalize hcd : BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32) = c at hix2 hb2 hw2' ⊢
    obtain ⟨hKr, hMr⟩ := slot_rd (b := s.regs.rbx.toBitVec) c hwT
    generalize hH : uidx c = H at hKr hMr ⊢
    rw [slot_cells s.regs.rbx.toBitVec ws c hwslD, hH]
    xrun hkG
    · have hkey : ws.getD (2 * uslot c) 0#64 = c := by assumption
      xcut (.mark v D dw ws)
      · refine ⟨hfr _ rfl rfl rfl rfl rfl hdf, hent, hv, h12, hUS, ?_⟩
        have h2c := hit_claim hinvD hwslD (kid_ne_zero hwf.toWF hw2') hkey
        rw [hix2] at h2c
        rw [hstep]
        exact Claim.cat hcl h2c
      · refine hmem3 _ _ _ m ?_
        simp only [UCells, RCells]
        rw [← h14s, ← h15s, ← hbxs, slot_cells s.regs.rbx.toBitVec ws c hwslD, hH]
        xsep hm
    · refine wpS_callU (F := ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R)
        (by xtgt) hbm { x with h := kid2 v, D := D, dw := dw, ws := ws } ?_ ?_ ⟨hlp2, hH.symm, hk2lt⟩ hrB0 hrL0
        hwR0 hwT0 hneed harea hal0 hdf ?_ ?_
      · simp only [UCells, RCells]
        rw [← h14s, ← h15s, ← hbxs, slot_cells s.regs.rbx.toBitVec ws c hwslD, hH]
        xent
      · refine ⟨?_, ?_, ?_, ?_, hwf, har, ⟨w2, hw2, hkd2⟩, hspec, hinvD, hdictD, hwslD, hlo, hRw⟩
        · simpa [callEntry, Reg64s.get64, Reg64s.set64] using h14s
        · simpa [callEntry, Reg64s.get64, Reg64s.set64] using h15s
        · simpa [callEntry, Reg64s.get64, Reg64s.set64] using hbxs
        · simpa [callEntry, Reg64s.get64, Reg64s.set64] using hix2
      · intro s' D' dw' ws' hpost
        obtain ⟨hpre', hdict', hwsl', hinv', hcl'⟩ := hpost
        xrun hkG
        xcut (.mark v D' dw' ws')
        · refine ⟨hfr _ rfl rfl rfl rfl rfl rfl, hent, hv, h12, ⟨hpreD.trans hpre', hdict', hwsl', hinv'⟩, ?_⟩
          rw [hstep]
          exact Claim.cat (hcl.prefix hpre' hinv'.nodup) hcl'
        · refine hmem3 _ _ _ m ?_
          simp only [UCells, RCells] at hm ⊢
          xsep hm
      · intro ra' a' s' hg ha hm'
        exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h143 h153 hkept, ha⟩,
          anyAbs (anyAbs (anyAbs (anyAbs hm')))⟩))

end ConLecheX86.Hand.Prove.Lpu
