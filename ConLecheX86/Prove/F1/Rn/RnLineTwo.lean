import ConLecheX86.Prove.F1.Rn.RnLineC
import ConLecheX86.Prove.F1.Rn.RnLinePl
import ConLecheX86.Prove.F1.ValBase
import X86WP.Heap.Store
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model.Renum ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.PgView ConLecheX86.Prove.F1.PgLine ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1 (end_mem)

namespace ConLecheX86.Prove.F1.Rn.RnLine

variable [XHost]

omit [XHost] in
/-- A projection's code. -/
theorem code14 {pl : LinePayload} (h : plCode pl = 14) : ∃ n i s, pl = .expr (.proj n i s) := by
  cases pl with
  | name r => cases r <;> simp [plCode] at h
  | level r => cases r <;> simp [plCode] at h
  | expr r => cases r <;> first | exact ⟨_, _, _, rfl⟩ | (simp [plCode] at h)
  | decl d => cases d <;> simp [plCode] at h
  | header => simp [plCode] at h
  | absent => simp [plCode] at h

omit [XHost] in
/-- A constant's code. -/
theorem code9 {pl : LinePayload} (h : plCode pl = 9) : ∃ n us, pl = .expr (.const n us) := by
  cases pl with
  | name r => cases r <;> simp [plCode] at h
  | level r => cases r <;> simp [plCode] at h
  | expr r => cases r <;> first | exact ⟨_, _, rfl⟩ | (simp [plCode] at h)
  | decl d => cases d <;> simp [plCode] at h
  | header => simp [plCode] at h
  | absent => simp [plCode] at h

omit [XHost] in
/-- A declaration's code. -/
theorem code17 {pl : LinePayload} (h : 17 ≤ plCode pl) (h2 : plCode pl ≤ 21) : ∃ d, pl = .decl d := by
  cases pl with
  | name r => cases r <;> simp [plCode] at h
  | level r => cases r <;> simp [plCode] at h
  | expr r => cases r <;> first | (simp [plCode] at h; done) | (simp [plCode] at h2)
  | decl d => exact ⟨d, rfl⟩
  | header => simp [plCode] at h2
  | absent => simp [plCode] at h

set_option maxHeartbeats 2000000 in
/-- Region `two`: a name, then by the kind the constant's levels, the projection's expression, or a declaration's
level parameters and expressions. -/
theorem r_two {k0 : Nat} (hk : XInfixAt code k0) (dc : Nat) (hseg : segC.Meets dc (Kraken.Labels.label! "rn_ids"))
    (x : RnArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts dc x R ra t).Region (lineC.Outcome (dc + 16) x R ra t) .two := by
  xenter hk
  obtain ⟨hcall, hkind⟩ := hpre
  obtain ⟨hsp, h14, h15, hdf, hkept, hbx⟩ := callFacts hcall
  obtain ⟨hregs, hargs, hacc, hal, hstk, hdc⟩ := hcall
  have hargs0 := hargs
  obtain ⟨hdi0, hrec, hne23, hT, hcnt⟩ := hargs0
  have hacc0 := hacc
  obtain ⟨⟨hS, hLA, hIA, hRA⟩, hTa⟩ := hacc0
  have hTlen : x.T.names.length = tabLen := hT.names.len
  have hl12 : x.wi.lr.length = 12 := hrec.len
  have e16 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 16#64 := by rw [hsp]; bv_omega
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := al16 hsp hal
  have hstk1 : StackAt dc (s.regs.rsp.toBitVec - 8#64) := by rw [e16]; exact stk16 hstk
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hstk1.ret_below
  have hbx1 : s.regs.rbx.toBitVec = s.regs.r14.toBitVec + 1280#64 := by rw [hbx, h14]
  have hW0 : WrOK (s.regs.rbx.toBitVec) (8 * 12) := by rw [hbx]; exact hS.sub 1280 96 (by omega)
  simp only [Mem]
  rw [recCells_pick _ _ false, tabCells_pick _ _ (k := 1) (by omega) (by omega), ← h14]
  xrun hk
  xcallHe hseg with (⟨1, tabOf x.T 1, segBase s.regs.r14.toBitVec x.wi false, segWords x.wi false, 2, 1⟩ : SegArgs) (frame := F)
  case hd => omega
  case hmem =>
    simp only [segC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal0
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, rfl, rfl, Nat.le_refl 1, Nat.le_of_ble_eq_true rfl, hTlen, by show 2 + 1 ≤ x.wi.lr.length; omega, by show 1 < 2 ^ 61; omega⟩
    show s.regs.rbx.toBitVec + 16#64 = s.regs.r14.toBitVec + 1280#64 + BitVec.ofNat 64 (8 * 2)
    rw [hbx1]
  case hacc =>
    show RdOK (tabAt s.regs.r14.toBitVec 1) (4 * tabLen) ∧
      WrOK (s.regs.r14.toBitVec + 1280#64 + BitVec.ofNat 64 (8 * 2)) (8 * 1)
    rw [h14]
    exact ⟨RdOK.of_wr hTa.1, (hS.sub 1280 96 (by omega)).sub (8 * 2) (8 * 1) (by omega)⟩
  case hstk => exact hstk1
  case hend => intro _ _ _ hends _; exact False.elim hends
  case hret =>
    intro s1 _
    simp only [segC, afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    obtain ⟨wi1, hwi1⟩ : ∃ w, segImg x.T x.wi false 2 1 1 = w := ⟨_, rfl⟩
    have hlr1 : segOut (tabOf x.T 1) (segWords x.wi false) 2 1 = wi1.lr := by rw [← hwi1]; rfl
    have hrw1 : Reworded x.wi wi1 := hwi1 ▸ segImg_reworded (Reworded.refl _) (by show 2 + 1 ≤ x.wi.lr.length; omega)
    have hl1 : wi1.lr.length = 12 := hrw1.lr.trans hl12
    have hword : ∀ j, j ≠ 2 → wi1.lr.getD j 0#64 = x.wi.lr.getD j 0#64 := by
      intro j hj
      refine BitVec.eq_of_toNat_eq ?_
      have h := nameWord (T := x.T) hrec j
      rw [ite_eq_right hj, hwi1] at h; exact h
    have hsb : segBase s.regs.r14.toBitVec x.wi false = s.regs.rbx.toBitVec := hbx1.symm
    rw [hlr1, hsb]
    have h0 : wi1.lr.getD 0 0#64 = x.wi.lr.getD 0 0#64 := hword 0 (by decide)
    have h3 : wi1.lr.getD 3 0#64 = x.wi.lr.getD 3 0#64 := hword 3 (by decide)
    have h4 : wi1.lr.getD 4 0#64 = x.wi.lr.getD 4 0#64 := hword 4 (by decide)
    have hkd : ∀ {c : Nat}, c < 2 ^ 64 → x.wi.lr.getD 0 0#64 = BitVec.ofNat 64 c → plCode x.pl = c := by
      intro c hc h
      have h1 : (x.wi.lr.getD 0 0#64).toNat = plCode x.pl := plAt_code_pj hrec.words
      rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at h1; exact h1.symm
    have hw1 : x.idx.isSome → wn wi1.lr 1 = idxVal x.idx := by
      intro h
      have h2 := nameWord (T := x.T) hrec 1
      rw [ite_eq_right (by decide), hwi1] at h2
      exact h2.trans (hrec.word1 h)
    have hcall1 : ∀ {st : MachineData}, st.regs.rsp = s.regs.rsp → st.regs.rbx = s.regs.rbx → st.regs.rbp = s.regs.rbp →
        st.regs.r12 = s.regs.r12 → st.regs.r13 = s.regs.r13 → st.regs.r14 = s.regs.r14 → st.regs.r15 = s.regs.r15 →
        st.df = false → Call dc x t st := by
      intro st a1 a2 a3 a4 a5 a6 a7 a8
      obtain ⟨-, rbp, r12, r13, -, -, -, -, -⟩ := hregs
      exact ⟨⟨by rw [a1, hsp], a3.trans rbp, a4.trans r12, a5.trans r13, a6.trans h14, a7.trans h15, a8,
        ⟨rfl, rfl, rfl, rfl⟩, by rw [a2, hbx]⟩, hargs, hacc, hal, hstk, hdc⟩
    have hcell1 : RecCells t.regs.r14.toBitVec wi1 =
        (s.regs.rbx.toBitVec ↦₆₄* wi1.lr) ∗ recRest s.regs.r14.toBitVec x.wi false := by
      rw [← hwi1, recCells_seg _ _ _ false, ← h14, hsb, hlr1, hwi1]
    have hcellT : TabCells t.regs.r14.toBitVec x.T = ConLecheX86.Prove.Store.pointsToWords32 (tabAt s.regs.r14.toBitVec 1)
        (tabOf x.T 1) ∗ tabRest s.regs.r14.toBitVec x.T 1 := by
      rw [h14]; exact tabCells_pick _ _ (Nat.le_refl 1) (by decide)
    xrun hk
    ·
      rename_i heq
      xcut (.last wi1 false 4 1 3)
      · obtain ⟨n, i, sf, hpl⟩ := code14 (hkd (c := 14) (by omega) (h0 ▸ heq))
        have hf := proj_facts (m := x.m) (hpl ▸ hrec) hT
        rw [hwi1, ← hpl] at hf
        refine ⟨hcall1 rfl rfl rfl rfl rfl rfl rfl rfl, ?_, trivial, trivial, trivial, trivial, trivial, ?_, hrw1, ?_, hf, ?_⟩
        · rw [hbx]; rfl
        · show 4 + 1 ≤ wi1.lr.length; omega
        · have := hkd (c := 14) (by omega) (h0 ▸ heq); omega
        · intro h
          exact ((wn_seg (by omega) 1).trans (by rw [ite_eq_right (by omega)])).trans (hw1 h)
      · simp only [Mem]
        rw [hcell1, hcellT, ← h14]
        xsep hm
    ·
      rename_i hne14 heq
      have hc := hkd (c := 9) (by omega) (h0 ▸ heq)
      obtain ⟨n, us, hpl⟩ := code9 hc
      obtain ⟨o, ho, hn, hle, hf⟩ := const_facts (m := x.m) (hpl ▸ hrec) hT
      rw [hwi1, ← hpl] at hf
      have hLAw : wi1.c.LA = x.wi.c.LA := by rw [← hwi1]; rfl
      have hn61 : us.length < 2 ^ 61 := by have := hrec.ok.1.2; omega
      xcut (.last wi1 true o us.length 2)
      · refine ⟨hcall1 rfl rfl rfl rfl rfl rfl rfl rfl, ?_, ?_, trivial, trivial, trivial, ?_, ?_, hrw1, ?_, hf, ?_⟩
        · rw [h3, ho]; show _ = wi1.c.LA.b + _; rw [hLAw]
        · rw [h4]; exact BitVec.eq_of_toNat_eq (by rw [hn, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by omega)).symm)
        · exact hn61
        · show o + us.length ≤ wi1.c.LA.W.length; rw [hLAw]; exact hle
        · omega
        · exact hw1
      · simp only [Mem]
        rw [hcell1, hcellT, ← h14]
        xsep hm
    ·
      rename_i hne14 hne9
      have hnk : ∀ {c : Nat}, c < 2 ^ 64 → (wi1.lr.getD 0 0#64 == BitVec.ofNat 64 c) = false → plCode x.pl ≠ c := by
        intro c hc h e
        have h1 : (x.wi.lr.getD 0 0#64).toNat = plCode x.pl := plAt_code_pj hrec.words
        have : wi1.lr.getD 0 0#64 = BitVec.ofNat 64 c := by
          rw [h0]
          exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]; exact h1.trans e)
        rw [this] at h; simp at h
      have hc17 : 17 ≤ plCode x.pl ∧ plCode x.pl ≤ 21 := by
        have := hnk (c := 14) (by omega) hne14
        have := hnk (c := 9) (by omega) hne9
        omega
      obtain ⟨d, hpl⟩ := code17 hc17.1 hc17.2
      obtain ⟨o, n, ho, hn, hle, hf⟩ := decl_facts (m := x.m) (hpl ▸ hrec) hT (by rw [← hpl]; omega)
      rw [← hpl] at hf
      have hLAw : wi1.c.LA = x.wi.c.LA := by rw [← hwi1]; rfl
      have hn61 : n < 2 ^ 61 := by have := hrec.ok.1.2; omega
      have hle1 : o + n ≤ (segWords wi1 true).length := by show o + n ≤ wi1.c.LA.W.length; rw [hLAw]; exact hle
      have hb1 : segBase s.regs.r14.toBitVec wi1 true = x.wi.c.LA.b := by show wi1.c.LA.b = _; rw [hLAw]
      have hrest : recRest s.regs.r14.toBitVec x.wi false =
          (segBase s.regs.r14.toBitVec wi1 true ↦₆₄* segWords wi1 true) ∗ (x.wi.c.IA.b ↦₆₄* x.wi.c.IA.W) ∗
            (x.wi.c.RA.b ↦₆₄* x.wi.c.RA.W) := by
        rw [hb1, show segWords wi1 true = x.wi.c.LA.W by show wi1.c.LA.W = _; rw [hLAw]]; rfl
      rw [hrest]
      xcallHe hseg with (⟨1, tabOf x.T 1, segBase s.regs.r14.toBitVec wi1 true, segWords wi1 true, o, n⟩ : SegArgs) (frame := F)
      case hd => omega
      case hmem =>
        simp only [segC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xent
      case hal => exact hal0
      case hdf => rfl
      case hargs =>
        refine ⟨?_, ?_, rfl, Nat.le_refl 1, Nat.le_of_ble_eq_true rfl, hTlen, hle1, hn61⟩
        · show wi1.lr.getD 3 0#64 = segBase s.regs.r14.toBitVec wi1 true + BitVec.ofNat 64 (8 * o)
          rw [h3, ho, hb1]
        · show (wi1.lr.getD 4 0#64).toNat = n
          rw [h4]; exact hn
      case hacc =>
        show RdOK (tabAt s.regs.r14.toBitVec 1) (4 * tabLen) ∧
          WrOK (segBase s.regs.r14.toBitVec wi1 true + BitVec.ofNat 64 (8 * o)) (8 * n)
        rw [hb1, h14]
        exact ⟨RdOK.of_wr hTa.1, hLA.sub (8 * o) (8 * n) (by omega)⟩
      case hstk => exact hstk1
      case hend => intro _ _ _ hends _; exact False.elim hends
      case hret =>
        intro s2 _
        simp only [segC, afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        obtain ⟨wi2, hwi2⟩ : ∃ w, segImg x.T wi1 true o n 1 = w := ⟨_, rfl⟩
        have hrw2 : Reworded x.wi wi2 := hwi2 ▸ segImg_reworded hrw1 hle1
        have hlr2 : wi2.lr = wi1.lr := by rw [← hwi2]; rfl
        have hf2 : ∀ c, c = (if plCode x.pl = 17 ∨ plCode x.pl = 21 then 1 else 2) →
            PlAt x.base x.L (segImg x.T wi2 false 5 c 3) (segImg x.T wi2 false 5 c 3).lr (renPl x.m x.pl) := by
          intro c hc
          have h := hf c hc
          unfold declImg at h
          rw [hwi1, hwi2] at h; exact h
        have hcell2 : RecCells t.regs.r14.toBitVec wi2 =
            (segBase s.regs.r14.toBitVec wi1 true ↦₆₄* segOut (tabOf x.T 1) (segWords wi1 true) o n) ∗
              (s.regs.rbx.toBitVec ↦₆₄* wi1.lr) ∗ (x.wi.c.IA.b ↦₆₄* x.wi.c.IA.W) ∗ (x.wi.c.RA.b ↦₆₄* x.wi.c.RA.W) := by
          rw [← hwi2, recCells_seg _ _ _ true, ← h14]
          rw [hbx1, ← hwi1]; rfl
        have hl2 : wi2.lr.length = 12 := by rw [hlr2]; exact hl1
        have hix2 : ∀ c, c ≤ 2 → x.idx.isSome → wn (segImg x.T wi2 false 5 c 3).lr 1 = idxVal x.idx := by
          intro c hc h
          refine ((wn_seg (by omega) 1).trans (by rw [ite_eq_right (by omega)])).trans ?_
          rw [hlr2]; exact hw1 h
        have hb2 : s.regs.rbx.toBitVec + 40#64 = segBase t.regs.r14.toBitVec wi2 false + 40#64 := by rw [hbx]; rfl
        have h22 : plCode x.pl ≠ 22 := by omega
        have hw12 : (segWords wi2 false).length = 12 := hl2
        xrun hk
        · rename_i heq
          have hc := hkd (c := 17) (by omega) (h0 ▸ heq)
          xcut (.last wi2 false 5 1 3)
          · exact ⟨hcall1 rfl rfl rfl rfl rfl rfl rfl rfl, hb2, trivial, trivial, trivial, trivial, trivial, by omega, hrw2, h22,
              hf2 1 (by rw [ite_eq_left (Or.inl hc)]), hix2 1 (by omega)⟩
          · simp only [Mem]
            rw [hcell2, hcellT, ← h14]
            xsep hm
        · rename_i hne heq
          have hc := hkd (c := 21) (by omega) (h0 ▸ heq)
          xcut (.last wi2 false 5 1 3)
          · exact ⟨hcall1 rfl rfl rfl rfl rfl rfl rfl rfl, hb2, trivial, trivial, trivial, trivial, trivial, by omega, hrw2, h22,
              hf2 1 (by rw [ite_eq_left (Or.inr hc)]), hix2 1 (by omega)⟩
          · simp only [Mem]
            rw [hcell2, hcellT, ← h14]
            xsep hm
        · rename_i hne1 hne2
          have hc1 := hnk (c := 17) (by omega) hne1
          have hc2 := hnk (c := 21) (by omega) hne2
          xcut (.last wi2 false 5 2 3)
          · exact ⟨hcall1 rfl rfl rfl rfl rfl rfl rfl rfl, hb2, trivial, trivial, trivial, trivial, trivial, by omega, hrw2, h22,
              hf2 2 (by rw [ite_eq_right (by omega)]), hix2 2 (by omega)⟩
          · simp only [Mem]
            rw [hcell2, hcellT, ← h14]
            xsep hm

end ConLecheX86.Prove.F1.Rn.RnLine
