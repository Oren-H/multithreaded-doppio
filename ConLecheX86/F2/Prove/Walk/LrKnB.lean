import ConLecheX86.F2.Prove.Walk.LrKid
import ConLecheX86.F2.Prove.Walk.GoMMiss

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Walk.GoM (node_at cut_of_jbe nocut_of_jbe enter_bvar_arg af_tag1 af_args_get af_arg_dec af_neg0
  three_le_unitsM)

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide} [XHost]

omit [XHost] in
/-- A register that holds a zero-extended 32-bit value. -/
private theorem lo32 {r : BitVec 64} {n : Nat} (h : r.toNat = n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = n := by
  simp only [BitVec.toNat_setWidth]; omega

omit [XHost] in
private theorem zx32 (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  simp only [BitVec.toNat_setWidth]; have := v.isLt; omega

set_option maxHeartbeats 32000000 in
/-- A child without level names, at the place `u`. -/
theorem r_kn_u {k : Nat} (hk : XInfixAt LrCode.code_inst_lr_go k) {dm dd : Nat} (cal : CalleesL V Λ dm) (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) (κ : Kd) (c : LSt V Λ)
    (hdl : ∀ {st}, Done x t st κ .u → κ.d < satLbr) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) (.kn .u κ c) := by
  obtain ⟨hP, -, -, -, -, -, -, hlim, hrsp⟩ := id G.args
  obtain ⟨hsa, hva, hwW, hrA, hla⟩ := id G.acc
  have hdd := G.dd64
  simp only [MachineData.noMem] at hrsp hsa hva hla
  obtain ⟨W, hW⟩ : ∃ W : SepProp, frameL x t ra dd κ (Site.u).depth = W := ⟨_, rfl⟩
  · xenter hk
    obtain ⟨hin, hdi, hdone, hc, hdec, hlp⟩ := hpre
    have hdl' := hdl hdone
    obtain ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hg⟩ := id hin
    have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.state
    have hwB : WrOK s.regs.r15.toBitVec (4 * c.img.us.length) := by rw [h15]; exact (hsa.of_grow hc.grow).arena
    obtain ⟨v, hv, htg, hfl, hspan⟩ := node_at hc.ok hdec
    have hc32 : κ.c < 2 ^ 32 := handle_lt32 hc.ok.wf hdec
    have hw3 : κ.c + 3 ≤ c.img.us.length := by
      have := three_le_unitsM v; omega
    have hbpl : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbp]; exact hdl'
    have hdi' : s.regs.rdi.toBitVec.toNat < c.img.us.length := by rw [hdi]; omega
    have hdecR : c.st.decodeE s.regs.rdi.toBitVec.toNat = some κ.E := by rw [hdi]; exact hdec
    rw [hW]
    simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
    rw [← h14, ← h15]
    xrun hk
    ·
      rename_i hlt
      have hcut := cut_of_jbe hc.ok hdecR hbpl rfl hlt
      rw [hdi, hbp] at hcut
      xcut (.kw .u κ c.st c κ.c)
      · exact ⟨hin, lo32 hdi hc32, hdone, Ans.self hc hdec hlp hcut⟩
      · rw [hW]
        simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        rw [← h14, ← h15]
        exact hm
    ·
      rename_i hlt _
      have hnc := nocut_of_jbe hc.ok hdecR hbpl rfl hlt
      rw [hdi, hbp] at hnc
      refine rev_at (R := R) (ra := ra) cal G .u (by xtgt) hin hdi hdl' hc hdec hlp hnc ?_ ?_ ?_
      · rw [hW]
        simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        rw [← h14, ← h15]
        exact entails_refl _
      · intro st h
        exact Runs.done (Or.inl h)
      · intro s' c' hin' hA
        xrun hk
        xcut (.kw .u κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
        · exact ⟨hin', rfl, hdone, hA⟩
        · exact hm

    ·
      rename_i hlt h1
      have hnc := nocut_of_jbe hc.ok hdecR hbpl rfl hlt
      rw [hdi, hbp] at hnc
      obtain ⟨i, hvi⟩ := af_tag1 hc.ok hdecR h1
      rw [hdi] at hvi
      rw [hv] at hvi; cases hvi
      obtain ⟨hdi0, hi16⟩ := bvar_facts hc.ok.wf hv hnc hdl'
      have hw2 : s.regs.rdi.toBitVec.toNat + 6 ≤ c.img.us.length := by
        have := hspan; simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ↓reduceIte] at this; omega
      have hw3' : s.regs.rdi.toBitVec.toNat + 2 + 1 < c.img.us.length := by omega
      have hfl' : u64At c.img.us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 i := by rw [hdi]; exact hfl
      have hrA' : RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := hrA
      have hrc : (BitVec.ofNat 64 i - s.regs.rbp.toBitVec).toNat = i - κ.d := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hbp]
        have hsl : satLbr = 65535 := rfl
        omega
      have hkn := hP.kn
      have htop := hP.top
      have hkok := hP.kok
      have hk64 : x.k < 2 ^ 64 := by have := x.top.isLt; omega
      have hkN : (BitVec.ofNat 64 x.k).toNat = x.k := by rw [BitVec.toNat_ofNat]; omega
      xrun hk
      ·
        rename_i hj
        rw [hfl'] at hj ⊢
        have hj' : i - κ.d < x.k := by
          simp only [BitVec.ult, decide_eq_true_eq, hrc, hkN] at hj; exact hj
        have hneg : (-(BitVec.ofNat 64 i - s.regs.rbp.toBitVec)).toNat = (2 ^ 64 - (i - κ.d)) % 2 ^ 64 := by
          rw [BitVec.toNat_neg, hrc]
        have hJ : (x.top + -(BitVec.ofNat 64 i - s.regs.rbp.toBitVec) * 4#64 - 4#64 -
            (x.top - BitVec.ofNat 64 (4 * x.vs.length))).toNat / 4 = x.vs.length - 1 - (i - κ.d) := by
          have := x.top.isLt
          simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hneg]
          omega
        have hjn : x.vs.length - 1 - (i - κ.d) < x.vs.length := by omega
        have hag := af_args_get x.toGoMArgs hjn
        obtain ⟨Ew, hEw⟩ : ∃ Ew, c.st.decodeE (x.vs.getD (x.vs.length - 1 - (i - κ.d)) 0#32).toNat = some Ew :=
          af_arg_dec hc.args hag
        have hwk := MkApp.kid_facts2 hc.ok (by rw [hEw]; rfl)
        have hvn : x.vs.length ≤ x.args.size := argsL x ▸ Nat.le_refl _
        xrun hk
        ·
          rename_i h0
          rw [hJ]
          have h0' : i - κ.d = 0 := af_neg0 hrc (by simpa using h0)
          xcut (.kw .u κ c.st c (x.vs.getD (x.vs.length - 1 - (i - κ.d)) 0#32).toNat)
          · exact ⟨hin, zx32 _, hdone, Ans.rev (κ := κ) hkn hc hc hdec hlp
              (enter_bvar_arg hnc hv hj' hkn hvn hag (Or.inl h0'))⟩
          · rw [hW]
            simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
            rw [← h14, ← h15]
            exact hm
        ·
          rw [hJ]
          obtain ⟨vw, hvw⟩ : ∃ vw, x.vs.getD (x.vs.length - 1 - (i - κ.d)) 0#32 = vw := ⟨_, rfl⟩
          rw [hvw] at hEw hwk hag ⊢
          have hsw : (BitVec.setWidth 64 vw).toNat = vw.toNat := zx32 vw
          have hvwL : (BitVec.setWidth 64 vw).toNat < c.img.us.length := by omega
          xrun hk
          ·
            have hjbe : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult
                (BitVec.setWidth 16 (c.img.us.getD (BitVec.setWidth 64 vw).toNat 0#32 >>> 16)) = false := by assumption
            rw [hsw] at hjbe
            have hcut1 : lbrCut c.st vw.toNat s.regs.rbp.toBitVec.toNat = true := cut_of_jbe hc.ok hEw hbpl rfl hjbe
            rw [hbp] at hcut1
            xcut (.kw .u κ c.st c vw.toNat)
            · exact ⟨hin, hsw, hdone, Ans.rev (κ := κ) hkn hc hc hdec hlp
                (enter_bvar_arg hnc hv hj' hkn hvn hag (Or.inr hcut1))⟩
            · rw [hW]
              simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
              rw [← h14, ← h15]
              exact hm
          ·
            refine rev_at (R := R) (ra := ra) cal G .u (by xtgt) hin hdi hdl' hc hdec hlp hnc ?_ ?_ ?_
            · rw [hW]
              simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
              rw [← h14, ← h15]
              exact entails_refl _
            · intro st h
              exact Runs.done (Or.inl h)
            · intro s' c' hin' hA
              xrun hk
              xcut (.kw .u κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
              · exact ⟨hin', rfl, hdone, hA⟩
              · exact hm

      ·
        refine rev_at (R := R) (ra := ra) cal G .u (by xtgt) hin hdi hdl' hc hdec hlp hnc ?_ ?_ ?_
        · rw [hW]
          simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          rw [← h14, ← h15]
          exact entails_refl _
        · intro st h
          exact Runs.done (Or.inl h)
        · intro s' c' hin' hA
          xrun hk
          xcut (.kw .u κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
          · exact ⟨hin', rfl, hdone, hA⟩
          · exact hm

set_option maxHeartbeats 32000000 in
/-- A child without level names, at the place `v`. -/
theorem r_kn_v {k : Nat} (hk : XInfixAt LrCode.code_inst_lr_go k) {dm dd : Nat} (cal : CalleesL V Λ dm) (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) (κ : Kd) (c : LSt V Λ)
    (hdl : ∀ {st}, Done x t st κ .v → κ.d < satLbr) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) (.kn .v κ c) := by
  obtain ⟨hP, -, -, -, -, -, -, hlim, hrsp⟩ := id G.args
  obtain ⟨hsa, hva, hwW, hrA, hla⟩ := id G.acc
  have hdd := G.dd64
  simp only [MachineData.noMem] at hrsp hsa hva hla
  obtain ⟨W, hW⟩ : ∃ W : SepProp, frameL x t ra dd κ (Site.v).depth = W := ⟨_, rfl⟩
  · xenter hk
    obtain ⟨hin, hdi, hdone, hc, hdec, hlp⟩ := hpre
    have hdl' := hdl hdone
    obtain ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hg⟩ := id hin
    have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.state
    have hwB : WrOK s.regs.r15.toBitVec (4 * c.img.us.length) := by rw [h15]; exact (hsa.of_grow hc.grow).arena
    obtain ⟨v, hv, htg, hfl, hspan⟩ := node_at hc.ok hdec
    have hc32 : κ.c < 2 ^ 32 := handle_lt32 hc.ok.wf hdec
    have hw3 : κ.c + 3 ≤ c.img.us.length := by
      have := three_le_unitsM v; omega
    have hbpl : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbp]; exact hdl'
    have hdi' : s.regs.rdi.toBitVec.toNat < c.img.us.length := by rw [hdi]; omega
    have hdecR : c.st.decodeE s.regs.rdi.toBitVec.toNat = some κ.E := by rw [hdi]; exact hdec
    rw [hW]
    simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
    rw [← h14, ← h15]
    xrun hk
    ·
      rename_i hlt
      have hcut := cut_of_jbe hc.ok hdecR hbpl rfl hlt
      rw [hdi, hbp] at hcut
      xcut (.kw .v κ c.st c κ.c)
      · exact ⟨hin, lo32 hdi hc32, hdone, Ans.self hc hdec hlp hcut⟩
      · rw [hW]
        simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        rw [← h14, ← h15]
        exact hm
    ·
      rename_i hlt _
      have hnc := nocut_of_jbe hc.ok hdecR hbpl rfl hlt
      rw [hdi, hbp] at hnc
      refine rev_at (R := R) (ra := ra) cal G .v (by xtgt) hin hdi hdl' hc hdec hlp hnc ?_ ?_ ?_
      · rw [hW]
        simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        rw [← h14, ← h15]
        exact entails_refl _
      · intro st h
        exact Runs.done (Or.inl h)
      · intro s' c' hin' hA
        xrun hk
        xcut (.kw .v κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
        · exact ⟨hin', rfl, hdone, hA⟩
        · exact hm

    ·
      rename_i hlt h1
      have hnc := nocut_of_jbe hc.ok hdecR hbpl rfl hlt
      rw [hdi, hbp] at hnc
      obtain ⟨i, hvi⟩ := af_tag1 hc.ok hdecR h1
      rw [hdi] at hvi
      rw [hv] at hvi; cases hvi
      obtain ⟨hdi0, hi16⟩ := bvar_facts hc.ok.wf hv hnc hdl'
      have hw2 : s.regs.rdi.toBitVec.toNat + 6 ≤ c.img.us.length := by
        have := hspan; simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ↓reduceIte] at this; omega
      have hw3' : s.regs.rdi.toBitVec.toNat + 2 + 1 < c.img.us.length := by omega
      have hfl' : u64At c.img.us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 i := by rw [hdi]; exact hfl
      have hrA' : RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := hrA
      have hrc : (BitVec.ofNat 64 i - s.regs.rbp.toBitVec).toNat = i - κ.d := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hbp]
        have hsl : satLbr = 65535 := rfl
        omega
      have hkn := hP.kn
      have htop := hP.top
      have hkok := hP.kok
      have hk64 : x.k < 2 ^ 64 := by have := x.top.isLt; omega
      have hkN : (BitVec.ofNat 64 x.k).toNat = x.k := by rw [BitVec.toNat_ofNat]; omega
      xrun hk
      ·
        rename_i hj
        rw [hfl'] at hj ⊢
        have hj' : i - κ.d < x.k := by
          simp only [BitVec.ult, decide_eq_true_eq, hrc, hkN] at hj; exact hj
        have hneg : (-(BitVec.ofNat 64 i - s.regs.rbp.toBitVec)).toNat = (2 ^ 64 - (i - κ.d)) % 2 ^ 64 := by
          rw [BitVec.toNat_neg, hrc]
        have hJ : (x.top + -(BitVec.ofNat 64 i - s.regs.rbp.toBitVec) * 4#64 - 4#64 -
            (x.top - BitVec.ofNat 64 (4 * x.vs.length))).toNat / 4 = x.vs.length - 1 - (i - κ.d) := by
          have := x.top.isLt
          simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hneg]
          omega
        have hjn : x.vs.length - 1 - (i - κ.d) < x.vs.length := by omega
        have hag := af_args_get x.toGoMArgs hjn
        obtain ⟨Ew, hEw⟩ : ∃ Ew, c.st.decodeE (x.vs.getD (x.vs.length - 1 - (i - κ.d)) 0#32).toNat = some Ew :=
          af_arg_dec hc.args hag
        have hwk := MkApp.kid_facts2 hc.ok (by rw [hEw]; rfl)
        have hvn : x.vs.length ≤ x.args.size := argsL x ▸ Nat.le_refl _
        xrun hk
        ·
          rename_i h0
          rw [hJ]
          have h0' : i - κ.d = 0 := af_neg0 hrc (by simpa using h0)
          xcut (.kw .v κ c.st c (x.vs.getD (x.vs.length - 1 - (i - κ.d)) 0#32).toNat)
          · exact ⟨hin, zx32 _, hdone, Ans.rev (κ := κ) hkn hc hc hdec hlp
              (enter_bvar_arg hnc hv hj' hkn hvn hag (Or.inl h0'))⟩
          · rw [hW]
            simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
            rw [← h14, ← h15]
            exact hm
        ·
          rw [hJ]
          obtain ⟨vw, hvw⟩ : ∃ vw, x.vs.getD (x.vs.length - 1 - (i - κ.d)) 0#32 = vw := ⟨_, rfl⟩
          rw [hvw] at hEw hwk hag ⊢
          have hsw : (BitVec.setWidth 64 vw).toNat = vw.toNat := zx32 vw
          have hvwL : (BitVec.setWidth 64 vw).toNat < c.img.us.length := by omega
          xrun hk
          ·
            have hjbe : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult
                (BitVec.setWidth 16 (c.img.us.getD (BitVec.setWidth 64 vw).toNat 0#32 >>> 16)) = false := by assumption
            rw [hsw] at hjbe
            have hcut1 : lbrCut c.st vw.toNat s.regs.rbp.toBitVec.toNat = true := cut_of_jbe hc.ok hEw hbpl rfl hjbe
            rw [hbp] at hcut1
            xcut (.kw .v κ c.st c vw.toNat)
            · exact ⟨hin, hsw, hdone, Ans.rev (κ := κ) hkn hc hc hdec hlp
                (enter_bvar_arg hnc hv hj' hkn hvn hag (Or.inr hcut1))⟩
            · rw [hW]
              simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
              rw [← h14, ← h15]
              exact hm
          ·
            refine rev_at (R := R) (ra := ra) cal G .v (by xtgt) hin hdi hdl' hc hdec hlp hnc ?_ ?_ ?_
            · rw [hW]
              simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
              rw [← h14, ← h15]
              exact entails_refl _
            · intro st h
              exact Runs.done (Or.inl h)
            · intro s' c' hin' hA
              xrun hk
              xcut (.kw .v κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
              · exact ⟨hin', rfl, hdone, hA⟩
              · exact hm

      ·
        refine rev_at (R := R) (ra := ra) cal G .v (by xtgt) hin hdi hdl' hc hdec hlp hnc ?_ ?_ ?_
        · rw [hW]
          simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          rw [← h14, ← h15]
          exact entails_refl _
        · intro st h
          exact Runs.done (Or.inl h)
        · intro s' c' hin' hA
          xrun hk
          xcut (.kw .v κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
          · exact ⟨hin', rfl, hdone, hA⟩
          · exact hm

set_option maxHeartbeats 32000000 in
/-- A child without level names, at the place `w`. -/
theorem r_kn_w {k : Nat} (hk : XInfixAt LrCode.code_inst_lr_go k) {dm dd : Nat} (cal : CalleesL V Λ dm) (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) (κ : Kd) (c : LSt V Λ)
    (hdl : ∀ {st}, Done x t st κ .w → κ.d < satLbr) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) (.kn .w κ c) := by
  obtain ⟨hP, -, -, -, -, -, -, hlim, hrsp⟩ := id G.args
  obtain ⟨hsa, hva, hwW, hrA, hla⟩ := id G.acc
  have hdd := G.dd64
  simp only [MachineData.noMem] at hrsp hsa hva hla
  obtain ⟨W, hW⟩ : ∃ W : SepProp, frameL x t ra dd κ (Site.w).depth = W := ⟨_, rfl⟩
  · xenter hk
    obtain ⟨hin, hdi, hdone, hc, hdec, hlp⟩ := hpre
    have hdl' := hdl hdone
    obtain ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hg⟩ := id hin
    have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.state
    have hwB : WrOK s.regs.r15.toBitVec (4 * c.img.us.length) := by rw [h15]; exact (hsa.of_grow hc.grow).arena
    obtain ⟨v, hv, htg, hfl, hspan⟩ := node_at hc.ok hdec
    have hc32 : κ.c < 2 ^ 32 := handle_lt32 hc.ok.wf hdec
    have hw3 : κ.c + 3 ≤ c.img.us.length := by
      have := three_le_unitsM v; omega
    have hbpl : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbp]; exact hdl'
    have hdi' : s.regs.rdi.toBitVec.toNat < c.img.us.length := by rw [hdi]; omega
    have hdecR : c.st.decodeE s.regs.rdi.toBitVec.toNat = some κ.E := by rw [hdi]; exact hdec
    rw [hW]
    simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
    rw [← h14, ← h15]
    xrun hk
    ·
      rename_i hlt
      have hcut := cut_of_jbe hc.ok hdecR hbpl rfl hlt
      rw [hdi, hbp] at hcut
      xcut (.kw .w κ c.st c κ.c)
      · exact ⟨hin, lo32 hdi hc32, hdone, Ans.self hc hdec hlp hcut⟩
      · rw [hW]
        simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        rw [← h14, ← h15]
        exact hm
    ·
      rename_i hlt _
      have hnc := nocut_of_jbe hc.ok hdecR hbpl rfl hlt
      rw [hdi, hbp] at hnc
      refine rev_at (R := R) (ra := ra) cal G .w (by xtgt) hin hdi hdl' hc hdec hlp hnc ?_ ?_ ?_
      · rw [hW]
        simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        rw [← h14, ← h15]
        exact entails_refl _
      · intro st h
        exact Runs.done (Or.inl h)
      · intro s' c' hin' hA
        xrun hk
        xcut (.kw .w κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
        · exact ⟨hin', rfl, hdone, hA⟩
        · exact hm

    ·
      rename_i hlt h1
      have hnc := nocut_of_jbe hc.ok hdecR hbpl rfl hlt
      rw [hdi, hbp] at hnc
      obtain ⟨i, hvi⟩ := af_tag1 hc.ok hdecR h1
      rw [hdi] at hvi
      rw [hv] at hvi; cases hvi
      obtain ⟨hdi0, hi16⟩ := bvar_facts hc.ok.wf hv hnc hdl'
      have hw2 : s.regs.rdi.toBitVec.toNat + 6 ≤ c.img.us.length := by
        have := hspan; simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ↓reduceIte] at this; omega
      have hw3' : s.regs.rdi.toBitVec.toNat + 2 + 1 < c.img.us.length := by omega
      have hfl' : u64At c.img.us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 i := by rw [hdi]; exact hfl
      have hrA' : RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := hrA
      have hrc : (BitVec.ofNat 64 i - s.regs.rbp.toBitVec).toNat = i - κ.d := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hbp]
        have hsl : satLbr = 65535 := rfl
        omega
      have hkn := hP.kn
      have htop := hP.top
      have hkok := hP.kok
      have hk64 : x.k < 2 ^ 64 := by have := x.top.isLt; omega
      have hkN : (BitVec.ofNat 64 x.k).toNat = x.k := by rw [BitVec.toNat_ofNat]; omega
      xrun hk
      ·
        rename_i hj
        rw [hfl'] at hj ⊢
        have hj' : i - κ.d < x.k := by
          simp only [BitVec.ult, decide_eq_true_eq, hrc, hkN] at hj; exact hj
        have hneg : (-(BitVec.ofNat 64 i - s.regs.rbp.toBitVec)).toNat = (2 ^ 64 - (i - κ.d)) % 2 ^ 64 := by
          rw [BitVec.toNat_neg, hrc]
        have hJ : (x.top + -(BitVec.ofNat 64 i - s.regs.rbp.toBitVec) * 4#64 - 4#64 -
            (x.top - BitVec.ofNat 64 (4 * x.vs.length))).toNat / 4 = x.vs.length - 1 - (i - κ.d) := by
          have := x.top.isLt
          simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hneg]
          omega
        have hjn : x.vs.length - 1 - (i - κ.d) < x.vs.length := by omega
        have hag := af_args_get x.toGoMArgs hjn
        obtain ⟨Ew, hEw⟩ : ∃ Ew, c.st.decodeE (x.vs.getD (x.vs.length - 1 - (i - κ.d)) 0#32).toNat = some Ew :=
          af_arg_dec hc.args hag
        have hwk := MkApp.kid_facts2 hc.ok (by rw [hEw]; rfl)
        have hvn : x.vs.length ≤ x.args.size := argsL x ▸ Nat.le_refl _
        xrun hk
        ·
          rename_i h0
          rw [hJ]
          have h0' : i - κ.d = 0 := af_neg0 hrc (by simpa using h0)
          xcut (.kw .w κ c.st c (x.vs.getD (x.vs.length - 1 - (i - κ.d)) 0#32).toNat)
          · exact ⟨hin, zx32 _, hdone, Ans.rev (κ := κ) hkn hc hc hdec hlp
              (enter_bvar_arg hnc hv hj' hkn hvn hag (Or.inl h0'))⟩
          · rw [hW]
            simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
            rw [← h14, ← h15]
            exact hm
        ·
          rw [hJ]
          obtain ⟨vw, hvw⟩ : ∃ vw, x.vs.getD (x.vs.length - 1 - (i - κ.d)) 0#32 = vw := ⟨_, rfl⟩
          rw [hvw] at hEw hwk hag ⊢
          have hsw : (BitVec.setWidth 64 vw).toNat = vw.toNat := zx32 vw
          have hvwL : (BitVec.setWidth 64 vw).toNat < c.img.us.length := by omega
          xrun hk
          ·
            have hjbe : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult
                (BitVec.setWidth 16 (c.img.us.getD (BitVec.setWidth 64 vw).toNat 0#32 >>> 16)) = false := by assumption
            rw [hsw] at hjbe
            have hcut1 : lbrCut c.st vw.toNat s.regs.rbp.toBitVec.toNat = true := cut_of_jbe hc.ok hEw hbpl rfl hjbe
            rw [hbp] at hcut1
            xcut (.kw .w κ c.st c vw.toNat)
            · exact ⟨hin, hsw, hdone, Ans.rev (κ := κ) hkn hc hc hdec hlp
                (enter_bvar_arg hnc hv hj' hkn hvn hag (Or.inr hcut1))⟩
            · rw [hW]
              simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
              rw [← h14, ← h15]
              exact hm
          ·
            refine rev_at (R := R) (ra := ra) cal G .w (by xtgt) hin hdi hdl' hc hdec hlp hnc ?_ ?_ ?_
            · rw [hW]
              simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
              rw [← h14, ← h15]
              exact entails_refl _
            · intro st h
              exact Runs.done (Or.inl h)
            · intro s' c' hin' hA
              xrun hk
              xcut (.kw .w κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
              · exact ⟨hin', rfl, hdone, hA⟩
              · exact hm

      ·
        refine rev_at (R := R) (ra := ra) cal G .w (by xtgt) hin hdi hdl' hc hdec hlp hnc ?_ ?_ ?_
        · rw [hW]
          simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          rw [← h14, ← h15]
          exact entails_refl _
        · intro st h
          exact Runs.done (Or.inl h)
        · intro s' c' hin' hA
          xrun hk
          xcut (.kw .w κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
          · exact ⟨hin', rfl, hdone, hA⟩
          · exact hm

set_option maxHeartbeats 32000000 in
/-- A child without level names, at the place `x`. -/
theorem r_kn_x {k : Nat} (hk : XInfixAt LrCode.code_inst_lr_go k) {dm dd : Nat} (cal : CalleesL V Λ dm) (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) (κ : Kd) (c : LSt V Λ)
    (hdl : ∀ {st}, Done x t st κ .x → κ.d < satLbr) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) (.kn .x κ c) := by
  obtain ⟨hP, -, -, -, -, -, -, hlim, hrsp⟩ := id G.args
  obtain ⟨hsa, hva, hwW, hrA, hla⟩ := id G.acc
  have hdd := G.dd64
  simp only [MachineData.noMem] at hrsp hsa hva hla
  obtain ⟨W, hW⟩ : ∃ W : SepProp, frameL x t ra dd κ (Site.x).depth = W := ⟨_, rfl⟩
  · xenter hk
    obtain ⟨hin, hdi, hdone, hc, hdec, hlp⟩ := hpre
    have hdl' := hdl hdone
    obtain ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hg⟩ := id hin
    have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.state
    have hwB : WrOK s.regs.r15.toBitVec (4 * c.img.us.length) := by rw [h15]; exact (hsa.of_grow hc.grow).arena
    obtain ⟨v, hv, htg, hfl, hspan⟩ := node_at hc.ok hdec
    have hc32 : κ.c < 2 ^ 32 := handle_lt32 hc.ok.wf hdec
    have hw3 : κ.c + 3 ≤ c.img.us.length := by
      have := three_le_unitsM v; omega
    have hbpl : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbp]; exact hdl'
    have hdi' : s.regs.rdi.toBitVec.toNat < c.img.us.length := by rw [hdi]; omega
    have hdecR : c.st.decodeE s.regs.rdi.toBitVec.toNat = some κ.E := by rw [hdi]; exact hdec
    rw [hW]
    simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
    rw [← h14, ← h15]
    xrun hk
    ·
      rename_i hlt
      have hcut := cut_of_jbe hc.ok hdecR hbpl rfl hlt
      rw [hdi, hbp] at hcut
      xcut (.kw .x κ c.st c κ.c)
      · exact ⟨hin, lo32 hdi hc32, hdone, Ans.self hc hdec hlp hcut⟩
      · rw [hW]
        simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        rw [← h14, ← h15]
        exact hm
    ·
      rename_i hlt _
      have hnc := nocut_of_jbe hc.ok hdecR hbpl rfl hlt
      rw [hdi, hbp] at hnc
      refine rev_at (R := R) (ra := ra) cal G .x (by xtgt) hin hdi hdl' hc hdec hlp hnc ?_ ?_ ?_
      · rw [hW]
        simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        rw [← h14, ← h15]
        exact entails_refl _
      · intro st h
        exact Runs.done (Or.inl h)
      · intro s' c' hin' hA
        xrun hk
        xcut (.kw .x κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
        · exact ⟨hin', rfl, hdone, hA⟩
        · exact hm

    ·
      rename_i hlt h1
      have hnc := nocut_of_jbe hc.ok hdecR hbpl rfl hlt
      rw [hdi, hbp] at hnc
      obtain ⟨i, hvi⟩ := af_tag1 hc.ok hdecR h1
      rw [hdi] at hvi
      rw [hv] at hvi; cases hvi
      obtain ⟨hdi0, hi16⟩ := bvar_facts hc.ok.wf hv hnc hdl'
      have hw2 : s.regs.rdi.toBitVec.toNat + 6 ≤ c.img.us.length := by
        have := hspan; simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ↓reduceIte] at this; omega
      have hw3' : s.regs.rdi.toBitVec.toNat + 2 + 1 < c.img.us.length := by omega
      have hfl' : u64At c.img.us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 i := by rw [hdi]; exact hfl
      have hrA' : RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := hrA
      have hrc : (BitVec.ofNat 64 i - s.regs.rbp.toBitVec).toNat = i - κ.d := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hbp]
        have hsl : satLbr = 65535 := rfl
        omega
      have hkn := hP.kn
      have htop := hP.top
      have hkok := hP.kok
      have hk64 : x.k < 2 ^ 64 := by have := x.top.isLt; omega
      have hkN : (BitVec.ofNat 64 x.k).toNat = x.k := by rw [BitVec.toNat_ofNat]; omega
      xrun hk
      ·
        rename_i hj
        rw [hfl'] at hj ⊢
        have hj' : i - κ.d < x.k := by
          simp only [BitVec.ult, decide_eq_true_eq, hrc, hkN] at hj; exact hj
        have hneg : (-(BitVec.ofNat 64 i - s.regs.rbp.toBitVec)).toNat = (2 ^ 64 - (i - κ.d)) % 2 ^ 64 := by
          rw [BitVec.toNat_neg, hrc]
        have hJ : (x.top + -(BitVec.ofNat 64 i - s.regs.rbp.toBitVec) * 4#64 - 4#64 -
            (x.top - BitVec.ofNat 64 (4 * x.vs.length))).toNat / 4 = x.vs.length - 1 - (i - κ.d) := by
          have := x.top.isLt
          simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hneg]
          omega
        have hjn : x.vs.length - 1 - (i - κ.d) < x.vs.length := by omega
        have hag := af_args_get x.toGoMArgs hjn
        obtain ⟨Ew, hEw⟩ : ∃ Ew, c.st.decodeE (x.vs.getD (x.vs.length - 1 - (i - κ.d)) 0#32).toNat = some Ew :=
          af_arg_dec hc.args hag
        have hwk := MkApp.kid_facts2 hc.ok (by rw [hEw]; rfl)
        have hvn : x.vs.length ≤ x.args.size := argsL x ▸ Nat.le_refl _
        xrun hk
        ·
          rename_i h0
          rw [hJ]
          have h0' : i - κ.d = 0 := af_neg0 hrc (by simpa using h0)
          xcut (.kw .x κ c.st c (x.vs.getD (x.vs.length - 1 - (i - κ.d)) 0#32).toNat)
          · exact ⟨hin, zx32 _, hdone, Ans.rev (κ := κ) hkn hc hc hdec hlp
              (enter_bvar_arg hnc hv hj' hkn hvn hag (Or.inl h0'))⟩
          · rw [hW]
            simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
            rw [← h14, ← h15]
            exact hm
        ·
          rw [hJ]
          obtain ⟨vw, hvw⟩ : ∃ vw, x.vs.getD (x.vs.length - 1 - (i - κ.d)) 0#32 = vw := ⟨_, rfl⟩
          rw [hvw] at hEw hwk hag ⊢
          have hsw : (BitVec.setWidth 64 vw).toNat = vw.toNat := zx32 vw
          have hvwL : (BitVec.setWidth 64 vw).toNat < c.img.us.length := by omega
          xrun hk
          ·
            have hjbe : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult
                (BitVec.setWidth 16 (c.img.us.getD (BitVec.setWidth 64 vw).toNat 0#32 >>> 16)) = false := by assumption
            rw [hsw] at hjbe
            have hcut1 : lbrCut c.st vw.toNat s.regs.rbp.toBitVec.toNat = true := cut_of_jbe hc.ok hEw hbpl rfl hjbe
            rw [hbp] at hcut1
            xcut (.kw .x κ c.st c vw.toNat)
            · exact ⟨hin, hsw, hdone, Ans.rev (κ := κ) hkn hc hc hdec hlp
                (enter_bvar_arg hnc hv hj' hkn hvn hag (Or.inr hcut1))⟩
            · rw [hW]
              simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
              rw [← h14, ← h15]
              exact hm
          ·
            refine rev_at (R := R) (ra := ra) cal G .x (by xtgt) hin hdi hdl' hc hdec hlp hnc ?_ ?_ ?_
            · rw [hW]
              simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
              rw [← h14, ← h15]
              exact entails_refl _
            · intro st h
              exact Runs.done (Or.inl h)
            · intro s' c' hin' hA
              xrun hk
              xcut (.kw .x κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
              · exact ⟨hin', rfl, hdone, hA⟩
              · exact hm

      ·
        refine rev_at (R := R) (ra := ra) cal G .x (by xtgt) hin hdi hdl' hc hdec hlp hnc ?_ ?_ ?_
        · rw [hW]
          simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          rw [← h14, ← h15]
          exact entails_refl _
        · intro st h
          exact Runs.done (Or.inl h)
        · intro s' c' hin' hA
          xrun hk
          xcut (.kw .x κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
          · exact ⟨hin', rfl, hdone, hA⟩
          · exact hm

end ConLecheX86.F2.Prove.Walk.Lr
