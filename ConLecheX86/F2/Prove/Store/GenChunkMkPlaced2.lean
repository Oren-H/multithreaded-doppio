import ConLecheX86.F2.Prove.Store.GenChunkMk2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenChunkMk.BigNat
open_if_ns ConLecheX86.Prove.Store.GenChunkMk ConLecheX86.Prove.Store ConLecheX86.Prove

open ConLecheX86.F2.Prove.Store.MkBigNat (Args mkBigNatC mkBigNatGC limCell InPlace meets_of_gc gc_true_pre gc_true_post)
open ConLecheX86.F2.Prove.Store.BigPlace (limb0 limbs_ne_unit bnUs_place place_eq)

set_option linter.unusedSectionVars false

variable [XHost]

omit [XHost] in
/-- The address of the top limb, from the arena's base: `movq`'s operand `-8(%rdi,%rsi,8)`. -/
theorem off_top {B d r : BitVec 64} {c k : Nat} (hd : d = B + BitVec.ofNat 64 c * 4#64) (hr : r.toNat = k) (h1 : 1 ≤ k)
    (h : c + 2 * k < 2 ^ 60) : (d + r * 8#64 - 8#64 - B).toNat = 4 * (c + 2 * (k - 1)) := by
  have e : d + r * 8#64 - 8#64 - B = BitVec.ofNat 64 c * 4#64 + r * 8#64 - 8#64 := by
    rw [hd]; generalize BitVec.ofNat 64 c * 4#64 = u; generalize r * 8#64 = v
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e]
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr]
  lia

omit [XHost] in
/-- The top limb, read in the arena, is not zero. -/
theorem top_place {us : List (BitVec 32)} {ls : List (BitVec 64)} {c i : Nat}
    (hls : ∀ j, j < ls.length → u64At us (c + 2 * j) = ls.getD j 0#64) (hi : i = c + 2 * (ls.length - 1))
    (h1 : 1 ≤ ls.length) (h : (u64At us i == 0#64) = false) : ls.getD (ls.length - 1) 0#64 ≠ 0#64 := by
  rw [← hls _ (by lia), ← hi]
  exact fun e => by rw [e] at h; exact absurd h (by decide)

omit [XHost] in
/-- The other way of the compare: an address that is not `40(%r8)` is not the place. -/
theorem ne_place {a B : BitVec 64} {p : Nat} (h : (a == B + BitVec.ofNat 64 p * 4#64 + 40#64) = false) :
    a ≠ B + BitVec.ofNat 64 (p + 10) * 4#64 := by
  intro e; rw [e, place_eq, beq_self_eq_true] at h; exact Bool.noConfusion h

set_option maxHeartbeats 16000000 in
theorem r_entryP {k : Nat} (hk : XInfixAt code k)
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts true x R ra t).Region ((mkBigNatGC true).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨⟨hok, hg, hp⟩, hlr, hsi⟩, hin⟩, ⟨hacc, hgacc, -⟩, hstk, hdi⟩ := hpre
  obtain ⟨hda, hroomP, hls⟩ := hin rfl
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  rw [gc_true_pre]
  delta StoreCells2 HotCellsApp2 HotCells LitCell; try dsimp only
  rw [← h14, ← h15]
  xrun hk
  · xend
    exact GenMk.exh_out (fun _ _ h => h) hsp h14 h15 hdf hkept hm
  · xend
    exact GenMk.exh_out (fun _ _ h => h) hsp h14 h15 hdf hkept hm
  have h2 : 2 ≤ s.regs.rsi.toBitVec.toNat := by
    have h := ult_false (show s.regs.rsi.toBitVec.ult 2#64 = false by assumption)
    rw [show (2#64).toNat = 2 from rfl] at h; exact h
  have h32 : s.regs.rsi.toBitVec.toNat < 2 ^ 32 := GenMk.lt32_of_shr (by assumption)
  have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
  have htopc : x.img.top ≤ x.img.limit := by rw [hok.top, hok.limit]; exact hok.wf2.top_le
  have hcap : x.img.limit ≤ 2 ^ 32 := by rw [hok.limit]; exact hok.wf2.cap_le
  have hplace := place_code (top := x.img.top) (by lia)
  have hl0 : limb0 x.img = x.img.top + x.img.top % 2 + 10 := rfl
  have hoff : (s.regs.rdi.toBitVec + s.regs.rsi.toBitVec * 8#64 - 8#64 - s.regs.r15.toBitVec).toNat =
      4 * (limb0 x.img + 2 * (x.ls.length - 1)) := off_top hda hsi (by lia) (by lia)
  have hidx : (s.regs.rdi.toBitVec + s.regs.rsi.toBitVec * 8#64 - 8#64 - s.regs.r15.toBitVec).toNat / 4 =
      limb0 x.img + 2 * (x.ls.length - 1) := by rw [hoff]; lia
  have hrdT : RdOK (s.regs.rdi.toBitVec + s.regs.rsi.toBitVec * 8#64 - 8#64) 8 :=
    RdOK.within hwB (by rw [hoff]; lia)
  xrun hk
  · xend
    exact GenMk.exh_out (fun _ _ h => h) hsp h14 h15 hdf hkept hm
  · xend
    exact GenMk.exh_out (fun _ _ h => h) hsp h14 h15 hdf hkept hm
  all_goals have hroom := room2 (by assumption) h32 htopc hcap
  all_goals have hl := top_place hls hidx (by lia) (by assumption)
  all_goals have htl : x.img.top < x.img.us.length := by lia
  all_goals have hTW : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64) (4 * (x.img.us.length - x.img.top)) := by
                  have := hwP.2.unit (i := BitVec.ofNat 64 x.img.top) (g := x.img.top) (by rw [BitVec.toNat_ofNat]; lia) hok.floor (by lia) (by lia)
                  first | exact this | (rw [h15]; exact this)
  all_goals have hTP : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 (x.img.top + x.img.top % 2) * 4#64) (4 * (x.img.us.length - (x.img.top + x.img.top % 2))) := by
                  have := hwP.2.unit (i := BitVec.ofNat 64 (x.img.top + x.img.top % 2)) (g := x.img.top + x.img.top % 2) (by rw [BitVec.toNat_ofNat]; lia)
                    (Nat.le_trans hok.floor (Nat.le_add_right _ _)) (by lia) (by lia)
                  first | exact this | (rw [h15]; exact this)
  all_goals rw [hplace]
  all_goals xrun hk
  all_goals have hP : (BitVec.ofNat 64 (x.img.top + x.img.top % 2)).toNat = x.img.top + x.img.top % 2 := (by rw [BitVec.toNat_ofNat]; lia)
  all_goals have hT : (BitVec.ofNat 64 x.img.top).toNat = x.img.top := by rw [BitVec.toNat_ofNat]; lia
  · xcut (.placed 6153#64)
    · refine ⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi,
        ⟨⟨hok, hg, hp⟩, hlr, by lia, by lia, hl, by (unfold pl; lia), Or.inl ⟨rfl, ?_⟩⟩,
        ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc⟩
      exact natRes_of_set hlr (by assumption)
    · rw [hP, hT, ofNat_add_ofNat, ofNat_toNat_eq hsi, h14, h15, hsp] at hm
      delta LoopMem StoreCells2 HotCellsApp2 HotCells LitCell limCell
      rw [show pl x = x.img.top + x.img.top % 2 from rfl, bnUs_place x.img.us 6153#64 x.ls (by lia) (by lia) hls _ (Nat.le_refl _), bnUs_zero]
      delta bnBase set64
      try dsimp only
      rw [lo_6153, hi_6153, lo_0, hi_0, lo_29, hi_29]
      xsep hm
  ·
    exact absurd hda (ne_place (by assumption))
  · xcut (.placed 7177#64)
    · refine ⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi,
        ⟨⟨hok, hg, hp⟩, hlr, by lia, by lia, hl, by (unfold pl; lia), Or.inr ⟨rfl, ?_⟩⟩,
        ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc⟩
      exact natRes_of_clear hlr (by assumption)
    · rw [hP, hT, ofNat_add_ofNat, ofNat_toNat_eq hsi, h14, h15, hsp] at hm
      delta LoopMem StoreCells2 HotCellsApp2 HotCells LitCell limCell
      rw [show pl x = x.img.top + x.img.top % 2 from rfl, bnUs_place x.img.us 7177#64 x.ls (by lia) (by lia) hls _ (Nat.le_refl _), bnUs_zero]
      delta bnBase set64
      try dsimp only
      rw [lo_7177, hi_7177, lo_0, hi_0, lo_29, hi_29]
      xsep hm
  ·
    exact absurd hda (ne_place (by assumption))

/-- **`st_mk_bignat` with the limbs in their place** meets `mkBigNatGC true`: the same value, post and ends as `mkBigNatC`,
no cells beside the store's. -/
theorem bignat_placed_meets_code {k : Nat} (hk : XInfixAt code k)
    (hgv : GenVar.genVarC.Meets 0 (Kraken.Labels.label! "st_gen_var")) :
    (mkBigNatGC true).Meets 0 (Kraken.Labels.label! "st_mk_bignat") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts true x R ra t).runs_label
    (fun | .entry => r_entryP hk x R ra t | .limbs hd i => r_limbs hk true x R ra t hd i
         | .placed hd => r_placed hk hgv true x R ra t hd)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk, rfl⟩ hmem

end ConLecheX86.F2.Prove.Store.GenChunkMk.BigNat

namespace ConLecheX86.F2.Prove.Store.GenChunkMk

variable [XHost]

end ConLecheX86.F2.Prove.Store.GenChunkMk
