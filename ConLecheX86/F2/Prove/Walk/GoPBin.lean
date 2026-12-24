import ConLecheX86.F2.Prove.Walk.GoPVar

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.Walk.GoP

namespace ConLecheX86.F2.Prove.Walk.GoP
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open ConLecheX86.F2.Prove.Walk.GoCode

variable [XHost]

omit [XHost] in
theorem bin_units {us : List (BitVec 32)} {h : Nat} {lam : Bool} {ty b : Nat}
    (hf : FieldsOK2 us h (.e (binNode lam ty b))) (hu : h + (Node.e (binNode lam ty b)).units ≤ us.length) :
    us.getD (h + 1) 0 = BitVec.ofNat 32 ty ∧ us.getD (h + 2) 0 = BitVec.ofNat 32 b ∧ h + 3 ≤ us.length := by
  cases lam
  · exact ⟨hf.1, hf.2, by simpa [binNode, Node.units, Node.small] using hu⟩
  · exact ⟨hf.1, hf.2, by simpa [binNode, Node.units, Node.small] using hu⟩

omit [XHost] in
/-- The tag byte of a header unit as the stepper leaves `cmpb $n, 0(%r15,%r,4)` (the 8-bit load at byte 0 of the
unit). -/
theorem tag8_of {us : List (BitVec 32)} {j : Nat} {v : NodeE}
    (ht : ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8 = tagOf (.e v)) :
    (us.getD j 0#32).setWidth 8 = BitVec.ofNat 8 (tagOf (.e v)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  simp only [ConLecheX86.Prove.Store.fld, hdrAt, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one] at ht
  have hl := (us.getD j 0).isLt
  have hlt : tagOf (.e v) < 256 := by cases v <;> simp [tagOf]
  rw [show (0#32 : BitVec 32) = 0 from rfl]
  rw [Nat.mod_eq_of_lt (by lia : (us.getD j 0).toNat < 2 ^ 64)] at ht
  lia

omit [XHost] in
/-- A header unit whose tag byte is 1 (`cmpb $1, 0(%r15,%r,4); je` taken) is a bound variable's. -/
theorem bin_tag_bvar {us : List (BitVec 32)} {j : Nat} {v : NodeE}
    (ht : ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8 = tagOf (.e v))
    (h : (us.getD j 0#32).setWidth 8 = 1#8) : ∃ i, v = .bvar i := by
  rw [tag8_of ht] at h
  cases v <;> first | exact ⟨_, rfl⟩ | (simp only [tagOf] at h; exact absurd h (by decide))

set_option maxHeartbeats 4000000 in
theorem r_bin {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat}
    (ih : GoBelowP V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goPC V dm dd).args x t.noMem) (hacc : (goPC V dm dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) (lam : Bool) :
    (cuts V dm dd x R ra t).Region ((goPC V dm dd).Outcome dd x R ra t) (.bin lam) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi⟩, ty, b, hv⟩ := hpre
  dsimp only [goPC, goMC] at hargs hacc
  have hxok := XOK.of_args (dd := dd) hargs
  have hy0 := MidOK.init (dm := dm) (dd := dd) hargs hacc
  obtain ⟨⟨hok, hvok, hAD, hkn, -, -, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩, hfit, hcl⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hty, hb, et, eb, hdt, hdb⟩ := bin_kids hok.wf hv hdec
  simp only [Handle] at hty hb
  have ht32 := handle_lt32 hok.wf hdt
  have hb32 := handle_lt32 hok.wf hdb
  obtain ⟨v, hv', -, hfl, hwd, -, -⟩ := node_at hok hdec
  rw [hv] at hv'
  cases hv'
  obtain ⟨hu1, -, hu3⟩ := bin_units hfl hwd
  have hdiB : s.regs.rdi.toBitVec = t.regs.rdi.toBitVec := by rw [hdi]
  have hbpB : s.regs.rbp.toBitVec = t.regs.rbp.toBitVec := by rw [hbp]
  have hspB : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hw1 : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 ty := by rw [hdiB]; exact hu1
  have hw3 : s.regs.rdi.toBitVec.toNat + 1 < x.img.us.length := by rw [hdiB]; lia
  have hlo : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = ty :=
    kid_val hw1 ht32
  have hfw : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat <
      x.img.us.length := by
    rw [hlo]; rw [hdiB] at hw3; lia
  have hdect : x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat =
      some et := by rw [hlo]; exact hdt
  have hbpL' : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbpB]; exact hbpL
  have hsa' := hsa
  rw [← h14, ← h15] at hsa'
  have hS := hsa'.state
  have hB := hsa'.arena
  have hy0' := hy0
  rw [← h14] at hy0'
  have hstk' : StackAt dd s.regs.rsp.toBitVec := by rw [hspB]; exact hstk
  have ⟨hsr, hsw⟩ := hstk'
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hspB]; exact hal
  have e8 : s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24t : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64 + 24#64 := by rw [e24, hspB]
  simp only [EntryMem, goPC_pre, StoreCells2, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15]
  obtain ⟨hfd, hfs⟩ := hcl.floor hok hdec
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat := by rw [hspB]
  xrun hk
  ·
    have hj : (s.regs.rbp.toBitVec.setWidth 16).ult ((x.img.us.getD (BitVec.setWidth 64
        (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32 >>> 16).setWidth 16) = false := by
      assumption
    have hc := cut_of_jbe hok hdect hbpL' rfl hj
    rw [hlo, hbpB] at hc
    xcut (.bin_t lam ty b (Mid.of x))
    · refine ⟨⟨e24t, hdi, hbp, h13, h14, h15, hdf, hkept⟩, hv, hy0, ?_, ?_⟩
      · show Run x ty _ x.st x.st (BitVec.setWidth 64
          (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat
        rw [hlo]; exact child_cut hc
      · rw [hlo]; exact ht32
    · simp only [FrameMem, MidCells, Mid.of, StoreCells2, WalkCellsM, WalkCells, StateCells]
      rw [e8, e16, e24, ← h12, ← hbp, ← hbx]
      xsep hm
  ·
    have hj : (s.regs.rbp.toBitVec.setWidth 16).ult ((x.img.us.getD (BitVec.setWidth 64
        (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32 >>> 16).setWidth 16) = true := by
      assumption
    have hc := nocut_of_jbe hok hdect hbpL' rfl hj
    rw [hlo, hbpB] at hc
    have h1 : (x.img.us.getD (BitVec.setWidth 64
        (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32).setWidth 8 = 1#8 := by
      assumption
    obtain ⟨vt, hvt, htt, -, -, -, -⟩ := node_at hok hdect
    obtain ⟨i, rfl⟩ := bin_tag_bvar htt h1
    rw [hlo] at hvt
    xcut (.bin_tv lam ty b)
    · exact ⟨⟨e24t, hdi, hbp, h13, h14, h15, hdf, hkept⟩, hv, hlo, hc, i, hvt⟩
    · simp only [FrameMem, MidCells, Mid.of, StoreCells2, WalkCellsM, WalkCells, StateCells]
      rw [e8, e16, e24, ← h12, ← hbp, ← hbx]
      xsep hm
  ·
    have hj : (s.regs.rbp.toBitVec.setWidth 16).ult ((x.img.us.getD (BitVec.setWidth 64
        (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32 >>> 16).setWidth 16) = true := by
      assumption
    have hc := nocut_of_jbe hok hdect hbpL' rfl hj
    have hr32 : (s.regs.rsp.toBitVec - 24#64 - 8).toNat = s.regs.rsp.toBitVec.toNat - 32 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    xcallRe (ih (dd - 32) (by lia)) with (child x (Mid.of x) et)
    case frame =>
      exact ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R
    case room => exact dd - 8 - 8 - 8
    case hroom => lia
    case hD => lia
    case hmem =>
      simp only [goPC_pre, child, Mid.of, StoreCells2, WalkCellsM, WalkCells, StateCells, callEntry,
        MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      refine child_args hxok hy0' ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat < 2 ^ 32
        rw [hlo]; exact ht32
      · exact hdect
      · exact hbpL'
      · exact hc
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 24#64 - 8).toNat →
          (s.regs.rsp.toBitVec - 24#64 - 8).toNat + 48 + dm ≤ dd - 32 + x.lim.toNat
        rw [hr32]; lia
      · show Fit x s.regs.rbp.toBitVec.toNat et
        rw [hbpB]; exact Fit.kidS hfit hdec hv (by cases lam <;> exact Or.inl rfl) hdt
      · show ClassRoom dm (dd - 32) (s.regs.rsp.toBitVec - 24#64 - 8).toNat x.img.us
          (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat
        rw [hr32]; exact (hcl.bin_t (lam := lam) (t := ty) (b := b) hok hy0.grow hv (by lia) (by lia)).at hlo
    case hacc => exact child_acc hy0' hsa' hwT hrA
    case hstk =>
      show StackAt (dd - 32) (s.regs.rsp.toBitVec - 24#64 - 8)
      rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact StackAt.down hstk' hdd (by lia)
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
      exact Runs.done (Or.inl (exh_out (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
        (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hret =>
      intro s' _
      rw [goPC_post]
      refine wpS_open6 (fun st' img' vi' gen' ws' c' hφ => ?_)
      simp only [callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hφ
      rw [hlo] at hφ hc
      obtain ⟨hy1, hrun1, hr32', -, -⟩ := child_post hkn hy0' (c := ty) hdt hbpL' hc hφ
      rw [hbpB] at hrun1
      xrun hk
      xcut (.bin_t lam ty b ⟨st', img', vi', gen', ws', c'⟩)
      · have hrax : (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat =
            s'.regs.rax.toBitVec.toNat := by
          simp only [BitVec.toNat_setWidth]; lia
        refine ⟨⟨e24t, hdi, hbp, h13, h14, h15, rfl, Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩⟩, hv,
          by rw [← h14]; exact hy1, ?_, ?_⟩
        · rw [hrax]; exact hrun1
        · rw [hrax]; exact hr32'
      · simp only [FrameMem, MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells]
        simp only [StoreCells2, WalkCellsM, WalkCells, StateCells, child, Mid.of] at hm
        rw [e8, e16, e24, ← h12, ← hbp, ← hbx]
        xsep hm

theorem r_bin_tv {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat}
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goPC V dm dd).args x t.noMem) (hacc : (goPC V dm dd).acc x t.noMem) (lam : Bool) (ty b : Nat) :
    (cuts V dm dd x R ra t).Region ((goPC V dm dd).Outcome dd x R ra t) (.bin_tv lam ty b) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h13, h14, h15, hdf, hkept⟩, hv, hdi, hcty, i, hvi⟩ := hpre
  dsimp only [goPC, goMC] at hargs hacc
  have hy0 := MidOK.init (dm := dm) (dd := dd) hargs hacc
  obtain ⟨⟨hok, -, -, hkn, -, -, htop, -, hdec, hbpL, -⟩, hfit, hcl⟩ := hargs
  obtain ⟨hsa, -, -, hrA⟩ := hacc
  obtain ⟨-, -, et, eb, hdt, -⟩ := bin_kids hok.wf hv hdec
  have hsa' := hsa
  rw [← h14, ← h15] at hsa'
  simp only [FrameMem, MidCells, Mid.of, StoreCells2, WalkCellsM, WalkCells, StateCells]
  xstep 1
  refine var_step (y := Mid.of x) hkn htop hy0 hok.wf hvi hdt hcty hbpL
    (Fit.kidS hfit hdec hv (by cases lam <;> exact Or.inl rfl) hdt) hdi (by rw [hbp])
    (by dsimp only [Mid.of]; xent) (by xent) (by xent) hsa'.arena hsa'.state hrA (fun W C fl hW hrunW => ?_)
  have hW2 : (BitVec.setWidth 64 (BitVec.setWidth 32 W)).toNat = W.toNat := by
    simp only [BitVec.toNat_setWidth]; lia
  xrun hk
  xcut (.bin_t lam ty b (Mid.of x))
  · refine ⟨⟨hsp, hbx, hbp, h13, h14, h15, hdf, hkept⟩, hv, hy0, ?_, ?_⟩
    · rw [hW2]; exact hrunW
    · rw [hW2]; exact hW
  · simp only [FrameMem, MidCells, Mid.of, StoreCells2, WalkCellsM, WalkCells, StateCells]
    xsep hm

set_option maxHeartbeats 4000000 in
theorem r_bin_t {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat}
    (ih : GoBelowP V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goPC V dm dd).args x t.noMem) (hacc : (goPC V dm dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) (lam : Bool)
    (ty b : Nat) (y : Mid V) :
    (cuts V dm dd x R ra t).Region ((goPC V dm dd).Outcome dd x R ra t) (.bin_t lam ty b y) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h13, h14, h15, hdf, hkept⟩, hv, hy, hrun1, hdi32⟩ := hpre
  dsimp only [goPC, goMC] at hargs hacc
  have hxok := XOK.of_args (dd := dd) hargs
  obtain ⟨⟨hok, hvok, hAD, hkn, -, -, htop, -, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩, hfit, hcl⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  obtain ⟨hfd, hfs⟩ := hcl.floor hok hdec
  obtain ⟨hty, hb, et, eb, hdt, hdb⟩ := bin_kids hok.wf hv hdec
  simp only [Handle] at hty hb
  have ht32 := handle_lt32 hok.wf hdt
  have hb32 := handle_lt32 hok.wf hdb
  have hdecy := decodeE_ext hy.ext hdec
  have hdby := decodeE_ext hy.ext hdb
  obtain ⟨v, hvy, -, hfl, hwd, -, -⟩ := node_at hy.ok hdecy
  rw [hy.ext.viewE? hv] at hvy
  cases hvy
  obtain ⟨-, hu2, hu3⟩ := bin_units hfl hwd
  obtain ⟨-, -, -, et', het'⟩ := enter_spec' (by rw [args_size]; exact Nat.le_refl _) hkn hbpL hok.wf hAD hdt hrun1
  have hsay := StoreAcc2.of_grow hsa hy.grow
  have hsax := hsa
  rw [← h14, ← h15] at hsay hsax
  have hy' := hy
  rw [← h14] at hy'
  have hS := hsay.state
  have hB := hsay.arena
  have hw1 : y.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 b := by rw [hbx]; exact hu2
  have hhi : (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = b :=
    kid_val hw1 hb32
  have hw3 : s.regs.rbx.toBitVec.toNat + 2 < y.img.us.length := by rw [hbx]; lia
  have hbw : (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat <
      y.img.us.length := by
    rw [hhi]; rw [hbx] at hw3; lia
  have hdecb : y.st.decodeE (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat =
      some eb := by rw [hhi]; exact hdby
  have hbpB : s.regs.rbp.toBitVec = t.regs.rbp.toBitVec := by rw [hbp]
  have hrp : s.regs.rbp.toBitVec.toNat = t.regs.rbp.toBitVec.toNat := by rw [hbp]
  have hr12 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = s.regs.rdi.toBitVec.toNat := by
    simp only [BitVec.toNat_setWidth]; lia
  have hsp' : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hrp1 : (s.regs.rbp.toBitVec + 1#64).toNat = t.regs.rbp.toBitVec.toNat + 1 := by
    have : t.regs.rbp.toBitVec.toNat < 2 ^ 64 - 1 := by unfold satLbr at hbpL; lia
    rw [BitVec.toNat_add, hrp]; simp only [BitVec.toNat_ofNat]; lia
  have hbp1 : s.regs.rbp.toBitVec + 1#64 = t.regs.rbp.toBitVec + 1#64 := by rw [hbpB]
  simp only [FrameMem, MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells]
  xrun hk
  ·
    xend
    exact exh_out h14 h15 hdf hkept (by xdrop hm)
  ·
    have hj : ((s.regs.rbp.toBitVec + 1#64).setWidth 16).ult ((y.img.us.getD (BitVec.setWidth 64
        (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32 >>> 16).setWidth 16) = false := by
      assumption
    have hg1 : (s.regs.rbp.toBitVec + 1#64).ult 65535#64 = true := by assumption
    have hd1 : t.regs.rbp.toBitVec.toNat + 1 < satLbr := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, hrp1] at hg1; unfold satLbr; lia
    have hc := cut_of_jbe hy.ok hdecb (by rw [hrp1]; exact hd1) rfl hj
    rw [hhi, hrp1] at hc
    xcut (.bin_b lam ty b s.regs.rdi.toBitVec.toNat y)
    · refine ⟨⟨hsp, hbx, hbp1, h13, h14, h15, hdf, hkept⟩, hv, hy, ⟨y.st, hrun1, ?_⟩, hr12, hdi32, ?_,
        by rw [het']; rfl, hd1⟩
      · show Run x b _ y.st y.st (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat
        rw [hhi]; exact child_cut hc
      · rw [hhi]; exact hb32
    · simp only [FrameMem, MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    have hj : ((s.regs.rbp.toBitVec + 1#64).setWidth 16).ult ((y.img.us.getD (BitVec.setWidth 64
        (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32 >>> 16).setWidth 16) = true := by
      assumption
    have hg1 : (s.regs.rbp.toBitVec + 1#64).ult 65535#64 = true := by assumption
    have hd1 : t.regs.rbp.toBitVec.toNat + 1 < satLbr := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, hrp1] at hg1; unfold satLbr; lia
    have hc := nocut_of_jbe hy.ok hdecb (by rw [hrp1]; exact hd1) rfl hj
    rw [hhi, hrp1] at hc
    have h1 : (y.img.us.getD (BitVec.setWidth 64
        (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32).setWidth 8 = 1#8 := by
      assumption
    obtain ⟨vb, hvb, htb, -, -, -, -⟩ := node_at hy.ok hdecb
    obtain ⟨i, rfl⟩ := bin_tag_bvar htb h1
    rw [hhi] at hvb
    obtain ⟨vx, hvx, -, -, -, -, -⟩ := node_at hok hdb
    have hvx' := hy.ext.viewE? hvx
    rw [hvb] at hvx'
    cases hvx'
    have hcx : lbrCut x.st b (t.regs.rbp.toBitVec.toNat + 1) = false := by
      rw [← ConLecheX86.F2.Prove.Walk.lbrCut_ext hy.ext hdb]; exact hc
    xcut (.bin_bv lam ty b s.regs.rdi.toBitVec.toNat y)
    · exact ⟨⟨hsp, hbx, hbp1, h13, h14, h15, hdf, hkept⟩, hv, hy, hrun1, hr12, hdi32,
        by rw [het']; rfl, hd1, hhi, hcx, i, hvx⟩
    · simp only [FrameMem, MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    have hj : ((s.regs.rbp.toBitVec + 1#64).setWidth 16).ult ((y.img.us.getD (BitVec.setWidth 64
        (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32 >>> 16).setWidth 16) = true := by
      assumption
    have hg1 : (s.regs.rbp.toBitVec + 1#64).ult 65535#64 = true := by assumption
    have hd1 : t.regs.rbp.toBitVec.toNat + 1 < satLbr := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, hrp1] at hg1; unfold satLbr; lia
    have hc := nocut_of_jbe hy.ok hdecb (by rw [hrp1]; exact hd1) rfl hj
    have hr32 : (s.regs.rsp.toBitVec - 8).toNat = s.regs.rsp.toBitVec.toNat - 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    xcallRe (ih (dd - 32) (by lia)) with (child x y eb)
    case frame =>
      exact (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ R
    case room => exact dd - 8 - 8 - 8
    case hroom => lia
    case hD => lia
    case hmem =>
      simp only [goPC_pre, child, StoreCells2, WalkCellsM, WalkCells, StateCells, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => exact hdf
    case hargs =>
      refine child_args hxok hy' ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · show (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat < 2 ^ 32
        rw [hhi]; exact hb32
      · exact hdecb
      · show (s.regs.rbp.toBitVec + 1#64).toNat < satLbr
        rw [hrp1]; exact hd1
      · exact hc
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 32 + x.lim.toNat
        rw [hr32]; lia
      · show Fit x (s.regs.rbp.toBitVec + 1#64).toNat eb
        rw [hrp1]; exact Fit.kid hfit hdec hv (by cases lam <;> exact Or.inr rfl) hdb
      · show ClassRoom dm (dd - 32) (s.regs.rsp.toBitVec - 8).toNat y.img.us
          (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat
        rw [hr32]; exact (hcl.bin_b (lam := lam) (t := ty) (b := b) hok hy.grow hv (by lia) (by lia)).at hhi
    case hacc => exact child_acc hy' hsax hwT hrA
    case hstk =>
      show StackAt (dd - 32) (s.regs.rsp.toBitVec - 8)
      rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact StackAt.down hstk hdd (by lia)
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
      exact Runs.done (Or.inl (exh_out (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
        (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hret =>
      intro s' _
      rw [goPC_post]
      refine wpS_open6 (fun st' img' vi' gen' ws' c' hφ => ?_)
      simp only [callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hφ
      rw [hhi, hrp1] at hφ
      rw [hhi, hrp1] at hc
      obtain ⟨hy1, hrun2, hr32', -, hxy⟩ := child_post hkn hy' (c := b) hdby hd1 hc hφ
      xrun hk
      xcut (.bin_b lam ty b s.regs.rdi.toBitVec.toNat ⟨st', img', vi', gen', ws', c'⟩)
      · have hrax : (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat =
            s'.regs.rax.toBitVec.toNat := by
          simp only [BitVec.toNat_setWidth]; lia
        refine ⟨⟨hsp, hbx, hbp1, h13, h14, h15, rfl, Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩⟩, hv,
          by rw [← h14]; exact hy1, ⟨y.st, hrun1, ?_⟩, hr12, hdi32, ?_, ?_, hd1⟩
        · rw [hrax]; exact hrun2
        · rw [hrax]; exact hr32'
        · rw [decodeE_ext hxy het']; rfl
      · simp only [FrameMem, MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells]
        simp only [StoreCells2, WalkCellsM, WalkCells, StateCells, child] at hm
        xsep hm

theorem r_bin_bv {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat}
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goPC V dm dd).args x t.noMem) (hacc : (goPC V dm dd).acc x t.noMem) (lam : Bool) (ty b ty' : Nat) (y : Mid V) :
    (cuts V dm dd x R ra t).Region ((goPC V dm dd).Outcome dd x R ra t) (.bin_bv lam ty b ty' y) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp1, h13, h14, h15, hdf, hkept⟩, hv, hy, hrun1, hr12, ht32', hdt'', hd1, hdi, hcb,
    i, hvi⟩ := hpre
  dsimp only [goPC, goMC] at hargs hacc
  obtain ⟨⟨hok, -, -, hkn, -, -, htop, -, hdec, hbpL, -⟩, hfit, hcl⟩ := hargs
  obtain ⟨hsa, -, -, hrA⟩ := hacc
  obtain ⟨-, -, et, eb, -, hdb⟩ := bin_kids hok.wf hv hdec
  have hsa' := StoreAcc2.of_grow hsa hy.grow
  rw [← h14, ← h15] at hsa'
  have hd1' : t.regs.rbp.toBitVec.toNat + 1 < satLbr := hd1
  have hbpN : s.regs.rbp.toBitVec.toNat = t.regs.rbp.toBitVec.toNat + 1 := by
    have : t.regs.rbp.toBitVec.toNat + 1 < 2 ^ 64 := by unfold satLbr at hd1'; lia
    rw [hbp1, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; lia
  simp only [FrameMem, MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells]
  xstep 1
  refine var_step hkn htop hy hok.wf hvi hdb hcb hd1 (Fit.kid hfit hdec hv (by cases lam <;> exact Or.inr rfl) hdb) hdi hbpN
    (by xent) (by xent) (by xent) hsa'.arena hsa'.state hrA (fun W C fl hW hrunW => ?_)
  have hW2 : (BitVec.setWidth 64 (BitVec.setWidth 32 W)).toNat = W.toNat := by
    simp only [BitVec.toNat_setWidth]; lia
  xrun hk
  xcut (.bin_b lam ty b ty' y)
  · refine ⟨⟨hsp, hbx, hbp1, h13, h14, h15, hdf, hkept⟩, hv, hy, ⟨y.st, hrun1, ?_⟩, hr12, ht32', ?_, hdt'', hd1⟩
    · rw [hW2]; exact hrunW
    · rw [hW2]; exact hW
  · simp only [FrameMem, MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells]
    xsep hm

set_option maxHeartbeats 4000000 in
theorem r_bin_b {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat} (cal : CalleesM V dm)
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goPC V dm dd).args x t.noMem) (hacc : (goPC V dm dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) (lam : Bool)
    (ty b ty' : Nat) (y : Mid V) :
    (cuts V dm dd x R ra t).Region ((goPC V dm dd).Outcome dd x R ra t) (.bin_b lam ty b ty' y) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp1, h13, h14, h15, hdf, hkept⟩, hv, hy, ⟨st1, hrun1, hrun2⟩, hr12, ht32', hdi32,
    hdt'', hd1⟩ := hpre
  dsimp only [goPC, goMC] at hargs hacc
  obtain ⟨⟨hok, hvok, hAD, hkn, -, -, htop, -, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩, hfit, hcl⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  obtain ⟨hfd, hfs⟩ := hcl.floor hok hdec
  obtain ⟨hty, hb, et, eb, hdt, hdb⟩ := bin_kids hok.wf hv hdec
  simp only [Handle] at hty hb
  have hsp1 := enter_spec' (by rw [args_size]; exact Nat.le_refl _) hkn hbpL hok.wf hAD hdt hrun1
  obtain ⟨-, -, -, eb', heb'⟩ := enter_spec' (by rw [args_size]; exact Nat.le_refl _) hkn hd1 hsp1.1 hsp1.2.2.1
    (decodeE_ext hsp1.2.1 hdb) hrun2
  have hdecy := decodeE_ext hy.ext hdec
  obtain ⟨v, hvy, htag, hfl, hwd, -, -⟩ := node_at hy.ok hdecy
  rw [hy.ext.viewE? hv] at hvy
  cases hvy
  obtain ⟨-, -, hu3⟩ := bin_units hfl hwd
  have hsay := StoreAcc2.of_grow hsa hy.grow
  rw [← h14, ← h15] at hsay
  have hS := hsay.state
  have hB := hsay.arena
  have hsp' : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hrd : RdOK s.regs.rsp.toBitVec 32 := by
    have := StackOK.rd hstk hdd (j := 24) (n := 32) (by lia) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hr12' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec)).toNat = ty' := by
    simp only [BitVec.toNat_setWidth]; lia
  have hdi' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = s.regs.rdi.toBitVec.toNat := by
    simp only [BitVec.toNat_setWidth]; lia
  have hbw : s.regs.rbx.toBitVec.toNat < y.img.us.length := by
    rw [hbx]; lia
  have htag' : (y.img.us.getD s.regs.rbx.toBitVec.toNat 0#32).setWidth 8 =
      BitVec.ofNat 8 (tagOf (.e (binNode lam ty b))) := by rw [hbx]; exact tag8_of htag
  simp only [FrameMem, MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells]
  cases lam
  · simp only [binNode, Bool.false_eq_true, ite_false] at htag' hv
    xrun hk
    ·
      exfalso
      have h6 : (y.img.us.getD s.regs.rbx.toBitVec.toNat 0#32).setWidth 8 = 6#8 := by assumption
      rw [htag'] at h6
      simp [tagOf] at h6
    xcallRe cal.pi with (⟨y.st, y.img, ty', s.regs.rdi.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)
    case frame =>
      exact V.cells s.regs.r14.toBitVec y.vi ∗ WalkCellsM s.regs.r14.toBitVec x.toGoArgs y.gen y.ws y.c48 ∗
        (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ R
    case room => exact dd - 8 - 8 - 8
    case hroom => lia
    case hD => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, StoreCells2, WalkCellsM,
        WalkCells, StateCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => exact hdf
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      exact ⟨hy.ok, hdt'', by rw [heb']; rfl, hr12', hdi'⟩
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      exact hsay
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8)
      rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact StackAt.mono (StackAt.down hstk hdd (by lia)) (Nat.zero_le _) (by lia)
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨rfl, -, h14', h15', hdf', hk'⟩ := hends
      exact Runs.done (Or.inl (exh_out (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
    case hret =>
      intro s' _
      simp only [ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC]
      refine wpS_open2 (fun st' img' hφ => ?_)
      simp only [afterCall] at hφ
      obtain ⟨hmk, hok', hgr⟩ := hφ
      obtain ⟨ef', hef'⟩ := Option.isSome_iff_exists.1 hdt''
      obtain ⟨hwf', hxt, -⟩ := mkForallE2_spec hy.ok.wf hef' heb' hmk
      xrun hk
      xend
      refine ret_frame hdd (by lia) ⟨st', img', y.vi, y.gen, y.ws, y.c48⟩ hsp
        (by show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl
        ⟨rfl, rfl, rfl, h13, h14, h15⟩ (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩)
        (go_forallE_run hv hty hb hd1 hrun1 hrun2 hmk)
        (hy.step hok' (cal.keep.pi hmk hy.ok hok' hgr hy.vok) hy.vacc hgr hwf' hxt) ?_
      show m ⊨ _
      simp only [MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells]
      rw [← h14, ← h15]
      simp only [StoreCells2, WalkCellsM, WalkCells, StateCells] at hm
      xsep hm
  · simp only [binNode, ite_true] at htag' hv
    xrun hk
    xcallRe cal.lam with (⟨y.st, y.img, ty', s.regs.rdi.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)
    case frame =>
      exact V.cells s.regs.r14.toBitVec y.vi ∗ WalkCellsM s.regs.r14.toBitVec x.toGoArgs y.gen y.ws y.c48 ∗
        (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ R
    case room => exact dd - 8 - 8 - 8
    case hroom => lia
    case hD => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC, StoreCells2, WalkCellsM,
        WalkCells, StateCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => exact hdf
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      exact ⟨hy.ok, hdt'', by rw [heb']; rfl, hr12', hdi'⟩
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      exact hsay
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8)
      rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact StackAt.mono (StackAt.down hstk hdd (by lia)) (Nat.zero_le _) (by lia)
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨rfl, -, h14', h15', hdf', hk'⟩ := hends
      exact Runs.done (Or.inl (exh_out (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
    case hret =>
      intro s' _
      simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC]
      refine wpS_open2 (fun st' img' hφ => ?_)
      simp only [afterCall] at hφ
      obtain ⟨hmk, hok', hgr⟩ := hφ
      obtain ⟨ef', hef'⟩ := Option.isSome_iff_exists.1 hdt''
      obtain ⟨hwf', hxt, -⟩ := mkLam2_spec hy.ok.wf hef' heb' hmk
      xrun hk
      xend
      refine ret_frame hdd (by lia) ⟨st', img', y.vi, y.gen, y.ws, y.c48⟩ hsp
        (by show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl
        ⟨rfl, rfl, rfl, h13, h14, h15⟩ (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩)
        (go_lam_run hv hty hb hd1 hrun1 hrun2 hmk)
        (hy.step hok' (cal.keep.lam hmk hy.ok hok' hgr hy.vok) hy.vacc hgr hwf' hxt) ?_
      show m ⊨ _
      simp only [MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells]
      rw [← h14, ← h15]
      simp only [StoreCells2, WalkCellsM, WalkCells, StateCells] at hm
      xsep hm

end ConLecheX86.F2.Prove.Walk.GoP
