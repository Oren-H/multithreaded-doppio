import ConLecheX86.F2.Prove.Walk.GoPUp
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.Walk.GoP

namespace ConLecheX86.F2.Prove.Walk.GoP
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open ConLecheX86.F2.Prove.Walk.GoCode

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_lett {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat}
    (ih : GoBelowP V dm dd) (x : GoPArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goPC V dm dd).args x t.noMem) (hacc : (goPC V dm dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) :
    (cuts V dm dd x R ra t).Region ((goPC V dm dd).Outcome dd x R ra t) .lett := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi⟩, ty, w, b, hv⟩ := hpre
  dsimp only [goPC, goMC, MachineData.noMem] at hargs hacc
  have hxok := XOK.of_args (dd := dd) hargs
  have hy0 := MidOK.init (dm := dm) (dd := dd) hargs hacc
  obtain ⟨⟨hok, hvok, hAD, hkn, -, -, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩, hfit, hcl, hrl⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hty, hvv, hb, et, ev, eb, hdt, hdv, hdb⟩ := let_kids hok.wf hv hdec
  simp only [Handle] at hty hvv hb
  have ht32 := handle_lt32 hok.wf hdt
  have hw32 := handle_lt32 hok.wf hdv
  obtain ⟨v, hv', -, hfl, hwd, -, -⟩ := node_at hok hdec
  rw [hv] at hv'
  cases hv'
  rw [show (Node.e (.letE ty w b)).units = 8 from rfl] at hwd
  simp only [Handle] at hwd
  obtain ⟨hu2, -⟩ := pack_units hfl.1 ht32 hw32
  have hdiB : s.regs.rdi.toBitVec = t.regs.rdi.toBitVec := by rw [hdi]
  have hspB : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hu2' : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 ty := by
    rw [hdiB]; exact hu2
  have hlo : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = ty :=
    kid_val hu2' ht32
  have hw3 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by rw [hdiB]; lia
  have hfw : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat <
      x.img.us.length := by rw [hlo]; lia
  have hdect : x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat =
      some et := by rw [hlo]; exact hdt
  have hbpL' : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbp]; exact hbpL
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
  simp only [EntryMem, goPC_pre, StoreCells2, PlainCells]
  rw [← h14, ← h15]
  obtain ⟨hfd, hfs⟩ := hcl.floor hok hdec
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat := by rw [hspB]
  xstep 5
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hB (fun hU => ?_)
  obtain ⟨rk, ak⟩ := hU.unit s.regs.rdi.toBitVec 8 2 rfl hw3
  obtain ⟨rkh, akh⟩ := hU.high (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)) hfw
  xrun hk
  ·
    have hj : (s.regs.rbp.toBitVec.setWidth 16).ult ((x.img.us.getD (BitVec.setWidth 64
        (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat 0#32 >>> 16).setWidth 16) = false := by
      assumption
    have hc := cut_of_jbe hok hdect hbpL' rfl hj
    rw [hlo, hbp] at hc
    xcut (.let_t ty w b (Mid.of x))
    · refine ⟨⟨e24t, hdi, hbp, h12, h14, h15, hdf, hkept⟩, hv, hy0, ?_, ?_⟩
      · show Run x ty _ x.st x.st (BitVec.setWidth 64
          (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat
        rw [hlo]; exact child_cut hc
      · rw [hlo]; exact ht32
    · simp only [FrameMem, MidCells, Mid.of, StoreCells2, PlainCells]
      rw [e8, e16, e24, ← h13, ← hbp, ← hbx]
      xsep hm
  ·
    have hj : (s.regs.rbp.toBitVec.setWidth 16).ult ((x.img.us.getD (BitVec.setWidth 64
        (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat 0#32 >>> 16).setWidth 16) = true := by
      assumption
    have hc := nocut_of_jbe hok hdect hbpL' rfl hj
    have hr32 : (s.regs.rsp.toBitVec - 24#64 - 8).toNat = s.regs.rsp.toBitVec.toNat - 32 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    xcallRe (ih (dd - 32) (by lia)) with (child x (Mid.of x) et)
    case frame =>
      exact ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R
    case room => exact dd - 8 - 8 - 8
    case hroom => lia
    case hD => lia
    case hmem =>
      simp only [goPC_pre, child, Mid.of, StoreCells2, PlainCells, callEntry,
        MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      refine child_args hxok hy0' ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by show s.regs.r12.toBitVec = x.top + s.regs.rbp.toBitVec * 4#64; rw [h12, hbp]; exact hrl)
      · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat < 2 ^ 32
        rw [hlo]; exact ht32
      · exact hdect
      · exact hbpL'
      · exact hc
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 24#64 - 8).toNat →
          (s.regs.rsp.toBitVec - 24#64 - 8).toNat + 48 + dm ≤ dd - 32 + x.lim.toNat
        rw [hr32]; lia
      · show Fit x s.regs.rbp.toBitVec.toNat et
        rw [hbp]; exact Fit.kidS hfit hdec hv (Or.inl rfl) hdt
      · show ClassRoom dm (dd - 32) (s.regs.rsp.toBitVec - 24#64 - 8).toNat x.img.us
          (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat
        rw [hr32]; exact (hcl.let_t hok hy0.grow hv (by lia) (by lia)).at hlo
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
      rw [hbp] at hrun1
      xrun hk
      xcut (.let_t ty w b ⟨st', img', vi', gen', ws', c'⟩)
      · have hrax : (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat =
            s'.regs.rax.toBitVec.toNat := by
          simp only [BitVec.toNat_setWidth]; lia
        refine ⟨⟨e24t, hdi, hbp, h12, h14, h15, rfl, Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩⟩, hv,
          by rw [← h14]; exact hy1, ?_, ?_⟩
        · rw [hrax]; exact hrun1
        · rw [hrax]; exact hr32'
      · simp only [FrameMem, MidCells, StoreCells2, PlainCells]
        simp only [StoreCells2, PlainCells, child, Mid.of] at hm
        rw [e8, e16, e24, ← h13, ← hbp, ← hbx]
        xsep hm

set_option maxHeartbeats 4000000 in
theorem r_let_t {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat}
    (ih : GoBelowP V dm dd) (x : GoPArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goPC V dm dd).args x t.noMem) (hacc : (goPC V dm dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) (f a b : Nat)
    (y : Mid V) :
    (cuts V dm dd x R ra t).Region ((goPC V dm dd).Outcome dd x R ra t) (.let_t f a b y) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept⟩, hv, hy, hrun1, hdi32⟩ := hpre
  dsimp only [goPC, goMC, MachineData.noMem] at hargs hacc
  have hxok := XOK.of_args (dd := dd) hargs
  obtain ⟨⟨hok, hvok, hAD, hkn, -, -, htop, -, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩, hfit, hcl, hrl⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  obtain ⟨hfd, hfs⟩ := hcl.floor hok hdec
  obtain ⟨hf, ha, hb, ef, ea, eb, hdf', hda', hdb⟩ := let_kids hok.wf hv hdec
  simp only [Handle] at hf ha hb
  have hf32 := handle_lt32 hok.wf hdf'
  have ha32 := handle_lt32 hok.wf hda'
  have hdecy := decodeE_ext hy.ext hdec
  have hday := decodeE_ext hy.ext hda'
  obtain ⟨v, hvy, -, hfl, hwd, -, -⟩ := node_at hy.ok hdecy
  rw [hy.ext.viewE? hv] at hvy
  cases hvy
  rw [show (Node.e (.letE f a b)).units = 8 from rfl] at hwd
  simp only [Handle] at hwd
  obtain ⟨-, hu3⟩ := pack_units hfl.1 hf32 ha32
  obtain ⟨-, -, -, ef', hef'⟩ := enter_spec' (by rw [args_size]; exact Nat.le_refl _) hkn hbpL hok.wf hAD hdf'
    hrun1
  have hsay := StoreAcc2.of_grow hsa hy.grow
  have hvay := hy.vacc
  have hsax := hsa
  rw [← h14, ← h15] at hsay hsax
  rw [← h14] at hvay hy
  have hS := hsay.state
  have hB := hsay.arena
  have hbxB : s.regs.rbx.toBitVec = t.regs.rdi.toBitVec := by rw [hbx]
  have hu3' : y.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32 = BitVec.ofNat 32 a := by
    rw [hbxB]; exact hu3
  have hhi : (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = a :=
    kid_val hu3' ha32
  have hw3 : s.regs.rbx.toBitVec.toNat + 3 < y.img.us.length := by rw [hbxB]; lia
  have haw : (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat <
      y.img.us.length := by rw [hhi]; lia
  have hdeca : y.st.decodeE (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat =
      some ea := by rw [hhi]; exact hday
  have hrp : s.regs.rbp.toBitVec.toNat = t.regs.rbp.toBitVec.toNat := by rw [hbp]
  have hbpL' : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hrp]; exact hbpL
  have hr12 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat =
      s.regs.rdi.toBitVec.toNat := by
    simp only [BitVec.toNat_setWidth]; lia
  have hsp' : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [FrameMem, MidCells, StoreCells2, PlainCells]
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := y.img.us) (by xent) hB (fun hU => ?_)
  obtain ⟨rk, ak⟩ := hU.unit s.regs.rbx.toBitVec 12 3 rfl hw3
  obtain ⟨rkh, akh⟩ := hU.high (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)) haw
  xrun hk
  ·
    have hj : (s.regs.rbp.toBitVec.setWidth 16).ult ((y.img.us.getD (BitVec.setWidth 64
        (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat 0#32 >>> 16).setWidth 16) = false := by
      assumption
    have hc := cut_of_jbe hy.ok hdeca hbpL' rfl hj
    rw [hhi, hrp] at hc
    xcut (.let_v f a b s.regs.rdi.toBitVec.toNat y)
    · refine ⟨⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept⟩, hv, by rw [← h14]; exact hy,
        ⟨y.st, hrun1, ?_⟩, hr12, hdi32, ?_, by rw [hef']; rfl⟩
      · show Run x a _ y.st y.st (BitVec.setWidth 64
          (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat
        rw [hhi]; exact child_cut hc
      · rw [hhi]; exact ha32
    · simp only [FrameMem, MidCells, StoreCells2, PlainCells]
      xsep hm
  ·
    have hj : (s.regs.rbp.toBitVec.setWidth 16).ult ((y.img.us.getD (BitVec.setWidth 64
        (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat 0#32 >>> 16).setWidth 16) = true := by
      assumption
    have hc := nocut_of_jbe hy.ok hdeca hbpL' rfl hj
    have hr32 : (s.regs.rsp.toBitVec - 8).toNat = s.regs.rsp.toBitVec.toNat - 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    xcallRe (ih (dd - 32) (by lia)) with (child x y ea)
    case frame =>
      exact (s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ R
    case room => exact dd - 8 - 8 - 8
    case hroom => lia
    case hD => lia
    case hmem =>
      simp only [goPC_pre, child, StoreCells2, PlainCells, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => exact hdf
    case hargs =>
      refine child_args hxok hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by show s.regs.r12.toBitVec = x.top + s.regs.rbp.toBitVec * 4#64; rw [h12, hbp]; exact hrl)
      · show (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat < 2 ^ 32
        rw [hhi]; exact ha32
      · exact hdeca
      · exact hbpL'
      · exact hc
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 32 + x.lim.toNat
        rw [hr32]; lia
      · show Fit x s.regs.rbp.toBitVec.toNat ea
        rw [hrp]; exact Fit.kidS hfit hdec hv (Or.inr (Or.inl rfl)) hda'
      · show ClassRoom dm (dd - 32) (s.regs.rsp.toBitVec - 8).toNat y.img.us
          (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat
        rw [hr32]; exact (hcl.let_v hok hy.grow hv (by lia) (by lia)).at hhi
    case hacc => exact child_acc hy hsax hwT hrA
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
      rw [hhi] at hφ hc
      obtain ⟨hy1, hrun2, hr32', -, hxy⟩ := child_post hkn hy (c := a) hday hbpL' hc hφ
      rw [hrp] at hrun2
      xrun hk
      xcut (.let_v f a b s.regs.rdi.toBitVec.toNat ⟨st', img', vi', gen', ws', c'⟩)
      · have hrax : (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat =
            s'.regs.rax.toBitVec.toNat := by
          simp only [BitVec.toNat_setWidth]; lia
        refine ⟨⟨hsp, hbx, hbp, h12, h14, h15, rfl, Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩⟩, hv,
          by rw [← h14]; exact hy1, ⟨y.st, hrun1, ?_⟩, hr12, hdi32, ?_, ?_⟩
        · rw [hrax]; exact hrun2
        · rw [hrax]; exact hr32'
        · rw [decodeE_ext hxy hef']; rfl
      · simp only [FrameMem, MidCells, StoreCells2, PlainCells]
        simp only [StoreCells2, PlainCells, child] at hm
        xsep hm

set_option maxHeartbeats 4000000 in
theorem r_let_v {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat}
    (ih : GoBelowP V dm dd) (x : GoPArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goPC V dm dd).args x t.noMem) (hacc : (goPC V dm dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64)
    (ty w b ty' : Nat) (y : Mid V) :
    (cuts V dm dd x R ra t).Region ((goPC V dm dd).Outcome dd x R ra t) (.let_v ty w b ty' y) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept⟩, hv, hy, ⟨st1, hrun1, hrun2⟩, hq12, ht32', hdi32,
    hdt''⟩ := hpre
  dsimp only [goPC, goMC, MachineData.noMem] at hargs hacc
  have hxok := XOK.of_args (dd := dd) hargs
  obtain ⟨⟨hok, hvok, hAD, hkn, -, -, htop, -, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩, hfit, hcl, hrl⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  obtain ⟨hfd, hfs⟩ := hcl.floor hok hdec
  obtain ⟨hty, hvv, hb, et, ev, eb, hdt, hdv, hdb⟩ := let_kids hok.wf hv hdec
  simp only [Handle] at hty hvv hb
  have ht32 := handle_lt32 hok.wf hdt
  have hb32 := handle_lt32 hok.wf hdb
  have hdecy := decodeE_ext hy.ext hdec
  have hdby := decodeE_ext hy.ext hdb
  obtain ⟨v, hvy, -, hfl, hwd, -, -⟩ := node_at hy.ok hdecy
  rw [hy.ext.viewE? hv] at hvy
  cases hvy
  rw [show (Node.e (.letE ty w b)).units = 8 from rfl] at hwd
  simp only [Handle] at hwd
  obtain ⟨hu6, -⟩ := pack_units hfl.2 hb32 (by decide)
  have hsp1 := enter_spec' (by rw [args_size]; exact Nat.le_refl _) hkn hbpL hok.wf hAD hdt hrun1
  obtain ⟨-, -, -, ev', hev'⟩ := enter_spec' (by rw [args_size]; exact Nat.le_refl _) hkn hbpL hsp1.1
    hsp1.2.2.1 (decodeE_ext hsp1.2.1 hdv) hrun2
  have hv32 : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := hdi32
  have hq : (s.regs.r13.toBitVec ||| s.regs.rdi.toBitVec <<< 32).toNat =
      ty' + s.regs.rdi.toBitVec.toNat * 2 ^ 32 := by
    rw [BitVec.or_comm, key_regs hq12 rfl ht32' hv32, pack_toNat ht32' hv32]
  have hsay := StoreAcc2.of_grow hsa hy.grow
  have hsax := hsa
  rw [← h14, ← h15] at hsay hsax
  have hy' := hy
  rw [← h14] at hy'
  have hS := hsay.state
  have hB := hsay.arena
  have hbxB : s.regs.rbx.toBitVec = t.regs.rdi.toBitVec := by rw [hbx]
  have hu6' : y.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32 = BitVec.ofNat 32 b := by
    rw [hbxB]; exact hu6
  have hhi : (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat = b :=
    kid_val hu6' hb32
  have hw3 : s.regs.rbx.toBitVec.toNat + 6 < y.img.us.length := by rw [hbxB]; lia
  have hbw : (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat <
      y.img.us.length := by rw [hhi]; lia
  have hdecb : y.st.decodeE (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat =
      some eb := by rw [hhi]; exact hdby
  have hrp : s.regs.rbp.toBitVec.toNat = t.regs.rbp.toBitVec.toNat := by rw [hbp]
  have hrp1 : (s.regs.rbp.toBitVec + 1#64).toNat = t.regs.rbp.toBitVec.toNat + 1 := by
    have : t.regs.rbp.toBitVec.toNat < 2 ^ 64 - 1 := by unfold satLbr at hbpL; lia
    rw [BitVec.toNat_add, hrp]; simp only [BitVec.toNat_ofNat]; lia
  have hsp' : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [FrameMem, MidCells, StoreCells2, PlainCells]
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := y.img.us) (by xent) hB (fun hU => ?_)
  obtain ⟨rk, ak⟩ := hU.unit s.regs.rbx.toBitVec 24 6 rfl hw3
  obtain ⟨rkh, akh⟩ := hU.high (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)) hbw
  xrun hk
  ·
    xend
    exact exh_out h14 h15 hdf hkept (by xdrop hm)
  ·
    have hj : ((s.regs.rbp.toBitVec + 1#64).setWidth 16).ult ((y.img.us.getD (BitVec.setWidth 64
        (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat 0#32 >>> 16).setWidth 16) = false := by
      assumption
    have hg1 : (s.regs.rbp.toBitVec + 1#64).ult 65535#64 = true := by assumption
    have hd1 : t.regs.rbp.toBitVec.toNat + 1 < satLbr := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, hrp1] at hg1; unfold satLbr; lia
    have hc := cut_of_jbe hy.ok hdecb (by rw [hrp1]; exact hd1) rfl hj
    rw [hhi, hrp1] at hc
    xcut (.let_b ty w b ty' s.regs.rdi.toBitVec.toNat y)
    · refine ⟨⟨hsp, hbx, by rw [hbp] <;> rfl, by show s.regs.r12.toBitVec + 4#64 = _; rw [h12], h14, h15, hdf, hkept⟩, hv, hy,
        ⟨st1, y.st, hrun1, hrun2, ?_⟩, ?_, ht32', hv32, ?_, hdt'', by rw [hev']; rfl, hd1⟩
      · show Run x b _ y.st y.st (BitVec.setWidth 64
          (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat
        rw [hhi]; exact child_cut hc
      · exact hq
      · rw [hhi]; exact hb32
    · simp only [FrameMem, MidCells, StoreCells2, PlainCells]
      xsep hm
  ·
    have hj : ((s.regs.rbp.toBitVec + 1#64).setWidth 16).ult ((y.img.us.getD (BitVec.setWidth 64
        (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat 0#32 >>> 16).setWidth 16) = true := by
      assumption
    have hg1 : (s.regs.rbp.toBitVec + 1#64).ult 65535#64 = true := by assumption
    have hd1 : t.regs.rbp.toBitVec.toNat + 1 < satLbr := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, hrp1] at hg1; unfold satLbr; lia
    have hc := nocut_of_jbe hy.ok hdecb (by rw [hrp1]; exact hd1) rfl hj
    have hr32 : (s.regs.rsp.toBitVec - 8).toNat = s.regs.rsp.toBitVec.toNat - 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    xcallRe (ih (dd - 32) (by lia)) with (child x y eb)
    case frame =>
      exact (s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ R
    case room => exact dd - 8 - 8 - 8
    case hroom => lia
    case hD => lia
    case hmem =>
      simp only [goPC_pre, child, StoreCells2, PlainCells, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => exact hdf
    case hargs =>
      refine child_args hxok hy' ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by show s.regs.r12.toBitVec + 4#64 = x.top + (s.regs.rbp.toBitVec + 1#64) * 4#64; exact r12_up (d := t.regs.rbp.toBitVec) (by rw [h12]) hrl (by rw [hbp]))
      · show (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat < 2 ^ 32
        rw [hhi]; exact hb32
      · exact hdecb
      · show (s.regs.rbp.toBitVec + 1#64).toNat < satLbr
        rw [hrp1]; exact hd1
      · exact hc
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 32 + x.lim.toNat
        rw [hr32]; lia
      · show Fit x (s.regs.rbp.toBitVec + 1#64).toNat eb
        rw [hrp1]; exact Fit.kid hfit hdec hv (Or.inr (Or.inr rfl)) hdb
      · show ClassRoom dm (dd - 32) (s.regs.rsp.toBitVec - 8).toNat y.img.us
          (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat
        rw [hr32]; exact (hcl.let_b hok hy.grow hv (by lia) (by lia)).at hhi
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
      obtain ⟨hy1, hrun3, hr32', -, hxy⟩ := child_post hkn hy' (c := b) hdby hd1 hc hφ
      xrun hk
      xcut (.let_b ty w b ty' s.regs.rdi.toBitVec.toNat ⟨st', img', vi', gen', ws', c'⟩)
      · have hrax : (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat =
            s'.regs.rax.toBitVec.toNat := by
          simp only [BitVec.toNat_setWidth]; lia
        obtain ⟨et'', het''⟩ := Option.isSome_iff_exists.1 hdt''
        refine ⟨⟨hsp, hbx, by rw [hbp] <;> rfl, by show s.regs.r12.toBitVec + 4#64 = _; rw [h12], h14, h15, rfl, Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩⟩,
          hv, by rw [← h14]; exact hy1, ⟨st1, y.st, hrun1, hrun2, ?_⟩, ?_, ht32', hv32, ?_,
          by rw [decodeE_ext hxy het'']; rfl, by rw [decodeE_ext hxy hev']; rfl, hd1⟩
        · rw [hrax]; exact hrun3
        · exact hq
        · rw [hrax]; exact hr32'
      · simp only [FrameMem, MidCells, StoreCells2, PlainCells]
        simp only [StoreCells2, PlainCells, child] at hm
        xsep hm

set_option maxHeartbeats 4000000 in
theorem r_let_b {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat}
    (cal : CalleesM V dm) (x : GoPArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goPC V dm dd).args x t.noMem) (hacc : (goPC V dm dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64)
    (ty w b ty' w' : Nat) (y : Mid V) :
    (cuts V dm dd x R ra t).Region ((goPC V dm dd).Outcome dd x R ra t) (.let_b ty w b ty' w' y) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp1, h12, h14, h15, hdf, hkept⟩, hv, hy, ⟨st1, st2, hrun1, hrun2, hrun3⟩, hr12,
    ht32', hw32', hdi32, hdt'', hdv'', hd1⟩ := hpre
  dsimp only [goPC, goMC, MachineData.noMem] at hargs hacc
  obtain ⟨⟨hok, hvok, hAD, hkn, -, -, htop, -, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩, hfit, hcl, hrl⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  obtain ⟨hfd, hfs⟩ := hcl.floor hok hdec
  obtain ⟨hty, hvv, hb, et, ev, eb, hdt, hdv, hdb⟩ := let_kids hok.wf hv hdec
  simp only [Handle] at hty hvv hb
  have hsp1 := enter_spec' (by rw [args_size]; exact Nat.le_refl _) hkn hbpL hok.wf hAD hdt hrun1
  have hsp2 := enter_spec' (by rw [args_size]; exact Nat.le_refl _) hkn hbpL hsp1.1 hsp1.2.2.1
    (decodeE_ext hsp1.2.1 hdv) hrun2
  obtain ⟨-, -, -, eb', heb'⟩ := enter_spec' (by rw [args_size]; exact Nat.le_refl _) hkn hd1 hsp2.1
    hsp2.2.2.1 (decodeE_ext (hsp1.2.1.trans hsp2.2.1) hdb) hrun3
  have hsay := StoreAcc2.of_grow hsa hy.grow
  rw [← h14, ← h15] at hsay
  have hy' := hy
  rw [← h14] at hy'
  have hS := hsay.state
  have hB := hsay.arena
  have hsp' : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hrd : RdOK s.regs.rsp.toBitVec 32 := by
    have := StackOK.rd hstk hdd (j := 24) (n := 32) (by lia) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hr12' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)).toNat = ty' := by
    simp only [BitVec.toNat_setWidth]; lia
  have hsi : (s.regs.r13.toBitVec >>> 32).toNat = w' := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; lia
  have hdi' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat =
      s.regs.rdi.toBitVec.toNat := by
    simp only [BitVec.toNat_setWidth]; lia
  simp only [FrameMem, MidCells, StoreCells2, PlainCells]
  xrun hk
  xcallRe cal.letE with (⟨y.st, y.img, y.vi⟩ : MkArgs2 V)
  case frame =>
    exact PlainCells s.regs.r14.toBitVec x y.gen y.ws y.c48 ∗
      (s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ R
  case room => exact dd - 8 - 8 - 8
  case hroom => lia
  case hD => lia
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, StoreCells2, PlainCells,
      callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, sepConj_emp]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    exact ⟨hy.ok, hy.vok, by rw [hr12']; exact hdt'', by rw [hsi]; exact hdv'', by rw [hdi', heb']; rfl⟩
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    exact ⟨hsay, hy'.vacc, trivial⟩
  case hstk =>
    show StackAt dm (s.regs.rsp.toBitVec - 8)
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact StackAt.mono (StackAt.down hstk hdd (by lia)) (by lia) (by lia)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨rfl, -, h14', h15', hdf', hk'⟩ := hends
    exact Runs.done (Or.inl (exh_out (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
      (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm')))))))
  case hret =>
    intro s' _
    simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2]
    refine wpS_open3 (fun st' img' vi' hφ => ?_)
    simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hφ
    obtain ⟨hmk, hok', hvok', hva', hgr, -⟩ := hφ
    rw [hr12', hsi, hdi'] at hmk
    obtain ⟨et', het'⟩ := Option.isSome_iff_exists.1 hdt''
    obtain ⟨ev', hev'⟩ := Option.isSome_iff_exists.1 hdv''
    obtain ⟨hwf', hxt, -⟩ := mkLetE2_spec hy.ok.wf het' hev' heb' hmk
    xrun hk
    xend
    refine ret_frame hdd (by lia) ⟨st', img', vi', y.gen, y.ws, y.c48⟩ hsp
      (by show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl
      ⟨rfl, rfl, r12_down h12, rfl, h14, h15⟩ (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩)
      (go_letE_run hv hty hvv hb hd1 hrun1 hrun2 hrun3 hmk)
      (hy.step hok' hvok' (by rw [← h14]; exact hva') hgr hwf' hxt) ?_
    show m ⊨ _
    simp only [MidCells, StoreCells2, PlainCells]
    rw [← h14, ← h15]
    simp only [StoreCells2, PlainCells] at hm
    xsep hm

end ConLecheX86.F2.Prove.Walk.GoP
