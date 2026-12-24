import ConLecheX86.F2.Prove.Lvl.Nf.Table
import ConLecheX86.F2.Prove.Lvl.Nf.Code
import X86WP.Loop.Tactic

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Nf
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Lvl.Nf

/-- One bit of a word, as the code tests it. -/
theorem bit_test (w : BitVec 64) {n : Nat} (hn : n < 64) : w &&& 1#64 <<< n = 0#64 ↔ w.getLsbD n = false := by
  constructor
  · intro h
    have := congrArg (fun v => v.getLsbD n) h
    simpa [hn] using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    by_cases e : j = n
    · subst e; simp [h]
    · have : ¬ (j - n = 0 ∧ n ≤ j) := by lia
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, BitVec.getLsbD_zero, Bool.and_eq_false_iff]
      right
      by_cases h1 : j < n
      · simp [h1]
      · simp [show ¬ j - n = 0 by lia]

/-- The low six bits of a count. -/
theorem cl_mod {c : BitVec 64} {i : Nat} (h : c.toNat = i) : (BitVec.extractLsb' 0 8 c).toNat &&& 63 = i % 64 := by
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.extractLsb'_toNat, h, Nat.shiftRight_zero]; lia

inductive GCut where
  | entry
  | probe (d : Nat)
  | hit (i : Nat)
  | miss

variable [XHost]

/-- What the look-up keeps. -/
def GPre (x : GetA) (lo : BitVec 64) (t s : MachineData) : Prop :=
  s.df = false ∧ StackArea lo t.regs.rsp.toBitVec ∧ s.regs.rsp = t.regs.rsp ∧ t.regs.rsp.toBitVec.toNat + 8 < 2 ^ 64 ∧ KeepB t s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ getC.args x t.noMem

/-- The look-up's facts at a state with the same kept registers. -/
theorem GPre.same {x : GetA} {lo : BitVec 64} {t s s' : MachineData} (h : GPre x lo t s) (h1 : s'.df = false) (h2 : s'.regs.rsp = s.regs.rsp) (h3 : s'.regs.rbx = s.regs.rbx)
    (h4 : s'.regs.rbp = s.regs.rbp) (h5 : s'.regs.r14 = s.regs.r14) (h6 : s'.regs.r15 = s.regs.r15) (h7 : s'.regs.rdi = s.regs.rdi) (h8 : s'.regs.r12 = s.regs.r12)
    (h9 : s'.regs.r13 = s.regs.r13) : GPre x lo t s' := by
  obtain ⟨a1, a2, a3, a4, ⟨b1, b2, b3, b4⟩, a6, a7, a8, a9⟩ := h
  exact ⟨h1, a2, h2.trans a3, a4, ⟨h3.trans b1, h4.trans b2, h5.trans b3, h6.trans b4⟩, h7.trans a6, h8.trans a7, h9.trans a8, a9⟩

/-- The cut table: the search has passed `d` taken places from the handle's home. -/
noncomputable def gcuts (x : GetA) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts GCut where
  lab
    | .entry => "lvl_nf_get"
    | .probe _ => "lvl_nf_get__probe"
    | .hit _ => "lvl_nf_get__hit"
    | .miss => "lvl_nf_get__miss"
  pre
    | .entry => fun s => GPre x lo t s
    | .probe d => fun s => GPre x lo t s ∧ d < 2048 ∧ s.regs.rcx.toBitVec.toNat = (home x.h + d) % 2048 ∧
        ∀ j, j < d → taken x.bits ((home x.h + j) % 2048) = true ∧ (x.tab.getD (4 * ((home x.h + j) % 2048)) 0#32).toNat ≠ x.h
    | .hit i => fun s => GPre x lo t s ∧ i < 2048 ∧ s.regs.rax.toBitVec = x.F + 328#64 + BitVec.ofNat 64 (16 * i) ∧ taken x.bits i = true ∧ (x.tab.getD (4 * i) 0#32).toNat = x.h
    | .miss => fun s => GPre x lo t s ∧ look x.memo x.l = none
  mem := fun _ s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (Tab x.F x.bits x.tab ∗ R)))
  meas
    | .entry => fun _ => 4096
    | .probe d => fun _ => 2048 - d
    | .hit _ | .miss => fun _ => 0

section Regions
variable {k : Nat} (hk : XInfixAt Get.code k) (x : GetA) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData)
include hk

set_option maxHeartbeats 4000000 in
theorem g_probe (d : Nat) : (gcuts x lo R ra t).Region (getC.Out x lo R ra t) (.probe d) := by
  xenter hk
  obtain ⟨hP, hd, hcx, hj⟩ := hpre
  have hP0 := hP
  obtain ⟨hdf, har, hrsp, hr8, hkp, hrdi, h12, h13, hF, hbp, hdi, hwf, hdl, hT⟩ := hP0
  have hF1 := hF.top
  have hFw := hF.wr
  have hbl := hT.blen
  have htl := hT.tlen
  have hbp' : s.regs.rbp.toBitVec = x.F := by rw [hkp.2.1]; exact hbp
  obtain ⟨i, hi, hci⟩ : ∃ i, i < 2048 ∧ s.regs.rcx.toBitVec.toNat = i := ⟨_, Nat.mod_lt _ (by decide), hcx⟩
  rw [hci] at hcx
  have hR1 : RdOK (s.regs.rbp.toBitVec + 32#64) (8 * x.bits.length) := by
    rw [hbp', hbl]; exact RdOK.of_wr (hFw.within (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia))
  have hR2 : RdOK (s.regs.rbp.toBitVec + 328#64) (4 * x.tab.length) := by
    rw [hbp', htl]; exact RdOK.of_wr (hFw.within (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia))
  have ha1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec >>> 6)).toNat = i / 64 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, hci, Nat.shiftRight_eq_div_pow]; lia
  have ha2 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec >>> 6) * 8#64).toNat / 8 < x.bits.length := by
    rw [BitVec.toNat_mul, ha1, BitVec.toNat_ofNat, hbl]; lia
  have hb1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec <<< 4)).toNat = 16 * i := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, hci, Nat.shiftLeft_eq]; lia
  have hb2 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec <<< 4)).toNat / 4 < x.tab.length := by rw [hb1, htl]; lia
  simp only [Tab]
  rw [← hbp']
  have hcl := cl_mod hci
  have ha3 : (s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec >>> 6) * 8#64 + 32#64 - (s.regs.rbp.toBitVec + 32#64)).toNat / 8 = i / 64 := by
    generalize BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec >>> 6) = X at ha1
    rw [show s.regs.rbp.toBitVec + X * 8#64 + 32#64 - (s.regs.rbp.toBitVec + 32#64) = X * 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_mul, ha1, BitVec.toNat_ofNat]; lia
  xstep 7
  ·
    rename_i h0
    rw [ha3, hcl, bit_test _ (Nat.mod_lt _ (by decide))] at h0
    xcut .miss
    · exact ⟨hP.same (by first | rfl | exact hdf) rfl rfl rfl rfl rfl rfl rfl rfl, hT.miss hwf.toWF hdl hd hj (by rw [← hcx]; exact h0)⟩
    · simp only [Tab]; rw [← hbp']; xsep hm
    · lia
  rename_i h0
  rw [ha3, hcl] at h0
  have htk : taken x.bits i = true := by
    unfold taken
    cases hb : (x.bits.getD (i / 64) 0#64).getLsbD (i % 64) with
    | true => rfl
    | false => rw [(bit_test _ (Nat.mod_lt _ (by decide))).mpr hb, beq_self_eq_true] at h0; cases h0
  clear h0
  have hb3 : (s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec <<< 4) + 328#64 - (s.regs.rbp.toBitVec + 328#64)).toNat / 4 = 4 * i := by
    generalize BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec <<< 4) = X at hb1
    rw [show s.regs.rbp.toBitVec + X + 328#64 - (s.regs.rbp.toBitVec + 328#64) = X by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hb1]; lia
  have hrd : (BitVec.setWidth 32 s.regs.rdi.toBitVec).toNat = x.h := by
    have h1 : x.h < 2 ^ 32 := decodeL_lt32 hwf.toWF hdl
    have h2 : s.regs.rdi.toBitVec.toNat = x.h := by rw [hrdi]; exact hdi
    rw [BitVec.toNat_setWidth, h2]; lia
  xstep 2
  obtain ⟨X, hX⟩ : ∃ X, BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec <<< 4) = X := ⟨_, rfl⟩
  rw [hX] at hb1 hb2 hb3 ⊢
  xstep 3
  ·
    rename_i h0
    rw [hb3] at h0
    xcut (.hit i)
    · refine ⟨hP.same (by first | rfl | exact hdf) rfl rfl rfl rfl rfl rfl rfl rfl, hi, ?_, htk, by rw [h0]; exact hrd⟩
      show s.regs.rbp.toBitVec + X + 328#64 = x.F + 328#64 + BitVec.ofNat 64 (16 * i)
      rw [show X = BitVec.ofNat 64 (16 * i) from BitVec.eq_of_toNat_eq (by rw [hb1, BitVec.toNat_ofNat]; lia), hbp']
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · simp only [Tab]; rw [← hbp']; xsep hm
    · lia
  rename_i h0
  rw [hb3] at h0
  have hne : (x.tab.getD (4 * i) 0#32).toNat ≠ x.h := by
    intro e
    rw [BitVec.eq_of_toNat_eq (e.trans hrd.symm), beq_self_eq_true] at h0; cases h0
  have hj' : ∀ j, j < d + 1 → taken x.bits ((home x.h + j) % 2048) = true ∧ (x.tab.getD (4 * ((home x.h + j) % 2048)) 0#32).toNat ≠ x.h := by
    intro j hjd
    rcases Nat.lt_or_ge j d with h | h
    · exact hj j h
    · obtain rfl : j = d := by lia
      rw [← hcx]; exact ⟨htk, hne⟩
  have hd' := hT.free (fun j h => (hj' j h).1)
  clear h0 hb1 hb2 hb3 ha1 ha2 ha3 hcl hX
  xstep 3
  xcut (.probe (d + 1))
  · refine ⟨hP.same (by first | rfl | exact hdf) rfl rfl rfl rfl rfl rfl rfl rfl, hd', ?_, hj'⟩
    show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec + 1#32 &&& 2047#32)).toNat = (home x.h + (d + 1)) % 2048
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, show (2047#32).toNat = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, BitVec.toNat_setWidth, hci, hcx,
      BitVec.toNat_ofNat]
    have := home_lt x.h
    lia
  · simp only [Tab]; rw [← hbp']; xsep hm
  · lia

set_option maxHeartbeats 4000000 in
/-- The handle's home. -/
theorem g_entry : (gcuts x lo R ra t).Region (getC.Out x lo R ra t) .entry := by
  xenter hk
  have hP := hpre
  obtain ⟨hdf, har, hrsp, hr8, hkp, hrdi, h12, h13, hF, hbp, hdi, hwf, hdl, hT⟩ := hpre
  have hh0 : ((s.regs.rdi.toBitVec * 11400714819323198485#64) >>> 53).toNat = home x.h := by
    have h2 : s.regs.rdi.toBitVec = BitVec.ofNat 64 x.h := by
      apply BitVec.eq_of_toNat_eq
      have h1 : s.regs.rdi.toBitVec.toNat = x.h := by rw [hrdi]; exact hdi
      rw [BitVec.toNat_ofNat, ← h1]; exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm
    rw [h2, home]
  xrun hk
  obtain ⟨c, hc⟩ : ∃ c, (s.regs.rdi.toBitVec * 11400714819323198485#64) >>> 53 = c := ⟨_, rfl⟩
  rw [hc] at hh0 ⊢
  obtain ⟨d, hd⟩ : ∃ d, d = 0 := ⟨0, rfl⟩
  xcut (.probe d)
  · refine ⟨hP.same (by first | rfl | exact hdf) rfl rfl rfl rfl rfl rfl rfl rfl, by lia, ?_, fun j h => absurd h (by lia)⟩
    show c.toNat = (home x.h + d) % 2048
    rw [hh0, hd, Nat.add_zero, Nat.mod_eq_of_lt (home_lt _)]
  · xsep hm
  · show 2048 - d < 4096
    lia

set_option maxHeartbeats 4000000 in
/-- No list: 0. -/
theorem g_miss : (gcuts x lo R ra t).Region (getC.Out x lo R ra t) .miss := by
  xenter hk
  obtain ⟨hP, hl⟩ := hpre
  obtain ⟨hdf, har, hrsp, hr8, hkp, hrdi, h12, h13, hA⟩ := hP
  have hrr : RdOK s.regs.rsp.toBitVec 8 := by
    have := (har.guard (slack := 0) (by have := har.1; lia)).1
    rw [hrsp]; simpa using this
  xrun hk
  xend
  rw [hrsp] at hm
  refine Proc.out_ret () har.1 hr8 (by rw [hrsp]) hdf hkp ⟨hrdi, h12, h13, ?_⟩ hm
  rw [hl]; exact rfl

set_option maxHeartbeats 4000000 in
/-- The entry's two places. -/
theorem g_hit (i : Nat) : (gcuts x lo R ra t).Region (getC.Out x lo R ra t) (.hit i) := by
  xenter hk
  obtain ⟨hP, hi, hax, htk, hh⟩ := hpre
  obtain ⟨hdf, har, hrsp, hr8, hkp, hrdi, h12, h13, hF, hbp, hdi, hwf, hdl, hT⟩ := hP
  obtain ⟨f, e, hlk, h2, h3, hfe, he⟩ := hT.hit hi htk hh hdl
  have hF1 := hF.top
  have hrr : RdOK s.regs.rsp.toBitVec 8 := by
    have := (har.guard (slack := 0) (by have := har.1; lia)).1
    rw [hrsp]; simpa using this
  have hbl := hT.tlen
  have hR2 : RdOK (x.F + 328#64) (4 * x.tab.length) := by
    rw [hbl]; exact RdOK.of_wr (hF.wr.within (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia))
  have hbp' : s.regs.rbp.toBitVec = x.F := by rw [hkp.2.1]; exact hbp
  have e0 : (BitVec.ofNat 64 (16 * i)).toNat = 16 * i := by rw [BitVec.toNat_ofNat]; lia
  have e1 : ∀ c : BitVec 64, x.F + 328#64 + BitVec.ofNat 64 (16 * i) + c - (x.F + 328#64) = BitVec.ofNat 64 (16 * i) + c := by intro c; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [Tab] at hmem ⊢
  xstep 1
  obtain ⟨⟨⟨rax⟩, rbx, rcx, rdx, rsi, rdi, rsp, ⟨rbp⟩, r8, r9, r10, r11, r12, r13, r14, r15⟩, z, sf, df, dm⟩ := s
  dsimp only at hax hbp' hrsp hdf hrdi h12 h13 hkp hrr
  subst hax hbp' hrsp hdf
  xstep 6
  xend
  have e8 : (BitVec.ofNat 64 (16 * i) + 8#64).toNat / 4 = 4 * i + 2 := by rw [BitVec.toNat_add, e0, BitVec.toNat_ofNat]; lia
  have e12 : (BitVec.ofNat 64 (16 * i) + 12#64).toNat / 4 = 4 * i + 3 := by rw [BitVec.toNat_add, e0, BitVec.toNat_ofNat]; lia
  have hz : ∀ {v : BitVec 32} {j : Nat}, v.toNat = 33096 + 40 * j → j ≤ 5200 → x.F + BitVec.setWidth 64 v = At (x.F + 33096#64) j := by
    intro v j hv hj
    unfold At
    rw [show BitVec.setWidth 64 v = 33096#64 + BitVec.ofNat 64 (40 * j) from BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_setWidth, hv, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia), BitVec.add_assoc]
  rw [e8, e12, hz h2 (by lia), hz h3 he]
  refine Proc.out_ret (c := getC) (x := x) () har.1 hr8 ?_ ?_ ?_ ⟨hrdi, h12, h13, ?_⟩ ?_
  · rfl
  · rfl
  · exact ⟨hkp.1, hkp.2.1, hkp.2.2.1, hkp.2.2.2⟩
  · rw [hlk]; exact ⟨rfl, rfl⟩
  · exact hm

end Regions

/-- **`lvl_nf_get` meets its contract.** -/
theorem get_meets {k : Nat} (hk : XInfixAt Get.code k) : getC.Meets (Kraken.Labels.label! "lvl_nf_get") := by
  intro x lo R ra t hdf har hneed hr8 hargs hm
  exact (gcuts x lo R ra t).runs_label (fun
    | .entry => g_entry hk x lo R ra t
    | .probe d => g_probe hk x lo R ra t d
    | .hit i => g_hit hk x lo R ra t i
    | .miss => g_miss hk x lo R ra t) .entry rfl ⟨hdf, har, rfl, hr8, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, hargs⟩ hm
end ConLecheX86.F2.Prove.Lvl.Nf
