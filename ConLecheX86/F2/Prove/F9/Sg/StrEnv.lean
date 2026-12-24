import ConLecheX86.F2.Prove.F9.Sg.StrEnvCode

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.F1.Decl (DeclRd DeclCells DeclImg)
open ConLecheX86.Model.StrGate
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin (CoreLaws)

set_option linter.unusedSimpArgs false

namespace ConLecheX86.F2.Prove.F9.Sg.StrEnv

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

variable [XHost] {A : ArmsIR}

section Regions

variable {T : Tables2} {k : Nat} (hk : XInfixAt code k)
  (hP : PinsCIR A T) (hL : CoreLaws A.C) (hFL : DmCertCheck.FvLiftR A) (hG : GateSlots)
  (hBA : (envTestA A byteArraySupported).Meets 0 (Kraken.Labels.label! "byte_arr_ok"))
  (hNS : (natShapeA A).Meets 0 (Kraken.Labels.label! "nat_shape"))
  (hF : (findA A).Meets 0 (Kraken.Labels.label! "env_find"))
  (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
  (x : AArgsR A Unit) (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (strEnvA A).args x t.noMem)
  (hacc : (strEnvA A).acc x t.noMem) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)

include hk hP hL hFL hG hBA hNS hF hEF hargs hacc hal in
set_option maxHeartbeats 4000000 in
theorem r_entry : (cuts x R ra t).Region ((strEnvA A).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨rfl, hdf⟩ := hpre
  obtain ⟨h14t, h15t, -, hlo, hneed⟩ := hargs
  obtain ⟨hA, hsa⟩ := hacc
  change StackArea x.lo s.regs.rsp.toBitVec at hsa
  change s.regs.r14.toBitVec = x.S at h14t
  change s.regs.r15.toBitVec = x.B at h15t
  change x.lo.toNat + 320 ≤ s.regs.rsp.toBitVec.toNat at hneed
  have hst : GStk x.lo s 8 (s.regs.rsp.toBitVec - 8#64) := g_stk rfl hal (by decide) hsa (by lia)
  have hrd := hst.rd
  have hwr := hst.wr
  rw [show (strEnvA A).pre x s.noMem = ACellsR A x.S x.B x.d x.σ x.g ∗
      memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) from rfl,
    DivModPin.area_call (lo := x.lo) (r := s.regs.rsp.toBitVec) (by lia)]
  refine ConLecheX86.Prove.F9.PinsC.wpS_held (V := A.V x.S x.B x.σ x.g) (Rest := ?rest) ?ent (fun hH => ?_)
  case ent => unfold ACellsR; xent
  obtain ⟨env, hw, hV0⟩ : ∃ env, (stOR A x.σ).WF ∧ EnvOKV (stOR A x.σ) (A.fv x.σ x.g) env := by
    obtain ⟨y, -, -, -, -, h1, h2, -, h3, -⟩ := hP.split x.S x.B x.σ x.g x.lo hlo hH
    refine ⟨y.env, h1 ▸ h3.img.wf, ?_⟩
    rw [← h1, ← h2]; exact h3.okv
  xrun hk
  refine g_env hFL (Fr ra s.regs.rsp.toBitVec) (by unfold Fr; xent) hst rfl hdf rfl rfl h14t h15t hlo (by lia) hA hV0
    hBA X86WP.tgt_label ?_
  intro s1 g1 hr1 hg1 hlo1 hf1 hV1
  refine rd_slotN hP hlo1 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g1) (by xent) h14t 99 8588 (by decide)
    (by decide) hG.nU8OfNat (fun w hw1 hl1 ha hd => ?_)
  refine rd_slotE hP hlo1 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g1) (by xent) h14t 1698 14984
    (by decide) (by decide) hG.eU8OfNat (fun w' hw2 hl2 ha' hd' => ?_)
  xrun hk
  rotate_left
  · have hf : strCertEnvGuard env = false := by
      rw [strGuard_eq, resZ_false hr1 (by assumption)]; simp only [Bool.false_and, Bool.and_false]
    xcut (.out none g1)
    · exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hg1, liftC_of (strEnv_none hV0 hf), rfl⟩
    · exact hm
  have hb1 := resZ_true hr1 (by assumption)
  xld hd ha
  xrun hk
  refine g_shape hFL (Fr ra s.regs.rsp.toBitVec) (by xent) hst rfl rfl rfl rfl h14t h15t hlo1 (by lia) hA hV1 hNS hw
    X86WP.tgt_label hw1 hl1 hw2 rfl rfl rfl rfl ?_
  clear hd' ha' hw1 hl1 hw2 hl2
  intro s2 g2 hr2 hg2 hlo2 hf2 hV2
  refine rd_slotN hP hlo2 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g2) (by xent) h14t 28 8304 (by decide)
    (by decide) hG.nAdd (fun w hw1 hl1 ha hd => ?_)
  xrun hk
  rotate_left
  · have hf : strCertEnvGuard env = false := by
      rw [strGuard_eq, show uint8OfNatTyOk (env.find? uint8OfNatName) = false from (u8OfNat_tyIs _).trans (resZ_false hr2 (by assumption))]; simp only [Bool.false_and, Bool.and_false]
    xcut (.out none g2)
    · exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, (A.grows_trans hg1 hg2), liftC_of (strEnv_none hV0 hf), rfl⟩
    · exact hm
  have hb2 := (u8OfNat_tyIs _).trans (resZ_true hr2 (by assumption))
  refine g_find hFL (Fr ra s.regs.rsp.toBitVec) (by xent) hst rfl rfl rfl rfl h14t h15t hlo2 (by lia) hA hV2 hF
    X86WP.tgt_label hw1 hl1 rfl ?_
  clear hd ha hw1 hl1
  intro s3 g3 hr3 hg3 hlo3 hf3 hV3
  refine rd_slotN hP hlo3 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g3) (by xent) h14t 34 8328 (by decide)
    (by decide) hG.nDiv (fun w hw1 hl1 ha hd => ?_)
  xrun hk
  rotate_left
  · have hf : strCertEnvGuard env = false := by
      rw [strGuard_eq, resNZ_false hr3 (by assumption)]; simp only [Bool.false_and, Bool.and_false]
    xcut (.out none g3)
    · exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, (A.grows_trans (A.grows_trans hg1 hg2) hg3), liftC_of (strEnv_none hV0 hf), rfl⟩
    · exact hm
  have hb3 := resNZ_true hr3 (by assumption)
  refine g_find hFL (Fr ra s.regs.rsp.toBitVec) (by xent) hst rfl rfl rfl rfl h14t h15t hlo3 (by lia) hA hV3 hF
    X86WP.tgt_label hw1 hl1 rfl ?_
  clear hd ha hw1 hl1
  intro s4 g4 hr4 hg4 hlo4 hf4 hV4
  refine rd_slotN hP hlo4 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g4) (by xent) h14t 35 8332 (by decide)
    (by decide) hG.nMod (fun w hw1 hl1 ha hd => ?_)
  xrun hk
  rotate_left
  · have hf : strCertEnvGuard env = false := by
      rw [strGuard_eq, resNZ_false hr4 (by assumption)]; simp only [Bool.false_and, Bool.and_false]
    xcut (.out none g4)
    · exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, (A.grows_trans (A.grows_trans (A.grows_trans hg1 hg2) hg3) hg4), liftC_of (strEnv_none hV0 hf), rfl⟩
    · exact hm
  have hb4 := resNZ_true hr4 (by assumption)
  refine g_find hFL (Fr ra s.regs.rsp.toBitVec) (by xent) hst rfl rfl rfl rfl h14t h15t hlo4 (by lia) hA hV4 hF
    X86WP.tgt_label hw1 hl1 rfl ?_
  clear hd ha hw1 hl1
  intro s5 g5 hr5 hg5 hlo5 hf5 hV5
  refine rd_slotN hP hlo5 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g5) (by xent) h14t 33 8324 (by decide)
    (by decide) hG.nBle (fun w hw1 hl1 ha hd => ?_)
  xrun hk
  rotate_left
  · have hf : strCertEnvGuard env = false := by
      rw [strGuard_eq, resNZ_false hr5 (by assumption)]; simp only [Bool.false_and, Bool.and_false]
    xcut (.out none g5)
    · exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans hg1 hg2) hg3) hg4) hg5), liftC_of (strEnv_none hV0 hf), rfl⟩
    · exact hm
  have hb5 := resNZ_true hr5 (by assumption)
  refine g_find hFL (Fr ra s.regs.rsp.toBitVec) (by xent) hst rfl rfl rfl rfl h14t h15t hlo5 (by lia) hA hV5 hF
    X86WP.tgt_label hw1 hl1 rfl ?_
  clear hd ha hw1 hl1
  intro s6 g6 hr6 hg6 hlo6 hf6 hV6
  refine rd_slotN hP hlo6 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g6) (by xent) h14t 0 8192 (by decide)
    (by decide) hG.nEq (fun w hw1 hl1 ha hd => ?_)
  xrun hk
  rotate_left
  · have hf : strCertEnvGuard env = false := by
      rw [strGuard_eq, resNZ_false hr6 (by assumption)]; simp only [Bool.false_and, Bool.and_false]
    xcut (.out none g6)
    · exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans hg1 hg2) hg3) hg4) hg5) hg6), liftC_of (strEnv_none hV0 hf), rfl⟩
    · exact hm
  have hb6 := resNZ_true hr6 (by assumption)
  refine g_find hFL (Fr ra s.regs.rsp.toBitVec) (by xent) hst rfl rfl rfl rfl h14t h15t hlo6 (by lia) hA hV6 hF
    X86WP.tgt_label hw1 hl1 rfl ?_
  clear hd ha hw1 hl1
  intro s7 g7 hr7 hg7 hlo7 hf7 hV7
  refine rd_slotN hP hlo7 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g7) (by xent) h14t 42 8360 (by decide)
    (by decide) hG.nBool (fun w hw1 hl1 ha hd => ?_)
  xrun hk
  rotate_left
  · have hf : strCertEnvGuard env = false := by
      rw [strGuard_eq, resNZ_false hr7 (by assumption)]; simp only [Bool.false_and, Bool.and_false]
    xcut (.out none g7)
    · exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans hg1 hg2) hg3) hg4) hg5) hg6) hg7), liftC_of (strEnv_none hV0 hf), rfl⟩
    · exact hm
  have hb7 := resNZ_true hr7 (by assumption)
  refine g_find hFL (Fr ra s.regs.rsp.toBitVec) (by xent) hst rfl rfl rfl rfl h14t h15t hlo7 (by lia) hA hV7 hF
    X86WP.tgt_label hw1 hl1 rfl ?_
  clear hd ha hw1 hl1
  intro s8 g8 hr8 hg8 hlo8 hf8 hV8
  refine rd_slotN hP hlo8 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g8) (by xent) h14t 43 8364 (by decide)
    (by decide) hG.nTrue (fun w hw1 hl1 ha hd => ?_)
  xrun hk
  rotate_left
  · have hf : strCertEnvGuard env = false := by
      rw [strGuard_eq, resNZ_false hr8 (by assumption)]; simp only [Bool.false_and, Bool.and_false]
    xcut (.out none g8)
    · exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans hg1 hg2) hg3) hg4) hg5) hg6) hg7) hg8), liftC_of (strEnv_none hV0 hf), rfl⟩
    · exact hm
  have hb8 := resNZ_true hr8 (by assumption)
  refine g_find hFL (Fr ra s.regs.rsp.toBitVec) (by xent) hst rfl rfl rfl rfl h14t h15t hlo8 (by lia) hA hV8 hF
    X86WP.tgt_label hw1 hl1 rfl ?_
  clear hd ha hw1 hl1
  intro s9 g9 hr9 hg9 hlo9 hf9 hV9
  refine rd_slotN hP hlo9 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g9) (by xent) h14t 1703 15004
    (by decide) (by decide) hG.nValid (fun w hw1 hl1 ha hd => ?_)
  refine rd_slotE hP hlo9 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g9) (by xent) h14t 3299 21388
    (by decide) (by decide) hG.eValid (fun w' hw2 hl2 ha' hd' => ?_)
  xrun hk
  rotate_left
  · have hf : strCertEnvGuard env = false := by
      rw [strGuard_eq, resNZ_false hr9 (by assumption)]; simp only [Bool.false_and, Bool.and_false]
    xcut (.out none g9)
    · exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans hg1 hg2) hg3) hg4) hg5) hg6) hg7) hg8) hg9), liftC_of (strEnv_none hV0 hf), rfl⟩
    · exact hm
  have hb9 := resNZ_true hr9 (by assumption)
  xld hd ha
  xrun hk
  refine g_shape hFL (Fr ra s.regs.rsp.toBitVec) (by xent) hst rfl rfl rfl rfl h14t h15t hlo9 (by lia) hA hV9 hNS hw
    X86WP.tgt_label hw1 hl1 hw2 rfl rfl rfl rfl ?_
  clear hd' ha' hw1 hl1 hw2 hl2
  intro s10 g10 hr10 hg10 hlo10 hf10 hV10
  refine rd_slotN hP hlo10 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g10) (by xent) h14t 3298 21384
    (by decide) (by decide) hG.nUtf8 (fun w hw1 hl1 ha hd => ?_)
  xrun hk
  rotate_left
  · have hf : strCertEnvGuard env = false := by
      rw [strGuard_eq, show isValidUTF8TyOk (env.find? byteArrayIsValidUTF8Name) = false from (validUTF8_tyIs _).trans
        (resZ_false hr10 (by assumption))]; simp only [Bool.false_and, Bool.and_false]
    xcut (.out none g10)
    · exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans hg1 hg2) hg3) hg4) hg5) hg6) hg7) hg8) hg9) hg10), liftC_of (strEnv_none hV0 hf), rfl⟩
    · exact hm
  have hb10 := (validUTF8_tyIs _).trans (resZ_true hr10 (by assumption))
  refine call_rec hP hEF X86WP.tgt_label w.toNat (Fr ra s.regs.rsp.toBitVec) (by xent) hst rfl rfl rfl rfl h14t h15t
    (zext_w w) hl1 hlo10 (by lia) hA ?_
  clear hd ha
  intro s11 g11 VV hVV hg11 hlo11 hf11 hres
  have hw2 : (stOR A x.σ).WF2 := wf_of_held hP hlo hH
  cases hfd : (A.fv x.σ g10).findV (stOR A x.σ) w.toNat with
  | none =>
    rw [hfd] at hres
    have hu := utf8Def_none hV10 hw1 hfd
    xrun hk
    have hf : strCertEnvGuard env = false := by
      rw [strGuard_eq, hu]; simp only [Bool.false_and, Bool.and_false]
    xcut (.out none g11)
    · exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans hg1 hg2) hg3) hg4) hg5) hg6) hg7) hg8) hg9) hg10) hg11), liftC_of (strEnv_none hV0 hf), rfl⟩
    · exact Satisfies.mono (close_v hVV) hm
  | some c =>
    rw [hfd] at hres
    obtain ⟨hne, kd, lp, cnt, vl, hkd, hcnt, hvl, r1, r2, r3, r4, hrds⟩ := hres
    have hu := utf8Def_rec hV10 hw1 hfd
    refine wpS_rd (a := s11.regs.rax.toBitVec) (hrds _ _ (by xent)).1 (fun d1 => ?_)
    refine wpS_rd (a := s11.regs.rax.toBitVec + 12#64) (hrds _ _ (by xent)).2.1 (fun d2 => ?_)
    refine wpS_rd (a := s11.regs.rax.toBitVec + 20#64) (hrds _ _ (by xent)).2.2.1 (fun d3 => ?_)
    refine wpS_rd (a := s11.regs.rdx.toBitVec + BitVec.setWidth 64 lp * 8#64) (hrds _ _ (by xent)).2.2.2 (fun d4 => ?_)
    xrun hk
    ·
      rename_i hk2 hc0
      have h2 : ConLecheX86.Prove.Env.ckOf c = 2 := by
        rw [← hkd]
        have h := congrArg BitVec.toNat hk2
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le kd.isLt (by decide))] at h
        exact h
      have h0 : c.cv.lps.length = 0 := by rw [← hcnt, hc0]; rfl
      obtain ⟨cv, v, hh, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_defn.mp h2
      have hvv := hvl cv v hh rfl
      have hg : strCertEnvGuard env = true := by
        rw [strGuard_eq, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hu, decide_eq_true ⟨h2, h0⟩]; rfl
      rw [show A.fv x.σ g10 = A.fv x.σ x.g from (hf10.trans (hf9.trans (hf8.trans (hf7.trans (hf6.trans (hf5.trans (hf4.trans (hf3.trans (hf2.trans hf1)))))))))] at hfd
      have hdv : ((stOR A x.σ).decodeE v).isSome := by
        obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp (findV_decCI_isSome hV0 hfd)
        have ht := ConLecheX86.Link.decCI_some hc'
        cases c' <;> first
          | exact False.elim ht
          | exact Option.isSome_iff_exists.mpr ⟨_, ht.2.1⟩
      obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hdv
      xcut (.out (some v) g11)
      · refine ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans hg1 hg2) hg3) hg4) hg5) hg6) hg7) hg8) hg9) hg10) hg11), liftC_of (strEnv_some hL hw hV0 hg hw1 hfd), ?_,
          ne_zero_of_decE hw hdv, live_of_dec hP hw2 hE⟩
        exact (zext_w vl).trans hvv
      · exact Satisfies.mono (close_v hVV) hm
    ·
      rename_i hk2 _
      have h2 : ¬ConLecheX86.Prove.Env.ckOf c = 2 := by
        rw [← hkd]
        intro h
        rw [beq_eq_false_iff_ne] at hk2
        apply hk2
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, h]; rfl
      rw [decide_eq_false (fun h => h2 h.1)] at hu
      have hf : strCertEnvGuard env = false := by
        rw [strGuard_eq, hu]; simp only [Bool.false_and, Bool.and_false]
      xcut (.out none g11)
      · exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans hg1 hg2) hg3) hg4) hg5) hg6) hg7) hg8) hg9) hg10) hg11), liftC_of (strEnv_none hV0 hf), rfl⟩
      · exact Satisfies.mono (close_v hVV) hm
    ·
      rename_i hc0 _
      have h0 : ¬c.cv.lps.length = 0 := by
        rw [← hcnt]
        intro h
        rw [beq_eq_false_iff_ne] at hc0
        exact hc0 (BitVec.eq_of_toNat_eq h)
      rw [decide_eq_false (fun h => h0 h.2)] at hu
      have hf : strCertEnvGuard env = false := by
        rw [strGuard_eq, hu]; simp only [Bool.false_and, Bool.and_false]
      xcut (.out none g11)
      · exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans hg1 hg2) hg3) hg4) hg5) hg6) hg7) hg8) hg9) hg10) hg11), liftC_of (strEnv_none hV0 hf), rfl⟩
      · exact Satisfies.mono (close_v hVV) hm

include hk hargs hacc hal in
/-- The exit: the frame's 8 bytes given back, and the return. -/
theorem r_out (v : Option Handle) (g : A.G) :
    (cuts x R ra t).Region ((strEnvA A).Outcome 0 x R ra t) (.out v g) := by
  xenter hk
  obtain ⟨hsp, hdf, ⟨hbx, hbp, h12, h13, h14, h15⟩, hg, hm0, hres⟩ := hpre
  obtain ⟨-, -, -, hlo, hneed⟩ := hargs
  obtain ⟨-, hsa⟩ := hacc
  change StackArea x.lo t.regs.rsp.toBitVec at hsa
  change x.lo.toNat + 320 ≤ t.regs.rsp.toBitVec.toNat at hneed
  have hst : GStk x.lo t 8 (t.regs.rsp.toBitVec - 8#64) := g_stk rfl hal (by decide) hsa (by lia)
  have hrd := hst.rd
  have hsp' : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [← hsp] at hrd
  unfold Fr
  rw [hsp', show s.regs.rsp.toBitVec + 8#64 - 8#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  xrun hk
  xend
  refine amC_retR A (v := v) (σ' := x.σ) (g' := g) ?_ hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ ⟨rfl, rfl, rfl, rfl⟩ hm0 hres
    hg ?_
  · rw [hsp']; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · rw [DivModPin.area_call (lo := x.lo) (r := t.regs.rsp.toBitVec) (by lia), hsp',
      show s.regs.rsp.toBitVec + 8#64 - 8#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xsep hm

end Regions

/-- **`sg_str_env` meets its contract**, given the contracts of `byte_arr_ok`, `nat_shape` and `env_find`. -/
theorem sg_str_env_meets {T : Tables2} {k : Nat} (hk : XInfixAt code k) (hP : PinsCIR A T) (hL : CoreLaws A.C)
    (hFL : DmCertCheck.FvLiftR A) (hG : GateSlots)
    (hBA : (envTestA A byteArraySupported).Meets 0 (Kraken.Labels.label! "byte_arr_ok"))
    (hNS : (natShapeA A).Meets 0 (Kraken.Labels.label! "nat_shape"))
    (hF : (findA A).Meets 0 (Kraken.Labels.label! "env_find"))
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) :
    (strEnvA A).Meets 0 (Kraken.Labels.label! "sg_str_env") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk hP hL hFL hG hBA hNS hF hEF x R ra t hargs hacc hal
         | .out v g => r_out hk x R ra t hargs hacc hal v g)
    .entry rfl ⟨rfl, hdf⟩ hmem

end

end ConLecheX86.F2.Prove.F9.Sg.StrEnv
