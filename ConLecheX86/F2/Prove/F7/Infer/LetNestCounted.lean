import ConLecheX86.F2.Prove.F7.Infer.LetNestCount
import ConLecheX86.F2.Prove.F7.Infer.AppMem

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLeche.Cached (peelFuel)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.LetNest
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer ConLecheX86.F2.Prove.F7.Infer.Body
open ConLecheX86.F2.Prove.F7.Infer.Body.Bind (StOK BRest bKCells_eq blive_facts bwpS_ent bwpS_frame region_take ofNat_of_toNat
  setWidth_ofNat32 words32_single bend_any peelFuel_val)

theorem nand16_toNat (x : BitVec 64) : (x &&& 18446744073709551600#64).toNat = x.toNat / 16 * 16 :=
  (Bind.and_m16_toNat x).trans (Nat.mul_comm _ _)

section
variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH)

attribute [local irreducible] nOf in
set_option maxHeartbeats 1600000 in
theorem r_counted {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b : Handle)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm tc : Nat) :
    (cuts L W K n y R ra t ty v b).Region ((bodyC L W K n).Outcome 0 y R ra t) (.counted σc xc φc nm tc) := by
  xenter hk
  obtain ⟨⟨⟨hsp, ⟨hdf, hkept, h14, h15, h12, hent, hf, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, hbx, hax, hcx,
    hmod, hc1, hcF, hwalk, htc⟩, hvl⟩, hstop⟩ := hpre
  obtain ⟨hS, hB, hal, hlim, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent
  have hBs : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hSs : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have hlo88 : y.lo.toNat + 88 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  obtain ⟨hsr, hsw⟩ : StackAt 88 t.regs.rsp.toBitVec := harea.guard hlo88
  have hb88' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 88 := hsp
  rw [← hb88'] at hsr hsw
  have hSw : WrOK s.regs.r14.toBitVec 4096 := hSs ▸ (hacc.of_geom hG).1.1
  simp only [RetMem, bKCells_eq, KnotWords, LimitCell]
  rw [← hBs, ← hSs, ← hsp]
  xstep 30
  · xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 (by first | rfl | exact hdf)
      hkept (bend_any hm (by xent))
  · xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 (by first | rfl | exact hdf)
      hkept (bend_any hm (by xent))
  rename_i hr1 hr2
  have hnmB : nm ≤ 16777217 := by rw [peelFuel_val] at hcF; omega
  have hc48 : 32 + 4 * nm ≤ nOf nm := by unfold nOf; omega
  have hcB : nOf nm ≤ 4 * nm + 47 := by unfold nOf; omega
  have hrcx : s.regs.rax.toBitVec * 4#64 + 47#64 &&& 18446744073709551600#64 = BitVec.ofNat 64 (nOf nm) := by
    apply BitVec.eq_of_toNat_eq
    rw [nand16_toNat]
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hax, nOf]
    omega
  rw [hrcx] at hr2 ⊢
  have hb88 : s.regs.rsp.toBitVec.toNat + 88 = t.regs.rsp.toBitVec.toNat := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hroom1 : y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
    simpa [BitVec.ult] using hr1
  have hroom2 : y.lim.toNat + nOf nm ≤ s.regs.rsp.toBitVec.toNat := by
    have h2 := hr2
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat] at h2
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hcb : y.lo.toNat + nOf nm ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  have hlob : y.lo.toNat + (88 + nOf nm) ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hbr, hbw⟩ : StackAt (88 + nOf nm) t.regs.rsp.toBitVec := harea.guard hlob
  have hbase : t.regs.rsp.toBitVec - BitVec.ofNat 64 (88 + nOf nm) =
      s.regs.rsp.toBitVec - BitVec.ofNat 64 (nOf nm) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [hbase] at hbr hbw
  have hbbN : (s.regs.rsp.toBitVec - BitVec.ofNat 64 (nOf nm)).toNat = s.regs.rsp.toBitVec.toNat - nOf nm := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine bwpS_frame (F := ?fr2) (region_take (lo := y.lo) (r := s.regs.rsp.toBitVec) hcb) ?he2 ?_
  case he2 => xent
  refine bwpS_nbuf (F := ?fr3) (r := s.regs.rsp.toBitVec - BitVec.ofNat 64 (nOf nm)) hc1 hc48 (by omega) ?he3 ?_
  case he3 => xent
  intro v0 v1 v2 v3 f0 gf hgf
  simp only [NBuf, sepConj_assoc]
  have hviewc := hX.viewE? hview
  obtain ⟨⟨hi8, hlen⟩, ⟨hty, hvv, hbl⟩, ⟨hty32, hv32, hb32⟩, -, hwv, hwb⟩ := let_facts hrep.1 hviewc
  have hBw : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := hBs ▸ (hacc.of_geom hG).1.2.1
  have hi8' : s.regs.rbx.toBitVec.toNat + 8 ≤ xc.img.us.length := by rw [hbx]; exact hi8
  have hrspLt := s.regs.rsp.toBitVec.isLt
  generalize hq : s.regs.rsp.toBitVec - BitVec.ofNat 64 (nOf nm) = bb at hbbN hbr hbw ⊢
  xrun hk
  have hrax := ofNat_of_toNat hax
  have ha36 : bb + 32#64 + BitVec.ofNat 64 (4 * 1) = bb + 36#64 := by
    rw [BitVec.add_assoc]; rfl
  xcut (.loop σc xc φc nm 1 b [v] gf v2 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (xc.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 >>> 16)))))
  · refine ⟨⟨?_, rfl, ?_⟩, ⟨by first | rfl | exact hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlim, harea, hslack,
      hφn, hφt, hd64, hi32⟩, hf, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, ?_, rfl, ?_, rfl, hgf, ?_,
      ⟨tc, hwalk, hstop⟩, Nat.le_refl 1, hc1, hcF, ?_⟩
    · show bb.toNat + nOf nm + 88 = t.regs.rsp.toBitVec.toNat
      omega
    · show y.lim.toNat ≤ bb.toNat
      omega
    · show (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat = b
      rw [hbx]; exact lunit_val hwb hb32
    · rw [Nat.sub_self, Nat.sub_zero]
      exact hmod
    · intro a ha
      rw [List.mem_singleton] at ha
      rw [ha]; exact hvl
    · intro h0
      have hz : σc.store.lbr y.a.i = 0 := by
        have h1 := congrArg BitVec.toNat h0
        rw [← App.rng_lbr hrep.1 hviewc, ← hbx]
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1 ⊢
        omega
      obtain ⟨-, ⟨h2, -⟩, h3, h4⟩ := Bind.lbr_let hrep.1.wf hviewc (p := 0) (Nat.le_of_eq hz) (by rw [hz]; decide)
      refine ⟨fun a ha => ?_, h3, h4⟩
      rw [List.mem_singleton] at ha
      rw [ha]; exact Nat.le_zero.1 h2
  · have hf0 : xc.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32 = BitVec.ofNat 32 v := by rw [hbx]; exact hwv
    simp only [NLMem, KnotWords, LimitCell, List.map_cons, List.map_nil, words32_single, ha36]
    rw [← hBs, ← hSs]
    rw [hf0, hrax] at hm
    xsep hm

end

end

end ConLecheX86.F2.Prove.F7.Infer.Body.LetNest
