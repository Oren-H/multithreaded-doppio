import ConLecheX86.F2.Prove.Head.WmHeadBase

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE RangeA resH resOH)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Infer.Body.Bind

namespace ConLecheX86.F2.Prove.Head.WmHead

section

variable [XHost] {W : KView} {K : EnvV → Nat → Bool → KnotH} {num : EnvV → Handle → Nat}
variable {n : Nat} {y : KArgs (KView.withEnv W) HA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}

set_option maxHeartbeats 4000000 in
theorem r_body {k : Nat} (hk : XInfixAt code k) {nir : Nat} (hnir : nir + 144 ≤ hNeed)
    (hrc : (instRevRangeCK (KView.withEnv W) nir).Meets 0 (Kraken.Labels.label! "inst_rev_range_c"))
    (hcf : CtxFree (KView.withEnv W)) (g : HG W) (Q e : Handle) (ts vs : List Handle) :
    (cuts K num n y R ra t b).Region ((wmHeadC W K num n).Outcome 0 y R ra t) (.body g Q e ts vs) := by
  xenter hk
  obtain ⟨hC, hB, hpos, hel, hbx, h12, h13, hw8, hrun⟩ := hpre
  have F := hC.facts
  have hbp := hC.rbp
  have hsp := hC.rsp
  subst hbp
  have hle4 := hB.le4
  have hG := hC.rep.1
  have hwf2 := hG.wf2
  have hwf := hG.wf
  have he32 : e < 2 ^ 32 := hel.lt32 hwf
  have h32 : ∀ a ∈ vs, a < 2 ^ 32 := fun a ha => (hB.vlive a ha).lt32 hwf
  have hfr := F.fr
  have hl32 := hC.l32
  have hs := hcf.strict hC.rep
  have hrl := s.regs.rbp.toBitVec.isLt
  have htop := F.top
  have htl := t.regs.rsp.toBitVec.isLt
  have hn2 : hNeed = 131072 := rfl
  have hvl : (vs.map (BitVec.ofNat 32)).length = vs.length := List.length_map ..
  have hTop : s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64 + 32#64 = s.regs.rbp.toBitVec + 32#64 + BitVec.ofNat 64 (4 * (vs.map (BitVec.ofNat 32)).length) := by
    apply BitVec.eq_of_toNat_eq
    rw [hvl]
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h13]; omega
  have hxc := range_xcells (e := e) (d := 0) hTop
  have hs32 := split32 (s.regs.rbp.toBitVec + 32#64) g.L32 vs.length (by omega)
  rw [hB.vw] at hs32
  have h13e : s.regs.r13.toBitVec = BitVec.ofNat 64 vs.length := by
    apply BitVec.eq_of_toNat_eq; rw [h13, BitVec.toNat_ofNat]; omega
  rw [hmem_eq] at hmem ⊢
  simp only [Loc] at hmem ⊢
  rw [← F.h15] at hmem ⊢
  xrun hk
  rw [hs32]
  xcallK hrc with ({ y with
      x := g.x, σ := g.σ, φ := g.φ,
      a := (⟨e, s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64 + 32#64, vs.map (BitVec.ofNat 32), 0⟩ : RangeA) } : KArgs (KView.withEnv W) RangeA) (frame := F1)
  case hmem =>
    simp only [KAt, bKCells_eq]
    rw [hxc, hsp, ← F.h15]
    xent
  case h14 => exact F.h14
  case h15 => exact F.h15
  case hregs =>
    refine ⟨⟨ConLecheX86.Prove.F7.zx32 h12 he32, rfl, ?_, rfl, ?_, dec_live hwf hel, Loop.dec_of_live32 hwf2 hB.vlive h32⟩, hB.nest.ok.closed hwf h32, Or.inl rfl⟩
    · show s.regs.r13.toBitVec.toNat = _
      rw [hvl]; exact h13
    · show 4 * (vs.map (BitVec.ofNat 32)).length ≤ (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64 + 32#64).toNat
      rw [hvl]
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h13]; omega
  case hrep => exact hC.rep
  case hn => exact F.ftop
  case htop => exact F.ftop
  case hlo => exact hC.ent.slack
  case hneed => show y.lo.toNat + nir + 8 ≤ s.regs.rsp.toBitVec.toNat; have := F.low; omega
  case hacc => exact F.acc
  case hxacc =>
    show RdOK _ (4 * (vs.map (BitVec.ofNat 32)).length)
    refine RdOK.within_wr hfr ?_
    rw [hvl]
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, h13]; omega
  case harea => exact F.area
  case hal => exact F.al
  case hdf => first | rfl | exact hC.df
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of (KView.withEnv W) hg' hC.r14 hC.r15 Kept.intro (bend_any hm' (by xent))))
  case hret =>
  intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpad1
  dsimp only at hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpad1
  obtain ⟨hr1, hl1⟩ := hres1
  replace hr1 : s1.regs.rax.toBitVec.toNat = v1 := hr1
  have hv1 : v1 < 2 ^ 32 := hl1.lt32 hrep1.1.wf
  have hm1' : instListRevHF2 e vs.toArray 0 g.σ = .ok (v1, σ1) := by
    rw [← Loop.range_model e (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64 + 32#64) h32]; exact hm1
  obtain ⟨st1, -, hst1⟩ := instRev_store hm1'
  have hk1 : ConLecheX86.Prove.F11.Strict.Kept (y.a.d + vs.length) g.σ σ1 := by rw [hst1]; exact kept_store hs _ _
  refine wp_ent (P' := HMem y R ra t s.regs.rbp.toBitVec { g with σ := σ1, x := x1, φ := φ1, w80 := s.regs.r13.toBitVec }) ?_ ?_
  · rw [hmem_eq]
    simp only [KAt, bKCells_eq, Loc]
    rw [hxc, hsp, hs32]
    xent
  xrun hk
  xcut (.loop { g with σ := σ1, x := x1, φ := φ1, w80 := s.regs.r13.toBitVec } Q v1 ts vs 8)
  · refine ⟨hC.move hrep1 hgeo1 (.of_ext hext1) hφ1 hpad1 ⟨hC.l16, hC.l32, hC.l48⟩ ⟨rfl, rfl, by first | rfl | exact hC.df, rfl, rfl⟩,
      ⟨hB.move hk1 hext1 rfl rfl, hpos, h13e, hbx, ConLecheX86.Prove.F7.zx32 hr1 hv1, hl1⟩, trivial, hw8, ?_⟩
    rw [hrun]
    exact under_bind hm1'
  · exact hm

end

end ConLecheX86.F2.Prove.Head.WmHead
