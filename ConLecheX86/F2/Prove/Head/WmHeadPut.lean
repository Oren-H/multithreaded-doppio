import ConLecheX86.F2.Prove.Head.WmHeadTake
import ConLecheX86.F2.Prove.Head.WmHeadBase
import ConLecheX86.F2.Prove.F11.Strict.M3a

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE RangeA resH resOH)
open ConLecheX86.Prove.F7.WhnfCore (MA)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Infer.Body.Bind

namespace ConLecheX86.F2.Prove.Head.WmHead

/-! ## The places -/

/-- Up by `i` arguments. -/
theorem argAt_up (b : BitVec 64) {m i : Nat} (hm : m ≤ 8) (hi : i ≤ m) : argAt b (m - i) = argAt b m + BitVec.ofNat 64 (4 * i) := by
  unfold argAt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 80 - 4 * m + 4 * i = 80 - 4 * (m - i) by lia]

/-- How many arguments stand between two places: `subq`, `shrq $2`. -/
theorem argAt_count (a : BitVec 64) {i : Nat} (hi : i ≤ 8) : ((a + BitVec.ofNat 64 (4 * i) - a) >>> 2).toNat = i := by
  rw [show a + BitVec.ofNat 64 (4 * i) - a = BitVec.ofNat 64 (4 * i) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  lia

/-- The spine's units: those before the arguments, the first `i` arguments, the others. -/
theorem slots_split (b : BitVec 64) {l : List (BitVec 32)} {as : List Handle} (hl : l.length = 8) (hm : as.length ≤ 8) (h : l.drop (8 - as.length) = as.map (BitVec.ofNat 32))
    {i : Nat} (hi : i ≤ as.length) :
    X86WP.Heap.pointsToWords32 (b + 48#64) l = X86WP.Heap.pointsToWords32 (b + 48#64) (l.take (8 - as.length)) ∗
      X86WP.Heap.pointsToWords32 (argAt b as.length) ((as.take i).map (BitVec.ofNat 32)) ∗
        X86WP.Heap.pointsToWords32 (argAt b (as.length - i)) ((as.drop i).map (BitVec.ofNat 32)) := by
  rw [split32 (b + 48#64) l (8 - as.length) (by lia), h, split32 _ (as.map (BitVec.ofNat 32)) i (by rw [List.length_map]; exact hi), List.map_take, List.map_drop,
    argAt_up b hm hi, show b + 48#64 + BitVec.ofNat 64 (4 * (8 - as.length)) = argAt b as.length by
      unfold argAt; rw [BitVec.add_assoc, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ← BitVec.ofNat_add, show 48 + 4 * (8 - as.length) = 80 - 4 * as.length by lia]]

section

variable [XHost] {W : KView} {K : EnvV → Nat → Bool → KnotH} {num : EnvV → Handle → Nat}
variable {n : Nat} {y : KArgs (KView.withEnv W) HA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}

omit [XHost] in
/-- The two calls are the model's step. -/
theorem take_run {w₀ w e E' : Handle} {bs : List Handle} {i : Nat} {σ σ₁ σ₂ : RState} (h : takeLams σ.store bs.length w₀ = (w, i))
    (h1 : instListRevHF2 w (bs.take i).toArray 0 σ = .ok (e, σ₁)) (h2 : Red.mkAppRangeF2 e (bs.drop i).toArray 0 (bs.drop i).length σ₁ = .ok (E', σ₂)) :
    headTakeHF2 w₀ bs σ = .ok (E', σ₂) := by
  unfold headTakeHF2
  rw [get_bind, h]
  exact (rm_bind h1).trans h2

set_option maxHeartbeats 4000000 in
/-- **`wm_head__put`.** -/
theorem r_put {k : Nat} (hk : XInfixAt code k) {nir nma : Nat} (hnir : nir + 144 ≤ hNeed) (hnma : nma + 144 ≤ hNeed)
    (hrc : (instRevRangeCK (KView.withEnv W) nir).Meets 0 (Kraken.Labels.label! "inst_rev_range_c"))
    (han : (WhnfCore.mkAppNK W nma).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (hcf : CtxFree (KView.withEnv W)) (g : HG W) (Q : Handle) (ts vs : List Handle) (j : Nat) (w₀ : Handle) (bs : List Handle) (i : Nat) (w : Handle) :
    (cuts K num n y R ra t b).Region ((wmHeadC W K num n).Outcome 0 y R ra t) (.put g Q ts vs j w₀ bs i w) := by
  xenter hk
  obtain ⟨hC, hO, hj, hw8, hA, hi, htk, hr13, hrsi, hrun⟩ := hpre
  have F := hC.facts
  have hbp := hC.rbp
  have hsp := hC.rsp
  subst hbp
  have h8 := hA.le8
  have hG := hC.rep.1
  have hwf2 := hG.wf2
  have hwf := hG.wf
  have hw32 : w < 2 ^ 32 := hO.liveE.lt32 hwf
  have h32 : ∀ a ∈ bs, a < 2 ^ 32 := fun a ha => (hA.live a ha).lt32 hwf
  have h32t : ∀ a ∈ bs.take i, a < 2 ^ 32 := fun a ha => h32 a (List.mem_of_mem_take ha)
  have h32d : ∀ a ∈ bs.drop i, a < 2 ^ 32 := fun a ha => h32 a (List.mem_of_mem_drop ha)
  have hfr := F.fr
  have hs := hcf.strict hC.rep
  have hrl := s.regs.rbp.toBitVec.isLt
  have htop := F.top
  have htl := t.regs.rsp.toBitVec.isLt
  have hn2 : hNeed = 131072 := rfl
  have htlen : ((bs.take i).map (BitVec.ofNat 32)).length = i := by rw [List.length_map, List.length_take_of_le hi]
  have hdlen : ((bs.drop i).map (BitVec.ofNat 32)).length = bs.length - i := by rw [List.length_map, List.length_drop]
  have hrs' : s.regs.rsi.toBitVec = s.regs.r13.toBitVec + BitVec.ofNat 64 (4 * i) := by rw [hrsi, hr13]; exact argAt_up _ h8 hi
  have hxc := range_xcells (e := w) (d := 0) (top := s.regs.rsi.toBitVec) (a := s.regs.r13.toBitVec) (cs := (bs.take i).map (BitVec.ofNat 32)) (by rw [htlen]; exact hrs')
  have hs48 := slots_split s.regs.rbp.toBitVec hC.l48 h8 hA.aw hi
  rw [← hr13, ← hrsi] at hs48
  have h13N : s.regs.r13.toBitVec.toNat = s.regs.rbp.toBitVec.toNat + (80 - 4 * bs.length) := by
    rw [hr13]; unfold argAt; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hsiN : s.regs.rsi.toBitVec.toNat = s.regs.rbp.toBitVec.toNat + (80 - 4 * (bs.length - i)) := by
    rw [hrsi]; unfold argAt; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [hmem_eq] at hmem ⊢
  simp only [Loc] at hmem ⊢
  rw [← F.h15] at hmem ⊢
  xrun hk
  rw [hs48]
  xcallK hrc with ({ y with
      x := g.x, σ := g.σ, φ := g.φ,
      a := (⟨w, s.regs.rsi.toBitVec, (bs.take i).map (BitVec.ofNat 32), 0⟩ : RangeA) } : KArgs (KView.withEnv W) RangeA) (frame := F1)
  case hmem =>
    simp only [KAt, bKCells_eq]
    rw [hxc, hsp, ← F.h15]
    xent
  case h14 => exact F.h14
  case h15 => exact F.h15
  case hregs =>
    refine ⟨⟨ConLecheX86.Prove.F7.zx32 hO.r12 hw32, rfl, ?_, rfl, ?_, dec_live hwf hO.liveE, Loop.dec_of_live32 hwf2 (fun a ha => hA.live a (List.mem_of_mem_take ha)) h32t⟩, ?_, Or.inl rfl⟩
    · show ((s.regs.rsi.toBitVec - s.regs.r13.toBitVec) >>> 2).toNat = _
      rw [htlen, hrs']; exact argAt_count _ (by lia)
    · show 4 * ((bs.take i).map (BitVec.ofNat 32)).length ≤ s.regs.rsi.toBitVec.toNat
      rw [htlen, hsiN]; lia
    · intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h32t a ha)]
      exact hA.rng a (List.mem_of_mem_take ha)
  case hrep => exact hC.rep
  case hn => exact F.ftop
  case htop => exact F.ftop
  case hlo => exact hC.ent.slack
  case hneed => show y.lo.toNat + nir + 8 ≤ s.regs.rsp.toBitVec.toNat; have := F.low; lia
  case hacc => exact F.acc
  case hxacc =>
    show RdOK (s.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * ((bs.take i).map (BitVec.ofNat 32)).length)) (4 * ((bs.take i).map (BitVec.ofNat 32)).length)
    refine RdOK.within_wr hfr ?_
    rw [htlen, hrs', BitVec.add_sub_cancel]
    simp only [BitVec.toNat_sub, h13N]; lia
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
  have hm1' : instListRevHF2 w (bs.take i).toArray 0 g.σ = .ok (v1, σ1) := by
    rw [← Loop.range_model w s.regs.rsi.toBitVec h32t]; exact hm1
  obtain ⟨st1, -, hst1⟩ := instRev_store hm1'
  have hk1 : ConLecheX86.Prove.F11.Strict.Kept (y.a.d + vs.length) g.σ σ1 := by rw [hst1]; exact kept_store hs _ _
  have hxm : MA.xcells ⟨v1, s.regs.rsi.toBitVec, (bs.drop i).map (BitVec.ofNat 32), 0, bs.length - i⟩ =
      X86WP.Heap.pointsToWords32 s.regs.rsi.toBitVec ((bs.drop i).map (BitVec.ofNat 32)) := by
    delta MA.xcells; exact (Loop.words32_heap _ _).symm
  simp only [KAt, bKCells_eq]
  rw [hxc, hsp, ← F.h15]
  xrun hk
  xcallK han with ({ y with
      x := x1, σ := σ1, φ := φ1,
      a := (⟨v1, s.regs.rsi.toBitVec, (bs.drop i).map (BitVec.ofNat 32), 0, bs.length - i⟩ : MA) } : KArgs (KView.withEnv W) MA) (frame := F2)
  case hmem =>
    simp only [KAt, bKCells_eq]
    rw [hxm, hsp, ← F.h15]
    xent
  case h14 => exact F.h14
  case h15 => exact F.h15
  case hregs =>
    refine ⟨ConLecheX86.Prove.F7.zx32 hr1 hv1, rfl, rfl, ?_, Nat.zero_le _, Nat.le_of_eq hdlen.symm, ?_, hl1, ?_⟩
    · show ((s.regs.rbp.toBitVec + 80#64 - s.regs.rsi.toBitVec) >>> 2).toNat = bs.length - i
      have e : s.regs.rbp.toBitVec + 80#64 = s.regs.rsi.toBitVec + BitVec.ofNat 64 (4 * (bs.length - i)) := by
        rw [hrsi, ← argAt_up s.regs.rbp.toBitVec (m := bs.length - i) (i := bs.length - i) (by lia) (Nat.le_refl _), Nat.sub_self]; rfl
      rw [e]; exact argAt_count _ (by lia)
    · show s.regs.rsi.toBitVec.toNat + 4 * ((bs.drop i).map (BitVec.ofNat 32)).length < 2 ^ 64
      rw [hdlen, hsiN]; lia
    · intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h32d a ha)]
      exact (hA.live a (List.mem_of_mem_drop ha)).ext hext1
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hφ1 F.ftop
  case htop => exact Nat.le_trans hφ1 F.ftop
  case hlo => exact hC.ent.slack
  case hneed => show y.lo.toNat + nma + 8 ≤ s.regs.rsp.toBitVec.toNat; have := F.low; lia
  case hacc => exact F.acc.of_geom hgeo1
  case hxacc =>
    show RdOK s.regs.rsi.toBitVec (4 * ((bs.drop i).map (BitVec.ofNat 32)).length)
    refine RdOK.within_wr hfr ?_
    rw [hdlen]
    simp only [BitVec.toNat_sub, hsiN]; lia
  case harea => exact F.area
  case hal => exact F.al
  case hdf => first | rfl | exact hC.df
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of (KView.withEnv W) hg' hC.r14 hC.r15 Kept.intro (bend_any hm' (by xent))))
  case hret =>
  intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hpad2
  dsimp only at hm2 hres2 hrep2 hgeo2 hext2 hφ2 hpad2
  obtain ⟨hr2, hl2⟩ := hres2
  replace hr2 : s2.regs.rax.toBitVec.toNat = v2 := hr2
  have hv2 : v2 < 2 ^ 32 := hl2.lt32 hrep2.1.wf
  have hm2' : Red.mkAppRangeF2 v1 (bs.drop i).toArray 0 (bs.drop i).length σ1 = .ok (v2, σ2) := by
    have h := hm2
    change Red.mkAppRangeF2 v1 (((bs.drop i).map (BitVec.ofNat 32)).map BitVec.toNat).toArray 0 (bs.length - i) σ1 = _ at h
    rw [Loop.map_toNat_ofNat32 h32d] at h
    rw [List.length_drop]; exact h
  have hk2 : ConLecheX86.Prove.F11.Strict.Kept (y.a.d + vs.length) σ1 σ2 :=
    (ConLecheX86.F2.Prove.F11.Strict.M3a.st_Red_mkAppRange v1 _ 0 _ σ1 σ2 v2 hk1.strict hm2').1
  simp only [KAt, bKCells_eq]
  rw [hxm, hsp, ← F.h15]
  xrun hk
  xcut (.loop { g with σ := σ2, x := x2, φ := φ2 } Q v2 ts vs j)
  · refine ⟨hC.move hrep2 (hgeo1.trans hgeo2) (.of_ext (hext1.trans hext2)) (Nat.le_trans hφ2 hφ1) (KPadsKept.trans hext1 hext2 hpad1 hpad2) ⟨hC.l16, hC.l32, hC.l48⟩
        ⟨rfl, rfl, by first | rfl | exact hC.df, rfl, rfl⟩,
      ⟨hO.binds.move (hk1.trans hk2) (hext1.trans hext2) rfl rfl, hO.pos, hO.w80, hO.rbx, ConLecheX86.Prove.F7.zx32 hr2 hv2, hl2⟩, Nat.le_of_lt hj, hw8,
      hrun.trans (under_bind (take_run htk hm1' hm2'))⟩
  · rw [hmem_eq]
    simp only [Loc]
    rw [← F.h15, hs48]
    rw [← hsp] at hm ⊢
    xsep hm
  · show 100 + 32 * j < 100 + 32 * j + 1
    lia

end

end ConLecheX86.F2.Prove.Head.WmHead
