import ConLecheX86.F2.Prove.Lvl.Nf.GoTail
import ConLecheX86.F2.Prove.Lvl.Nf.Side

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Nf
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Lvl.Nf

/-! ## Facts -/

theorem wide32 (w : BitVec 32) : (BitVec.setWidth 64 w).toNat = w.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans w.isLt (by decide))

theorem narrow32 {b : BitVec 64} (h : b.toNat < 2 ^ 32) : (BitVec.setWidth 32 b).toNat = b.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt h

theorem narrow_wide {b : BitVec 64} (h : b.toNat < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.setWidth 32 b)).toNat = b.toNat := by rw [wide32, narrow32 h]

theorem isMax_eq {l : Level} (h : isMax l = true) : ∃ a c, l = .max a c := by
  cases l <;> first | exact ⟨_, _, rfl⟩ | cases h

/-- A level larger than all that was kept since has no list yet. -/
theorem new_of_keys {σ σ' : St} {l : Level} {n : Nat} (h : σ.get l = none) (hk : Keys σ σ' n) (hn : n < sizeOf l) : σ'.get l = none := by
  unfold St.get
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro q hq
  rw [beq_iff_eq]
  rintro rfl
  rcases hk q hq with hq | hq
  · exact get_no h q hq rfl
  · lia

/-- The locals below the spine's node, for both loops. -/
theorem locals_split (r : BitVec 64) : memRegion (r + 4#64) 60 = memRegion (r + 4#64) 4 ∗ memRegion (r + 8#64) 8 ∗ memRegion (r + 16#64) 48 := by
  have h1 := memRegion_split (r + 4#64) 4 56 (by decide)
  have h2 := memRegion_split (r + 8#64) 8 48 (by decide)
  rw [show (60 : Nat) = 4 + 56 from rfl, h1, show r + 4#64 + BitVec.ofNat 64 4 = r + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show (56 : Nat) = 8 + 48 from rfl, h2, show r + 8#64 + BitVec.ofNat 64 8 = r + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- The locals of both loops are the 64 bytes. -/
theorem fst_any (r : BitVec 64) (v : BitVec 32) : (r ↦₃₂ v) ∗ memRegion (r + 4#64) 4 ∗ memRegion (r + 8#64) 8 ∗ memRegion (r + 16#64) 48 ⊢ anyL r := by
  have h := pointsToBytes_memRegion r (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h
  have h1 : memRegion r 64 = memRegion r 4 ∗ memRegion (r + 4#64) 60 := memRegion_split r 4 60 (by decide)
  rw [locals_split] at h1
  unfold anyL
  rw [h1]
  exact sepConj_mono_left h

theorem snd_any (r : BitVec 64) (v : BitVec 32) (e : BitVec 64) : sndL r v e ⊢ anyL r :=
  entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _)))) (fst_any r v)

variable [XHost]

omit [XHost] in
theorem pool_ne' {F : BitVec 64} (hF : F.toNat + 241096 < 2 ^ 64) {i : Nat} (hi : i ≤ 5200) : At (F + 33096#64) i ≠ 0#64 := by
  have h : (F + 33096#64).toNat = F.toNat + 33096 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  exact At_ne_zero (by lia) (by lia) hi

/-- A place of the pool is not address 0. -/
theorem pool_ne {F : BitVec 64} (hF : FrameOK F) {i : Nat} (hi : i ≤ 5200) : At (F + 33096#64) i ≠ 0#64 := pool_ne' hF.top hi

theorem Env.below {x : GoA} {d : Nat} {lo : BitVec 64} {t : MachineData} (h : Env x d lo t) : StackArea lo (Nf.bas t - 8#64) := by
  have h2 := h.room
  have := h.area.below (n := 80) (by lia)
  rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = Nf.bas t - 8#64 by unfold Nf.bas; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this

section
variable {k : Nat} (hk : XInfixAt Go.code k) (x : GoA) (d : Nat) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData)
include hk

set_option maxHeartbeats 4000000 in
theorem r_mfirst (hside : sideC.Meets (Kraken.Labels.label! "lvl_nf_side")) (hgo : (goAt d).Meets (Kraken.Labels.label! "lvl_nf_go")) (f : Fr) (σ : St) (v : BitVec 32) (a c : Level) :
    Goal x d lo R ra t (.mFirst f σ v a c) := by
  xenter hk
  obtain ⟨hE, hG, hv, hsz, hmx, hrun⟩ := hpre
  obtain ⟨b1, b2, b3⟩ := hE.bas
  obtain ⟨hrs, hws⟩ := hE.stk
  have hsa := hE.below
  have hsp := hG.sp
  have har := hE.ar
  have hrB := har.rd
  have h15 : s.regs.r15.toBitVec = x.B := (congrArg UInt64.toBitVec hG.r15).trans hE.r15
  have hbpF : s.regs.rbp.toBitVec = x.F := (congrArg UInt64.toBitVec hG.rbp).trans hE.rbp
  have hdf := hG.df
  simp only [cutMem]
  unfold BM fstL
  rw [← hsp] at hrs hws hsa b1 b3 ⊢
  rw [locals_split]
  xrun hk
  refine wpS_callP hside (⟨x.toAr, v.toNat, a, c⟩ : SideA) lo
    (F := ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₃₂ v) ∗ memRegion (s.regs.rsp.toBitVec + 4#64) 4 ∗
      memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 48 ∗ FrM x.F f ∗ R)
    ?_ hdf hsa (by show lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia) ⟨har, h15, wide32 v, hv⟩ ?_
  · show _ ⊢ _ ∗ (X86WP.Heap.pointsToWords32 x.B x.us ∗ _)
    xent
  rintro - s1 ⟨g12, g13, gp, gq⟩
  have gp' : x.st.decodeL s1.regs.rax.toBitVec.toNat = some (side a c).1 := gp
  have gq' : x.st.decodeL s1.regs.rdx.toBitVec.toNat = some (side a c).2 := gq
  have hp32 := decodeL_lt32 har.wf.toWF gp'
  have hq32 := decodeL_lt32 har.wf.toWF gq'
  show wpS _ _ _ _ (Satisfies (_ ∗ (X86WP.Heap.pointsToWords32 x.B x.us ∗ _)))
  simp only [afterP]
  xrun hk
  have r12' : s1.regs.r12.toBitVec = At (x.F + 33096#64) σ.pool.length := (congrArg UInt64.toBitVec g12).trans hG.r12
  have r13' : s1.regs.r13.toBitVec.toNat = σ.b := (congrArg (fun r : UInt64 => r.toBitVec.toNat) g13).trans hG.r13
  refine wpS_callP hgo (⟨x.toAr, x.F, f, d, σ, s1.regs.rax.toBitVec.toNat, (side a c).1⟩ : GoA) lo
    (F := ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₃₂ BitVec.setWidth 32 s1.regs.rdx.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec + 4#64) 4 ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 48 ∗ R)
    ?_ rfl hsa (by show lo.toNat + (80 * d + 64) + 8 ≤ s.regs.rsp.toBitVec.toNat; lia) ⟨⟨hE.fr, har, hbpF, h15, narrow_wide hp32, gp', r12', r13', hG.st, hG.ok⟩, rfl⟩ ?_
  · show _ ⊢ _ ∗ ((X86WP.Heap.pointsToWords32 x.B x.us ∗ FrM x.F f) ∗ _)
    xent
  rintro f1 s2 ⟨hL1, hres1⟩
  have hlt := side_size a c
  have hlt2 := side_lt a c
  have hdq : x.st.decodeL (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rdx.toBitVec)).toNat = some (side a c).2 := by rw [narrow_wide hq32]; exact gq'
  obtain ⟨hlen, htg⟩ := lv_tag har.wf har.ar hdq
  have hj : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rdx.toBitVec)).toNat < x.us.length := by lia
  rw [← h15] at hrB
  show wpS _ _ _ _ (Satisfies (_ ∗ ((X86WP.Heap.pointsToWords32 x.B x.us ∗ FrM x.F f1) ∗ _)))
  rw [← h15]
  have hres : GoRes { x with d := d } f1 s2 (go d (side a c).1 σ) := hres1
  cases hg : go d (side a c).1 σ with
  | none =>
    rw [hg] at hres
    have hax : s2.regs.rax.toBitVec = 0#64 := hres
    simp only [afterP]
    xrun hk
    xcut (.fail f1)
    · exact ⟨hE, ⟨hsp, hG.rbp, hG.r15, hG.r14, rfl⟩, hL1, by rw [hrun, first_max, hg]; rfl⟩
    · simp only [cutMem]
      refine Satisfies.mono (BM_any (L := fstL (bas t) (BitVec.setWidth 32 s1.regs.rdx.toBitVec)) (by unfold fstL; rw [locals_split]; exact fst_any _ _)) ?_
      unfold BM fstL
      rw [← hsp, locals_split, ← h15]
      xsep hm
    · show 0 < 50000 + sizeOf x.l + sizeOf (Level.max a c); lia
  | some q =>
    obtain ⟨r1, σ1⟩ := q
    rw [hg] at hres
    obtain ⟨hf1, h12a, h13a, hst1⟩ := hres
    have W1 := go_ok d hG.ok hg
    have hne0 : s2.regs.rax.toBitVec ≠ 0#64 := by rw [hf1.1]; exact pool_ne hE.fr (Nat.le_trans W1.le (Nat.le_trans W1.inn W1.ok.pool))
    simp only [afterP]
    xrun hk
    ·
      rename_i h1
      rw [htg] at h1
      have hm2 := (tag_max _).mp h1
      obtain ⟨a', c', hac⟩ := isMax_eq hm2
      xcut (.mFirst f1 σ1 (BitVec.setWidth 32 s1.regs.rdx.toBitVec) a' c')
      · refine ⟨hE, ⟨⟨hsp, hG.rbp, hG.r15, hG.r14, rfl⟩, hG.rbx, h12a, h13a, W1.ok.steps, hst1, W1.ok, new_of_keys hG.new W1.keys (by lia)⟩, ?_, by rw [← hac]; lia, hmx, ?_⟩
        · rw [narrow32 hq32, gq', hac]
        · rw [hrun, first_max, hg]
          dsimp only
          rw [ite_eq_left hm2, hac]
      · simp only [cutMem]
        unfold BM fstL
        rw [← hsp, locals_split, ← h15]
        xsep hm
      · show 50000 + sizeOf x.l + sizeOf (Level.max a' c') < 50000 + sizeOf x.l + sizeOf (Level.max a c)
        rw [← hac]; lia
    ·
      rename_i h1
      rw [htg] at h1
      have hm2 : ¬ isMax (side a c).2 = true := fun h => by rw [(tag_max _).mpr h] at h1; exact absurd h1 (by decide)
      refine wpS_callP hgo (⟨x.toAr, x.F, f1, d, σ1, (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rdx.toBitVec)).toNat, (side a c).2⟩ : GoA) lo
        (F := ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₃₂ BitVec.setWidth 32 s1.regs.rdx.toBitVec) ∗
          memRegion (s.regs.rsp.toBitVec + 4#64) 4 ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 48 ∗ R)
        ?_ rfl hsa (by show lo.toNat + (80 * d + 64) + 8 ≤ s.regs.rsp.toBitVec.toNat; lia) ⟨⟨hE.fr, har, hbpF, h15, rfl, hdq, h12a, h13a, hst1, W1.ok⟩, rfl⟩ ?_
      · show _ ⊢ _ ∗ ((X86WP.Heap.pointsToWords32 x.B x.us ∗ FrM x.F f1) ∗ _)
        rw [← h15]
        xent
      rintro f2 s3 ⟨hL2, hres2⟩
      show wpS _ _ _ _ (Satisfies (_ ∗ ((X86WP.Heap.pointsToWords32 x.B x.us ∗ FrM x.F f2) ∗ _)))
      rw [← h15]
      have hres' : GoRes { x with d := d } f2 s3 (go d (side a c).2 σ1) := hres2
      cases hg2 : go d (side a c).2 σ1 with
      | none =>
        rw [hg2] at hres'
        have hax : s3.regs.rax.toBitVec = 0#64 := hres'
        simp only [afterP]
        xrun hk
        xcut (.fail f2)
        · exact ⟨hE, ⟨hsp, hG.rbp, hG.r15, hG.r14, rfl⟩, hL2, by rw [hrun, first_max, hg]; dsimp only; rw [ite_eq_right hm2, hg2]; rfl⟩
        · simp only [cutMem]
          refine Satisfies.mono (BM_any (L := fstL (bas t) (BitVec.setWidth 32 s1.regs.rdx.toBitVec)) (by unfold fstL; rw [locals_split]; exact fst_any _ _)) ?_
          unfold BM fstL
          rw [← hsp, locals_split, ← h15]
          xsep hm
        · show 0 < 50000 + sizeOf x.l + sizeOf (Level.max a c); lia
      | some q =>
        obtain ⟨r2, σ2⟩ := q
        rw [hg2] at hres'
        obtain ⟨hf2, h12b, h13b, hst2⟩ := hres'
        have W2 := go_ok d W1.ok hg2
        have hne1 : s3.regs.rax.toBitVec ≠ 0#64 := by rw [hf2.1]; exact pool_ne hE.fr (Nat.le_trans W2.le (Nat.le_trans W2.inn W2.ok.pool))
        obtain ⟨a0, c0, hl⟩ := isMax_eq hmx
        have hh32 := decodeL_lt32 har.wf.toWF hE.dl
        have hbx := hG.rbx
        simp only [afterP]
        xrun hk
        xcut (.mSecond f2 σ2 (BitVec.setWidth 32 s.regs.rbx.toBitVec) a0 c0 [] σ2.b)
        · refine ⟨hE, ⟨⟨hsp, hG.rbp, hG.r15, hG.r14, rfl⟩, hG.rbx, h12b, h13b, W2.ok.steps, hst2, W2.ok,
            new_of_keys (new_of_keys hG.new W1.keys (by lia)) W2.keys (by lia)⟩, ?_, by rw [hl]; exact Nat.le_refl _, W2.ok.pool, rfl, ?_⟩
          · rw [narrow32 (by rw [hbx]; exact hh32), hbx, ← hl]; exact hE.dl
          · rw [hrun, first_max, hg]
            dsimp only
            rw [ite_eq_right hm2, hg2, ← hl]; rfl
        · simp only [cutMem, List.length_nil, Nat.add_zero]
          unfold BM sndL
          rw [← hsp, ← h15, ← h12b]
          xsep hm
        · show 40000 + sizeOf (Level.max a0 c0) < 50000 + sizeOf x.l + sizeOf (Level.max a c)
          rw [← hl]; lia
end

end ConLecheX86.F2.Prove.Lvl.Nf
