import ConLecheX86.F2.Prove.Lvl.Nf.GoMake
import ConLecheX86.F2.Prove.Lvl.Nf.GoImax

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Nf
open ConLecheX86.F2.Prove.Lvl.Zeroness (lnode kids_units)
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Lvl.Nf

/-- The locals as cells: nothing said, but for the seventh word. -/
def locL (r v : BitVec 64) : SepProp := memRegion r 8 ∗ memRegion (r + 8#64) 8 ∗ memRegion (r + 16#64) 8 ∗ memRegion (r + 24#64) 8 ∗ memRegion (r + 32#64) 8 ∗ memRegion (r + 40#64) 8 ∗
  ((r + 48#64) ↦₆₄ v) ∗ memRegion (r + 56#64) 8

theorem loc8 (r : BitVec 64) : anyL r = memRegion r 8 ∗ memRegion (r + 8#64) 8 ∗ memRegion (r + 16#64) 8 ∗ memRegion (r + 24#64) 8 ∗ memRegion (r + 32#64) 8 ∗ memRegion (r + 40#64) 8 ∗
    memRegion (r + 48#64) 8 ∗ memRegion (r + 56#64) 8 := by
  have st : ∀ o n, n ≤ 64 → memRegion (r + BitVec.ofNat 64 o) (8 + n) = memRegion (r + BitVec.ofNat 64 o) 8 ∗ memRegion (r + BitVec.ofNat 64 (o + 8)) n := fun o n h => by
    rw [memRegion_split (r + BitVec.ofNat 64 o) 8 n (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
  have z : r = r + BitVec.ofNat 64 0 := (BitVec.add_zero r).symm
  unfold anyL
  rw [show memRegion r 64 = memRegion (r + BitVec.ofNat 64 0) 64 by rw [← z], st 0 56 (by decide), st 8 48 (by decide), st 16 40 (by decide), st 24 32 (by decide), st 32 24 (by decide),
    st 40 16 (by decide), st 48 8 (by decide), ← z]

theorem shE (a b l0 l1 l2 l3 l4 l5 e l7 g : SepProp) : a ∗ b ∗ (l0 ∗ l1 ∗ l2 ∗ l3 ∗ l4 ∗ l5 ∗ e ∗ l7) ∗ g = e ∗ (a ∗ b ∗ (l0 ∗ l1 ∗ l2 ∗ l3 ∗ l4 ∗ l5 ∗ l7) ∗ g) := by ac_rfl

variable [XHost]

/-- A run over the body's memory may name the seventh local. -/
theorem wpS_loc {x : GoA} {lo : BitVec 64} {R : SepProp} {ra : Int64} {t : MachineData} {f : Fr} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (h : ∀ v, wpS p Q E s (Satisfies (BM x lo R ra t (locL (bas t) v) f))) : wpS p Q E s (Satisfies (BM x lo R ra t (anyL (bas t)) f)) := by
  intro m ⟨hh, hp, hk⟩
  unfold BM at hp
  rw [loc8, shE, memRegion_eight (bas t + 48#64), sepExists_sepConj] at hp
  obtain ⟨v, hp⟩ := hp
  refine h v m ⟨hh, ?_, hk⟩
  unfold BM locL
  rw [shE]
  exact hp

omit [XHost] in
/-- The first two locals are given back. -/
theorem loc2 (r c0 c1 v : BitVec 64) : (r ↦₆₄ c0) ∗ ((r + 8#64) ↦₆₄ c1) ∗ memRegion (r + 16#64) 8 ∗ memRegion (r + 24#64) 8 ∗ memRegion (r + 32#64) 8 ∗ memRegion (r + 40#64) 8 ∗
    ((r + 48#64) ↦₆₄ v) ∗ memRegion (r + 56#64) 8 ⊢ anyL r := by
  rw [loc8]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (pointsTo64_memRegion _ _)))))))

omit [XHost] in
/-- The first four locals are given back. -/
theorem loc4 (r c0 c1 c2 c3 v : BitVec 64) : (r ↦₆₄ c0) ∗ ((r + 8#64) ↦₆₄ c1) ∗ ((r + 16#64) ↦₆₄ c2) ∗ ((r + 24#64) ↦₆₄ c3) ∗ memRegion (r + 32#64) 8 ∗ memRegion (r + 40#64) 8 ∗
    ((r + 48#64) ↦₆₄ v) ∗ memRegion (r + 56#64) 8 ⊢ anyL r := by
  rw [loc8]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _)))))))

seal At

section
variable {k : Nat} (hk : XInfixAt Go.code k) (x : GoA) (d : Nat) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData)
include hk

set_option maxHeartbeats 8000000 in
theorem r_imax (hgo : (goAt d).Meets (Kraken.Labels.label! "lvl_nf_go")) (f : Fr) (a c : Level) : Goal x d lo R ra t (.imax f a c) := by
  xenter hk
  obtain ⟨hE, hL, hl, hgs⟩ : Env x d lo t ∧ Live x d t f x.σ x.σ.pool.length x.σ.b s ∧ x.l = .imax a c ∧ go x.d x.l x.σ = kRight d x.l a (go d c x.σ) := hpre
  obtain ⟨hwf, har, hrd⟩ := hE.ar
  have hcap := hwf.cap_le
  have hlenc := har.len
  obtain ⟨b1, b2, b3⟩ := hE.bas
  obtain ⟨hrs, hws⟩ := hE.stk
  have hsp : bas t = s.regs.rsp.toBitVec := hL.sp.symm
  have hbp : x.F = s.regs.rbp.toBitVec := by rw [hL.rbp]; exact hE.rbp.symm
  have hB : x.B = s.regs.r15.toBitVec := by rw [hL.r15]; exact hE.r15.symm
  have hrbx := hL.rbx
  have hPO := hE.pool
  obtain ⟨ha, hc, hv, -, -, hda, hdc⟩ := decodeL_inv (hl ▸ hE.dl)
  obtain ⟨hlen, htag, hfo⟩ := lnode hwf har hv
  replace hfo : u64At x.us (s.regs.rbx.toBitVec.toNat + 2) = pack ha hc := by rw [hrbx]; exact hfo
  obtain ⟨hka, hkc⟩ := kids_units hfo (decodeL_lt32 hwf.toWF hda) (decodeL_lt32 hwf.toWF hdc)
  have hj : s.regs.rbx.toBitVec.toNat + 6 ≤ x.us.length := by omega
  have har1 : StackArea lo (s.regs.rsp.toBitVec - 8#64) := by rw [← hsp]; exact hE.under
  have hneed : lo.toNat + goNeed d + 8 ≤ s.regs.rsp.toBitVec.toNat := by rw [← hsp]; unfold goNeed; omega
  have hsa : sizeOf a < sizeOf x.l := by rw [hl]; simp only [Level.imax.sizeOf_spec]; omega
  have hsc : sizeOf c < sizeOf x.l := by rw [hl]; simp only [Level.imax.sizeOf_spec]; omega
  simp only [cutMem]
  refine wpS_loc (fun re => ?_)
  unfold BM locL
  rw [hsp]
  rw [hbp]
  rw [hB] at hrd ⊢
  rw [hsp] at hrs hws
  xrun hk
  refine wpS_callP hgo ⟨⟨s.regs.r15.toBitVec, x.st, x.us⟩, s.regs.rbp.toBitVec, f, d, x.σ, hc, c⟩ lo
    (F := ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ locL s.regs.rsp.toBitVec re ∗ R) ?_ hL.df har1 hneed ?_ ?_
  · show _ ⊢ memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us ∗ FrM s.regs.rbp.toBitVec f) ∗ _)
    unfold locL
    xent
  · exact ⟨⟨hbp ▸ hE.fr, hB ▸ hE.ar, rfl, rfl, hkc, hdc, hbp ▸ hL.r12, hL.r13, hL.st, hL.ok⟩, rfl⟩
  · intro y s' hres
    obtain ⟨hyl, hres⟩ := hres
    have hres : GoRes ⟨⟨s.regs.r15.toBitVec, x.st, x.us⟩, s.regs.rbp.toBitVec, f, d, x.σ, hc, c⟩ y s' (go d c x.σ) := hres
    unfold afterP
    dsimp only
    show wpS _ _ _ _ (Satisfies (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us ∗ FrM s.regs.rbp.toBitVec y) ∗ _)))
    unfold locL
    cases hgo1 : go d c x.σ with
    | none =>
      rw [hgo1] at hres hgs
      have h0 : s'.regs.rax.toBitVec = 0#64 := hres
      xrun hk
      xcut (.fail y)
      · exact ⟨hE, ⟨hL.sp, hL.rbp, hL.r15, hL.r14, rfl⟩, hyl, hgs⟩
      · simp only [cutMem]
        unfold BM
        rw [hsp, hbp, hB, loc8]
        refine Satisfies.mono ?_ hm
        refine entails_trans (Q := ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ re) ∗ (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us ∗
          FrM s.regs.rbp.toBitVec y) ∗ (((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (memRegion s.regs.rsp.toBitVec 8 ∗
          memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 24#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 32#64) 8 ∗
          memRegion (s.regs.rsp.toBitVec + 40#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 56#64) 8) ∗ R)))) (by xent) (entails_trans (sepConj_mono_left (pointsTo64_memRegion _ _)) ?_)
        xent
      · show cutMeas x _ < cutMeas x _
        simp only [cutMeas]; omega
    | some q =>
      obtain ⟨rc, σ₁⟩ := q
      rw [hgo1] at hres hgs
      obtain ⟨⟨h1, h2⟩, h3, h4, hS⟩ := hres
      dsimp only at h1 h2 h3 h4 hS
      rw [← hbp] at h1 h2 h3
      have w := go_ok d hL.ok hgo1
      have wl := w.le
      have wi := w.inn
      have wp := w.ok.pool
      have wn := go_new hL.ok hgo1 hL.new hsc
      have hne : s'.regs.rax.toBitVec ≠ 0#64 := by rw [h1]; exact At_ne_zero hPO.1 hPO.2 (by omega)
      have heq : s'.regs.rax.toBitVec = s'.regs.rdx.toBitVec ↔ rc.1 = rc.2 := by rw [h1, h2]; exact At_inj hPO.2 (by omega) (by omega)
      xrun hk
      ·
        rename_i h0
        have hrr : rc.1 = rc.2 := heq.mp h0
        xcut (.keep y σ₁ rc)
        · refine ⟨hE, ⟨⟨hL.sp, hL.rbp, hL.r15, hL.r14, rfl⟩, hL.rbx, h3, h4, w.ok.steps, hS, w.ok, wn⟩, wl, wi, ⟨h1, h2⟩, ?_⟩
          rw [hgs]; exact ite_eq_left hrr
        · simp only [cutMem]
          refine Satisfies.mono (BM_any (by rw [hsp]; exact loc2 _ s'.regs.rax.toBitVec s'.regs.rdx.toBitVec re)) ?_
          unfold BM
          rw [hsp, hbp, hB]
          xsep hm
        · show cutMeas x _ < cutMeas x _
          simp only [cutMeas]; omega
      rename_i h0
      have hrr : ¬ rc.1 = rc.2 := fun h => by rw [heq.mpr h] at h0; simp at h0
      have hgs1 : go x.d x.l x.σ = kLeft x.l rc (go d a σ₁) := by rw [hgs]; exact ite_eq_right hrr
      refine wpS_callP hgo ⟨⟨s.regs.r15.toBitVec, x.st, x.us⟩, s.regs.rbp.toBitVec, y, d, σ₁, ha, a⟩ lo
        (F := ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec ↦₆₄ s'.regs.rax.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ s'.regs.rdx.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 24#64) 8 ∗
          memRegion (s.regs.rsp.toBitVec + 32#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 40#64) 8 ∗ ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ re) ∗ memRegion (s.regs.rsp.toBitVec + 56#64) 8) ∗ R)
        ?_ rfl har1 hneed ?_ ?_
      · show _ ⊢ memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us ∗ FrM s.regs.rbp.toBitVec y) ∗ _)
        xent
      · exact ⟨⟨hbp ▸ hE.fr, hB ▸ hE.ar, rfl, rfl, hka, hda, hbp ▸ h3, h4, hS, w.ok⟩, rfl⟩
      · intro y2 s2 hres2
        obtain ⟨hyl2, hres2⟩ := hres2
        have hres2 : GoRes ⟨⟨s.regs.r15.toBitVec, x.st, x.us⟩, s.regs.rbp.toBitVec, y, d, σ₁, ha, a⟩ y2 s2 (go d a σ₁) := hres2
        unfold afterP
        dsimp only
        show wpS _ _ _ _ (Satisfies (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us ∗ FrM s.regs.rbp.toBitVec y2) ∗ _)))
        clear hres
        cases hgo2 : go d a σ₁ with
        | none =>
          rw [hgo2] at hres2 hgs1
          have h0 : s2.regs.rax.toBitVec = 0#64 := hres2
          xrun hk
          xcut (.fail y2)
          · exact ⟨hE, ⟨hL.sp, hL.rbp, hL.r15, hL.r14, rfl⟩, hyl2, hgs1⟩
          · simp only [cutMem]
            refine Satisfies.mono (BM_any (by rw [hsp]; exact loc2 _ s'.regs.rax.toBitVec s'.regs.rdx.toBitVec re)) ?_
            unfold BM
            rw [hsp, hbp, hB]
            xsep hm
          · show cutMeas x _ < cutMeas x _
            simp only [cutMeas]; omega
        | some q =>
          obtain ⟨rl, σ₂⟩ := q
          rw [hgo2] at hres2 hgs1
          obtain ⟨⟨g1, g2⟩, g3, g4, hS2⟩ := hres2
          dsimp only at g1 g2 g3 g4 hS2
          rw [← hbp] at g1 g2 g3
          have v := go_ok d w.ok hgo2
          have vl := v.le
          have vi := v.inn
          have vp := v.ok.pool
          have vx := v.ext.pool.length_le
          have vn := go_new w.ok hgo2 wn hsa
          have hne2 : s2.regs.rax.toBitVec ≠ 0#64 := by rw [g1]; exact At_ne_zero hPO.1 hPO.2 (by omega)
          have heq2 : s2.regs.rax.toBitVec = s2.regs.rdx.toBitVec ↔ rl.1 = rl.2 := by rw [g1, g2]; exact At_inj hPO.2 (by omega) (by omega)
          have heq3 : s'.regs.rax.toBitVec = s2.regs.rax.toBitVec ↔ rl.1 = rc.1 := by rw [g1, h1]; exact (At_inj hPO.2 (by omega) (by omega)).trans eq_comm
          have hkeep : rl.1 = rl.2 ∨ rl.1 = rc.1 → go x.d x.l x.σ = St.keep σ₂ x.l rc := fun h => by rw [hgs1]; exact ite_eq_left h
          xrun hk
          ·
            rename_i h5 h6
            have n1 : ¬ (rl.1 = rl.2 ∨ rl.1 = rc.1) := by
              rintro (h | h)
              · rw [heq2.mpr h] at h5; simp at h5
              · rw [heq3.mpr h] at h6; simp at h6
            xcut (.iCond y2 σ₂ rc rl [] 0 σ₂.b re)
            · refine ⟨hE, ⟨⟨hL.sp, hL.rbp, hL.r15, hL.r14, rfl⟩, hL.rbx, g3, g4, v.ok.steps, hS2, v.ok, vn⟩, ⟨by omega, Nat.le_trans wi vx, vl, vi⟩, wl, Or.inr (by omega), vp, rfl, ?_⟩
              rw [hgs1]; exact ite_eq_right n1
            · simp only [cutMem, List.length_nil, Nat.add_zero]
              rw [← h1, ← h2, ← g1, ← g2, ← g3]
              unfold BM imL
              rw [hsp, hbp, hB]
              xsep hm
            · show cutMeas x _ < cutMeas x _
              simp only [cutMeas]; omega
          ·
            rename_i h0
            xcut (.keep y2 σ₂ rc)
            · exact ⟨hE, ⟨⟨hL.sp, hL.rbp, hL.r15, hL.r14, rfl⟩, hL.rbx, g3, g4, v.ok.steps, hS2, v.ok, vn⟩, wl, Nat.le_trans wi vx, ⟨h1, h2⟩, hkeep (Or.inl (heq2.mp h0))⟩
            · simp only [cutMem]
              refine Satisfies.mono (BM_any (by rw [hsp]; exact loc4 _ s'.regs.rax.toBitVec s'.regs.rdx.toBitVec s2.regs.rax.toBitVec s2.regs.rdx.toBitVec re)) ?_
              unfold BM
              rw [hsp, hbp, hB]
              xsep hm
            · show cutMeas x _ < cutMeas x _
              simp only [cutMeas]; omega
          ·
            rename_i h0
            xcut (.keep y2 σ₂ rc)
            · exact ⟨hE, ⟨⟨hL.sp, hL.rbp, hL.r15, hL.r14, rfl⟩, hL.rbx, g3, g4, v.ok.steps, hS2, v.ok, vn⟩, wl, Nat.le_trans wi vx, ⟨h1, h2⟩, hkeep (Or.inr (heq3.mp h0))⟩
            · simp only [cutMem]
              refine Satisfies.mono (BM_any (by rw [hsp]; exact loc4 _ s'.regs.rax.toBitVec s'.regs.rdx.toBitVec s2.regs.rax.toBitVec s2.regs.rdx.toBitVec re)) ?_
              unfold BM
              rw [hsp, hbp, hB]
              xsep hm
            · show cutMeas x _ < cutMeas x _
              simp only [cutMeas]; omega

end

end ConLecheX86.F2.Prove.Lvl.Nf
