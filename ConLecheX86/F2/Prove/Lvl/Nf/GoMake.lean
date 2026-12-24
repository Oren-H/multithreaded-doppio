import ConLecheX86.F2.Prove.Lvl.Nf.GoHead

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Nf
open ConLecheX86.Prove.Lvl.Zeroness (tagNe)
open ConLecheX86.F2.Prove.Lvl.Zeroness (lnode kids_units)
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Lvl.Nf

variable [XHost]

/-- The stack area with the 72 bytes of the frame apart. -/
theorem area_split {x : GoA} {d : Nat} {lo : BitVec 64} {t : MachineData} (hE : Env x d lo t) : memRegion lo (t.regs.rsp.toBitVec.toNat - lo.toNat) =
    memRegion lo ((bas t).toNat - lo.toNat) ∗ (memRegion (bas t) 64 ∗ memRegion (bas t + 64#64) 8) := by
  obtain ⟨h1, h2, h3⟩ := hE.bas
  rw [← h1, show (bas t).toNat + 72 - lo.toNat = ((bas t).toNat - lo.toNat) + 72 by lia, memRegion_split lo _ 72 (by have := t.regs.rsp.toBitVec.isLt; lia)]
  have e2 : lo + BitVec.ofNat 64 ((bas t).toNat - lo.toNat) = bas t := by
    apply BitVec.eq_of_toNat_eq
    have := (bas t).isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [e2, show (72 : Nat) = 64 + 8 from rfl, memRegion_split (bas t) 64 8 (by decide)]

/-- Where the stack stands for a call out of the body. -/
theorem Env.under {x : GoA} {d : Nat} {lo : BitVec 64} {t : MachineData} (h : Env x d lo t) : StackArea lo (Nf.bas t - 8#64) := by
  have h1 := h.room
  rw [show Nf.bas t - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 80 by unfold Nf.bas; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  exact h.area.below (by lia)

theorem Env.pool {x : GoA} {d : Nat} {lo : BitVec 64} {t : MachineData} (h : Env x d lo t) : 0 < (x.F + 33096#64).toNat ∧ (x.F + 33096#64).toNat + 208000 < 2 ^ 64 := by
  have := h.fr.top
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia

seal At

section
variable {k : Nat} (hk : XInfixAt Go.code k) (x : GoA) (d : Nat) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData)
include hk

set_option maxHeartbeats 8000000 in
theorem r_make (hgo : (goAt d).Meets (Kraken.Labels.label! "lvl_nf_go")) (hG : Give x lo t) : Goal x d lo R ra t .make := by
  xenter hk
  obtain ⟨hE, hM⟩ : Env x d lo t ∧ Mk x t s := hpre
  obtain ⟨-, -, -, -, a5, a6, a7, a8, a9, a10⟩ := hG.args
  change t.regs.rdi.toBitVec.toNat = x.h at a5
  change t.regs.r12.toBitVec = _ at a7
  change t.regs.r13.toBitVec.toNat = _ at a8
  obtain ⟨hwf, har, hrd⟩ := hE.ar
  have hcap := hwf.cap_le
  have hlenc := har.len
  obtain ⟨b1, b2, b3⟩ := hE.bas
  obtain ⟨hrs, hws⟩ := hE.stk
  have hFw := hE.fr.wr
  have hbp : x.F = s.regs.rbp.toBitVec := by rw [hM.rbp]; exact hE.rbp.symm
  have hB : x.B = s.regs.r15.toBitVec := by rw [hM.r15]; exact hE.r15.symm
  have hdi : s.regs.rdi.toBitVec.toNat = x.h := by rw [hM.rdi]; exact a5
  have hrsp : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hM.rsp]
  have hba : bas t = s.regs.rsp.toBitVec - 72#64 := by unfold bas; rw [hrsp]
  have hbb : bas t + 64#64 = s.regs.rsp.toBitVec - 8#64 := by rw [hba]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hbc : bas t + 72#64 = s.regs.rsp.toBitVec := by rw [hba]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hdep := a9.dep
  rw [hE.hd] at hdep
  have hdl := hE.dlt
  have hdep' : (x.f.dep - 1#32).toNat = d := by rw [BitVec.toNat_sub, hdep, BitVec.toNat_ofNat]; lia
  have hj : s.regs.rdi.toBitVec.toNat < x.us.length := by
    rw [hdi]; obtain ⟨ent, hent⟩ := ConLecheX86.Prove.Lvl.Zww.view_of_decodeL a6; have := (lnode hwf har hent).1; lia
  have hdw : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) = s.regs.rdi.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; lia
  simp only [cutMem]
  unfold EM FrM
  rw [area_split hE, hbb, hrsp, hba]
  rw [hbp] at hFw ⊢
  rw [hB] at hrd ⊢
  rw [hba] at hrs hws
  xstep 3
  ·
    rename_i h0
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h0; lia
  rename_i h0
  clear h0
  xstep 3
  rw [hdw]
  have hst : StOK x.st { x.f with dep := x.f.dep - 1#32 } d x.σ := a9.nest hdep'
  have hsm := a10.steps
  have h12 : s.regs.r12.toBitVec = At (x.F + 33096#64) x.σ.pool.length := by rw [hM.r12]; exact a7
  have h13 : s.regs.r13.toBitVec.toNat = x.σ.b := by rw [hM.r13]; exact a8
  have hrbx : t.regs.rbx.toBitVec = s.regs.rbx.toBitVec := by rw [hM.rbx]
  rcases hl : x.l with _ | l1 | ⟨l1, l2⟩ | ⟨l1, l2⟩ | q
  · exact absurd hl hM.nz
  ·
    obtain ⟨a, hv, -, hda⟩ := decodeL_inv (hl ▸ a6)
    obtain ⟨hlen, htag, hfo⟩ := lnode hwf har hv
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 17 := by rw [hdi]; exact tagXu htag
    have n18 := tagNe hX 18; have n19 := tagNe hX 19; have n20 := tagNe hX 20
    replace hfo : u64At x.us (s.regs.rdi.toBitVec.toNat + 2) = pack a 0 := by rw [hdi]; exact hfo
    have hah : a < 2 ^ 32 := decodeL_lt32 hwf.toWF hda
    obtain ⟨hka, -⟩ := kids_units hfo hah (by decide)
    have har1 : StackArea lo (s.regs.rsp.toBitVec - 72#64 - 8#64) := by rw [← hba]; exact hE.under
    have hneed : lo.toNat + goNeed d + 8 ≤ (s.regs.rsp.toBitVec - 72#64).toNat := by rw [← hba]; unfold goNeed; lia
    have hPO := hE.pool
    have hl1 : sizeOf l1 < sizeOf x.l := by rw [hl]; simp only [Level.succ.sizeOf_spec]; lia
    xrun hk
    refine wpS_callP hgo ⟨⟨s.regs.r15.toBitVec, x.st, x.us⟩, s.regs.rbp.toBitVec, { x.f with dep := x.f.dep - 1#32 }, d, x.σ, a, l1⟩ lo
      (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 72#64) 64 ∗ R) ?_ hM.df har1 hneed ?_ ?_
    · show _ ⊢ memRegion lo ((s.regs.rsp.toBitVec - 72#64).toNat - lo.toNat) ∗ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us ∗ FrM s.regs.rbp.toBitVec { x.f with dep := x.f.dep - 1#32 }) ∗ _)
      unfold FrM
      dsimp only
      xent
    · exact ⟨⟨hbp ▸ hE.fr, hB ▸ hE.ar, rfl, rfl, hka, hda, hbp ▸ h12, h13, hst, a10⟩, rfl⟩
    · intro y s' hres
      obtain ⟨hyl, hres⟩ := hres
      have hres : GoRes ⟨⟨s.regs.r15.toBitVec, x.st, x.us⟩, s.regs.rbp.toBitVec, { x.f with dep := x.f.dep - 1#32 }, d, x.σ, a, l1⟩ y s' (go d l1 x.σ) := hres
      have hgs : go x.d x.l x.σ = kSucc x.l (go d l1 x.σ) := by rw [hE.hd, hl]; exact go_succ (hl ▸ hM.new)
      unfold afterP
      dsimp only
      show wpS _ _ _ _ (Satisfies (memRegion lo ((s.regs.rsp.toBitVec - 72#64).toNat - lo.toNat) ∗ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us ∗ FrM s.regs.rbp.toBitVec y) ∗ _)))
      cases hgo1 : go d l1 x.σ with
      | none =>
        rw [hgo1] at hres hgs
        have h0 : s'.regs.rax.toBitVec = 0#64 := hres
        xrun hk
        xcut (.fail y)
        · exact ⟨hE, ⟨hba.symm, hM.rbp, hM.r15, hM.r14, rfl⟩, hyl, hgs⟩
        · simp only [cutMem]
          unfold BM anyL
          rw [hbb, hbc, hba, hbp, hB, hrbx]
          xsep hm
        · show cutMeas x _ < cutMeas x _
          simp only [cutMeas]; lia
      | some q =>
        obtain ⟨r, σ₁⟩ := q
        rw [hgo1] at hres hgs
        obtain ⟨⟨h1, h2⟩, h3, h4, hS⟩ := hres
        dsimp only at h1 h2 h3 h4 hS
        rw [← hbp] at h1 h2 h3
        have w := go_ok d a10 hgo1
        have wl := w.le
        have wi := w.inn
        have wp := w.ok.pool
        have hne : s'.regs.rax.toBitVec ≠ 0#64 := by rw [h1]; exact At_ne_zero hPO.1 hPO.2 (by lia)
        xrun hk
        xcut (.sCopy y σ₁ r 0)
        · exact ⟨hE, ⟨⟨hba.symm, hM.rbp, hM.r15, hM.r14, rfl⟩, hdi, h3, h4, w.ok.steps, hS, w.ok, go_new a10 hgo1 hM.new hl1⟩, wl, wi, Nat.zero_le _, wp, h1, h2, h3, rfl, rfl, hgs⟩
        · simp only [cutMem]
          unfold BM anyL
          rw [hbb, hbc, hba, hbp, hB, hrbx]
          xsep hm
        · show cutMeas x _ < cutMeas x _
          simp only [cutMeas]; lia
  ·
    obtain ⟨a, b, hv, ha, hb, hda, hdb⟩ := decodeL_inv (hl ▸ a6)
    obtain ⟨hlen, htag, hfo⟩ := lnode hwf har hv
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 18 := by rw [hdi]; exact tagXu htag
    have hsp4 : memRegion (s.regs.rsp.toBitVec - 72#64) 64 = memRegion (s.regs.rsp.toBitVec - 72#64) 4 ∗ memRegion (s.regs.rsp.toBitVec - 72#64 + 4#64) 60 :=
      memRegion_split (s.regs.rsp.toBitVec - 72#64) 4 60 (by decide)
    rw [hsp4]
    xrun hk
    xcut (.mFirst { x.f with dep := x.f.dep - 1#32 } x.σ (BitVec.setWidth 32 s.regs.rdi.toBitVec) l1 l2)
    · refine ⟨hE, ⟨⟨hba.symm, hM.rbp, hM.r15, hM.r14, hM.df⟩, hdi, h12, h13, hsm, hst, a10, hM.new⟩, ?_, by rw [hl]; exact Nat.le_refl _, by rw [hl]; rfl, ?_⟩
      · rw [BitVec.toNat_setWidth, hdi, Nat.mod_eq_of_lt (by lia), a6, hl]
      · rw [hE.hd, hl]; exact go_max (hl ▸ hM.new)
    · simp only [cutMem]
      unfold BM FrM fstL
      rw [hbb, hbc, hba, hbp, hB, hrbx, show s.regs.rsp.toBitVec - 72#64 + 4#64 = s.regs.rsp.toBitVec - 68#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xsep hm
    · show cutMeas x _ < cutMeas x _
      simp only [cutMeas, hl]
      have : 0 < sizeOf (Level.max l1 l2) := by simp only [Level.max.sizeOf_spec]; lia
      lia
  ·
    obtain ⟨a, b, hv, ha, hb, hda, hdb⟩ := decodeL_inv (hl ▸ a6)
    obtain ⟨hlen, htag, hfo⟩ := lnode hwf har hv
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 19 := by rw [hdi]; exact tagXu htag
    have n18 := tagNe hX 18
    xrun hk
    xcut (.imax { x.f with dep := x.f.dep - 1#32 } l1 l2)
    · refine ⟨hE, ⟨⟨hba.symm, hM.rbp, hM.r15, hM.r14, hM.df⟩, hdi, h12, h13, hsm, hst, a10, hM.new⟩, hl, ?_⟩
      rw [hE.hd, hl]; exact go_imax (hl ▸ hM.new)
    · simp only [cutMem]
      unfold BM FrM anyL
      rw [hbb, hbc, hba, hbp, hB, hrbx]
      xsep hm
    · show cutMeas x _ < cutMeas x _
      simp only [cutMeas]; lia
  ·
    obtain ⟨a, hv, -, hda⟩ := decodeL_inv (hl ▸ a6)
    obtain ⟨hlen, htag, hfo⟩ := lnode hwf har hv
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 20 := by rw [hdi]; exact tagXu htag
    have n18 := tagNe hX 18; have n19 := tagNe hX 19
    xrun hk
    xcut (.param { x.f with dep := x.f.dep - 1#32 } q)
    · refine ⟨hE, ⟨⟨hba.symm, hM.rbp, hM.r15, hM.r14, hM.df⟩, hdi, h12, h13, hsm, hst, a10, hM.new⟩, hl, ?_⟩
      rw [hE.hd, hl]; exact go_param (hl ▸ hM.new)
    · simp only [cutMem]
      unfold BM FrM anyL
      rw [hbb, hbc, hba, hbp, hB, hrbx]
      xsep hm
    · show cutMeas x _ < cutMeas x _
      simp only [cutMeas]; lia

end

end ConLecheX86.F2.Prove.Lvl.Nf
