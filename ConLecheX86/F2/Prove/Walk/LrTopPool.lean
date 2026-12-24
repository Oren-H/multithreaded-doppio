import ConLecheX86.F2.Prove.Walk.LrTopPoolNames

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.F5c (u32Of)
open ConLecheX86.Hand.Lx (poolBase PoolOK PoolGot PoolExt RecOK bumpOf idxCell recN namesAt poolRec0 poolBytes poolLimit poolIdxN NaP NaEnt naKey naVal naOff poolExt_na)
open ConLecheX86.Hand.Lx.PoolIntern (pm MW ult_t ult_f and_mask off_eq rdBase rdPool npc_ea npc_eq32 got_found ap_add_toNat ap_lit_toNat)

namespace ConLecheX86.F2.Prove.Walk.LrTopPool

variable [XHost]

section regions

variable {k : Nat} (hk : XInfixAt LrTopCode.code_inst_lr k) (a : PA) (hf : Facts a) (hn0 : NFacts a)
include hk hf

include hn0 in
theorem r_nopool : (cuts a).Region (post a) .nopool := by
  xenter hk
  xrun hk stops ["inst_lr__pin"]
  xend
  refine ⟨rfl, hpre.trans' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, a.pws, hn0.now hf.2.2.2.2.1, ?_, Or.inl rfl⟩
  show Satisfies (pm a.t.regs.r14.toBitVec a.lxb a.pws a.F) m
  rw [← hpre.r14]; exact hm

include hn0 in
theorem r_npc (off i : Nat) : (cuts a).Region (post a) (.npc off i) := by
  xenter hk
  obtain ⟨hK, hrec, hn, hrbx, hcx, hi, hpre⟩ := hpre
  have hN := hn0
  obtain ⟨hn1, hn32, hkl, hk32, hpok, hrdS, hrdP, hks, h10⟩ := hf
  have hlen : a.pws.length = 2097152 := hpok.1
  have hrec' := hrec
  obtain ⟨hr0, ho4, hob, hlow⟩ := hrec'
  rw [hn] at hob
  have hbump : bumpOf a.pws ≤ 16711680 := by
    rcases hpok.2.1 with h0 | ⟨_, h1, _⟩
    · simp only [poolRec0] at hr0; omega
    · simpa only [poolLimit] using h1
  have hoff : off + 4 + 4 * a.n ≤ 16711680 := by omega
  have heaP : (s.regs.rbx.toBitVec + s.regs.rcx.toBitVec * 4#64 - poolBase a.lxb).toNat = 4 * (off / 4 + 1 + i) := by
    rw [hrbx, npc_ea _ _ _ _ hcx (by omega)]; omega
  have hokP : RdOK (s.regs.rbx.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 :=
    RdOK.within hrdP (by rw [heaP]; simp only [poolBytes]; omega)
  refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro (a := s.regs.rbx.toBitVec + s.regs.rcx.toBitVec * 4#64)
    (w := .W32) (v := BitVec.ofNat 32 (u32Of a.pws (off / 4 + 1 + i))) (rdPool heaP (by omega)) (fun hrdP' => ?_)
  have hokK : RdOK (s.regs.r9.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 := by
    rw [hK.r9]; exact (hks emp i _ hi hcx).1
  refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro (a := s.regs.r9.toBitVec + s.regs.rcx.toBitVec * 4#64)
    (w := .W32) (v := BitVec.ofNat 32 (a.ks.getD i 0)) (by rw [hK.r9]; exact rdKs hks _ hi hcx) (fun hrdK => ?_)
  have hcxb := s.regs.rcx.toBitVec.isLt
  have h10s : s.regs.r10.toBitVec.toNat = a.n := by rw [hK.r10]; exact h10
  xrun hk stops ["inst_lr__pin"]
  ·
    xcut .nopool
    · exact hK.trans' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact hm
    · show 0 < MW + (a.n - i)
      have : 0 < MW := Nat.two_pow_pos 33
      omega
  ·
    rename_i heqv hc
    have hc' := ult_t hc
    have heq := npc_eq32 heqv (Nat.mod_lt _ (by decide)) (hk32 i hi)
    have h' : (s.regs.rcx.toBitVec + 1#64).toNat = i + 1 := by
      rw [BitVec.toNat_add, hcx]; simp only [BitVec.toNat_ofNat]; omega
    xcut (.npc off (i + 1))
    · refine ⟨hK.trans' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hrec, hn, hrbx, h', ?_, ?_⟩
      · rw [h', h10s] at hc'; exact hc'
      · intro i' hi'
        by_cases h : i' < i
        · exact hpre i' h
        · have : i' = i := by omega
          rw [this]; exact heq
    · exact hm
    · show MW + (a.n - (i + 1)) < MW + (a.n - i); omega
  ·
    rename_i heqv hc
    have hc' := ult_f hc
    have heq := npc_eq32 heqv (Nat.mod_lt _ (by decide)) (hk32 i hi)
    have h' : (s.regs.rcx.toBitVec + 1#64).toNat = i + 1 := by
      rw [BitVec.toNat_add, hcx]; simp only [BitVec.toNat_ofNat]; omega
    rw [h', h10s] at hc'
    have hnm : ∀ i', i' < a.n → u32Of a.pws (off / 4 + 1 + i') = a.ks.getD i' 0 := by
      intro i' hi'
      by_cases h : i' < i
      · exact hpre i' h
      · have : i' = i := by omega
        rw [this]; exact heq
    have hbv : s.regs.rbx.toBitVec = poolBase a.lxb + BitVec.ofNat 64 (4 * (off / 4 + 1)) := by
      rw [hrbx, show 4 * (off / 4 + 1) = off + 4 by omega]
    obtain ⟨hnow, hgot⟩ := na_note hN hpok hkl hn1 (got_found hpok hrec hn hnm hkl)
    rw [← hbv] at hnow hgot
    clear hrdP' hrdK hokP hokK
    obtain ⟨⟨r1, m1⟩, r2, m2⟩ := hN.rd (((s.regs.r14.toBitVec + 3632#64) ↦₆₄ a.lxb) ∗ (poolBase a.lxb ↦₆₄* a.pws))
    rw [← hK.rsp] at r1 m1
    rw [← hK.r15] at r2 m2
    replace m1 : MemRd (Satisfies (pm s.regs.r14.toBitVec a.lxb a.pws a.F)) (s.regs.rsp.toBitVec + 56#64) .W64 a.Lw := m1
    replace m2 : MemRd (Satisfies (pm s.regs.r14.toBitVec a.lxb a.pws a.F)) (s.regs.r15.toBitVec + a.Lw * 4#64 + 8#64) .W32 a.nm := m2
    have hbs : a.lxb = s.regs.r14.toBitVec + 301989888#64 := by rw [hK.r14]; exact hN.base
    xstep 4
    clear r1 m1 r2 m2
    rw [show BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 a.nm + BitVec.setWidth 64 a.nm) &&& 65520#32) = BitVec.ofNat 64 (16 * a.ix) from ix_off a]
    have hix := ix_lt a
    obtain ⟨e0, e8, -, -⟩ := na_cells hbs hlen
    have hwr := hN.wr
    have w0 : WrOK (s.regs.r14.toBitVec + BitVec.ofNat 64 (16 * a.ix) + 335478784#64) 8 := WrOK.within hwr (by rw [e0]; simp only [poolBytes, naOff]; omega)
    have w8 : WrOK (s.regs.r14.toBitVec + BitVec.ofNat 64 (16 * a.ix) + 335478792#64) 8 := WrOK.within hwr (by rw [e8]; simp only [poolBytes, naOff]; omega)
    have s0 := wrWord (S := s.regs.r14.toBitVec) (F := a.F) (W := a.pws) (v := BitVec.setWidth 64 a.nm) e0 (by simp only [naOff]; omega)
    xstep 1
    clear w0 s0
    have s8 := wrWord (S := s.regs.r14.toBitVec) (F := a.F) (W := a.pws.set (naOff + 2 * a.ix) (BitVec.setWidth 64 a.nm)) (v := s.regs.rbx.toBitVec) e8
      (by rw [List.length_set]; simp only [naOff]; omega)
    xrun hk stops ["inst_lr__pin"]
    xend
    refine ⟨rfl, hK.trans' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, a.noted s.regs.rbx.toBitVec, hnow, ?_, Or.inr ⟨off / 4 + 1, hgot, hbv⟩⟩
    show Satisfies (pm a.t.regs.r14.toBitVec a.lxb (a.noted s.regs.rbx.toBitVec) a.F) m
    rw [← hK.r14]; exact hm

theorem r_nh (i : Nat) : (cuts a).Region (post a) (.nh i) := by
  xenter hk
  obtain ⟨hK, hcx, hi⟩ := hpre
  obtain ⟨hn1, hn32, hkl, hk32, hpok, hrdS, hrdP, hks, h10⟩ := hf
  have hokK : RdOK (s.regs.r9.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 := by
    rw [hK.r9]; exact (hks emp i _ hi hcx).1
  refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro (a := s.regs.r9.toBitVec + s.regs.rcx.toBitVec * 4#64)
    (w := .W32) (v := BitVec.ofNat 32 (a.ks.getD i 0)) (by rw [hK.r9]; exact rdKs hks _ hi hcx) (fun hrdK => ?_)
  have hcxb := s.regs.rcx.toBitVec.isLt
  have h10s : s.regs.r10.toBitVec.toNat = a.n := by rw [hK.r10]; exact h10
  xrun hk stops ["inst_lr__pin"]
  ·
    rename_i hc
    have hc' := ult_t hc
    xcut (.nh (i + 1))
    · refine ⟨hK.trans' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
      · show (s.regs.rcx.toBitVec + 1#64).toNat = i + 1
        rw [BitVec.toNat_add, hcx]; simp only [BitVec.toNat_ofNat]; omega
      · rw [BitVec.toNat_add, hcx, h10s] at hc'; simp only [BitVec.toNat_ofNat] at hc'; omega
    · exact hm
    · show 2 * MW + (a.n - (i + 1)) < 2 * MW + (a.n - i); omega
  ·
    rename_i hc _ _ _
    have hokS : RdOK (s.regs.r14.toBitVec + 3632#64) 8 := by rw [hK.r14]; exact hrdS
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro (a := s.regs.r14.toBitVec + 3632#64) (w := .W64)
      (v := a.lxb) (rdBase _ _ _ _) (fun hrdS' => ?_)
    have hJ : ∀ v : BitVec 64, (v &&& 262140#64).toNat % 4 = 0 ∧ (v &&& 262140#64).toNat < 262144 := fun v => by
      rw [BitVec.toNat_and]; exact and_mask _
    generalize hj8 : ((BitVec.setWidth 64 (BitVec.ofNat 32 (a.ks.getD i 0)) + s.regs.r8.toBitVec) *
        s.regs.rdx.toBitVec) >>> 46 &&& 262140#64 = j8
    replace hJ := hj8 ▸ hJ _
    xrun hk stops ["inst_lr__pin"]
    generalize hpbv : a.lxb + 16777216#64 = pb
    have hpb' : pb = poolBase a.lxb := by rw [← hpbv]; rfl
    have hlen : a.pws.length = 2097152 := hpok.1
    obtain ⟨hj0, hj1⟩ := hJ
    have heaI : (pb + j8 + 8#64 - poolBase a.lxb).toNat = 4 * (2 + j8.toNat / 4) := by
      rw [hpb', BitVec.add_assoc, off_eq, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hokI : RdOK (pb + j8 + 8#64) 4 :=
      RdOK.within hrdP (by rw [heaI]; simp only [poolBytes]; omega)
    have hcell := hpok.2.2 (j8.toNat / 4) (by simp only [poolIdxN]; omega)
    unfold idxCell at hcell
    have hoff32 : u32Of a.pws (2 + j8.toNat / 4) < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have hrdI := rdPool (S := s.regs.r14.toBitVec) (F := a.F) (W := a.pws) heaI (by omega)
    generalize hoffd : u32Of a.pws (2 + j8.toNat / 4) = off at hcell hoff32 hrdI
    have hoffA : off % 4 = 0 ∧ off + 4 ≤ 16777216 := by
      rcases hcell with h0 | ⟨_, h2, h3, _⟩
      · omega
      · have hb := hpok.2.1
        simp only [poolRec0, poolLimit] at hb
        omega
    have hsw : (BitVec.setWidth 64 (BitVec.ofNat 32 off)).toNat = off := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have heaR : (pb + BitVec.setWidth 64 (BitVec.ofNat 32 off) - poolBase a.lxb).toNat = 4 * (off / 4) := by
      rw [hpb', off_eq, hsw]; omega
    have hokR : RdOK (pb + BitVec.setWidth 64 (BitVec.ofNat 32 off)) 4 :=
      RdOK.within hrdP (by rw [heaR]; simp only [poolBytes]; omega)
    have hrdR := rdPool (S := s.regs.r14.toBitVec) (F := a.F) (W := a.pws) heaR (by omega)
    have hMW : a.n < MW := Nat.lt_trans hn32 (by decide)
    xrun hk stops ["inst_lr__pin"]
    ·
      xcut .nopool
      · exact hK.trans' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact hm
      · omega
    ·
      xcut .nopool
      · exact hK.trans' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact hm
      · omega
    ·
      rename_i hz heq _
      have hoff0 : off ≠ 0 := by
        intro h
        rw [h] at hz
        exact absurd hz (by decide)
      have hrec : RecOK (poolBase a.lxb) a.pws (bumpOf a.pws) off := hcell.resolve_left hoff0
      have hrn : recN a.pws off = a.n := by
        have e := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, h10s] at e
        have hu : u32Of a.pws (off / 4) < 2 ^ 32 := Nat.mod_lt _ (by decide)
        unfold recN
        omega
      have hrbx : pb + BitVec.setWidth 64 (BitVec.ofNat 32 off) + 4#64 =
          poolBase a.lxb + BitVec.ofNat 64 (off + 4) := by
        rw [hpb', BitVec.add_assoc]
        have e : BitVec.setWidth 64 (BitVec.ofNat 32 off) + 4#64 = BitVec.ofNat 64 (off + 4) := by
          apply BitVec.eq_of_toNat_eq
          rw [ap_add_toNat hsw (ap_lit_toNat (c := 4) (by omega)) (by omega), ap_lit_toNat (by omega)]
        rw [e]
      xcut (.npc off 0)
      · exact ⟨hK.trans' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hrec, hrn, hrbx, trivial,
          by omega, fun i' h => absurd h (Nat.not_lt_zero _)⟩
      · exact hm
      · omega

end regions

/-- **Are the names in the pool.** From `inst_lr__names`: every run reaches `inst_lr__pin`, the registers of `Kept` as they were, the pool as it was or with the name's place noted, and
`rbx = 0` or the names' address of a record of the pool that holds them. The stack pointer is not below the limit. -/
theorem pool_look_runs {k : Nat} (hk : XInfixAt LrTopCode.code_inst_lr k) (a : PA) (hf : Facts a) (hn : NFacts a) {lim : BitVec 64} (hr : LimRd a lim)
    (hle : lim.toNat ≤ a.t.regs.rsp.toBitVec.toNat)
    (hmem : Satisfies (pm a.t.regs.r14.toBitVec a.lxb a.pws a.F) a.t.dmem) {Q : MachineState → Prop}
    (h : ∀ (s : MachineData) (pws : List (BitVec 64)), Kept a.t s → PoolNow a pws → Satisfies (pm a.t.regs.r14.toBitVec a.lxb pws a.F) s.dmem →
      (s.regs.rbx.toBitVec = 0#64 ∨ ∃ pa, PoolGot (poolBase a.lxb) pws pws a.n a.ks pa ∧
        s.regs.rbx.toBitVec = poolBase a.lxb + BitVec.ofNat 64 (4 * pa)) →
      Runs (Kraken.Labels.label! "inst_lr__pin") s Q) :
    Runs (Kraken.Labels.label! "inst_lr__names") a.t Q := by
  have hreg : ∀ i, (cuts a).Region (post a) i := fun
    | .names => r_names hk a hf hn hr hle
    | .nh i => r_nh hk a hf i
    | .npc off i => r_npc hk a hf hn off i
    | .nopool => r_nopool hk a hf hn
  refine runs_trans ((cuts a).runs_label hreg .names rfl (Kept.refl _) hmem) ?_
  rintro ⟨d, pc⟩ ⟨hpc, hkd, pws, hnow, hm, hb⟩
  simp only at hpc hkd hb hm ⊢
  rw [hpc]
  exact h d pws hkd hnow hm hb

/-- **Below the stack limit** the routine ends at once, nothing changed. -/
theorem pool_exh_runs {k : Nat} (hk : XInfixAt LrTopCode.code_inst_lr k) (a : PA) {lim : BitVec 64} (hr : LimRd a lim)
    (hlt : a.t.regs.rsp.toBitVec.toNat < lim.toNat) (hmem : Satisfies (pm a.t.regs.r14.toBitVec a.lxb a.pws a.F) a.t.dmem) :
    Runs (Kraken.Labels.label! "inst_lr__names") a.t (exh a) :=
  (exhCuts a).runs_label (r_exh hk a hr hlt) () rfl (Kept.refl _) hmem

end ConLecheX86.F2.Prove.Walk.LrTopPool
