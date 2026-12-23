import ConLecheX86.F2.Prove.Walk.LrTopCode
import ConLecheX86.Hand.Lx.PoolIntern

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.F5c (u32Of)
open ConLecheX86.Hand.Lx (poolBase PoolOK PoolGot RecOK bumpOf idxCell recN poolRec0 poolBytes poolIdxN)
open ConLecheX86.Hand.Lx.PoolIntern (pm MW ult_t ult_f and_mask off_eq rdBase rdPool npc_ea npc_eq32 got_found ap_add_toNat ap_lit_toNat)

namespace ConLecheX86.F2.Prove.Walk.LrTopPool

/-- The ghosts of the loops: the state at `inst_lr__nh`, LX's base word, the pool's words, the count and the names, the frame. -/
structure PA where
  t : MachineData
  lxb : BitVec 64
  pws : List (BitVec 64)
  n : Nat
  ks : List Handle
  F : SepProp

/-- The registers the loops leave as they were (`rax rbx rcx rdx r8` and the status flags are free). -/
def Kept (t s : MachineData) : Prop :=
  s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧
    s.regs.r11 = t.regs.r11 ∧ s.regs.rsp = t.regs.rsp ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧
    s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.zmms = t.zmms ∧ s.df = t.df

theorem Kept.r9 {t s : MachineData} (h : Kept t s) : s.regs.r9 = t.regs.r9 := h.2.2.1
theorem Kept.r10 {t s : MachineData} (h : Kept t s) : s.regs.r10 = t.regs.r10 := h.2.2.2.1
theorem Kept.r14 {t s : MachineData} (h : Kept t s) : s.regs.r14 = t.regs.r14 := h.2.2.2.2.2.2.2.2.2.1
theorem Kept.refl (t : MachineData) : Kept t t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Kept.trans' {t s S : MachineData} (h2 : Kept t s) (h1 : Kept s S) : Kept t S := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ := h2
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6, a7.trans b7, a8.trans b8,
    a9.trans b9, a10.trans b10, a11.trans b11, a12.trans b12, a13.trans b13⟩

variable [XHost]

/-- The names' reads: `ks[i]` at `r9 + 4i`. -/
def KsRd (a : PA) : Prop :=
  ∀ (Q : SepProp) (i : Nat) (w : BitVec 64), i < a.n → w.toNat = i →
    RdOK (a.t.regs.r9.toBitVec + w * 4#64) 4 ∧
      MemRd (Satisfies (Q ∗ a.F)) (a.t.regs.r9.toBitVec + w * 4#64) .W32 (BitVec.ofNat 32 (a.ks.getD i 0))

/-- The facts of the ghosts. -/
def Facts (a : PA) : Prop :=
  1 ≤ a.n ∧ a.n < 2 ^ 32 ∧ a.ks.length = a.n ∧ (∀ i, i < a.n → a.ks.getD i 0 < 2 ^ 32) ∧
    PoolOK (poolBase a.lxb) a.pws ∧ RdOK (a.t.regs.r14.toBitVec + 3632#64) 8 ∧
    RdOK (poolBase a.lxb) poolBytes ∧ KsRd a ∧ a.t.regs.r10.toBitVec.toNat = a.n

/-- The loops' end, at `inst_lr__pin`. -/
def post (a : PA) (st : MachineState) : Prop :=
  st.pc = Kraken.Labels.label! "inst_lr__pin" ∧ Kept a.t st.data ∧
    Satisfies (pm a.t.regs.r14.toBitVec a.lxb a.pws a.F) st.data.dmem ∧
    (st.data.regs.rbx.toBitVec = 0#64 ∨
      ∃ pa, PoolGot (poolBase a.lxb) a.pws a.pws a.n a.ks pa ∧
        st.data.regs.rbx.toBitVec = poolBase a.lxb + BitVec.ofNat 64 (4 * pa))

inductive Cut
  | nh (i : Nat)
  | npc (off i : Nat)
  | nopool

def cuts (a : PA) : Cuts Cut where
  lab
    | .nh _ => "inst_lr__nh"
    | .npc _ _ => "inst_lr__npc"
    | .nopool => "inst_lr__nopool"
  pre
    | .nh i => fun s => Kept a.t s ∧ s.regs.rcx.toBitVec.toNat = i ∧ i < a.n
    | .npc off i => fun s => Kept a.t s ∧ RecOK (poolBase a.lxb) a.pws (bumpOf a.pws) off ∧ recN a.pws off = a.n ∧
        s.regs.rbx.toBitVec = poolBase a.lxb + BitVec.ofNat 64 (off + 4) ∧ s.regs.rcx.toBitVec.toNat = i ∧
        i < a.n ∧ ∀ i', i' < i → u32Of a.pws (off / 4 + 1 + i') = a.ks.getD i' 0
    | .nopool => fun s => Kept a.t s
  mem _ := fun s => Satisfies (pm s.regs.r14.toBitVec a.lxb a.pws a.F)
  meas
    | .nh i => fun _ => 2 * MW + (a.n - i)
    | .npc _ i => fun _ => MW + (a.n - i)
    | .nopool => fun _ => 0

/-- The name `ks[i]`, from every pool. -/
theorem rdKs {a : PA} (hks : KsRd a) (S : BitVec 64) {i : Nat} {w : BitVec 64} (hi : i < a.n) (hw : w.toNat = i) :
    MemRd (Satisfies (pm S a.lxb a.pws a.F)) (a.t.regs.r9.toBitVec + w * 4#64) .W32 (BitVec.ofNat 32 (a.ks.getD i 0)) :=
  (hks (((S + 3632#64) ↦₆₄ a.lxb) ∗ (poolBase a.lxb ↦₆₄* a.pws)) i w hi hw).2

section regions

variable {k : Nat} (hk : XInfixAt LrTopCode.code_inst_lr k) (a : PA) (hf : Facts a)
include hk hf

omit hf in
theorem r_nopool : (cuts a).Region (post a) .nopool := by
  xenter hk
  xrun hk stops ["inst_lr__pin"]
  xend
  refine ⟨rfl, hpre.trans' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, Or.inl rfl⟩
  show Satisfies (pm a.t.regs.r14.toBitVec a.lxb a.pws a.F) m
  rw [← hpre.r14]; exact hm

theorem r_npc (off i : Nat) : (cuts a).Region (post a) (.npc off i) := by
  xenter hk
  obtain ⟨hK, hrec, hn, hrbx, hcx, hi, hpre⟩ := hpre
  obtain ⟨hn1, hn32, hkl, hk32, hpok, hrdS, hrdP, hks, h10⟩ := hf
  have hlen : a.pws.length = 2097152 := hpok.1
  have hrec' := hrec
  obtain ⟨hr0, ho4, hob, hlow⟩ := hrec'
  rw [hn] at hob
  have hbump : bumpOf a.pws ≤ 16777216 := by
    rcases hpok.2.1 with h0 | ⟨_, h1, _⟩
    · simp only [poolRec0] at hr0; omega
    · simpa only [poolBytes] using h1
  have hoff : off + 4 + 4 * a.n ≤ 16777216 := by omega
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
    xend
    refine ⟨rfl, hK.trans' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_,
      Or.inr ⟨off / 4 + 1, got_found hpok hrec hn hnm hkl, ?_⟩⟩
    · show Satisfies (pm a.t.regs.r14.toBitVec a.lxb a.pws a.F) m
      rw [← hK.r14]; exact hm
    · show s.regs.rbx.toBitVec = poolBase a.lxb + BitVec.ofNat 64 (4 * (off / 4 + 1))
      rw [hrbx, show 4 * (off / 4 + 1) = off + 4 by omega]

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
        simp only [poolRec0, poolBytes] at hb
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

/-- **Are the names in the pool.** From `inst_lr__nh` with `rcx = 0`: every run reaches `inst_lr__pin`, memory and the registers of
`Kept` as they were, with `rbx = 0` or the names' address of a record of the pool that holds them. -/
theorem pool_look_runs {k : Nat} (hk : XInfixAt LrTopCode.code_inst_lr k) (a : PA) (hf : Facts a)
    (hcx : a.t.regs.rcx.toBitVec = 0#64) (hmem : Satisfies (pm a.t.regs.r14.toBitVec a.lxb a.pws a.F) a.t.dmem)
    {Q : MachineState → Prop}
    (h : ∀ s : MachineData, Kept a.t s → Satisfies (pm a.t.regs.r14.toBitVec a.lxb a.pws a.F) s.dmem →
      (s.regs.rbx.toBitVec = 0#64 ∨ ∃ pa, PoolGot (poolBase a.lxb) a.pws a.pws a.n a.ks pa ∧
        s.regs.rbx.toBitVec = poolBase a.lxb + BitVec.ofNat 64 (4 * pa)) →
      Runs (Kraken.Labels.label! "inst_lr__pin") s Q) :
    Runs (Kraken.Labels.label! "inst_lr__nh") a.t Q := by
  have hreg : ∀ i, (cuts a).Region (post a) i := fun
    | .nh i => r_nh hk a hf i
    | .npc off i => r_npc hk a hf off i
    | .nopool => r_nopool hk a
  refine runs_trans ((cuts a).runs_label hreg (.nh 0) rfl ⟨Kept.refl _, by rw [hcx]; rfl, hf.1⟩ hmem) ?_
  rintro ⟨d, pc⟩ ⟨hpc, hkd, hm, hb⟩
  simp only at hpc hkd hb hm ⊢
  rw [hpc]
  exact h d hkd hm hb

end ConLecheX86.F2.Prove.Walk.LrTopPool
