import ConLecheX86.F2.Prove.Head.Lim

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

omit [XHost] in
/-- A constant node's name, its unit 2. -/
theorem name_unit {us : List (BitVec 32)} {c nm l : Nat} (hpk : u64At us (c + 2) = pack nm l) (hn : nm < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (c + 2) 0#32)).toNat = nm := by
  have h1 := ConLecheX86.Prove.Store.u64At_low us (c + 2)
  rw [hpk] at h1
  rw [BitVec.toNat_setWidth, show (0#32 : BitVec 32) = 0 from rfl, ← h1]
  simp only [pack, BitVec.toNat_ofNat]
  omega

/-! ## The model -/

section Model

variable {P : WmP} {s : MS} {σ : RState} {nm us : Handle}

omit [XHost]

theorem lim_mode (hv : σ.store.viewE? s.t = some (.const nm us)) (h : s.mode ≠ 1) : rLimF2 P s σ = .ok ((.hand, s), σ) := by
  unfold rLimF2
  rw [runBind (view_runC hv)]
  dsimp only
  rw [ite_eq_left h]; rfl

theorem lim_noarg (hv : σ.store.viewE? s.t = some (.const nm us)) (h : s.mode = 1) (ha : s.a = s.sb) : rLimF2 P s σ = .ok ((.stop, s), σ) := by
  unfold rLimF2
  rw [runBind (view_runC hv)]
  dsimp only
  rw [ite_eq_right (by simp [h]), ite_eq_left ha]; rfl

theorem lim_num (hv : σ.store.viewE? s.t = some (.const nm us)) (h : s.mode = 1) (ha : s.a ≠ s.sb) (hn : 8 ≤ P.C.num nm) :
    rLimF2 P s σ = .ok ((.stop, s), σ) := by
  unfold rLimF2
  rw [runBind (view_runC hv)]
  dsimp only
  rw [ite_eq_right (by simp [h]), ite_eq_right ha, ite_eq_left hn]; rfl

theorem lim_nodefn (hv : σ.store.viewE? s.t = some (.const nm us)) (h : s.mode = 1) (ha : s.a ≠ s.sb) (hn : ¬ 8 ≤ P.C.num nm)
    (hf : ∀ c, P.fe.base.findH σ.store nm = some c → ConLecheX86.Prove.Env.ckOf c ≠ 2) : rLimF2 P s σ = .ok ((.hand, s), σ) := by
  unfold rLimF2
  rw [runBind (view_runC hv)]
  dsimp only
  rw [ite_eq_right (by simp [h]), ite_eq_right ha, ite_eq_right hn, runBind link_run]
  cases ho : P.fe.base.findH σ.store nm with
  | none => rfl
  | some c =>
    have := hf c ho
    cases c <;> simp [ConLecheX86.Prove.Env.ckOf] at this <;> rfl

theorem lim_defn (hv : σ.store.viewE? s.t = some (.const nm us)) (h : s.mode = 1) (ha : s.a ≠ s.sb) (hn : ¬ 8 ≤ P.C.num nm) {cv : CValH} {x : Handle}
    {hint : ConLeche.ReducibilityHint} (hf : P.fe.base.findH σ.store nm = some (.defnInfo cv x hint)) :
    rLimF2 P s σ = rLimRk P s us cv x hint σ := by
  unfold rLimF2
  rw [runBind (view_runC hv)]
  dsimp only
  rw [ite_eq_right (by simp [h]), ite_eq_right ha, ite_eq_right hn, runBind link_run, hf]
  rfl

end Model

/-! ## The words -/

omit [XHost] in
theorem byte24 : ∀ v : BitVec 8, (v &&& 24#8 = 0#8) ↔ v.toNat % 32 < 8 := by decide

omit [XHost] in
/-- The flag byte's bits 3 and 4 are 0: the name's number is below 8. -/
theorem num_small {u : BitVec 32} {m : Nat} (hm : 8 ≤ u.toNat % 32 ↔ 8 ≤ m) : (BitVec.setWidth 8 u &&& 24#8 = 0#8) ↔ m < 8 := by
  rw [byte24, BitVec.toNat_setWidth]
  constructor <;> intro h <;> omega

omit [XHost] in
/-- The words of a record that the text reads lie in the table. -/
theorem rec_idx {ob : BitVec 64} {o lim len : Nat} (hob : ob.toNat = o) (h6 : o + 6 ≤ lim) (hl : lim ≤ len) (hcap : len < 2 ^ 32) :
    (ob * 8#64).toNat / 8 < len ∧ (ob * 8#64 + 1#64).toNat / 8 < len ∧ (ob * 8#64 + 24#64).toNat / 8 < len ∧ (ob * 8#64 + 24#64).toNat / 8 = o + 3 ∧
      ob * 8#64 = BitVec.ofNat 64 (8 * o) ∧ 8 * o < 2 ^ 64 ∧ o + 6 ≤ len := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by omega, by omega⟩
  · rw [BitVec.toNat_mul, hob, BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_add, BitVec.toNat_mul, hob, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_add, BitVec.toNat_mul, hob, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_add, BitVec.toNat_mul, hob, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hob]; omega

omit [XHost] in
theorem byte8 (w : BitVec 64) : (BitVec.setWidth 32 (BitVec.setWidth 8 (w >>> 8))).toNat = fld w 8 8 := by
  have hlt : fld w 8 8 < 2 ^ 32 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos 8)) (by decide)
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt hlt

omit [XHost] in
theorem rank_word (w : BitVec 64) : w + 4294967296#64 = BitVec.ofNat 64 (rankOf (.regular w.toNat)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  show (w.toNat + 4294967296 % 18446744073709551616) % 18446744073709551616 = (4294967296 + w.toNat) % 18446744073709551616 % 18446744073709551616
  omega

omit [XHost] in
theorem hint_rank {w0 w3 : BitVec 64} {hint : ConLeche.ReducibilityHint} (h : ConLecheX86.Prove.Env.HintAt w0 w3 hint) :
    (BitVec.setWidth 32 (BitVec.setWidth 8 (w0 >>> 8)) = 1#32 → 8589934592#64 = BitVec.ofNat 64 (rankOf hint)) ∧
    (BitVec.setWidth 32 (BitVec.setWidth 8 (w0 >>> 8)) = 2#32 → w3 + 4294967296#64 = BitVec.ofNat 64 (rankOf hint)) ∧
    ((BitVec.setWidth 32 (BitVec.setWidth 8 (w0 >>> 8)) == 1#32) = false → (BitVec.setWidth 32 (BitVec.setWidth 8 (w0 >>> 8)) == 2#32) = false →
      1#64 = BitVec.ofNat 64 (rankOf hint)) := by
  have hb := byte8 w0
  generalize BitVec.setWidth 32 (BitVec.setWidth 8 (w0 >>> 8)) = B at hb ⊢
  rcases hint with _ | _ | m
  · have h0 : fld w0 8 8 = 0 := h
    rw [h0] at hb
    exact ⟨fun e => by rw [e] at hb; exact absurd hb (by decide), fun e => by rw [e] at hb; exact absurd hb (by decide), fun _ _ => rfl⟩
  · have h0 : fld w0 8 8 = 1 := h
    rw [h0] at hb
    have e1 : B = 1#32 := BitVec.eq_of_toNat_eq hb
    subst e1
    exact ⟨fun _ => by decide, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩
  · have h0 : fld w0 8 8 = 2 := h.1
    rw [h0] at hb
    have e1 : B = 2#32 := BitVec.eq_of_toNat_eq hb
    subst e1
    exact ⟨fun e => absurd e (by decide), fun _ => by rw [← h.2]; exact rank_word w3, fun _ e => absurd e (by decide)⟩

omit [XHost] in
/-- Two slots with one address are one. -/
theorem slot_inj {b : BitVec 64} {i j : Nat} (hi : i ≤ Area.nSlots) (hj : j ≤ Area.nSlots) (h : slotAt b i = slotAt b j) : i = j := by
  simp only [slotAt, Area.off, Area.nSlots] at *
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  have := b.isLt
  omega

omit [XHost] in
theorem mode_one {m : Nat} (h : m < 2 ^ 16) (e : BitVec.ofNat 64 m = 1#64) : m = 1 := by
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat] at this; omega

omit [XHost] in
/-- The word of the unfoldings is written 0. -/
theorem lim_hw {P : WmP} {b : BitVec 64} {s : MS} {w : HW} (h : HwOK P b .lim s w) (hu : s.u = 0) : HwOK P b .clink s { w with u := 0#64 } :=
  ⟨h.d, h.want, h.sn, h.i, h.mode, h.rk, fun _ => h.sb (by simp), fun _ => h.nx (by simp),
    fun _ => (h.c (by simp)).elim .inl fun h => absurd h.1 (by simp [Lab.looseC]), fun _ => .inl (by rw [hu]), fun h => absurd h (by simp)⟩

set_option maxHeartbeats 4000000 in
theorem r_lim {k : Nat} (hk : XInfixAt codeD k) (hK : StepKeeps L (runP K C n y)) (hF : StepFalls L (runP K C n y)) {post : MachineState → Prop}
    (hNm : NameOK W C) (g : G W)
    (hD : ∀ {n₀ : Nat} {q₀ : MachineData}, Facts L hs K C wm n y t b M .lim g q₀ → wmMeas g.σ.store g.φ .lim g.s ≤ n₀ + 1 →
      ∀ i, (dcuts L K C wm n y R ra t b .lim g).Region ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) i) :
    (cuts L hs K C wm n y R ra t b M).Region post (.lab .lim g) := by
  xenter hk
  have h : Facts L hs K C wm n y t b M .lim g s := hpre
  have hbp := h.rbp
  subst hbp
  obtain ⟨hbx, h13, h12, -⟩ := h.head
  obtain ⟨hHd, hu0, nm, us, hcst⟩ := h.safe.at'
  have hacc := h.acc
  have h15 : s.regs.r15.toBitVec = y.B := by rw [h.r15]; exact h.run.h15
  have h14 : s.regs.r14.toBitVec = y.S := by rw [h.r14]; exact h.run.h14
  have hWA : WrOK s.regs.rbp.toBitVec 24880 := h.run.acc.1
  have hok := h.rep.1
  obtain ⟨-, -, -, hend, ht32⟩ := live_facts2 hok hcst
  obtain ⟨⟨vN, hvN⟩, ⟨lus, hlus⟩, hn32, hus32, hpk⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok hcst
  have hn4 := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvN
  have hB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
  have hu8 : (Node.e (NodeE.const nm us)).units = 8 := by simp [Node.units, Node.small, Node.words]
  have hbxN : s.regs.rbx.toBitVec.toNat = g.s.t := by rw [hbx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans ht32 (by decide))
  have hbx2 : s.regs.rbx.toBitVec.toNat + 2 < g.x.img.us.length := by omega
  have hdxN : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = nm := by
    rw [hbxN]; exact name_unit hpk hn32
  have hdl : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat + 5 < g.x.img.us.length := by rw [hdxN]; omega
  have hdl4 : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat + 4 < g.x.img.us.length := by rw [hdxN]; omega
  have henv := @id (ConLecheX86.F2.Prove.Env.EnvRep g.σ.store y.fe g.x.img g.x.env) h.rep.2.2.1.rep
  obtain ⟨hl0, hl1⟩ := link_found henv hvN
  have hSt : RdOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact RdOK.of_wr hacc.1.1
  have hlive : LiveE g.σ.store g.s.t := Option.isSome_iff_exists.mpr ⟨_, hcst⟩
  have hw0 := h.hw
  have hrdEb : RdOK (s.regs.r14.toBitVec + 1248#64) 8 := by
    refine RdOK.within hSt ?_
    rw [X86WP.bv_add_sub_cancel_left]; simp only [BitVec.toNat_ofNat]; omega
  have hrdE : RdOK g.x.env.eb (8 * g.x.env.ews.length) := RdOK.of_wr hacc.2.2.1.1
  obtain ⟨-, -, hnum⟩ := hNm h.rep
  simp only [Mem, HwC, KCells, StoreCells2] at hmem ⊢
  rw [show (KView.withEnv W).envCells y.S y.B g.x.env = ConLecheX86.Prove.Env.EnvCells y.S g.x.env from rfl] at hmem ⊢
  simp only [ConLecheX86.Prove.Env.EnvCells] at hmem ⊢
  rw [← h15, ← h14] at hmem ⊢
  have hsbw : g.w.sb = slotAt s.regs.rbp.toBitVec g.s.sb := hw0.sb (by simp)
  have hmw : g.w.mode = BitVec.ofNat 64 g.s.mode := hw0.mode
  have hm64 := mode_lt16 h.safe.wf h.safe.fr
  have hnm := hnum y.e (K y.fe n y.e) nm vN hvN
  have hmid := (h.mid (by simp) hbx h13 h12 ⟨_, _, hcst⟩ (lim_hw hw0 hu0) h.note (q' := s) ⟨rfl, rfl, h.df, rfl, rfl, rfl, rfl, rfl⟩)
  xstep 14
  ·
    rename_i hmo
    have hmo' : g.s.mode ≠ 1 := by intro e; rw [hmw, e] at hmo; exact absurd hmo (by decide)
    refine exit_lab hK hF h (Nat.le_succ _) .hand rfl ?_
    intro m' hm'
    refine ⟨{ g with s := g.s, w := { g.w with u := 0#64 } }, hmid.did (l' := .hand) (s' := g.s) (w' := { g.w with u := 0#64 }) (lim_mode hcst hmo') hlive rfl rfl h.df rfl rfl
      ⟨hbx, h13, h12, trivial⟩ (hmid.hw' (by decide) (t' := g.s.t)), ?_⟩
    refine Satisfies.mono ?_ hm'
    simp only [Mem, HwC, KCells, StoreCells2]
    rw [show (KView.withEnv W).envCells y.S y.B g.x.env = ConLecheX86.Prove.Env.EnvCells y.S g.x.env from rfl]
    simp only [ConLecheX86.Prove.Env.EnvCells]
    rw [← h15, ← h14]
    xent
  ·
    rename_i hmo hsb
    have hmo' : g.s.mode = 1 := mode_one hm64 (hmw.symm.trans hmo)
    have hae : g.s.a = g.s.sb := slot_inj (Nat.le_trans h.safe.a h.safe.sb) h.safe.sb (by rw [← h13, ← hsbw]; exact hsb)
    refine exit_lab hK hF h (Nat.le_succ _) .stop rfl ?_
    intro m' hm'
    refine ⟨{ g with s := g.s, w := { g.w with u := 0#64 } }, hmid.did (l' := .stop) (s' := g.s) (w' := { g.w with u := 0#64 }) (lim_noarg hcst hmo' hae) hlive rfl rfl h.df rfl rfl
      ⟨hbx, h13, h12, trivial⟩ (hmid.hw' (by decide) (t' := g.s.t)), ?_⟩
    refine Satisfies.mono ?_ hm'
    simp only [Mem, HwC, KCells, StoreCells2]
    rw [show (KView.withEnv W).envCells y.S y.B g.x.env = ConLecheX86.Prove.Env.EnvCells y.S g.x.env from rfl]
    simp only [ConLecheX86.Prove.Env.EnvCells]
    rw [← h15, ← h14]
    xent
  ·
    rename_i hmo hsb af hfl
    have hmo' : g.s.mode = 1 := mode_one hm64 (hmw.symm.trans hmo)
    have hae : g.s.a ≠ g.s.sb := fun e => beq_eq_false_iff_ne.mp hsb (by rw [h13, hsbw, e])
    rw [hdxN] at hfl
    have hnn : 8 ≤ (runP K C n y).C.num nm := Nat.not_lt.mp fun hlt => beq_eq_false_iff_ne.mp hfl ((num_small hnm).mpr hlt)
    refine exit_lab hK hF h (Nat.le_succ _) .stop rfl ?_
    intro m' hm'
    refine ⟨{ g with s := g.s, w := { g.w with u := 0#64 } }, hmid.did (l' := .stop) (s' := g.s) (w' := { g.w with u := 0#64 }) (lim_num hcst hmo' hae hnn) hlive rfl rfl h.df rfl rfl
      ⟨hbx, h13, h12, trivial⟩ (hmid.hw' (by decide) (t' := g.s.t)), ?_⟩
    refine Satisfies.mono ?_ hm'
    simp only [Mem, HwC, KCells, StoreCells2]
    rw [show (KView.withEnv W).envCells y.S y.B g.x.env = ConLecheX86.Prove.Env.EnvCells y.S g.x.env from rfl]
    simp only [ConLecheX86.Prove.Env.EnvCells]
    rw [← h15, ← h14]
    xent
  ·
    rename_i hmo hsb af hfl af2 hz
    have hmo' : g.s.mode = 1 := mode_one hm64 (hmw.symm.trans hmo)
    have hae : g.s.a ≠ g.s.sb := fun e => beq_eq_false_iff_ne.mp hsb (by rw [h13, hsbw, e])
    rw [hdxN] at hfl hz
    have hnn : ¬ 8 ≤ (runP K C n y).C.num nm := Nat.not_le.mpr ((num_small hnm).mp hfl)
    have hno := hl0 (by rw [hz]; rfl)
    refine exit_lab hK hF h (Nat.le_succ _) .hand rfl ?_
    intro m' hm'
    refine ⟨{ g with s := g.s, w := { g.w with u := 0#64 } }, hmid.did (l' := .hand) (s' := g.s) (w' := { g.w with u := 0#64 }) (lim_nodefn hcst hmo' hae hnn fun c hc => by rw [show (runP K C n y).fe.base.findH g.σ.store nm = none from hno] at hc; cases hc) hlive rfl rfl h.df rfl rfl
      ⟨hbx, h13, h12, trivial⟩ (hmid.hw' (by decide) (t' := g.s.t)), ?_⟩
    refine Satisfies.mono ?_ hm'
    simp only [Mem, HwC, KCells, StoreCells2]
    rw [show (KView.withEnv W).envCells y.S y.B g.x.env = ConLecheX86.Prove.Env.EnvCells y.S g.x.env from rfl]
    simp only [ConLecheX86.Prove.Env.EnvCells]
    rw [← h15, ← h14]
    xent
  · rename_i hmo hsb af hfl af2 hnz
    have hmo' : g.s.mode = 1 := mode_one hm64 (hmw.symm.trans hmo)
    have hae : g.s.a ≠ g.s.sb := fun e => beq_eq_false_iff_ne.mp hsb (by rw [h13, hsbw, e])
    rw [hdxN] at hfl
    have hnn : ¬ 8 ≤ (runP K C n y).C.num nm := Nat.not_le.mpr ((num_small hnm).mp hfl)
    have hne : (g.x.img.us.getD (nm + 4) 0#32).toNat ≠ 0 := by
      rw [← hdxN]; exact ConLecheX86.F2.Prove.Env.u32_ne_zero hnz
    obtain ⟨c, hfc, hfv, hcr⟩ := hl1 hne
    obtain ⟨ob, hobe, hob⟩ : ∃ ob : BitVec 64, BitVec.setWidth 64 (g.x.img.us.getD
        ((BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat + 4) 0#32) = ob ∧ ob.toNat = (g.x.img.us.getD (nm + 4) 0#32).toNat := by
      refine ⟨_, rfl, ?_⟩
      rw [hdxN, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))
    obtain ⟨hidx0, hidx1, hidx3, -, -, -, ho6⟩ := rec_idx hob hcr.1 henv.et_le henv.ews_cap
    have hgeo := henv.eb_geom.2
    rw [hobe]
    xrun hk stops ["wm_run__c_rk"]
    ·
      rename_i hk2
      have hidx := rec_idx hob hcr.1 henv.et_le henv.ews_cap
      refine exit_lab hK hF h (Nat.le_succ _) .hand rfl ?_
      intro m' hm'
      refine ⟨{ g with s := g.s, w := { g.w with u := 0#64 } }, hmid.did (l' := .hand) (s' := g.s) (w' := { g.w with u := 0#64 }) (lim_nodefn hcst hmo' hae hnn ?_)
        hlive rfl rfl h.df rfl rfl ⟨hbx, h13, h12, trivial⟩ (hmid.hw' (by decide) (t' := g.s.t)), ?_⟩
      · intro c' hc'
        rw [show (runP K C n y).fe.base.findH g.σ.store nm = some c from hfc] at hc'
        cases hc'
        exact ConLecheX86.Prove.F7.UnfoldDef.ck_ne (k := 2) hob hidx.2.2.2.2.2.1 hcr hk2 (by decide)
      · refine Satisfies.mono ?_ hm'
        simp only [Mem, HwC, KCells, StoreCells2]
        rw [show (KView.withEnv W).envCells y.S y.B g.x.env = ConLecheX86.Prove.Env.EnvCells y.S g.x.env from rfl]
        simp only [ConLecheX86.Prove.Env.EnvCells]
        rw [← h15, ← h14]
        xent
    ·
      rename_i hk2 hh1 hh2
      have hidx := rec_idx hob hcr.1 henv.et_le henv.ews_cap
      obtain ⟨cv, x, hint, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_defn.mp (ConLecheX86.Prove.F7.UnfoldDef.ck_eq (k := 2) hob hidx.2.2.2.2.2.1 hcr hk2 (by decide))
      have hlx : LiveE g.σ.store x := ConLecheX86.Prove.F7.liveE_of_decodeE (h.rep.2.2.1.decs.val hfv rfl)
      obtain ⟨hr1, hr2, hr0⟩ := hint_rank hcr.2.2.2.2.2.2
      rw [hob] at hh1 hh2
      refine exit_runs fun m' hm' => ?_
      refine (dcuts L K C wm n y R ra t _ .lim g).runs_label (hD h (Nat.le_succ _)) (.k { g with s := g.s, w := { g.w with u := 0#64 } } us cv x hint) rfl
        ⟨hmid.next (lim_defn hcst hmo' hae hnn hfc) ⟨rfl, rfl, h.df, rfl, rfl, rfl, rfl, rfl⟩, hlx, ⟨_, by show g.x.env.eb + ob * 8#64 = _; rw [hidx.2.2.2.2.1], rfl, hcr⟩, h.safe.c, ⟨nm, hcst⟩, hr0 hh1 hh2, (hw0.rk.1 hmo').1, (hw0.rk.1 hmo').2⟩ ?_
      show m' ⊨ Mem y R ra t _ _
      refine Satisfies.mono ?_ hm'
      simp only [Mem, HwC, KCells, StoreCells2]
      rw [show (KView.withEnv W).envCells y.S y.B g.x.env = ConLecheX86.Prove.Env.EnvCells y.S g.x.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells]
      rw [← h15, ← h14]
      xent
    ·
      rename_i hk2 hh1 hh2 af3 of3
      have hidx := rec_idx hob hcr.1 henv.et_le henv.ews_cap
      obtain ⟨cv, x, hint, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_defn.mp (ConLecheX86.Prove.F7.UnfoldDef.ck_eq (k := 2) hob hidx.2.2.2.2.2.1 hcr hk2 (by decide))
      have hlx : LiveE g.σ.store x := ConLecheX86.Prove.F7.liveE_of_decodeE (h.rep.2.2.1.decs.val hfv rfl)
      obtain ⟨hr1, hr2, hr0⟩ := hint_rank hcr.2.2.2.2.2.2
      rw [hob] at hh1 hh2
      refine exit_runs fun m' hm' => ?_
      refine (dcuts L K C wm n y R ra t _ .lim g).runs_label (hD h (Nat.le_succ _)) (.k { g with s := g.s, w := { g.w with u := 0#64 } } us cv x hint) rfl
        ⟨hmid.next (lim_defn hcst hmo' hae hnn hfc) ⟨rfl, rfl, h.df, rfl, rfl, rfl, rfl, rfl⟩, hlx, ⟨_, by show g.x.env.eb + ob * 8#64 = _; rw [hidx.2.2.2.2.1], rfl, hcr⟩, h.safe.c, ⟨nm, hcst⟩, (by rw [hidx.2.2.2.1]; exact hr2 hh2), (hw0.rk.1 hmo').1, (hw0.rk.1 hmo').2⟩ ?_
      show m' ⊨ Mem y R ra t _ _
      refine Satisfies.mono ?_ hm'
      simp only [Mem, HwC, KCells, StoreCells2]
      rw [show (KView.withEnv W).envCells y.S y.B g.x.env = ConLecheX86.Prove.Env.EnvCells y.S g.x.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells]
      rw [← h15, ← h14]
      xent
    ·
      rename_i hk2 hh1 af3 of3
      have hidx := rec_idx hob hcr.1 henv.et_le henv.ews_cap
      obtain ⟨cv, x, hint, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_defn.mp (ConLecheX86.Prove.F7.UnfoldDef.ck_eq (k := 2) hob hidx.2.2.2.2.2.1 hcr hk2 (by decide))
      have hlx : LiveE g.σ.store x := ConLecheX86.Prove.F7.liveE_of_decodeE (h.rep.2.2.1.decs.val hfv rfl)
      obtain ⟨hr1, hr2, hr0⟩ := hint_rank hcr.2.2.2.2.2.2
      rw [hob] at hh1
      refine exit_runs fun m' hm' => ?_
      refine (dcuts L K C wm n y R ra t _ .lim g).runs_label (hD h (Nat.le_succ _)) (.k { g with s := g.s, w := { g.w with u := 0#64 } } us cv x hint) rfl
        ⟨hmid.next (lim_defn hcst hmo' hae hnn hfc) ⟨rfl, rfl, h.df, rfl, rfl, rfl, rfl, rfl⟩, hlx, ⟨_, by show g.x.env.eb + ob * 8#64 = _; rw [hidx.2.2.2.2.1], rfl, hcr⟩, h.safe.c, ⟨nm, hcst⟩, hr1 hh1, (hw0.rk.1 hmo').1, (hw0.rk.1 hmo').2⟩ ?_
      show m' ⊨ Mem y R ra t _ _
      refine Satisfies.mono ?_ hm'
      simp only [Mem, HwC, KCells, StoreCells2]
      rw [show (KView.withEnv W).envCells y.S y.B g.x.env = ConLecheX86.Prove.Env.EnvCells y.S g.x.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells]
      rw [← h15, ← h14]
      xent

end

end ConLecheX86.F2.Prove.Head
