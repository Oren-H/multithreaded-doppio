import ConLecheX86.F2.Prove.Head.RegRecrBase
import ConLecheX86.F2.Prove.Head.RegConst
import ConLecheX86.Prove.F7.KSpine
import ConLecheX86.Prove.F7.EnvKView

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE resOH)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7.IotaB (IsName BufCells BufAcc BufOK)

namespace ConLecheX86.F2.Prove.Head

open ConLecheX86.F2.Prove.Head.WmCode (code_wm_run)

/-! ## The slots as a buffer -/

theorem slotAt_add {b : BitVec 64} (i m : Nat) : slotAt b i + BitVec.ofNat 64 (4 * m) = slotAt b (i + m) := by
  unfold slotAt Area.off
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega

theorem slotAt_next {b : BitVec 64} (i : Nat) : slotAt b i + 4#64 = slotAt b (i + 1) := slotAt_add i 1

theorem slotAt_ne {b : BitVec 64} {i j : Nat} (hi : i ≤ 1024) (hj : j ≤ 1024) (h : slotAt b i = slotAt b j) : i = j := by
  unfold slotAt Area.off at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  omega

/-- The first words of the slots `a .. a + m - 1`, taken out of the area. -/
theorem hp_buf {b : BitVec 64} {A : Area} (hA : A.Wf) {a m : Nat} (ha : a < 1024) :
    X86WP.Heap.pointsToWords32 (b + 128#64) A.hp =
      X86WP.Heap.pointsToWords32 (b + 128#64) (A.hp.take a) ∗
        (BufCells (slotAt b a) ((A.hp.drop a).take m) ∗ X86WP.Heap.pointsToWords32 (slotAt b a + BitVec.ofNat 64 (4 * ((A.hp.drop a).take m).length)) ((A.hp.drop a).drop m)) := by
  rw [hp_split b hA ha]
  congr 1
  have h := ConLecheX86.Prove.F7.WhnfCore.p32_take_drop (b + BitVec.ofNat 64 (Area.off a)) (A.hp.drop a) m
  rw [ConLecheX86.Prove.F7.p32_eq, h, ConLecheX86.Prove.F7.p32_eq]
  rfl

theorem buf_len {A : Area} (hA : A.Wf) {a m : Nat} (ham : a + m ≤ 1024) : ((A.hp.drop a).take m).length = m := by
  rw [List.length_take, List.length_drop, hA.hp]; omega

/-- The buffer's handles are the slots'. -/
theorem buf_hs {A : Area} (hA : A.Wf) {a m : Nat} (ham : a + m ≤ 1024) {vs : List Handle} (hl : vs.length = m)
    (hv : ∀ j (hj : j < vs.length), A.h (a + j) = vs[j]) : ConLecheX86.Prove.F7.IotaB.hs ((A.hp.drop a).take m) = vs := by
  unfold ConLecheX86.Prove.F7.IotaB.hs
  apply List.ext_getElem
  · rw [List.length_map, buf_len hA ham, hl]
  · intro j h1 h2
    have := hA.hp
    rw [List.getElem_map, List.getElem_take, List.getElem_drop, ← hv j h2, Area.h, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)]
    rfl

theorem lsLen_grow {st st' : Store} (hx : st.Ext st') {h : Handle} {n : Nat} (hv : st.lsLen? h = some n) : st'.lsLen? h = some n := by
  unfold Store.lsLen? at hv ⊢
  cases hl : st.viewLs? h with
  | none => rw [hl] at hv; cases hv
  | some l =>
    have : st'.viewLs? h = some l := by
      cases hn : st.nodes[h]? with
      | none => simp [Store.viewLs?, Store.node?, hn] at hl
      | some ent =>
        simp only [Store.viewLs?, Store.node?, hn, Option.map_some] at hl
        simp only [Store.viewLs?, Store.node?, hx.nodes h ent hn, Option.map_some]
        exact hl
    rw [hl] at hv; rw [this]; exact hv

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {lr : EnvV → Handle → Handle → Array Handle → RM Handle} {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

set_option maxHeartbeats 1000000 in
/-- **`iota_rec` called on the way**, its buffer the slots `a .. a + m - 1`. -/
theorem wpS_iotaRec {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp}
    (hcal : Callees W K C lr wm n y) {l : Lab} (hl : l ≠ .round) {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) {g' : G W} (w : Way wm y t b g g' s)
    (hA : g'.s.A.Wf) (hal4 : b.toNat % 4 = 0) {a m : Nat} (ham : a + m ≤ 1024) (hm0 : 0 < m) {vs : List Handle} (hvl : vs.length = m)
    (hvs : ∀ j (hj : j < vs.length), g'.s.A.h (a + j) = vs[j] ∧ LiveE g'.σ.store vs[j]) {r : RcA}
    (hfind : y.fe.base.findH g.σ.store r.c = some r.ci) (hlen : g.σ.store.lsLen? r.us = some r.cv.lps.length) (hmI : r.mI + 1 ≤ m)
    (hcr : ConLecheX86.Prove.Env.CRecAt g.x.env r.ci r.Rr r.Rb)
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr (Kraken.Labels.label! "iota_rec").toBitVec)
    (hmem : P ⊢ Mem y R ra t b g') (hdi : s.regs.rdi.toBitVec = r.Rr) (hsi : s.regs.rsi.toBitVec = r.Rb) (hdx : s.regs.rdx.toBitVec.toNat = r.us)
    (hcx : s.regs.rcx.toBitVec = slotAt b a) (h8 : s.regs.r8.toBitVec.toNat = m) (h9 : s.regs.r9.toBitVec.toNat = y.a.d) (hnt : g'.w.nt = 0#64)
    {post : MachineState → Prop} (hpost : EndsAt t R post) (hE : ∀ a s, post ⟨s, a⟩ → E a s)
    (hret : ∀ (s' : MachineData) (v : Option Handle) (σ' : RState) (x' : KImg (KView.withEnv W)) (φ' : Nat),
      (runP K C n y).C.iotaRec y.a.d r.c r.us r.ci vs g'.σ = .ok (v, σ') → resOH v σ' (afterCall s s').noMem → g'.σ.store.Ext σ'.store →
      Way wm y t b g { g' with σ := σ', x := x', φ := φ' } (afterCall s s') →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (Mem y R ra t b { g' with σ := σ', x := x', φ := φ' }))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  obtain ⟨hal, hlo, harea⟩ := h.stk w.rsp (u := 0) (by decide)
  have h14 : s.regs.r14.toBitVec = y.S := by rw [w.r14]; exact h.run.h14
  have h15 : s.regs.r15.toBitVec = y.B := by rw [w.r15]; exact h.run.h15
  obtain ⟨k1, k2, k3, k4, k5⟩ := hcal.recs h.rep hfind
  have hbl := buf_len hA ham
  have hbh := buf_hs hA ham hvl (fun j hj => (hvs j hj).1)
  have hac := h.run.acc
  have hsn : (slotAt b a).toNat = b.toNat + 128 + 4 * a := by
    have := hac.2
    unfold slotAt Area.off
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hbuf : X86WP.Heap.pointsToWords32 (b + 128#64) g'.s.A.hp = _ := hp_buf hA (m := m) (show a < 1024 by omega)
  obtain ⟨-, -, he, -, -⟩ := w.geom
  refine wpS_callKX (KView.withEnv W) htgt hcal.iotaRec ⟨y.S, y.B, y.fe, g'.x, g'.σ, g'.φ, y.e, y.lo, y.lim,
      ⟨r.Rr, r.Rb, r.us, slotAt b a, (g'.s.A.hp.drop a).take m, y.a.d, r.c, r.cv, r.mI, r.rP, r.isK, r.rules⟩⟩
    (F := (HwC b g'.w ∗ (X86WP.Heap.pointsToWords32 (b + 128#64) (g'.s.A.hp.take a) ∗
        X86WP.Heap.pointsToWords32 (slotAt b a + BitVec.ofNat 64 (4 * ((g'.s.A.hp.drop a).take m).length)) ((g'.s.A.hp.drop a).drop m) ∗
        X86WP.Heap.pointsToWords32 (b + 8320#64) g'.s.A.rc)) ∗ (WFrame ra t ∗ R)) ?_ h14 h15 ?_ ?_ w.rep (Nat.le_trans w.fuel (h.le_n hl))
    (Nat.le_trans (Nat.le_trans w.fuel h.fuel) h.run.top) h.run.slack hlo (KAcc.of_geom h.acc w.geom) ?_ harea hal w.df ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    simp only [Mem, KAt, AreaC, iotaRecSig]
    rw [w.rsp, hbuf]
    xent
  · refine ⟨hdi, hsi, hdx, hcx, ?_, h9, ⟨?_, ?_, ?_, ?_⟩, lsLen_grow w.ext hlen, ?_, k1, ?_, fun rl hr => ConLecheX86.Prove.F7.IsNameN.ext w.ext (k3 rl hr),
      ConLecheX86.Prove.F7.IsNameN.ext w.ext k4, fun rl hr => ConLecheX86.Prove.F7.FireLive.ext w.ext (k5 rl hr)⟩
    · show s.regs.r8.toBitVec.toNat = _; rw [hbl]; exact h8
    · show (slotAt b a).toNat % 4 = 0; omega
    · show (slotAt b a).toNat + 4 * ((g'.s.A.hp.drop a).take m).length < 2 ^ 64
      have := hac.2; rw [hbl, hsn]; omega
    · show ((g'.s.A.hp.drop a).take m).length < 2 ^ 32
      rw [hbl]; omega
    · intro v hv
      have h1 : v.toNat ∈ ConLecheX86.Prove.F7.IotaB.hs ((g'.s.A.hp.drop a).take m) := List.mem_map_of_mem hv
      rw [hbh] at h1
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem h1
      rw [← e]; exact (hvs j hj).2
    · show r.mI + 1 ≤ ((g'.s.A.hp.drop a).take m).length
      rw [hbl]; exact hmI
    · obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp k2
      show (g'.σ.store.decodeE r.cv.type).isSome
      rw [ConLecheX86.Link.decodeE_ext w.ext hX]; rfl
  · show ConLecheX86.Prove.Env.CRecAt g'.x.env _ _ _
    rw [he]; exact hcr
  · show RdOK (slotAt b a) (4 * ((g'.s.A.hp.drop a).take m).length)
    rw [hbl]
    refine RdOK.of_wr (hac.1.within ?_)
    rw [slotAt, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
    unfold Area.off; omega
  · intro s' v σ' x' φ' h1 h2 h3 h4 h5 h6 h7
    refine wpS_conseq ?_ (hret s' v σ' x' φ' ?_ h2 h5
      ⟨w.rbp, w.rsp, rfl, w.r14, w.r15, h3, KGeom.trans w.geom h4, w.ext.trans h5, Nat.le_trans h6 w.fuel, KPadsKept.trans w.ext h5 w.pads h7,
        by show NoteOK wm _ g'.w.nt _ _ _; rw [hnt]; exact NoteOK.zero⟩)
    · intro m' hm
      refine Satisfies.mono ?_ hm
      simp only [Mem, KAt, AreaC, iotaRecSig]
      rw [w.rsp, hbuf]
      xent
    · rw [show r.ci = .recInfo r.cv r.mI r.rP r.isK r.rules from rfl, hcal.iotaRecF, ← hbh]; exact h1
  · intro ra' a' s' hg hm'
    exact hE _ _ (hpost a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hg w.r14 w.r15 Kept.intro) (any_absorb (any_absorb hm')))

/-! ## The rule that fires and has no room -/

def fullT (wm : WMem (KView.withEnv W)) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns) (n : Nat) (y : KArgs (KView.withEnv W) RunA) (R : SepProp)
    (ra : Int64) (t : MachineData) (b : BitVec 64) (g : G W) (r : RcA) (g' : G W) (w' : HW) : Cuts Unit where
  lab _ := "wm_run__rec_full"
  pre _ := fun q => RcS K C wm n y t b g r g' q ∧ q.regs.r12.toBitVec = slotAt b g.s.e
  mem _ _ := SepProp.Satisfies (Mem y R ra t b { g' with w := w' })
  meas _ _ := 0

theorem RcFix.live {g g' : G W} {r : RcA} (hx : RcFix y g r) (he : g.σ.store.Ext g'.σ.store) : LiveE g'.σ.store g.s.t := by
  unfold ConLecheX86.Prove.F7.LiveE; rw [viewE_grow he hx.view]; rfl

variable {k : Nat} {post : MachineState → Prop} {g : G W} {r : RcA} {q0 : MachineData} {n0 : Nat}

set_option maxHeartbeats 2000000 in
theorem r_full (hc : XInfixAt code_wm_run k) (hk : StepKeeps L (runP K C n y)) (hf : StepFalls L (runP K C n y)) (h : Facts L hs K C wm n y t b M .recr g q0)
    (hm : wmMeas g.σ.store g.φ .recr g.s ≤ n0 + 1) (hx : RcFix y g r) (g' : G W) :
    (rcuts L K C wm n y R ra t b g r).Region ((cuts L hs K C wm n y R ra t b M).Tgt post n0) (.full g') := by
  intro s0 hpre0 m0 hmem0
  obtain ⟨hS0, h120, hst⟩ := hpre0
  obtain ⟨w', h96, hw', hn', hmem1⟩ := hmem0
  refine (fullT wm K C n y R ra t b g r g' w').runs_label (fun _ => ?_) () rfl ⟨hS0.regs rfl rfl rfl rfl rfl rfl, h120⟩ hmem1
  xenter hc
  obtain ⟨hS, h12⟩ := hpre
  have hbase := hS.way.rbp
  subst hbase
  have hacb := h.run.acc.1
  have es := hS.s
  have hsb : g'.s.sb = g.s.sb := by rw [es]
  have ht : g'.s.t = g.s.t := by rw [es]
  have ha : g'.s.a = g.s.a := by rw [es]
  have he : g'.s.e = g.s.e := by rw [es]
  simp only [Mem, HwC] at hmem ⊢
  xrun hc stops ["wm_run__hand"]
  refine rc_exit (rc_exit (exit_lab hk hf h hm .hand rfl fun m hm' => ⟨{ g' with w := w' }, Way.did ?_ (by decide) (by decide) hst ?_ ⟨?_, ?_, ?_, trivial⟩ hw', ?_⟩))
  · exact hS.way.upd g'.s w' rfl rfl rfl rfl rfl (by rw [hsb]; exact hn')
  · show LiveE g'.σ.store g'.s.t; rw [ht]; exact hx.live hS.way.ext
  · rw [ht]; exact h96
  · rw [ha]; exact hS.r13
  · rw [he]; exact h12
  · simp only [Mem, HwC]; exact hm'

/-! ## The arguments built, one after the other -/

set_option maxHeartbeats 2000000 in
theorem rec_old (hc : XInfixAt code_wm_run k) (h : Facts L hs K C wm n y t b M .recr g q0) (hx : RcFix y g r) {T : MachineState → Prop} (g' : G W) :
    (rcuts L K C wm n y R ra t b g r).Region T (.old g') := by
  xenter hc
  obtain ⟨hS, hst⟩ := hpre
  have hbase := hS.way.rbp
  subst hbase
  have hacb := h.run.acc.1
  have hsb := h.safe.sb
  have har := hx.args
  simp only [Area.nSlots] at hsb
  simp only [Mem, HwC] at hmem ⊢
  xrun hc stops ["wm_run__rec_l"]
  xcut (.l g' 0 [])
  · refine ⟨hS.regs rfl rfl rfl rfl rfl rfl, by omega, rfl, fun j hj => absurd hj (by simp), hS.r13, ?_, fun xs A2 σ2 hfa => ?_⟩
    · show s.regs.r13.toBitVec + g'.w.w88 = _
      rw [hS.w88, hS.r13, slotAt_add]
    · rw [hst]
      have := rc_old (P := runP K C n y) (s := g'.s) (r := r) (by rw [hS.s]; exact hfa)
      rw [this, hS.s]; rfl
  · simp only [Mem, HwC]
    xsep hm
  all_goals omega

omit [XHost] in
theorem snoc_vals {A : Area} {st : Store} {a : Nat} {vs : List Handle} (hv : ∀ j (hj : j < vs.length), A.h (a + j) = vs[j] ∧ LiveE st vs[j]) {x : Handle}
    (h1 : A.h (a + vs.length) = x) (h2 : LiveE st x) : ∀ j (hj : j < (vs ++ [x]).length), A.h (a + j) = (vs ++ [x])[j] ∧ LiveE st (vs ++ [x])[j] := by
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  by_cases hjl : j < vs.length
  · rw [List.getElem_append_left hjl]; exact hv j hjl
  · obtain rfl : j = vs.length := by omega
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_singleton]
    exact ⟨h1, h2⟩

set_option maxHeartbeats 4000000 in
theorem r_l (hc : XInfixAt code_wm_run k) (hcal : Callees W K C lr wm n y) (hpost : EndsAt t R post)
    (h : Facts L hs K C wm n y t b M .recr g q0) (hx : RcFix y g r) (g' : G W) (i : Nat) (vs : List Handle) :
    (rcuts L K C wm n y R ra t b g r).Region ((cuts L hs K C wm n y R ra t b M).Tgt post n0) (.l g' i vs) := by
  xenter hc
  obtain ⟨hS, hi, hvl, hvs, hbx, h12, hst⟩ := hpre
  have hbase := hS.way.rbp
  subst hbase
  have hacb := h.run.acc.1
  have hsb := h.safe.sb
  have har := hx.args
  simp only [Area.nSlots] at hsb
  obtain ⟨hsp, hwo, hdl⟩ := hp_at hS.awf (show g.s.a + i < 1024 by omega) hbx hacb
  have hro := RdOK.of_wr hwo
  have g0 : 0 < (g'.s.A.hp.drop (g.s.a + i)).length := by omega
  have hsbe : g'.s.sb = g.s.sb := by rw [hS.s]
  have ed0 : ((g'.s.A.hp.drop (g.s.a + i)).getD 0 0#32).toNat = g'.s.A.h (g.s.a + i) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Area.h, Nat.add_zero]
  obtain ⟨X, hX⟩ := hS.slots (g.s.a + i) (by omega) (by omega)
  have hR := relOK_safe y.fe
  simp only [Mem, AreaC] at hmem ⊢
  rw [hsp] at hmem ⊢
  xstep 3
  ·
    rename_i hne
    have h0 : g'.s.A.h (g.s.a + i) ≠ 0 := by
      intro e
      rw [← ed0] at e
      rw [show (g'.s.A.hp.drop (g.s.a + i)).getD 0 0#32 = 0#32 from BitVec.eq_of_toNat_eq e] at hne
      exact absurd hne (by decide)
    have hlx : LiveE g'.σ.store (g'.s.A.h (g.s.a + i)) := by
      cases hX with
      | node _ _ hd _ => exact live_of_dec (by rw [hd]; rfl)
      | rcd _ h1 _ _ _ => exact absurd h1 h0
    have hforce : (runP K C n y).C.force g'.s.A (g.s.a + i) g'.σ = .ok ((g'.s.A.h (g.s.a + i), g'.s.A), g'.σ) := by
      rw [hcal.forceF, wmForceH_eqF2, ite_eq_left h0]; rfl
    xcut (.n g' i (vs ++ [g'.s.A.h (g.s.a + i)]))
    · refine ⟨hS.regs rfl rfl rfl rfl rfl rfl, hi, by simp [hvl], snoc_vals hvs (by rw [hvl]) hlx, hbx, h12, fun xs A2 σ2 hfa => ?_⟩
      rw [List.append_assoc]
      refine hst (_ :: xs) A2 σ2 ?_
      rw [show r.mI + 1 - i = (r.mI + 1 - (i + 1)) + 1 by omega]
      exact forceAll_succ hforce (by rw [show r.mI + 1 - (i + 1) = r.mI - i by omega]; exact hfa)
    · simp only [Mem, AreaC]
      rw [hsp]
      xsep hm
    all_goals omega
  ·
    xrun hc
    refine wpS_force (ra := ra) (R := R) hcal h (hS.way.upd g'.s g'.w rfl rfl rfl rfl rfl hS.way.note) hS.awf (by xtgt) ?_ (i := g.s.a + i) hbx
      (by rw [hsbe]; exact hX) hpost (fun _ _ h => Runs.done (Or.inl (Or.inl h))) ?_
    · simp only [Mem, AreaC]
      rw [hsp]
      xent
    intro s1 x1 A1 nt1 σ1 im1 φ1 hf1 hB1 hd1 hx1 hA1 hax1 w1 hφ1
    have hS1 := fun q hw hr => hS.force (q' := q) (x' := im1) (φ' := φ1) (nt' := nt1) hB1 hw hr
    xrun hc stops ["wm_run__rec_n"]
    xcut (.n { s := { g'.s with A := A1 }, σ := σ1, x := im1, φ := φ1, w := { g'.w with nt := nt1 } } i (vs ++ [x1]))
    · refine ⟨hS1 _ ?_ rfl, hi, by simp [hvl], snoc_vals (fun j hj => ?_) (by rw [hvl]; exact hA1) (live_of_dec (by rw [hd1]; rfl)), hbx, h12, fun xs A2 σ2 hfa => ?_⟩
      · exact w1.upd _ _ rfl rfl rfl rfl rfl w1.note
      · obtain ⟨e1, e2⟩ := hvs j hj
        have hn0 : vs[j] ≠ 0 := ne_zero_of_live hS.way.rep.1.wf e2
        obtain ⟨Xj, hXj⟩ := hS.slots (g.s.a + j) (by omega) (by omega)
        have hdj : g'.σ.store.decodeE vs[j] = some Xj := by
          cases hXj with
          | node _ _ hd _ => rw [← e1]; exact hd
          | rcd _ h1 _ _ _ => exact absurd (e1.symm.trans h1) hn0
        have hdj' := ConLecheX86.Link.decodeE_ext (hB1.keep 0).ext hdj
        refine ⟨?_, live_of_dec (by rw [hdj']; rfl)⟩
        rcases (hB1.keep g.s.sb).h (.inr trivial) hXj with e | ⟨-, e'⟩
        · exact e.trans e1
        · exact ConLecheX86.Link.decodeE_inj hB1.wf e' hdj'
      · rw [List.append_assoc]
        refine hst (_ :: xs) A2 σ2 ?_
        rw [show r.mI + 1 - i = (r.mI + 1 - (i + 1)) + 1 by omega]
        exact forceAll_succ hf1 (by rw [show r.mI + 1 - (i + 1) = r.mI - i by omega]; exact hfa)
    · exact hm
    all_goals omega

set_option maxHeartbeats 4000000 in
theorem r_n (hc : XInfixAt code_wm_run k) (hk : StepKeeps L (runP K C n y)) (hf : StepFalls L (runP K C n y)) (hcal : Callees W K C lr wm n y) (hpost : EndsAt t R post)
    (hal4 : b.toNat % 4 = 0) (h : Facts L hs K C wm n y t b M .recr g q0) (hm0 : wmMeas g.σ.store g.φ .recr g.s ≤ n0 + 1) (hx : RcFix y g r)
    (g' : G W) (i : Nat) (vs : List Handle) :
    (rcuts L K C wm n y R ra t b g r).Region ((cuts L hs K C wm n y R ra t b M).Tgt post n0) (.n g' i vs) := by
  xenter hc
  obtain ⟨hS, hi, hvl, hvs, hbx, h12, hst⟩ := hpre
  have hbase := hS.way.rbp
  subst hbase
  have hac := h.run.acc
  have hacb := hac.1
  have hsb := h.safe.sb
  have har := hx.args
  simp only [Area.nSlots] at hsb
  have hnext : s.regs.rbx.toBitVec + 4#64 = slotAt s.regs.rbp.toBitVec (g.s.a + (i + 1)) := by rw [hbx, slotAt_next]; rfl
  simp only [Mem, HwC] at hmem ⊢
  xstep 4
  ·
    rename_i hne
    have hne' : i + 1 ≠ r.mI + 1 := by
      intro e
      rw [hnext, h12, e] at hne
      simp at hne
    xcut (.l g' (i + 1) vs)
    · exact ⟨hS.regs rfl rfl rfl rfl rfl rfl, by omega, hvl, hvs, hnext, h12, fun xs A2 σ2 hfa => hst xs A2 σ2 (by rw [show r.mI + 1 - (i + 1) = r.mI - i by omega]; exact hfa)⟩
    · simp only [Mem, HwC]
      xsep hm
    all_goals omega
  rename_i heq
  have hie : i + 1 = r.mI + 1 := by
    rw [hnext, h12] at heq
    have := slotAt_ne (by omega) (by omega) heq
    omega
  have hst' := hst [] g'.s.A g'.σ (by rw [hie, Nat.sub_self]; rfl)
  rw [List.append_nil] at hst'
  xrun hc
  have hsn : (slotAt s.regs.rbp.toBitVec g.s.a).toNat = s.regs.rbp.toBitVec.toNat + 128 + 4 * g.s.a := by
    have := hac.2
    unfold slotAt Area.off
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hv0 := hx.view
  have hv1 := viewE_grow hS.way.ext hv0
  obtain ⟨-, ⟨ul, hul⟩, hc32, hu32, -⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 h.rep.1 hv0
  have hu32 : r.us < 2 ^ 32 := hu32
  refine wpS_iotaRec (ra := ra) (R := R) (b := s.regs.rbp.toBitVec) (g' := { g' with w := { g'.w with nt := 0#64 } }) hcal (l := .recr) (by decide) h
    (hS.way.upd g'.s _ rfl rfl rfl rfl rfl NoteOK.zero) hS.awf hal4 (a := g.s.a) (m := r.mI + 1) (by omega) (by omega) (vs := vs) (by omega) hvs hx.find hx.len
    (Nat.le_refl _) hx.crec.crec (by xtgt) ?_ hS.w64 hS.w72 ?_ hS.r13 ?_ ?_ rfl hpost (fun _ _ h => Runs.done (Or.inl (Or.inl h))) ?_
  · simp only [Mem, HwC]
    xent
  · show g'.w.w80.toNat = _
    rw [hS.w80, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hu32 (by decide))
  · show (g'.w.w88 >>> 2).toNat = _
    rw [hS.w88, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  · show g'.w.d.toNat = _
    rw [hS.hw.d, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h.run.d
  intro s3 v σ3 im3 φ3 h3 hres hext w3
  have es := hS.s
  have h1c : cntOK (Lab.recr).looseC g'.s.c g'.w.c := hS.hw.c (by decide)
  have hcw : g'.w.c = BitVec.ofNat 64 g.s.c := by
    rcases h1c with e | ⟨e, -⟩
    · rw [e, es]
    · exact absurd e (by simp [Lab.looseC])
  have hc4 := h.safe.c
  have hw3 : ∀ (l' : Lab) (s' : MS) (c' : BitVec 64), l' ≠ .ldisp → s'.A = g'.s.A → s'.sb = g.s.sb → s'.mode = g.s.mode → s'.u = g.s.u → s'.e0 = g.s.e0 → cntOK l'.looseC s'.c c' →
      HwOK (runP K C n y) s.regs.rbp.toBitVec l' s' { g'.w with nt := 0#64, c := c' } := by
    intro l' s' c' hl' e1 e2 e3 e4 e5 hcc
    have h0 := hS.hw
    rw [es] at h0
    exact { d := h0.d, want := h0.want, sn := h0.sn, i := h0.i, mode := by rw [e3]; exact h0.mode, rk := by rw [e3, e5]; exact h0.rk,
            sb := fun _ => by rw [e2]; exact h0.sb (by decide), nx := fun _ => by rw [e1]; exact h0.nx (by decide), c := fun _ => hcc,
            u := fun _ => .inl (by rw [e4]; exact (h0.u (by decide)).resolve_right (fun x => absurd x.1 (by decide))), l := fun e => absurd e hl' }
  have hwx : ∀ (s' : MS) (c' : BitVec 64) (q : MachineData), q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = false → q.regs.r14 = s.regs.r14 →
      q.regs.r15 = s.regs.r15 → Way wm y t s.regs.rbp.toBitVec g { s := s', σ := σ3, x := im3, φ := φ3, w := { g'.w with nt := 0#64, c := c' } } q :=
    fun s' c' q e1 e2 e3 e4 e5 =>
    ⟨by rw [e1], by rw [e2]; exact hS.way.rsp, e3, by rw [e4]; exact hS.way.r14, by rw [e5]; exact hS.way.r15, w3.rep, w3.geom, w3.ext, w3.fuel, w3.pads, NoteOK.zero⟩
  have hst3 : wmStepF2 L (runP K C n y) .recr g.s g.σ = _ := hst'
  unfold rcRec at hst3
  rw [runBind (show (runP K C n y).C.iotaRec (runP K C n y).d r.c r.us r.ci vs g'.σ = .ok (v, σ3) from h3)] at hst3
  have hr15 : s.regs.r15.toBitVec = y.B := by rw [hS.way.r15]; exact h.run.h15
  have hrB : RdOK s.regs.r15.toBitVec (4 * im3.img.us.length) := by rw [hr15]; exact (KAcc.of_geom h.acc w3.geom).1.2.1
  simp only [Mem, HwC, KCells, StoreCells2]
  rw [← hr15]
  xstep 3
  ·
    rename_i hz
    obtain rfl : v = none := by
      cases v with
      | none => rfl
      | some v =>
        have h1 : s3.regs.rax.toBitVec.toNat = v := hres.1
        have h2 := ne_zero_of_live w3.rep.1.wf hres.2
        change s3.regs.rax.toBitVec = 0#64 at hz
        rw [hz] at h1
        exact absurd h1.symm h2
    refine rc_exit (exit_lab hk hf h hm0 .stop rfl fun m hm => ⟨{ s := { g.s with A := g'.s.A, e := g.s.a + (r.mI + 1) }, σ := σ3, x := im3, φ := φ3, w := { g'.w with nt := 0#64, c := g'.w.c } },
      Way.did ?_ (by decide) (by decide) hst3 ?_ ⟨?_, hS.r13, h12, trivial⟩ (hw3 .stop _ _ (by decide) rfl rfl rfl rfl rfl (.inl hcw)), ?_⟩)
    · exact hwx _ _ _ rfl rfl rfl rfl rfl
    · exact hx.live w3.ext
    · exact hS.w96
    · simp only [Mem, HwC, KCells, StoreCells2]
      rw [← hr15]
      exact hm
  rename_i hz
  obtain ⟨v, rfl⟩ : ∃ v', v = some v' := by
    cases v with
    | some v => exact ⟨v, rfl⟩
    | none =>
      have h1 : s3.regs.rax.toBitVec.toNat = 0 := hres
      change (s3.regs.rax.toBitVec == 0#64) = false at hz
      rw [show s3.regs.rax.toBitVec = 0#64 from BitVec.eq_of_toNat_eq h1] at hz
      exact absurd hz (by decide)
  obtain ⟨hax, hlv⟩ : s3.regs.rax.toBitVec.toNat = v ∧ LiveE σ3.store v := hres
  obtain ⟨nd, hnd⟩ := Option.isSome_iff_exists.mp hlv
  obtain ⟨-, -, -, hvend, hv32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 w3.rep.1 hnd
  have hvn : (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat = v := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hax]; omega
  have hvl : (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat < im3.img.us.length := by
    rw [hvn]; exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Node.units_pos _)) hvend
  have hvw : BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec) = BitVec.ofNat 64 v := by
    apply BitVec.eq_of_toNat_eq; rw [hvn, BitVec.toNat_ofNat]; omega
  dsimp only at hst3
  xstep 4
  ·
    rename_i hcz
    have hc0 : g.s.c = 0 := by
      rw [hcw] at hcz
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hcz
      omega
    rw [ite_eq_left hc0] at hst3
    refine rc_exit (exit_lab hk hf h hm0 .handT rfl fun m hm => ⟨{ s := { g.s with A := g'.s.A, t := v, e := g.s.a + (r.mI + 1), a := g.s.a + (r.mI + 1), c := g.s.c - 1 }, σ := σ3, x := im3, φ := φ3, w := { g'.w with nt := 0#64, c := g'.w.c - 1#64 } },
      Way.did ?_ (by decide) (by decide) hst3 hlv ⟨hvw, h12, h12⟩ (hw3 .handT _ _ (by decide) rfl rfl rfl rfl rfl (.inr ⟨trivial, by show g.s.c - 1 = 0; omega, by rw [hcw, hc0]; rfl⟩)), ?_⟩)
    · exact hwx _ _ _ rfl rfl rfl rfl rfl
    · simp only [Mem, HwC, KCells, StoreCells2]
      rw [← hr15]
      xsep hm
  rename_i hcz
  have hc0 : g.s.c ≠ 0 := by
    intro hc0; rw [hcw, hc0] at hcz; exact absurd hcz (by decide)
  have hcw' : g'.w.c - 1#64 = BitVec.ofNat 64 (g.s.c - 1) := by
    rw [hcw]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [ite_eq_right hc0] at hst3
  unfold rEnter at hst3
  rw [runBind (show lbrM v σ3 = .ok (σ3.store.lbr v, σ3) from rfl)] at hst3
  xrun hc stops ["wm_run__disp", "wm_run__hand_t"]
  · rename_i hl0
    rw [hvn] at hl0
    rw [ite_eq_left (lbr16_zero w3.rep.1 hlv hl0)] at hst3
    refine rc_exit (exit_lab hk hf h hm0 .disp rfl fun m hm => ⟨{ s := { g.s with A := g'.s.A, t := v, e := g.s.a + (r.mI + 1), a := g.s.a + (r.mI + 1), c := g.s.c - 1 }, σ := σ3, x := im3, φ := φ3, w := { g'.w with nt := 0#64, c := g'.w.c - 1#64 } },
      Way.did ?_ (by decide) (by decide) hst3 hlv ⟨hvw, h12, h12, trivial⟩ (hw3 .disp _ _ (by decide) rfl rfl rfl rfl rfl (.inl hcw')), ?_⟩)
    · exact hwx _ _ _ rfl rfl rfl rfl rfl
    · simp only [Mem, HwC, KCells, StoreCells2]
      rw [← hr15]
      xsep hm
  · rename_i hl0
    rw [hvn] at hl0
    rw [ite_eq_right (lbr16_ne w3.rep.1 hlv hl0)] at hst3
    refine rc_exit (exit_lab hk hf h hm0 .handT rfl fun m hm => ⟨{ s := { g.s with A := g'.s.A, t := v, e := g.s.a + (r.mI + 1), a := g.s.a + (r.mI + 1), c := g.s.c - 1 }, σ := σ3, x := im3, φ := φ3, w := { g'.w with nt := 0#64, c := g'.w.c - 1#64 } },
      Way.did ?_ (by decide) (by decide) hst3 hlv ⟨hvw, h12, h12⟩ (hw3 .handT _ _ (by decide) rfl rfl rfl rfl rfl (.inl hcw')), ?_⟩)
    · exact hwx _ _ _ rfl rfl rfl rfl rfl
    · simp only [Mem, HwC, KCells, StoreCells2]
      rw [← hr15]
      xsep hm

end

end ConLecheX86.F2.Prove.Head
