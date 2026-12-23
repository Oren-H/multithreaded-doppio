import ConLecheX86.F2.Prove.Head.RFrField

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Infer.Body.App (KCells_eq live_facts)

namespace ConLecheX86.F2.Prove.Head

/-! ## A large term by its tags -/

section
variable {st : Store} {img : StoreImg2}

/-- The tag byte of a node. -/
theorem tag_node (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE} (hv : st.viewE? h = some v) {c : Nat} (hc : c < 256) :
    BitVec.setWidth 8 (img.us.getD h 0#32) = BitVec.ofNat 8 c ↔ tagOf (.e v) = c := by
  rw [tag8 hc, (nodeTag hok hv).1]

theorem big_lam {t ty bd : Nat} (hv : st.viewE? t = some (.lam ty bd)) : bigField st t = true := by unfold bigField; rw [hv]

theorem big_app3 {t f x g x' : Nat} {v : NodeE} (hv : st.viewE? t = some (.app f x)) (hf : st.viewE? f = some (.app g x')) (hg : st.viewE? g = some v)
    (h5 : tagOf (.e v) = 5) : bigField st t = true := by
  obtain ⟨_, _, rfl⟩ := isApp h5
  unfold bigField; rw [hv]; dsimp only; rw [hf]; dsimp only; rw [hg]

theorem not_big0 {t : Nat} {v : NodeE} (hv : st.viewE? t = some v) (h6 : tagOf (.e v) ≠ 6) (h5 : tagOf (.e v) ≠ 5) : bigField st t = false := by
  unfold bigField; rw [hv]
  cases v <;> first | rfl | exact absurd rfl h6 | exact absurd rfl h5

theorem not_big1 {t f x : Nat} {v : NodeE} (hv : st.viewE? t = some (.app f x)) (hf : st.viewE? f = some v) (h5 : tagOf (.e v) ≠ 5) :
    bigField st t = false := by
  unfold bigField; rw [hv]; dsimp only; rw [hf]
  cases v <;> first | rfl | exact absurd rfl h5

theorem not_big2 {t f x g x' : Nat} {v : NodeE} (hv : st.viewE? t = some (.app f x)) (hf : st.viewE? f = some (.app g x')) (hg : st.viewE? g = some v)
    (h5 : tagOf (.e v) ≠ 5) : bigField st t = false := by
  unfold bigField; rw [hv]; dsimp only; rw [hf]; dsimp only; rw [hg]
  cases v <;> first | rfl | exact absurd rfl h5

end

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {wm : WMem (KView.withEnv W)} {lr : EnvV → Handle → Handle → Array Handle → RM Handle}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

/-- The value of `rdi`, named. -/
theorem wpS_rdiV {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.rdi.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with rdi := { toBitVec := v } } } M) : wpS p Q E s M := by
  have e : s = { s with regs := { s.regs with rdi := { toBitVec := v } } } := by subst h; rfl
  rw [e]; exact hw

omit [XHost] in
theorem field_h {P : WmP} {s : MS} {σ : RState} {j : Nat} (h0 : s.A.h j ≠ 0) : rFrFieldF2 L P s j σ = rFrBuiltF2 L P s (s.A.h j) σ := by
  unfold rFrFieldF2; rw [ite_eq_left h0]

omit [XHost] in
theorem field_rh {P : WmP} {s : MS} {σ : RState} {j : Nat} (h0 : s.A.h j = 0) (h1 : s.A.rh (s.A.p j) ≠ 0) :
    rFrFieldF2 L P s j σ = rFrBuiltF2 L P s (s.A.rh (s.A.p j)) σ := by
  unfold rFrFieldF2; rw [ite_eq_right (not_not_intro h0)]; dsimp only; rw [ite_eq_left h1]

set_option maxHeartbeats 12800000 in
/-- **`wm_run__ctor_ok`** in a frame. -/
theorem fr_ok_runs {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {post : MachineState → Prop} (hkp : StepKeeps L (runP K C n y))
    (hf : StepFalls L (runP K C n y)) (H : CtorCallees L W K C lr wm n y) (hpost : EndsAt t R post)
    {l : Lab} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) {n₀ : Nat}
    (hm : wmMeas g.σ.store g.φ l g.s ≤ n₀ + 1) (g' : G W) (j : Nat) (q : MachineData)
    (hw : FWay L K C n y t b l g (rFrFieldF2 L (runP K C n y) g'.s j) g' q)
    (hAw : g'.s.A.Wf) (hsb : g'.s.sb ≤ Area.nSlots) (hfr : FrR y.fe g'.σ.store g'.s.A g'.s.sb g'.s.mode) (hmd : 1 < g'.s.mode) {bt hi : Nat} {X : ConLeche.Expr}
    (hsl : SlotR GdS (LvS y.fe) g'.σ.store g'.s.A g'.s.sb bt hi j X) (hbt : placeLo g'.s.mode ≤ bt)
    (hnt : NoteOK wm g'.s.sb g'.w.nt g'.s.A g'.σ.store g'.x.kept) (hdi : q.regs.r13.toBitVec + q.regs.rsi.toBitVec * 4#64 = slotAt b j)
    (hhw : HwOK (runP K C n y) b .pk g'.s g'.w) :
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__ctor_ok") q
      (SepProp.Satisfies (Mem y R ra t b g')) := by
  refine exit_runs (fun m0 hm0 => ?_)
  obtain ⟨h14, h15, hB, hS, hA, hA2⟩ := hw.regs h
  have hac := h.run.acc
  have hok := hw.rep.1
  have hj : j < 1024 := by cases hsl <;> assumption
  obtain ⟨np, hnp, hput⟩ := H.put
  have hmo : g'.w.mode = BitVec.ofNat 64 g'.s.mode := hhw.mode
  have hm64 : g'.s.mode < 2 ^ 32 := by
    obtain ⟨_, _, _, _, _, hmade, -⟩ := fr_facts hfr hmd
    have := (RecIn.of_made hAw hmade).hi; omega
  obtain rfl := hw.rbp
  have hp : PtrAt (slotAt q.regs.rbp.toBitVec j) q.regs.rbp.toBitVec j := ⟨rfl⟩
  have ha1 := slot_wr hac hj (IsSlot.here hp)
  have ha2 := slot2_wr hac hj (IsSlot2.here hp)
  simp only [Mem, KCells_eq, HwC] at hm0
  rw [← h15, hmo] at hm0
  xgoto hk hm0
  xrun hk stops ["wm_run__ctor_ans", "wm_run__fr_built", "wm_run__fr_big", "wm_run__fr_full"]
  case ht =>
    rename_i hz
    have := congrArg BitVec.toNat hz
    rw [ofNat64_toNat hm64] at this
    exact absurd (show g'.s.mode = 0 from this) (by omega)
  refine wpS_rdiV (v := slotAt q.regs.rbp.toBitVec j) hdi ?_
  xrun hk stops ["wm_run__ctor_ans", "wm_run__fr_built", "wm_run__fr_big", "wm_run__fr_full"]
  case ht =>
    rename_i hz
    have h0 : g'.s.A.h j ≠ 0 := by intro e; rw [e] at hz; exact absurd hz (by decide)
    have hlv : LiveE g'.σ.store (g'.s.A.h j) := by
      cases hsl with
      | node _ _ hd => exact slot_live hok.wf hd
      | rcd _ h2 => exact absurd h2 h0
    refine ExitS_mono (fun m hm' => ?_) (fr_built_runs hk hkp hf H.core hput hnp hpost h hm g' (g'.s.A.h j) _ (hw.next (s' := g'.s) (w' := g'.w)
      (field_h h0) ⟨rfl, rfl, hw.df, rfl, rfl⟩) hAw hfr hmd hlv ?_ rfl hhw)
    · simp only [Mem, KCells_eq, HwC]; rw [← h15, hmo]; exact hm'
    · show (BitVec.setWidth 64 (BitVec.ofNat 32 (g'.s.A.h j))).toNat = _
      rw [sw32 (Area.h_lt _ _), ofNat64_toNat (Area.h_lt _ _)]
  have h0 : g'.s.A.h j = 0 := by
    have hz : BitVec.ofNat 32 (g'.s.A.h j) = 0#32 := by assumption
    have := congrArg BitVec.toNat hz
    rwa [Area.h_val] at this
  obtain ⟨hmp, ⟨T, hT⟩, -, hrh⟩ := slot_rec hsl h0
  have hrecp : RecIn (g'.s.A.p j) := .of_made hAw hmp
  have hptr2 : PtrRec q.regs.rbp.toBitVec (BitVec.ofNat 64 (g'.s.A.p j)) q.regs.rbp.toBitVec (g'.s.A.p j) := ⟨rfl⟩
  have hrwr2 := rec_wr16 hA hA2 hrecp
  refine wpS_rcx (v := BitVec.ofNat 64 (g'.s.A.p j)) (sw32 (Area.p_lt _ _)) ?_
  xrun hk stops ["wm_run__ctor_ans", "wm_run__fr_built", "wm_run__fr_big", "wm_run__fr_full"]
  case ht =>
    rename_i hz
    have h1 : g'.s.A.rh (g'.s.A.p j) ≠ 0 := by
      intro e; rw [show g'.s.A.r (g'.s.A.p j) 2 = 0 from e] at hz; exact absurd hz (by decide)
    obtain ⟨T1, hT1⟩ := hrh h1
    refine ExitS_mono (fun m hm' => ?_) (fr_built_runs hk hkp hf H.core hput hnp hpost h hm g' (g'.s.A.rh (g'.s.A.p j)) _ (hw.next (s' := g'.s) (w' := g'.w)
      (field_rh h0 h1) ⟨rfl, rfl, hw.df, rfl, rfl⟩) hAw hfr hmd (slot_live hok.wf hT1) ?_ rfl hhw)
    · simp only [Mem, KCells_eq, HwC]; rw [← h15, hmo]; exact hm'
    · show (BitVec.setWidth 64 (BitVec.ofNat 32 (g'.s.A.r (g'.s.A.p j) 2))).toNat = _
      rw [sw32 (Area.r_lt _ _ _), ofNat64_toNat (Area.r_lt _ _ _)]; rfl
  have h1 : g'.s.A.rh (g'.s.A.p j) = 0 := by
    have hz : BitVec.ofNat 32 (g'.s.A.r (g'.s.A.p j) 2) = 0#32 := by assumption
    have := congrArg BitVec.toNat hz
    rwa [Area.r_val] at this
  obtain ⟨v0, hv0⟩ := view_of_decode hT
  obtain ⟨-, hsp0, hr0⟩ := nodeTag hok hv0
  have hr0n := ofNat64_toNat hr0
  have full : bigField g'.σ.store (g'.s.A.rt (g'.s.A.p j)) = false → ∀ q' : MachineData, q'.regs.rbp = q.regs.rbp → q'.regs.rsp = q.regs.rsp → q'.df = q.df →
      q'.regs.r14 = q.regs.r14 → q'.regs.r15 = q.regs.r15 → q'.regs.rdi.toBitVec = slotAt q.regs.rbp.toBitVec j →
      ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t q.regs.rbp.toBitVec M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__fr_full") q'
        (SepProp.Satisfies (Mem y R ra t q.regs.rbp.toBitVec g')) := fun hb q' e1 e2 e3 e4 e5 e6 =>
    fr_full_runs hk hkp hf H hpost h hm g' j q' (hw.next (s' := g'.s) (w' := g'.w) (field_full h0 h1 (.inl hb)) ⟨e1, e2, e3.trans hw.df, e4, e5⟩)
      hAw hfr hmd hsl hbt hnt e6 hhw
  have big : bigField g'.σ.store (g'.s.A.rt (g'.s.A.p j)) = true → ∀ q' : MachineData, q'.regs.rbp = q.regs.rbp → q'.regs.rsp = q.regs.rsp → q'.df = q.df →
      q'.regs.r14 = q.regs.r14 → q'.regs.r15 = q.regs.r15 → q'.regs.rdi.toBitVec = slotAt q.regs.rbp.toBitVec j →
      q'.regs.rax.toBitVec = BitVec.ofNat 64 g'.s.mode → q'.regs.rcx.toBitVec = BitVec.ofNat 64 (g'.s.A.p j) →
      ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t q.regs.rbp.toBitVec M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__fr_big") q'
        (SepProp.Satisfies (Mem y R ra t q.regs.rbp.toBitVec g')) := fun hb q' e1 e2 e3 e4 e5 e6 e7 e8 =>
    fr_big_runs hk hkp hf H hpost h hm g' j q' (hw.next (s' := g'.s) (w' := g'.w) rfl ⟨e1, e2, e3.trans hw.df, e4, e5⟩)
      hAw hsb hfr hmd hsl hbt h0 h1 hb hnt e6 e7 e8 hhw
  refine wpS_rdx (v := BitVec.ofNat 64 (g'.s.A.rt (g'.s.A.p j))) (sw32 (Area.r_lt _ _ _)) ?_
  xrun hk stops ["wm_run__ctor_ans", "wm_run__fr_built", "wm_run__fr_big", "wm_run__fr_full"]
  case ht =>
    rename_i h6
    rw [hr0n] at h6
    obtain ⟨_, _, rfl⟩ := isLam ((tag_node hok hv0 (by decide)).mp h6)
    refine ExitS_mono (fun m hm' => ?_) (big (big_lam hv0) _ rfl rfl rfl rfl rfl rfl rfl rfl)
    simp only [Mem, KCells_eq, HwC]; rw [← h15, hmo]; exact hm'
  case ht =>
    rename_i h6 h5
    rw [hr0n] at h6 h5
    refine ExitS_mono (fun m hm' => ?_) (full (not_big0 hv0 (fun e => ?_) (fun e => ?_)) _ rfl rfl rfl rfl rfl rfl)
    · simp only [Mem, KCells_eq, HwC]; rw [← h15, hmo]; exact hm'
    · rw [(tag_node hok hv0 (by decide)).mpr e] at h6; exact absurd h6 (by decide)
    · rw [(tag_node hok hv0 (by decide)).mpr e] at h5; exact absurd h5 (by decide)
  have h5 : tagOf (.e v0) = 5 := by
    have h5 : BitVec.setWidth 8 (g'.x.img.us.getD (BitVec.ofNat 64 (g'.s.A.rt (g'.s.A.p j))).toNat 0#32) = 5#8 := by assumption
    rw [hr0n] at h5
    exact (tag_node hok hv0 (by decide)).mp h5
  obtain ⟨f, x, rfl⟩ := isApp h5
  obtain ⟨hf1, -, hlf, -, -⟩ := nodeApp hok hv0
  obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨-, hsp1, hr1⟩ := nodeTag hok hv1
  have hr1n := ofNat64_toNat hr1
  refine wpS_rdx (v := BitVec.ofNat 64 f) (by rw [hr0n]; exact zext hf1) ?_
  xrun hk stops ["wm_run__ctor_ans", "wm_run__fr_built", "wm_run__fr_big", "wm_run__fr_full"]
  case ht =>
    rename_i h6
    rw [hr1n] at h6
    refine ExitS_mono (fun m hm' => ?_) (full (not_big1 hv0 hv1 (fun e => ?_)) _ rfl rfl rfl rfl rfl rfl)
    · simp only [Mem, KCells_eq, HwC]; rw [← h15, hmo]; exact hm'
    · rw [(tag_node hok hv1 (by decide)).mpr e] at h6; exact absurd h6 (by decide)
  have h6 : tagOf (.e v1) = 5 := by
    have h5 : BitVec.setWidth 8 (g'.x.img.us.getD (BitVec.ofNat 64 f).toNat 0#32) = 5#8 := by assumption
    rw [hr1n] at h5
    exact (tag_node hok hv1 (by decide)).mp h5
  obtain ⟨u, x1, rfl⟩ := isApp h6
  obtain ⟨hu1, -, hlu, -, -⟩ := nodeApp hok hv1
  obtain ⟨v2, hv2⟩ := Option.isSome_iff_exists.mp hlu
  obtain ⟨-, hsp2, hr2⟩ := nodeTag hok hv2
  have hr2n := ofNat64_toNat hr2
  refine wpS_rdx (v := BitVec.ofNat 64 u) (by rw [hr1n]; exact zext hu1) ?_
  xrun hk stops ["wm_run__ctor_ans", "wm_run__fr_built", "wm_run__fr_big", "wm_run__fr_full"]
  case ht =>
    rename_i h7
    rw [hr2n] at h7
    refine ExitS_mono (fun m hm' => ?_) (full (not_big2 hv0 hv1 hv2 (fun e => ?_)) _ rfl rfl rfl rfl rfl rfl)
    · simp only [Mem, KCells_eq, HwC]; rw [← h15, hmo]; exact hm'
    · rw [(tag_node hok hv2 (by decide)).mpr e] at h7; exact absurd h7 (by decide)
  have h7 : tagOf (.e v2) = 5 := by
    have h5 : BitVec.setWidth 8 (g'.x.img.us.getD (BitVec.ofNat 64 u).toNat 0#32) = 5#8 := by assumption
    rw [hr2n] at h5
    exact (tag_node hok hv2 (by decide)).mp h5
  refine ExitS_mono (fun m hm' => ?_) (big (big_app3 hv0 hv1 hv2 h7) _ rfl rfl rfl rfl rfl rfl rfl rfl)
  simp only [Mem, KCells_eq, HwC]; rw [← h15, hmo]; exact hm'

set_option maxHeartbeats 6400000 in
/-- **`wm_run__ctor_ok`** without a frame. -/
theorem ans_ok_runs {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {post : MachineState → Prop} (hkp : StepKeeps L (runP K C n y))
    (hf : StepFalls L (runP K C n y)) (H : CtorCallees L W K C lr wm n y) (hpost : EndsAt t R post)
    {l : Lab} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) {n₀ : Nat}
    (hm : wmMeas g.σ.store g.φ l g.s ≤ n₀ + 1) (g' : G W) (j : Nat) (q : MachineData)
    (hw : FWay L K C n y t b l g ((runP K C n y).C.force g'.s.A j >>= fun r => pure (.ret true, { g'.s with A := r.2, t := r.1 })) g' q)
    (hAw : g'.s.A.Wf) (hmd : g'.s.mode = 0) {bt hi : Nat} {X : ConLeche.Expr}
    (hsl : SlotR GdS (LvS y.fe) g'.σ.store g'.s.A g'.s.sb bt hi j X)
    (hnt : NoteOK wm g'.s.sb g'.w.nt g'.s.A g'.σ.store g'.x.kept) (hdi : q.regs.r13.toBitVec + q.regs.rsi.toBitVec * 4#64 = slotAt b j)
    (hhw : HwOK (runP K C n y) b .pk g'.s g'.w) :
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__ctor_ok") q
      (SepProp.Satisfies (Mem y R ra t b g')) := by
  refine exit_runs (fun m0 hm0 => ?_)
  obtain ⟨h14, h15, hB, hS, hA, hA2⟩ := hw.regs h
  have hmo : g'.w.mode = 0#64 := by have := hhw.mode; rw [hmd] at this; exact this
  obtain rfl := hw.rbp
  simp only [Mem, HwC] at hm0
  rw [hmo] at hm0
  xgoto hk hm0
  xrun hk stops ["wm_run__ctor_ans"]
  refine ExitS_mono (fun m hm' => ?_) (ctor_ans_runs hk hkp hf H hpost h hm g' j _ (hw.next (s' := g'.s) (w' := g'.w) rfl ⟨rfl, rfl, hw.df, rfl, rfl⟩) hAw hsl hnt hdi hhw)
  simp only [Mem, HwC]; rw [hmo]; exact hm'

end

end ConLecheX86.F2.Prove.Head
