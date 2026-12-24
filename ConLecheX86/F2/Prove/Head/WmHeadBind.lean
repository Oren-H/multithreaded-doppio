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

/-! ## The model -/

section Model

variable {fe : EnvV} {nm : Handle → Nat} {k : KnotH} {d m : Nat} {R b ty e v v₁ : Handle} {ts vs G : List Handle} {σ σ₁ σ₂ : RState}

/-- The next binder opened: the model goes on under it. -/
theorem open_step (hv : σ.store.viewE? b = some (.lam ty e)) (h1 : instListRevHF2 ty vs.toArray 0 σ = .ok (v₁, σ₁)) (hs : σ₁.strict = false) (hw : σ₁.store.WF2)
    (hT : (σ₁.store.viewE? v₁).isSome) (h2 : openC opF2 (d + vs.length) v₁ vs.isEmpty σ₁ = .ok (v, σ₂)) (hG : vs = [] → σ₁.store.ctx = G) :
    goM vs G (headOpenHF2 fe nm k d R (m + 1) b ts vs) σ =
      under G (headOpenHF2 fe nm k d R m e (ts ++ [ty]) (vs ++ [v])) (putCtx σ₂ (ctxAt (d + vs.length) v σ₁.store.ctx)) := by
  have h3 : headOpenHF2 fe nm k d R (m + 1) b ts vs σ =
      under σ₁.store.ctx (headOpenHF2 fe nm k d R m e (ts ++ [ty]) (vs ++ [v])) (putCtx σ₂ (ctxAt (d + vs.length) v σ₁.store.ctx)) := by
    show (match σ.store.viewE? b with
      | some (.lam ty body) => (do
          let tyo ← instListRevHF2 ty vs.toArray
          withOpenF2 (d + vs.length) tyo (fun v => headOpenHF2 fe nm k d R m body (ts ++ [ty]) (vs ++ [v])) (first := vs.isEmpty) : RM Handle)
      | _ => headBodyHF2 fe nm k d R b ts vs) σ = _
    rw [hv]
    dsimp only
    rw [runBind h1]
    exact withOpenF2_eq hs hw hT h2
  unfold goM
  split
  · rename_i he
    rw [h3, hG he]
  · rw [under_congr h3, under_under]

/-- No more binder: the body. -/
theorem open_body (h : m = 0 ∨ ∀ ty e, σ.store.viewE? b ≠ some (.lam ty e)) : headOpenHF2 fe nm k d R m b ts vs σ = headBodyHF2 fe nm k d R b ts vs σ := by
  cases m with
  | zero => rfl
  | succ m =>
    have h := h.resolve_left (Nat.succ_ne_zero _)
    show (match σ.store.viewE? b with
      | some (.lam ty body) => (do
          let tyo ← instListRevHF2 ty vs.toArray
          withOpenF2 (d + vs.length) tyo (fun v => headOpenHF2 fe nm k d R m body (ts ++ [ty]) (vs ++ [v])) (first := vs.isEmpty) : RM Handle)
      | _ => headBodyHF2 fe nm k d R b ts vs) σ = _
    generalize σ.store.viewE? b = o at h ⊢
    cases o with
    | none => rfl
    | some x => cases x <;> first | rfl | exact absurd rfl (h _ _)

end Model

section

variable [XHost] {W : KView} {K : EnvV → Nat → Bool → KnotH} {num : EnvV → Handle → Nat}
variable {n : Nat} {y : KArgs (KView.withEnv W) HA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}

set_option maxHeartbeats 4000000 in
theorem r_bind {k : Nat} (hk : XInfixAt code k) {nir : Nat} (hnir : nir + 144 ≤ hNeed)
    (hrc : (instRevRangeCK (KView.withEnv W) nir).Meets 0 (Kraken.Labels.label! "inst_rev_range_c"))
    {nfv : Nat} (hnfv : nfv + 144 ≤ hNeed) (hfv : (ctxOpenC (KView.withEnv W) nfv).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hcf : CtxFree (KView.withEnv W)) (g : HG W) (Q e : Handle) (ts vs : List Handle) :
    (cuts K num n y R ra t b).Region ((wmHeadC W K num n).Outcome 0 y R ra t) (.bind g Q e ts vs) := by
  xenter hk
  obtain ⟨hC, hB, ⟨ty, e', hv⟩, hlt, hbx, h12, h13, hw8, hw88, hrun⟩ := hpre
  have F := hC.facts
  have hbp := hC.rbp
  have hsp := hC.rsp
  subst hbp
  have hlt4 : vs.length < 4 := Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
  have hG := hC.rep.1
  have hwf2 := hG.wf2
  have hwf := hG.wf
  have hel : LiveE g.σ.store e := by show (g.σ.store.viewE? e).isSome = true; rw [hv]; rfl
  obtain ⟨-, he3, hlen, heL, he32⟩ := blive_facts hG hel
  have hvk : g.σ.store.viewE? e = some (mkB false ty e') := hv
  obtain ⟨hlty, hle', htyi, he'i⟩ := kids_mkB hwf2 hvk
  have hu := word1_mkB hG.arena hvk
  have hty32 : ty < 2 ^ 32 := Nat.lt_trans htyi he32
  have he'32 : e' < 2 ^ 32 := Nat.lt_trans he'i he32
  have h32 : ∀ a ∈ vs, a < 2 ^ 32 := fun a ha => (hB.vlive a ha).lt32 hwf
  have hwb := F.bw
  have hfr := F.fr
  have hl16 := hC.l16
  have hl32 := hC.l32
  have hs := hcf.strict hC.rep
  have hrl := s.regs.rbp.toBitVec.isLt
  have htop := F.top
  have htl := t.regs.rsp.toBitVec.isLt
  have hd64 := hB.depth hC.ent.d64
  have hn2 : hNeed = 131072 := rfl
  have h12' : s.regs.r12.toBitVec.toNat + 2 < g.x.img.us.length := by omega
  have ha1 := idx_at (a := s.regs.rbp.toBitVec) (c := 16) h13 (by omega)
  have hTy : g.x.img.us.getD (s.regs.r12.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 ty := by rw [h12]; exact hu.1
  have hE' : g.x.img.us.getD (s.regs.r12.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 e' := by rw [h12]; exact hu.2
  have hvl : (vs.map (BitVec.ofNat 32)).length = vs.length := List.length_map ..
  have hTop : s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64 + 32#64 = s.regs.rbp.toBitVec + 32#64 + BitVec.ofNat 64 (4 * (vs.map (BitVec.ofNat 32)).length) := by
    apply BitVec.eq_of_toNat_eq
    rw [hvl]
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h13]; omega
  have hxc := range_xcells (e := ty) (d := 0) hTop
  have hs32 := split32 (s.regs.rbp.toBitVec + 32#64) g.L32 vs.length (by omega)
  rw [hB.vw] at hs32
  rw [hmem_eq] at hmem ⊢
  simp only [Loc] at hmem ⊢
  rw [← F.h15] at hmem ⊢
  xrun hk
  rw [ha1, hTy, hE']
  rw [hs32]
  xcallK hrc with ({ y with
      x := g.x, σ := g.σ, φ := g.φ,
      a := (⟨ty, s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64 + 32#64, vs.map (BitVec.ofNat 32), 0⟩ : RangeA) } : KArgs (KView.withEnv W) RangeA) (frame := F1)
  case hmem =>
    simp only [KAt, bKCells_eq]
    rw [hxc, hsp, ← F.h15]
    xent
  case h14 => exact F.h14
  case h15 => exact F.h15
  case hregs =>
    refine ⟨⟨by show (BitVec.setWidth 64 (BitVec.ofNat 32 ty)).toNat = ty; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hty32]; exact Nat.mod_eq_of_lt (Nat.lt_trans hty32 (by decide)), rfl, ?_, rfl, ?_, dec_live hwf hlty, Loop.dec_of_live32 hwf2 hB.vlive h32⟩, hB.nest.ok.closed hwf h32, Or.inl rfl⟩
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
  have hm1' : instListRevHF2 ty vs.toArray 0 g.σ = .ok (v1, σ1) := by
    rw [← Loop.range_model ty (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64 + 32#64) h32]; exact hm1
  have hs1 := hcf.strict hrep1
  have hN1 : FvN σ1 y.a.d vs := hB.nest.step hs (instRev_store hm1') hext1
  refine wp_ent (P' := HMem y R ra t s.regs.rbp.toBitVec { g with σ := σ1, x := x1, φ := φ1, L16 := g.L16.set vs.length (BitVec.ofNat 32 ty) }) ?_ ?_
  · rw [hmem_eq]
    simp only [KAt, bKCells_eq, Loc]
    rw [hxc, hsp, hs32]
    xent
  rw [hmem_eq]
  simp only [Loc]
  rw [← F.h15]
  xrun hk
  xcallKF2 hfv with ({ y with x := x1, σ := σ1, φ := φ1, a := (⟨y.a.d + vs.length, v1, vs.isEmpty⟩ : OA) } : KArgs (KView.withEnv W) OA) (frame := F2)
  case hxi => trivial
  case hxf => exact hN1.nest.afterOne fun h => by simpa using h
  case hmem =>
    simp only [KAt, bKCells_eq]
    rw [hsp, ← F.h15]
    xent
  case h14 => exact F.h14
  case h15 => exact F.h15
  case hregs =>
    refine ⟨?_, ConLecheX86.Prove.F7.zx32 hr1 hv1, ?_, hl1⟩
    · show (s.regs.r13.toBitVec + BitVec.ofNat 64 y.a.d).toNat = y.a.d + vs.length
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, h13]; omega
    · show vs.isEmpty = true ↔ s.regs.r13.toBitVec = 0#64
      rw [List.isEmpty_iff, ← List.length_eq_zero_iff, ← h13]
      exact ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by rw [h]; rfl⟩
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hφ1 F.ftop
  case htop => exact Nat.le_trans hφ1 F.ftop
  case hlo => exact hC.ent.slack
  case hneed => show y.lo.toNat + nfv + 8 ≤ s.regs.rsp.toBitVec.toNat; have := F.low; omega
  case hacc => exact F.acc.of_geom hgeo1
  case hxacc => trivial
  case harea => exact F.area
  case hal => exact F.al
  case hdf => first | rfl | exact hC.df
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of (KView.withEnv W) hg' hC.r14 hC.r15 Kept.intro (bend_any hm' (by xent))))
  case hret =>
  intro s4 v4 σ4' x4 φ4 hm4 hres4 hrep4' hgeo4 hext4' hφ4 hpad4'
  dsimp only at hm4 hres4 hrep4' hgeo4 hext4' hφ4 hpad4'
  obtain ⟨hr4, hl4'⟩ := hres4
  replace hr4 : s4.regs.rax.toBitVec.toNat = v4 := hr4
  have hstep := fun m => open_step (fe := y.fe) (nm := num y.fe) (k := K y.fe n y.e) (m := m) (R := Q) (ts := ts) (G := y.σ.store.ctx) hv hm1' hs1 hrep1.1.wf2 hl1 hm4
    (fun h => hext1.ctx.trans (hB.ctx0 h))
  obtain ⟨-, hext4, hnest4, kv, hfvv⟩ := openOK_opF2.opened hN1.nest hs1 hrep1.1.wf2 hl1 hm4 fun h => by simpa using h
  obtain ⟨σ4, hσ4⟩ : ∃ σ4, putCtx σ4' (ctxAt (y.a.d + vs.length) v4 σ1.store.ctx) = σ4 := ⟨_, rfl⟩
  have hrep4 : KRep (KView.withEnv W) y.fe x4 σ4 := hσ4 ▸ hcf.rep _ hrep4'
  have hl4 : LiveE σ4.store v4 := hσ4 ▸ hl4'
  have hpad4 : KPadsKept σ1.store σ4.store x1.img x4.img := hσ4 ▸ hpad4'
  rw [hσ4] at hstep hext4 hnest4 hfvv
  have hv4 : v4 < 2 ^ 32 := hl4.lt32 hrep4.1.wf
  have hX : ExtC g.σ.store σ4.store := (ExtC.of_ext hext1).trans hext4
  have hle4 : LiveE σ4.store e' := LiveE.extC hle' hX
  obtain ⟨-, -, -, he'L4, -⟩ := blive_facts hrep4.1 hle4
  have hC4 : Core n y t s.regs.rbp.toBitVec { g with σ := σ4, x := x4, φ := φ4, L16 := g.L16.set vs.length (BitVec.ofNat 32 ty), L32 := g.L32.set vs.length (BitVec.ofNat 32 v4) } s :=
    hC.move hrep4 (hgeo1.trans hgeo4) hX (Nat.le_trans hφ4 hφ1) (KPadsKept.transC (.of_ext hext1) hext4 hpad1 hpad4)
      ⟨by rw [List.length_set]; exact hl16, by rw [List.length_set]; exact hl32, hC.l48⟩ ⟨rfl, rfl, hC.df, rfl, rfl⟩
  have hB4 : Binds y { g with σ := σ4, x := x4, φ := φ4, L16 := g.L16.set vs.length (BitVec.ofNat 32 ty), L32 := g.L32.set vs.length (BitVec.ofNat 32 v4) } Q (ts ++ [ty]) (vs ++ [v4]) := by
    refine ⟨LiveE.extC hB.liveR hX, by simp [hB.tlen], by simp; omega, ?_, ?_, ?_, ?_, ⟨?_, hnest4⟩, fun h => by simp at h⟩
    · rw [List.length_append, List.length_singleton, take_set (by omega), hB.tw, List.map_append]; rfl
    · rw [List.length_append, List.length_singleton, take_set (by omega), hB.vw, List.map_append]; rfl
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact LiveE.extC (hB.tlive a ha) hX
      · rw [List.mem_singleton.1 ha]; exact LiveE.extC hlty hX
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact LiveE.extC (hB.vlive a ha) hX
      · rw [List.mem_singleton.1 ha]; exact hl4
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨i, T, he⟩ := hB.nest.ok a ha
        exact ⟨i, T, hX.viewE? he⟩
      · rw [List.mem_singleton.1 ha]; exact ⟨_, _, hfvv⟩
  have hwb4 : RdOK s.regs.r15.toBitVec (4 * x4.img.us.length) := accB hwb (hgeo1.trans hgeo4)
  refine wp_ent (P' := HMem y R ra t s.regs.rbp.toBitVec { g with σ := σ4, x := x4, φ := φ4, L16 := g.L16.set vs.length (BitVec.ofNat 32 ty) }) ?_ ?_
  · rw [hmem_eq]
    simp only [KAt, bKCells_eq, Loc]
    rw [hsp]
    xent
  rw [hmem_eq]
  simp only [Loc]
  rw [← F.h15]
  have ha2 := idx_at (a := s.regs.rbp.toBitVec) (c := 32) h13 (by omega)
  have h12n : (BitVec.setWidth 64 (BitVec.ofNat 32 e')).toNat = e' := by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he'32]; exact Nat.mod_eq_of_lt (Nat.lt_trans he'32 (by decide))
  obtain ⟨r12, hr12⟩ : ∃ r, BitVec.setWidth 64 (BitVec.ofNat 32 e') = r := ⟨_, rfl⟩
  rw [hr12] at h12n ⊢
  have hr13 : (s.regs.r13.toBitVec + 1#64).toNat = (vs ++ [v4]).length := by
    rw [List.length_append, List.length_singleton, BitVec.toNat_add, BitVec.toNat_ofNat, h13]; omega
  obtain ⟨u, hu'⟩ := Option.isSome_iff_exists.mp hle4
  have htg : (x4.img.us.getD r12.toNat 0#32).toNat % 256 = tagOf (.e u) := by rw [h12n]; exact tag_word hrep4.1.arena hu'
  have hmn : min y.a.nk 4 - vs.length = (min y.a.nk 4 - (vs ++ [v4]).length) + 1 := by rw [List.length_append, List.length_singleton]; omega
  rw [hmn, hstep] at hrun
  have hL2 := w32 hr4 hv4
  clear hstep hTop hxc hs32 hm1 hm1' hm4 hfvv hnest4 hN1 hrep1 hrep4' hl4' hpad4' hext4'
  xrun hk stops ["wm_head__body"]
  ·
    rename_i hne
    refine exit_cut (Cut.body { g with σ := σ4, x := x4, φ := φ4, L16 := g.L16.set vs.length (BitVec.ofNat 32 ty), L32 := g.L32.set vs.length (BitVec.ofNat 32 v4) } Q e' (ts ++ [ty]) (vs ++ [v4])) rfl ?_
    intro m' hm'
    refine ⟨⟨hC4.regs ⟨rfl, rfl, rfl⟩ ⟨hC4.l16, hC4.l32, hC4.l48⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩, hB4, by simp, hle4, hbx, h12n, hr13, hw8, ?_⟩, ?_, ?_⟩
    · rw [hrun]
      refine under_congr (open_body (.inr fun ty2 e2 he => ?_))
      rw [hu'] at he
      cases he
      have : (BitVec.setWidth 8 (x4.img.us.getD r12.toNat 0#32)) = 6#8 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth]; exact htg
      rw [this] at hne; exact absurd hne (by decide)
    · show SepProp.Satisfies (HMem y R ra t s.regs.rbp.toBitVec _) m'
      rw [ha2, hL2] at hm'
      rw [hmem_eq]
      simp only [Loc]
      rw [← F.h15]
      xsep hm'
    · show 800 < 900 - vs.length; omega
  ·
    rename_i h6 hltb
    have hlt' : (vs ++ [v4]).length < min y.a.nk 4 := by
      rw [hw88] at hltb
      simp only [BitVec.ult, hr13, BitVec.toNat_ofNat, decide_eq_true_eq] at hltb
      omega
    have hlam : ∃ ty2 e2, σ4.store.viewE? e' = some (.lam ty2 e2) := by
      have h6' : tagOf (.e u) = 6 := by
        have := congrArg BitVec.toNat h6
        rw [BitVec.toNat_setWidth] at this
        rw [← htg]; exact this
      rw [hu']
      cases u <;> simp only [tagOf] at h6' <;> first | exact ⟨_, _, rfl⟩ | exact absurd h6' (by decide)
    refine exit_cut (Cut.bind { g with σ := σ4, x := x4, φ := φ4, L16 := g.L16.set vs.length (BitVec.ofNat 32 ty), L32 := g.L32.set vs.length (BitVec.ofNat 32 v4) } Q e' (ts ++ [ty]) (vs ++ [v4])) rfl ?_
    intro m' hm'
    refine ⟨⟨hC4.regs ⟨rfl, rfl, rfl⟩ ⟨hC4.l16, hC4.l32, hC4.l48⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩, hB4, hlam, hlt', hbx, h12n, hr13, hw8, hw88, ?_⟩, ?_, ?_⟩
    · rw [hrun]
      unfold goM
      rw [ite_eq_right (by simp)]
    · show SepProp.Satisfies (HMem y R ra t s.regs.rbp.toBitVec _) m'
      rw [ha2, hL2] at hm'
      rw [hmem_eq]
      simp only [Loc]
      rw [← F.h15]
      xsep hm'
    · show 900 - (vs ++ [v4]).length < 900 - vs.length
      rw [List.length_append, List.length_singleton]; omega
  ·
    rename_i h6 hgeb
    have hge : min y.a.nk 4 - (vs ++ [v4]).length = 0 := by
      rw [hw88] at hgeb
      simp only [BitVec.ult, hr13, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hgeb
      omega
    refine exit_cut (Cut.body { g with σ := σ4, x := x4, φ := φ4, L16 := g.L16.set vs.length (BitVec.ofNat 32 ty), L32 := g.L32.set vs.length (BitVec.ofNat 32 v4) } Q e' (ts ++ [ty]) (vs ++ [v4])) rfl ?_
    intro m' hm'
    refine ⟨⟨hC4.regs ⟨rfl, rfl, rfl⟩ ⟨hC4.l16, hC4.l32, hC4.l48⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩, hB4, by simp, hle4, hbx, h12n, hr13, hw8, ?_⟩, ?_, ?_⟩
    · rw [hrun]
      exact under_congr (open_body (.inl hge))
    · show SepProp.Satisfies (HMem y R ra t s.regs.rbp.toBitVec _) m'
      rw [ha2, hL2] at hm'
      rw [hmem_eq]
      simp only [Loc]
      rw [← F.h15]
      xsep hm'
    · show 800 < 900 - vs.length; omega

end

end ConLecheX86.F2.Prove.Head.WmHead
