import ConLecheX86.F2.Prove.F7.WhnfCoreLemmas
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.Prove.F7.WcR4Aux
import ConLecheX86.F2.Prove.F7.AsksK

open Kraken.X64

open ConLecheX86.Hand.Model.ProjLazy
open ConLecheX86.Link.Head (whnfCoreLoopWF2 whnfCoreStepWF2 wmProjHF2 wmPm WmFns)

namespace ConLecheX86.F2.Prove.F7.WhnfCore

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore

/-! ## The model -/

section
variable {L : WcL} {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {c : Bool} {m : Nat} {P : List Handle}
  {cur : Handle}

/-- One binder more. -/
theorem peelRest_step {tb ty body : Handle} {ws : List (BitVec 32)} {i : Nat} {σ : RState}
    (hi : i < ws.length) (hv : σ.store.viewE? tb = some (.lam ty body)) :
    peelRest L fe e k d c m P cur tb (hs ws) i σ = peelRest L fe e k d c m P cur body (hs ws) (i + 1) σ := by
  unfold peelRest
  exact ConLecheX86.Prove.F7.WhnfCore.bind_run_congr
    (peel_step (by rw [ConLecheX86.Prove.F7.WhnfCore.hs_size]; exact hi) hv)

/-- The range of the first `i` cells is the spine's range `[0, i)`. -/
theorem inst_take {tb : Handle} {ws : List (BitVec 32)} {i : Nat} {σ σ1 : RState} {e' : Handle}
    (hi : i ≤ ws.length)
    (h : Red.instRevRangeF2 tb (((ws.take i).map BitVec.toNat).toArray) 0 (ws.take i).length 0 σ = .ok (e', σ1)) :
    Red.instRevRangeF2 tb (hs ws) 0 i 0 σ = .ok (e', σ1) := by
  rw [List.length_take, Nat.min_eq_left hi, List.map_take,
    instRevRange_take (by rw [List.length_map]; exact hi)] at h
  exact h

theorem askBeta_take {e tb e' : Handle} {ws : List (BitVec 32)} {i : Nat} {σ σ1 : RState} (hi : i ≤ ws.length)
    (h : askBetaHF2 e tb (((ws.take i).map BitVec.toNat).toArray) 0 (ws.take i).length σ = .ok (e', σ1)) :
    askBetaHF2 e tb (hs ws) 0 i σ = .ok (e', σ1) := by
  rw [ConLecheX86.F2.Prove.F7.askBetaHF2_run] at h ⊢
  exact inst_take hi h

/-- The peel's end at the spine's end: the substitution, the loop. -/
theorem peelRest_end {tb e' : Handle} {ws : List (BitVec 32)} {i : Nat} {σ σ1 : RState}
    (hi : i = ws.length) (h : askBetaHF2 cur tb (hs ws) 0 i σ = .ok (e', σ1)) :
    peelRest L fe e k d c m P cur tb (hs ws) i σ = contK L fe e k d c m P cur true (.cont e') σ1 := by
  unfold peelRest
  rw [ConLecheX86.Prove.F7.WhnfCore.bind_run_congr
    (peel_end (by rw [ConLecheX86.Prove.F7.WhnfCore.hs_size]; exact hi))]
  have h2 : (do let e' ← askBetaHF2 cur tb (hs ws) 0 i; pure (WhnfStepH.cont e') : RM WhnfStepH) σ =
      .ok (.cont e', σ1) := by
    rw [RM.bind_ok h]; rfl
  rw [RM.bind_ok h2]

/-- The peel's end at a non-λ body: the substitution, the rest of the spine, the loop. -/
theorem peelRest_stop {tb e' r : Handle} {ws : List (BitVec 32)} {i : Nat} {tv : NodeE} {σ σ1 σ2 : RState}
    (hi : i < ws.length) (hv : σ.store.viewE? tb = some tv) (hnl : ∀ ty b, tv ≠ .lam ty b)
    (h : askBetaHF2 cur tb (hs ws) 0 i σ = .ok (e', σ1))
    (hm : Red.mkAppRangeF2 e' (hs ws) i ws.length σ1 = .ok (r, σ2)) :
    peelRest L fe e k d c m P cur tb (hs ws) i σ = contK L fe e k d c m P cur true (.cont r) σ2 := by
  unfold peelRest
  rw [ConLecheX86.Prove.F7.WhnfCore.bind_run_congr
    (peel_stop (by rw [ConLecheX86.Prove.F7.WhnfCore.hs_size]; exact hi) hv hnl)]
  have h2 : (askBetaHF2 cur tb (hs ws) 0 i >>= fun e' =>
      (Red.mkAppRangeF2 e' (hs ws) i (hs ws).size >>= fun x => pure (WhnfStepH.cont x)) : RM WhnfStepH) σ =
      .ok (.cont r, σ2) := by
    rw [RM.bind_ok h, ConLecheX86.Prove.F7.WhnfCore.hs_size]
    show (Red.mkAppRangeF2 e' (hs ws) i ws.length >>= fun x => pure (WhnfStepH.cont x)) σ1 = _
    rw [RM.bind_ok hm]; rfl
  exact RM.bind_ok h2

end

/-! ## The not-stuck spine (`r_ns`) -/

section
variable (L : WcL) (fe : EnvV) (e : Bool) (k : KnotH) (d : Nat) (c : Bool) (m : Nat) (P : List Handle)
  (cur : Handle)

/-- The not-stuck arm after the lookup: the spine, the head's `whnfCore`, `whnfAppH` from 0, the loop. -/
noncomputable def nsBody (h : Handle) : RM Handle := do
  let args ← Red.appArgsArr cur
  let v ← k.whnfCore c d h
  let st ← whnfAppHF2 fe e k d cur v args 0
  contK L fe e k d c m P cur true st

end

section
variable {L : WcL} {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {c : Bool} {m : Nat} {P : List Handle}
  {cur : Handle}

theorem ns_loop {f a h : Handle} {hv : NodeE} {σ : RState} (hv1 : σ.store.viewE? cur = some (.app f a))
    (ha : Red.appFnS σ.store cur = some h) (hv2 : σ.store.viewE? h = some hv) (hs : Red.isStuckHeadN hv = false) :
    whnfCoreLoopWF2 L.lim L.C fe e k d c (m + 1) L.r P cur σ =
      ((if !c then probeU fe e .whnfCore cur else pure none) >>= fun o => match o with
        | some r => finH L fe e c P r
        | none => nsBody L fe e k d c m P cur h) σ :=
  loop_ns hv1 ha hv2 hs

theorem ns_hit {h r : Handle} {σ σ1 : RState}
    (hp : (if !c then probeU fe e .whnfCore cur else pure none : RM (Option Handle)) σ = .ok (some r, σ1)) :
    ((if !c then probeU fe e .whnfCore cur else pure none) >>= fun o => match o with
        | some r => finH L fe e c P r
        | none => nsBody L fe e k d c m P cur h) σ = finH L fe e c P r σ1 :=
  RM.bind_ok hp

theorem ns_miss {h : Handle} {σ σ1 : RState}
    (hp : (if !c then probeU fe e .whnfCore cur else pure none : RM (Option Handle)) σ = .ok (none, σ1)) :
    ((if !c then probeU fe e .whnfCore cur else pure none) >>= fun o => match o with
        | some r => finH L fe e c P r
        | none => nsBody L fe e k d c m P cur h) σ = nsBody L fe e k d c m P cur h σ1 :=
  RM.bind_ok hp

theorem nsBody_call {h v : Handle} {args : Array Handle} {σ σ1 : RState} (ha : Red.appArgsArr cur σ = .ok (args, σ))
    (hw : k.whnfCore c d h σ = .ok (v, σ1)) :
    nsBody L fe e k d c m P cur h σ = nlRest L fe e k d c m P cur v args σ1 := by
  unfold nsBody nlRest
  rw [RM.bind_ok ha, RM.bind_ok hw]

theorem nlRest_lam {v ty body : Handle} {args : Array Handle} {σ : RState}
    (hv : σ.store.viewE? v = some (.lam ty body)) (hs : 0 < args.size) :
    nlRest L fe e k d c m P cur v args σ = peelRest L fe e k d c m P cur body args 1 σ := by
  unfold nlRest peelRest
  exact ConLecheX86.Prove.F7.WhnfCore.bind_run_congr (whnfApp_lam hv hs)

end

/-- The byte test `cmpb $c` taken: the tag is `c`. -/
theorem tag8u_eq {us : List (BitVec 32)} {j : Nat} {v : NodeE} (ht : fld (hdrAt us j) 0 8 = tagOf (.e v))
    {c : Nat} (hc : c < 256) (h : BitVec.setWidth 8 (us.getD j 0#32) = BitVec.ofNat 8 c) : tagOf (.e v) = c := by
  have h1 := tag32u us j
  rw [ht, h] at h1
  rw [← h1]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

/-- The byte test `cmpb $c` not taken: the tag is not `c`. -/
theorem tag8u_ne {us : List (BitVec 32)} {j : Nat} {v : NodeE} (ht : fld (hdrAt us j) 0 8 = tagOf (.e v))
    {c : Nat} (hc : c < 256) (h : (BitVec.setWidth 8 (us.getD j 0#32) == BitVec.ofNat 8 c) = false) :
    tagOf (.e v) ≠ c := by
  intro he
  have : BitVec.setWidth 8 (us.getD j 0#32) = BitVec.ofNat 8 c := by
    apply BitVec.eq_of_toNat_eq
    have h1 := tag32u us j
    rw [ht, he] at h1
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1 ⊢
    lia
  rw [this] at h; simp at h

/-- A live expression node's first three units lie inside the arena (the reads of its header and its two children
at units `h + 1`, `h + 2`). -/
theorem live_units3 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) : h + 3 ≤ img.us.length := by
  obtain ⟨-, -, -, hend, -⟩ := live_facts2 hok hv
  have hu : 3 ≤ (Node.e v).units := by
    unfold Node.units
    split
    · lia
    · have := ConLecheX86.Prove.Store.two_le_words (Node.e v); lia
  lia

theorem lam_body_unit {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h ty b : Nat}
    (hv : st.viewE? h = some (.lam ty b)) {r : Nat} (hr : r = h) :
    (BitVec.setWidth 64 (img.us.getD (r + 2) 0#32)).toNat = b := by
  subst hr
  obtain ⟨-, hfl, -, -, -⟩ := live_facts2 hok hv
  obtain ⟨-, hlb⟩ := ConLecheX86.Prove.F7.WhnfCore.lam_kids_live hok.wf hv
  exact unit_val hfl.2 (hlb.lt32 hok.wf)

end ConLecheX86.F2.Prove.F7.WhnfCore

namespace ConLecheX86.F2.Prove.F7.WhnfCore.R4

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore ConLecheX86.Prove.F7.WhnfCore.R4
open ConLecheX86.F2.Prove.F7.WhnfCore

section
variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

theorem com_next {n f : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {t : MachineData}
    {σ : RState} {x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {φ : Nat} {P : List Handle} {sp : BitVec 64}
    {rest : RM Handle} {s : MachineData}
    (hC : Com W K n f y t σ x φ P sp rest s) {σ' : RState} {x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)}
    {φ' : Nat} {sp' : BitVec 64} {rest' : RM Handle} {s' : MachineData}
    (hsp : s'.regs.rsp.toBitVec = sp') (hbp : s'.regs.rbp = s.regs.rbp)
    (h12 : s'.regs.r12 = s.regs.r12) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = false) (hkept : Kept t s')
    (hal : sp'.toNat % 16 = 0) (hlim : y.lim.toNat ≤ sp'.toNat + 120)
    (hsppk : sp'.toNat ≤ (ConLecheX86.Prove.F7.WhnfCore.pk t P).toNat)
    (hφ : φ' ≤ φ) (hmod : rest σ = rest' σ')
    (hrep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x' σ')
    (hgeo : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x') (hext : σ.store.Ext σ'.store)
    (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept σ.store σ'.store x.img x'.img) :
    Com W K n f y t σ' x' φ' P sp' rest' s' := by
  obtain ⟨h14t, h15t, hal8, harea, hslack, hlimt, hφtop, -, hbp0, h120, h140, h150, -, -, -, -, -, hP, hn, hyn, hφy, hpk0,
    hmod0, -, hgeo0, hext0, hacc0, hlive, hcheap⟩ := hC
  exact ⟨h14t, h15t, hal8, harea, hslack, hlimt, hφtop, hsp, by rw [hbp]; exact hbp0, by rw [h12]; exact h120,
    by rw [h14, h140], by rw [h15, h150], hdf, hkept, hal, hlim, hsppk, hP, hn, hyn, by lia,
    ConLecheX86.F2.Prove.F7.KPadsKept.trans hext0 hext hpk0 hext_pk, hmod0.trans hmod, hrep,
    hgeo0.trans hgeo, hext0.trans hext, hacc0.of_geom hgeo, fun p hp => (hlive p hp).ext hext, hcheap⟩

end

section
variable (L : WcL) (fe : EnvV) (e : Bool) (k : KnotH) (d : Nat) (c : Bool) (m : Nat) (P : List Handle)
  (cur : Handle)

/-- The not-stuck arm after the spine is read: the head's `whnfCore`, `whnfAppH` from 0, the loop. -/
noncomputable def ncRest (h : Handle) (args : Array Handle) : RM Handle := do
  let v ← k.whnfCore c d h
  let st ← whnfAppHF2 fe e k d cur v args 0
  contK L fe e k d c m P cur true st

end

section
variable {L : WcL} {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {c : Bool} {m : Nat} {P : List Handle}
  {cur : Handle}

theorem nsBody_args {h : Handle} {args : Array Handle} {σ : RState} (ha : Red.appArgsArr cur σ = .ok (args, σ)) :
    nsBody L fe e k d c m P cur h σ = ncRest L fe e k d c m P cur h args σ := by
  unfold nsBody ncRest
  rw [RM.bind_ok ha]

theorem ncRest_call {h v : Handle} {args : Array Handle} {σ σ1 : RState} (hw : k.whnfCore c d h σ = .ok (v, σ1)) :
    ncRest L fe e k d c m P cur h args σ = nlRest L fe e k d c m P cur v args σ1 := by
  unfold ncRest nlRest
  rw [RM.bind_ok hw]

end

end ConLecheX86.F2.Prove.F7.WhnfCore.R4
