import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.Kept.ModelLink
import ConLecheX86.F2.Prove.F7.CtxK
import ConLecheX86.Hand.Kept.KeptTblRetop
import ConLecheX86.Prove.View.RBitsCtx
import ConLecheX86.M3k.CtxSwitch
import ConLecheX86.M3k.LBV

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept
open ConLecheX86.Prove.View (decCI_some decPT_some decodeE_someCtx RBase)
open X86WP (XHost)
open Kraken.X64

namespace ConLecheX86.F2.Prove.View.CtxFreeM

variable {st : Store} (G : List Handle)

/-! ## The store -/

theorem wf2_withCtx (h : st.WF2) : (st.withCtx G).WF2 where
  top_two := h.top_two
  top_le := h.top_le
  cap_le := h.cap_le
  span := h.span
  apart := h.apart
  parity := h.parity
  decodes := (wf_withCtx h.toWF G).decodes
  fits := h.fits
  hdr := h.hdr
  index := h.index

theorem storeImgOK2_withCtx {img : StoreImg2} (h : StoreImgOK2 st img) : StoreImgOK2 (st.withCtx G) img where
  wf2 := wf2_withCtx G h.wf2
  arena := ⟨h.arena.len, h.arena.unit0, h.arena.unit1, h.arena.node, h.arena.fvr⟩
  top := h.top
  limit := h.limit
  tapp := by have h1 := h.tapp; cases h1; constructor <;> assumption
  tlam := by have h1 := h.tlam; cases h1; constructor <;> assumption
  tpi := by have h1 := h.tpi; cases h1; constructor <;> assumption
  behind := ⟨h.behind.three, h.behind.lets⟩
  floor := h.floor
  tie := h.tie

theorem isSomeE (hwf : st.WF) {h : Handle} (hd : (st.decodeE h).isSome = true) : ((st.withCtx G).decodeE h).isSome = true := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨e', he'⟩ := decodeE_someCtx G hwf he
  rw [he']; rfl

theorem isSomeN {h : Handle} (hd : (st.decodeN h).isSome = true) : ((st.withCtx G).decodeN h).isSome = true := by rw [decodeN_withCtx]; exact hd
theorem isSomeL {h : Handle} (hd : (st.decodeL h).isSome = true) : ((st.withCtx G).decodeL h).isSome = true := by rw [decodeL_withCtx]; exact hd

theorem isSomeCI (hwf : st.WF) {c : CInfoH} (hd : (st.decCI c).isSome = true) : ((st.withCtx G).decCI c).isSome = true := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨e', he'⟩ := decCI_some G hwf he
  rw [he']; rfl

/-- The store's other tables. -/
theorem wT_withCtx {img : StoreImg2} {tv : StoreTImg} [XHost] (h : ConLecheX86.F2.Prove.View.wT.ok st img tv) :
    ConLecheX86.F2.Prove.View.wT.ok (st.withCtx G) img tv := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by cases h1; constructor <;> assumption, by cases h2; constructor <;> assumption, by cases h3; constructor <;> assumption⟩

/-! ## The environment -/

theorem envRep_withCtx {V : EnvV} {img : StoreImg2} {e : EnvImg} (h : ConLecheX86.F2.Prove.Env.EnvRep st V img e) :
    ConLecheX86.F2.Prove.Env.EnvRep (st.withCtx G) V img e := by
  cases h; constructor <;> assumption

theorem envDec_withCtx (hwf : st.WF) {fe : EnvV} (h : ConLecheX86.Prove.F7.EnvDec st fe) : ConLecheX86.Prove.F7.EnvDec (st.withCtx G) fe := by
  obtain ⟨env, he⟩ := Option.isSome_iff_exists.mp h
  simp only [EnvT.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
  obtain ⟨a, ha, b, hb, -⟩ := he
  obtain ⟨a', ha'⟩ := ConLecheX86.Prove.View.mapM_someSome (fun _ _ hx => decCI_some G hwf hx) ha
  obtain ⟨b', hb'⟩ := ConLecheX86.Prove.View.mapM_someSome (fun _ _ hx => decPT_some G hwf hx) hb
  unfold ConLecheX86.Prove.F7.EnvDec EnvT.decode
  simp [ha', hb']

theorem envOKW_withCtx {fe : EnvV} {img : StoreImg2} {e : EnvImg} (hwf : st.WF) (h : ConLecheX86.F2.Prove.F7.EnvOKW fe st img e) :
    ConLecheX86.F2.Prove.F7.EnvOKW fe (st.withCtx G) img e where
  rep := envRep_withCtx G h.rep
  names := h.names
  types := fun n c hf => isSomeE G hwf (h.types n c hf)
  tctors := h.tctors
  lives := fun n c hf => by
    obtain ⟨h1, h2, h3⟩ := h.lives n c hf
    refine ⟨h1, h2, ?_⟩
    cases c with
    | recInfo cv mI rP isK rules =>
      intro rl hr
      have h4 := h3 rl hr
      cases hfi : rl.fire with
      | plain => trivial
      | nested lv ps => rw [hfi] at h4; exact ⟨fun l hl => isSomeL G (h4.1 l hl), fun p hp => isSomeE G hwf (h4.2 p hp)⟩
      | levels lv => rw [hfi] at h4; exact fun l hl => isSomeL G (h4 l hl)
    | _ => trivial
  tbodies := fun T tb hf b hb => isSomeE G hwf (h.tbodies T tb hf b hb)
  decs := fun n c hf => by
    obtain ⟨h1, h2, h3, h4⟩ := h.decs n c hf
    exact ⟨isSomeN G h1, fun p hp => isSomeN G (h2 p hp), fun cv v hint hc => isSomeE G hwf (h3 cv v hint hc),
      fun cv mI rP isK rules hc rl hr => isSomeE G hwf (h4 cv mI rP isK rules hc rl hr)⟩
  flags := h.flags
  wkN := h.wkN
  envDec := envDec_withCtx G hwf h.envDec
  decls := fun g hg => h.decls g (by rw [decodeN_withCtx] at hg; exact hg)
  flagsX := h.flagsX
  ovlDec := fun c hc => isSomeCI G hwf (h.ovlDec c hc)

theorem hOKW_withCtx {fe : EnvV} {hs : List (BitVec 32)} (hwf : st.WF) (h : ConLecheX86.Prove.View.hOKW fe st hs) :
    ConLecheX86.Prove.View.hOKW fe (st.withCtx G) hs :=
  ⟨h.wk, fun k => by rw [decodeN_withCtx]; exact h.wkOK k, h.bi.withCtx hwf G⟩

/-! ## The kept tables -/

/-- The loose-variable walk reads the nodes alone. -/
theorem looseBVarInS_withCtx (w : Nat) : ∀ (h : Handle) (d : Nat), looseBVarInS (st.withCtx G) w h d = looseBVarInS st w h d := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro d
    rw [looseBVarInS, looseBVarInS, show lbrCut (st.withCtx G) h d = lbrCut st h d from rfl, show (st.withCtx G).viewE? h = st.viewE? h from rfl]
    split
    · rfl
    · cases st.viewE? h with
      | none => rfl
      | some v =>
        cases v <;> first
          | rfl
          | (dsimp only
             repeat' split
             all_goals first
               | rfl
               | simp_all)

section
variable {σ : RState}

theorem sideView_withCtx {m : Handle → Option Handle} {t : SideImg} (h : SideView st m t) : SideView (st.withCtx G) m t := ⟨h.ok, h.small, h.get, h.uniq⟩

theorem t12_withCtx {L2 : Lim2} {us : List (BitVec 32)} {t1m t2m : SideImg} (h : ConLecheX86.F2.Prove.Kept.T12Rel L2 σ us t1m t2m) :
    ConLecheX86.F2.Prove.Kept.T12Rel L2 { σ with store := σ.store.withCtx G } us t1m t2m where
  t1 := h.t1
  t2 := h.t2
  pl := h.pl
  side1 := sideView_withCtx G h.side1
  side2 := sideView_withCtx G h.side2
  cnt1 := h.cnt1
  cnt2 := h.cnt2
  lim1 := h.lim1
  lim2 := h.lim2
  t1dom := h.t1dom
  t2dom := h.t2dom
  t1ok := h.t1ok
  sh2 := h.sh2

theorem keptOKW_withCtx {L2 : Lim2} {fe : EnvV} {img : StoreImg2} {k : ConLecheX86.F2.Prove.View.KeptW} (h : ConLecheX86.F2.Prove.View.KeptOKW L2 fe img k σ) :
    ConLecheX86.F2.Prove.View.KeptOKW L2 fe img k { σ with store := σ.store.withCtx G } where
  krel := ⟨t12_withCtx G h.krel.t12, h.krel.x.store _, h.krel.pair.store _⟩
  t89 := ⟨h.t89.ty, h.t89.val, h.t89.tydom, h.t89.valdom⟩
  t11 := ⟨h.t11.simp, h.t11.dom, h.t11.lnz⟩
  side := ⟨h.side.rlg, h.side.qlg, h.side.rshape, h.side.qshape, h.side.rule, h.side.leqv, h.side.spare⟩
  leqvVals := h.leqvVals
  inst := h.inst
  walkLen := h.walkLen
  stamps := h.stamps
  lrel := ⟨h.lrel.ok, h.lrel.lg, h.lrel.gen, h.lrel.gen_lt, h.lrel.gen_pos, h.lrel.sets, h.lrel.big⟩
  lbound := h.lbound
  hbound := h.hbound
  lbvLen := h.lbvLen
  lbvFit := h.lbvFit
  lbvOK := fun i hi e c w a hc hw hs => by
    obtain ⟨h1, h2, h3⟩ := h.lbvOK i hi e c w a hc hw hs
    exact ⟨h1, h2, by rw [looseBVarInS_withCtx]; exact h3⟩
  geom := h.geom

theorem keptMore_withCtx {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {fe : EnvV} {k : ConLecheX86.F2.Prove.View.KeptW} (hwf : σ.store.WF)
    (h : ConLecheX86.F2.Prove.View.WholeM.KeptMore M fe k σ) :
    ConLecheX86.F2.Prove.View.WholeM.KeptMore M fe k { σ with store := σ.store.withCtx G } where
  live := h.live
  wfit := h.wfit
  lsBack := fun u v hu => by
    obtain ⟨lu, h1, h2⟩ := h.lsBack u v hu
    exact ⟨lu, by show (σ.store.withCtx G).decodeL u = _; rw [decodeL_withCtx]; exact h1,
      by show (σ.store.withCtx G).decodeL v = _; rw [decodeL_withCtx]; exact h2⟩
  liveT89 := h.liveT89
  liveRB := h.liveRB
  maxNat := h.maxNat
  limbLen := h.limbLen
  bools := h.bools
  lit := h.lit
  res := h.res.withCtx G
  lrHi := h.lrHi
  llive := h.llive
  mem := h.mem.withCtx hwf G

end

/-! ## The whole view -/

variable [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)

/-- **The whole view over a map says nothing of what is open now.** -/
theorem krep_withCtx {fe : EnvV} {x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)} {σ : RState}
    (h : ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ) :
    ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x { σ with store := σ.store.withCtx G } := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hwf := h1.wf
  exact ⟨storeImgOK2_withCtx G h1, wT_withCtx G h2, envOKW_withCtx G hwf h3, hOKW_withCtx G hwf h4, keptOKW_withCtx G h5.1, keptMore_withCtx G hwf h5.2⟩

/-- **The opening's flag is down** at every state that an image of the whole view stands for. -/
theorem krep_strict {fe : EnvV} {x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)} {σ : RState}
    (h : ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ) : σ.strict = false :=
  h.2.2.2.2.2.mem.2.2.2.2.2.2.2.1.1

/-- **`CtxFree` at the whole view over a map**, with the environment's image in its place. -/
theorem ctxFree_wholeM : ConLecheX86.F2.Prove.F7.CtxFree (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) where
  rep := fun G h => krep_withCtx G M L h
  strict := fun h => krep_strict M L h

end ConLecheX86.F2.Prove.View.CtxFreeM
