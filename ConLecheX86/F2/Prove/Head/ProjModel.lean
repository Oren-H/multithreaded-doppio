import ConLecheX86.F2.Prove.Head.ProjC
import ConLecheX86.F2.Prove.F7.Spine
import ConLecheX86.F2.Prove.Kept.CtGet
import ConLecheX86.F2.Prove.F5.HasLooseBVarLemmas2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (LiveE)
open ConLecheX86.Prove.F7.RM (bind_ok)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.Hand.Model.ProjLazy (projLazyOHF2)

namespace ConLecheX86.F2.Prove.Head.Pj

variable {L : Lim2} {P : WmP} {pe S : Handle} {i : Nat} {σ σ1 : RState}

/-- From `wm_proj__lv_h` on, the head `h` with its node `v` known. -/
noncomputable def pjLv (L : Lim2) (P : WmP) (pe S : Handle) (i : Nat) (h : Handle) (v : NodeE) : RM (Option Handle) :=
  match v with
  | .const .. => do
    if (← keptVal h).isSome then pjGoF2 L P pe S i else
    match ← projLazyOHF2 L P.C.lr P.fe P.eager S i pe with
    | some v => pure (some v)
    | none => pjGoF2 L P pe S i
  | _ => pjGoF2 L P pe S i

theorem view_run {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) : Red.view h σ = .ok (v, σ) :=
  Spine.readS_run (f := fun x => x.viewE? h) hv

theorem lbr_run (h : Handle) (σ : RState) : lbrM h σ = .ok (σ.store.lbr h, σ) := rfl

theorem kept_run (h : Handle) (σ : RState) : keptVal h σ = .ok (σ.constVal.get? h, σ) := rfl

theorem pj_hit {w : Handle} (hp : probeU P.fe P.eager .whnf pe σ = .ok (some w, σ1)) :
    wmProjHF2 L P pe S i σ = reduceProjCoreHF2 P.fe S i w σ1 := by
  rw [wmProjH_eqF2, bind_ok hp]

/-- A miss at a term whose head can be read. -/
theorem pj_miss {h : Handle} {v : NodeE} (hp : probeU P.fe P.eager .whnf pe σ = .ok (none, σ1)) (h0 : σ1.store.lbr pe = 0)
    (hf : Red.appFnS σ1.store pe = some h) (hv : σ1.store.viewE? pe = some v) :
    wmProjHF2 L P pe S i σ = (match v with
      | .proj .. => pjGoF2 L P pe S i
      | .const .. | .app .. => (Red.view h >>= fun vh => pjLv L P pe S i h vh)
      | _ => pjOldF2 P pe S i) σ1 := by
  rw [wmProjH_eqF2, bind_ok hp]
  dsimp only
  rw [bind_ok (lbr_run pe σ1), h0, ite_eq_right (by decide), bind_ok (Spine.appFn_run hf), bind_ok (view_run hv)]
  cases v <;> first | rfl | (refine congrArg (fun f => f σ1) (congrArg _ (funext fun vh => ?_)); cases vh <;> rfl)

/-- A term with a free place goes by `whnf`. -/
theorem pj_open (hp : probeU P.fe P.eager .whnf pe σ = .ok (none, σ1)) (h0 : σ1.store.lbr pe ≠ 0) :
    wmProjHF2 L P pe S i σ = pjOldF2 P pe S i σ1 := by
  rw [wmProjH_eqF2, bind_ok hp]
  dsimp only
  rw [bind_ok (lbr_run pe σ1), ite_eq_left h0]

/-- A node of another kind goes by `whnf`. -/
theorem pj_other {v : NodeE} (hp : probeU P.fe P.eager .whnf pe σ = .ok (none, σ1)) (h0 : σ1.store.lbr pe = 0)
    (hv : σ1.store.viewE? pe = some v) (ha : ∀ f a, v ≠ .app f a) (hc : ∀ n us, v ≠ .const n us) (hj : ∀ s j e, v ≠ .proj s j e) :
    wmProjHF2 L P pe S i σ = pjOldF2 P pe S i σ1 := by
  have hf : Red.appFnS σ1.store pe = some pe := by
    rw [Red.appFnS.eq_def, hv]; cases v <;> first | rfl | exact absurd rfl (ha _ _)
  rw [pj_miss hp h0 hf hv]
  cases v <;> first | rfl | exact absurd rfl (ha _ _) | exact absurd rfl (hc _ _) | exact absurd rfl (hj _ _ _)

/-- **A closed application, constant or projection**, its head `h` with the node `vh`. -/
theorem pj_head {h : Handle} {v vh : NodeE} (hp : probeU P.fe P.eager .whnf pe σ = .ok (none, σ1)) (h0 : σ1.store.lbr pe = 0)
    (hv : σ1.store.viewE? pe = some v) (hk : (∃ f a, v = .app f a) ∨ (∃ n us, v = .const n us) ∨ ∃ s j e, v = .proj s j e)
    (hf : Red.appFnS σ1.store pe = some h) (hh : σ1.store.viewE? h = some vh) :
    wmProjHF2 L P pe S i σ = pjLv L P pe S i h vh σ1 := by
  rw [pj_miss hp h0 hf hv]
  rcases hk with ⟨f, a, rfl⟩ | ⟨n, us, rfl⟩ | ⟨s, j, e, rfl⟩
  · exact bind_ok (view_run hh)
  · exact bind_ok (view_run hh)
  · have : h = pe := by rw [Red.appFnS.eq_def, hv] at hf; exact (Option.some.inj hf).symm
    subst this
    rw [hv] at hh; cases hh; rfl

/-! ## The head's stored range, as the text tests it -/

/-- `cmpw $0, 2(%r15,%rbx,4)`: the stored range of a live node. -/
theorem rng16 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE} (hv : st.viewE? h = some v) :
    (BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16)).toNat = st.lbr h := by
  obtain ⟨ent, hent, hev⟩ := node?_eq_some (ConLecheX86.Prove.F5.Spine.node_of_viewE hv)
  have hH := (hok.arena.node h ent hent).1
  have h1 : ConLecheX86.Prove.Store.fld (hdrAt img.us h) 16 16 = st.lbr h := by
    rw [hH.lbr]; simp only [Store.lbr, Store.hdrD, Store.hdr?, hent, Option.map_some, Option.getD_some]
  rw [← h1]
  simp only [ConLecheX86.Prove.Store.fld, hdrAt, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := (img.us.getD h 0#32).isLt
  show (img.us.getD h 0#32).toNat / 2 ^ 16 % 2 ^ 16 = (img.us.getD h 0#32).toNat % 2 ^ 64 / 2 ^ 16 % 2 ^ 16
  omega

/-! ## From `wm_proj__lv_h` -/

theorem lv_go {h : Handle} {v : NodeE} (hc : ∀ n us, v ≠ .const n us) : pjLv L P pe S i h v = pjGoF2 L P pe S i := by
  cases v <;> first | rfl | exact absurd rfl (hc _ _)

theorem lv_kept {h n us c : Handle} (hk : σ.constVal.get? h = some c) : pjLv L P pe S i h (.const n us) σ = pjGoF2 L P pe S i σ := by
  unfold pjLv
  dsimp only
  rw [bind_ok (kept_run h σ), hk]; rfl

theorem lv_lazy {h n us : Handle} {r : Option Handle} (hk : σ.constVal.get? h = none)
    (hl : projLazyOHF2 L P.C.lr P.fe P.eager S i pe σ = .ok (r, σ1)) :
    pjLv L P pe S i h (.const n us) σ = (match r with | some v => pure (some v) | none => pjGoF2 L P pe S i : RM (Option Handle)) σ1 := by
  unfold pjLv
  dsimp only
  rw [bind_ok (kept_run h σ), hk, ite_eq_right (by decide)]
  cases r <;> exact bind_ok hl

/-! ## From `wm_proj__run` -/

theorem go_seen {n : Nat} (hs : P.C.seenBy pe (i % 2 ^ 32) σ = .ok (n, σ1)) (h : 1 < n) : pjGoF2 L P pe S i σ = pjOldF2 P pe S i σ1 := by
  unfold pjGoF2
  rw [bind_ok hs, ite_eq_left h]

noncomputable def pjRun (L : Lim2) (P : WmP) (pe S : Handle) (i : Nat) (r : Option (Handle × Bool)) : RM (Option Handle) :=
  match r with
  | none => pjOldF2 P pe S i
  | some (v, f) => if f then pure (some v) else do
      putUMF2 L P.fe P.eager .whnf pe v
      reduceProjCoreHF2 P.fe S i v

theorem go_run {n : Nat} {σ2 : RState} {r : Option (Handle × Bool)} (hs : P.C.seenBy pe (i % 2 ^ 32) σ = .ok (n, σ1)) (h : ¬ 1 < n)
    (hr : wmRunHF2 L { P with want := true, sn := S, i := i } pe σ1 = .ok (r, σ2)) :
    pjGoF2 L P pe S i σ = pjRun L P pe S i r σ2 := by
  unfold pjGoF2
  rw [bind_ok hs, ite_eq_right h, bind_ok hr]
  cases r <;> rfl

theorem run_put {v : Handle} (hp : putUMF2 L P.fe P.eager .whnf pe v σ = .ok ((), σ1)) :
    pjRun L P pe S i (some (v, false)) σ = reduceProjCoreHF2 P.fe S i v σ1 := bind_ok hp

theorem old_run {w : Handle} (hw : P.k.whnf P.d pe σ = .ok (w, σ1)) : pjOldF2 P pe S i σ = reduceProjCoreHF2 P.fe S i w σ1 := bind_ok hw

end ConLecheX86.F2.Prove.Head.Pj
