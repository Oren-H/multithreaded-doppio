import ConLecheX86.F2.Prove.F7.Infer.Frame
import ConLecheX86.M3b.Runs
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.CtxF2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Roots.ViewE2
import ConLecheX86.F2.Model2.U5

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche.Cached (peelFuel)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.Bind
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

/-- The text's immediate (`cmpq $16777216`) is the model's fuel (by `rfl`: no equation lemma of `peelFuel`). -/
theorem peelFuel_val : peelFuel = 16777216 := rfl

/-! ## The arm's node -/

/-- The arm's node: `forallE` (`pi = true`, tag 7) or `lam` (`pi = false`, tag 6). -/
def mkB (pi : Bool) (ty b : Handle) : NodeE := if pi then .forallE ty b else .lam ty b

/-- The arm's tag byte. -/
def armTag (pi : Bool) : Nat := if pi then 7 else 6

theorem tag_mkB (pi : Bool) (ty b : Handle) : tagOf (.e (mkB pi ty b)) = armTag pi := by
  cases pi <;> rfl

/-- A node whose tag byte is the arm's is the arm's node. -/
theorem mkB_of_tag {pi : Bool} {v : NodeE} (h : tagOf (.e v) = armTag pi) : ∃ ty b, v = mkB pi ty b := by
  cases pi <;> cases v <;> simp only [tagOf, armTag, Bool.false_eq_true, ↓reduceIte] at h <;> first | exact ⟨_, _, rfl⟩ | exact absurd h (by decide)

/-! ## Facts of the store -/

/-- The fields of a live expression node in the arena units. -/
theorem fields_of_view {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) : FieldsOK2 us h (.e e) :=
  ConLecheX86.F2.Roots.ViewE.fields_of_view2 har hv

theorem word1_mkB {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {pi : Bool}
    {ty b : Handle} (hv : st.viewE? h = some (mkB pi ty b)) :
    us.getD (h + 1) 0 = BitVec.ofNat 32 ty ∧ us.getD (h + 2) 0 = BitVec.ofNat 32 b := by
  have := fields_of_view har hv
  cases pi <;> exact this

theorem word1_sort {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h u : Nat}
    (hv : st.viewE? h = some (.sort u)) : u64At us (h + 2) = pack u 0 :=
  fields_of_view har hv

/-- The low byte of a live node's header unit is its tag. -/
theorem tag_word {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) : (us.getD h 0).toNat % 256 = tagOf (.e e) :=
  ConLecheX86.F2.Roots.ViewE.tag_word2 har hv

/-- A live expression node decodes, and its children (of the arm's node) are live and below it. -/
theorem kids_mkB {st : Store} (hwf : st.WF2) {h : Nat} {pi : Bool} {ty b : Handle}
    (hv : st.viewE? h = some (mkB pi ty b)) :
    LiveE st ty ∧ LiveE st b ∧ ty < h ∧ b < h := by
  have hwf : st.WF := hwf.toWF
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE'
  have live_of : ∀ x : Handle, ∀ X, st.decodeE x = some X → LiveE st x := by
    intro x X hx
    have hd : (st.decodeE x).isSome := by rw [hx]; rfl
    rw [Store.decodeE.eq_def] at hd
    show (st.viewE? x).isSome = true
    cases hvx : st.viewE? x with
    | none => rw [hvx] at hd; simp at hd
    | some _ => rfl
  cases pi
  · obtain ⟨et, eb, ht, hb, rfl⟩ := ConLecheX86.Link.opt2_eq_some.1 hE'
    obtain ⟨ty', b', hv', hty, hbb, -, -⟩ := ConLecheX86.Link.decodeE_lam_inv hE
    have hv2 : st.viewE? h = some (.lam ty b) := hv
    rw [hv2] at hv'
    cases hv'
    exact ⟨live_of _ _ ht, live_of _ _ hb, hty, hbb⟩
  · obtain ⟨et, eb, ht, hb, rfl⟩ := ConLecheX86.Link.opt2_eq_some.1 hE'
    obtain ⟨ty', b', hv', hty, hbb, -, -⟩ := ConLecheX86.Link.decodeE_forallE_inv hE
    have hv2 : st.viewE? h = some (.forallE ty b) := hv
    rw [hv2] at hv'
    cases hv'
    exact ⟨live_of _ _ ht, live_of _ _ hb, hty, hbb⟩

/-- The level of a live sort node is a live level node. -/
theorem sort_level {st : Store} (hwf : st.WF2) {h u : Nat} (hv : st.viewE? h = some (.sort u)) :
    ConLecheX86.Prove.F7.Infer.LiveL st u := by
  have hwf : st.WF := hwf.toWF
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hs
  have hl : (st.decodeL u).isSome := by simpa using hs
  rw [Store.decodeL.eq_def] at hl
  show (st.viewL? u).isSome = true
  cases hvx : st.viewL? u with
  | none => rw [hvx] at hl; simp at hl
  | some _ => rfl

/-- The halves of a packed word. -/
theorem pack_lo {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : (pack x y).toNat % 2 ^ 32 = x := by
  simp only [pack, BitVec.toNat_ofNat]
  omega

/-! ## The fvar index `mkE` accepted is below `2^32` -/

/-! ## The raw chain the text counts (`infer_body__bcount`) -/

/-- `Walk st pi t c t'`: `c` nodes of the arm's kind from `t`, following the body, reach `t'`. -/
def Walk (st : Store) (pi : Bool) : Handle → Nat → Handle → Prop
  | t, 0, t' => t = t'
  | t, c + 1, t' => ∃ ty b, st.viewE? t = some (mkB pi ty b) ∧ Walk st pi b c t'

/-- `c` more binders from `t`, then a live node. -/
def PeelEnd (st : Store) (pi : Bool) (t : Handle) (c : Nat) : Prop :=
  ∃ t', Walk st pi t c t' ∧ LiveE st t'

theorem Walk.snoc {st : Store} {pi : Bool} {ty b : Handle} :
    ∀ {c : Nat} {t t' : Handle}, Walk st pi t c t' → st.viewE? t' = some (mkB pi ty b) → Walk st pi t (c + 1) b
  | 0, t, t', hw, hv => by
    have e : t = t' := hw
    subst e
    exact ⟨ty, b, hv, rfl⟩
  | c + 1, t, t', hw, hv => by
    obtain ⟨ty', b', hv', hw'⟩ := hw
    exact ⟨ty', b', hv', Walk.snoc hw' hv⟩

theorem PeelEnd.extC {st st' : Store} (hx : ExtC st st') {pi : Bool} {t : Handle} {c : Nat} (h : PeelEnd st pi t c) : PeelEnd st' pi t c := by
  have hw : ∀ {c : Nat} {t t' : Handle}, Walk st pi t c t' → Walk st' pi t c t' := by
    intro c
    induction c with
    | zero => exact fun h => h
    | succ c ih =>
      rintro t t' ⟨ty, b, hv, hw'⟩
      exact ⟨ty, b, hx.viewE? hv, ih hw'⟩
  obtain ⟨t', h1, hl⟩ := h
  obtain ⟨v, hv0⟩ := Option.isSome_iff_exists.1 hl
  exact ⟨t', hw h1, by show (st'.viewE? t').isSome = true; rw [hx.viewE? hv0]; rfl⟩

theorem PeelEnd.succ {st : Store} {pi : Bool} {t : Handle} {c : Nat}
    (h : PeelEnd st pi t (c + 1)) : ∃ ty b, st.viewE? t = some (mkB pi ty b) ∧ PeelEnd st pi b c := by
  obtain ⟨t', ⟨ty, b, hv, hw⟩, hs⟩ := h
  exact ⟨ty, b, hv, t', hw, hs⟩

theorem PeelEnd.zero {st : Store} {pi : Bool} {t : Handle} (h : PeelEnd st pi t 0) :
    LiveE st t := by
  obtain ⟨t', hw, hs⟩ := h
  have e : t = t' := hw
  subst e
  exact hs

theorem PeelEnd.of_walk {st : Store} {pi : Bool} {t t' : Handle} {c : Nat}
    (hw : Walk st pi t c t') (hs : LiveE st t') : PeelEnd st pi t c := ⟨t', hw, hs⟩

/-! ## Runs of the model monad -/

section Runs

variable {α β : Type}

theorem bok {m : RM α} {f : α → RM β} {σ σ₁ : RState} {v : α} (h : m σ = .ok (v, σ₁)) :
    (m >>= f) σ = f v σ₁ := ConLecheX86.Prove.F7.RM.bind_ok h

theorem viewE_run {σ : RState} {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) :
    viewE h σ = .ok (v, σ) := ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩

end Runs

section Unfold

variable (k : KnotH) (d : Nat)

theorem pis_unfold (f : Nat) (t : Handle) (n : Nat) (fvs : Array Handle) (stk : List Handle) :
    inferPisHF2 k d (f + 1) t n fvs stk = (do
      match ← viewE t with
      | .forallE ty body => do
        let tyo ← instListRevHF2 ty fvs
        let tty ← k.infer (d + n) tyo
        let wtty ← k.whnf (d + n) tty
        match ← viewE wtty with
        | .sort u => withOpenF2 (d + n) tyo (fun fv => inferPisHF2 k d f body (n + 1) (fvs.push fv) (u :: stk)) false
        | _ => failE (.invalid "expected a sort")
      | _ => inferPisLeafHF2 k d t n fvs stk) := rfl

theorem lams_unfold (f : Nat) (t : Handle) (n : Nat) (fvs : Array Handle) (stk : List Handle) :
    inferLamsSHF2 k d (f + 1) t n fvs stk = (do
      match ← viewE t with
      | .lam ty body => do
        let tyo ← instListRevHF2 ty fvs
        let tty ← k.infer (d + n) tyo
        let wtty ← k.whnf (d + n) tty
        match ← viewE wtty with
        | .sort _ => withOpenF2 (d + n) tyo (fun fv => inferLamsSHF2 k d f body (n + 1) (fvs.push fv) (ty :: stk)) false
        | _ => failE (.invalid "expected a sort")
      | _ => inferLamsLeafSHF2 k d t n fvs stk) := rfl

theorem pisLeaf_unfold (t : Handle) (n : Nat) (fvs : Array Handle) (stk : List Handle) :
    inferPisLeafHF2 k d t n fvs stk = (do
      let ob ← instListRevHF2 t fvs
      let bt ← k.infer (d + n) ob
      let wbt ← k.whnf (d + n) bt
      match ← viewE wbt with
      | .sort v => do
        let iv ← inferPisOutHF2 stk v
        mkEF2 (.sort iv)
      | _ => failE (.invalid "expected a sort")) := rfl

theorem lamsLeaf_unfold (t : Handle) (n : Nat) (fvs : Array Handle) (stk : List Handle) :
    inferLamsLeafSHF2 k d t n fvs stk = (do
      let ob ← instListRevHF2 t fvs
      let bt ← k.infer (d + n) ob
      let cur ← closeHF2 d fvs.toList bt
      inferLamsOutSHF2 d fvs stk (n - 1) cur) := rfl

theorem lamsOut_cons (fvs : Array Handle) (a : Handle) (rest : List Handle) (j : Nat) (cur : Handle) :
    inferLamsOutSHF2 d fvs (a :: rest) j cur = (do
      let tyAbs ← lamDomSHF2 d fvs a j
      let node ← mkEF2 (.forallE tyAbs cur)
      inferLamsOutSHF2 d fvs rest (j - 1) node) := rfl

theorem pisOut_cons (u : Handle) (rest : List Handle) (v : Handle) :
    inferPisOutHF2 (u :: rest) v = (do
      let v' ← mkLF2 (.imax u v)
      inferPisOutHF2 rest v') := rfl

end Unfold

/-! ## The arm's model in the text's shape -/

/-- The telescope of the arm (`inferPisH` for pi, `inferLamsH` for lam). -/
def teleH (pi : Bool) (k : KnotH) (d fuel : Nat) (t : Handle) (n : Nat) (fvs : Array Handle)
    (stk : List Handle) : RM Handle :=
  if pi then inferPisHF2 k d fuel t n fvs stk else inferLamsSHF2 k d fuel t n fvs stk

/-- The rest of the pi arm after the leaf's sort `v`: the `imax` fold, then the sort. -/
def pisTail (stk : List Handle) (v : Handle) : RM Handle := do
  let iv ← inferPisOutHF2 stk v
  mkEF2 (.sort iv)

section Steps

variable {k : KnotH} {d : Nat}

/-- `bodyM` at `io = 0` is models' strict body `inferBodySHF2` at every node but an application. -/
theorem bodyM_false {L : Lim2} {K : EnvV → Nat → Bool → KnotH} {n : Nat} {x : HFD} {fe : EnvV} {e : Bool}
    {σ : RState} {v : NodeE} (hf : x.f = false) (hv : σ.store.viewE? x.i = some v) (hn : tagOf (.e v) ≠ 5)
    (hn8 : tagOf (.e v) ≠ 8 := by simp [tagOf]) :
    bodyM L K n x fe e σ = inferBodySHF2 (probeU fe e .infer) (K fe n e) fe x.d x.i σ := by
  rw [bodyM_other hv hn hn8, hf]; rfl

/-- **The arm's opening**: infer the domain, whnf, a sort, the first fvar, then the
count of the nest and the telescope at that fuel, both from the body with `n = 1`. -/
theorem open_run {pk : Handle → RM (Option Handle)} {fe : EnvV} {pi : Bool} {e ty b tty w u fv : Handle} {σ σ1 σ2 σ3 : RState}
    (hv : σ.store.viewE? e = some (mkB pi ty b))
    (h1 : k.infer d ty σ = .ok (tty, σ1))
    (h2 : k.whnf d tty σ1 = .ok (w, σ2))
    (h3 : σ2.store.viewE? w = some (.sort u))
    (hs : σ2.strict = false) (hw : σ2.store.WF2) (hT : (σ2.store.viewE? ty).isSome)
    (h4 : openC opF2 d ty true σ2 = .ok (fv, σ3)) :
    inferBodySHF2 pk k fe d e σ =
      under σ2.store.ctx (nestLenH pk pi peelFuel b 1 >>= fun m => teleH pi k d m b 1 [fv].toArray [if pi then u else ty]) (putCtx σ3 (ctxAt d fv σ2.store.ctx)) := by
  cases pi
  · have hv' : σ.store.viewE? e = some (.lam ty b) := hv
    simp only [inferBodySHF2, bok (viewE_run hv'), bok h1, bok h2, bok (viewE_run h3), teleH,
      Bool.false_eq_true, ↓reduceIte]
    exact withOpenF2_eq hs hw hT h4
  · have hv' : σ.store.viewE? e = some (.forallE ty b) := hv
    simp only [inferBodySHF2, bok (viewE_run hv'), bok h1, bok h2, bok (viewE_run h3), teleH,
      Bool.false_eq_true, ↓reduceIte]
    exact withOpenF2_eq hs hw hT h4

/-- **One binder** of the telescope (`n < nmax`: the node is the arm's and the fuel is not out). -/
theorem tele_step {pi : Bool} {f n : Nat} {t ty b tyo tty w u fv : Handle} {fvs : List Handle}
    {stk : List Handle} {σ σ1 σ2 σ3 σ4 : RState}
    (hv : σ.store.viewE? t = some (mkB pi ty b))
    (h1 : instListRevHF2 ty fvs.toArray 0 σ = .ok (tyo, σ1))
    (h2 : k.infer (d + n) tyo σ1 = .ok (tty, σ2))
    (h3 : k.whnf (d + n) tty σ2 = .ok (w, σ3))
    (h4 : σ3.store.viewE? w = some (.sort u))
    (hs : σ3.strict = false) (hw : σ3.store.WF2) (hT : (σ3.store.viewE? tyo).isSome)
    (h5 : openC opF2 (d + n) tyo false σ3 = .ok (fv, σ4)) :
    teleH pi k d (f + 1) t n fvs.toArray stk σ =
      under σ3.store.ctx (teleH pi k d f b (n + 1) (fvs ++ [fv]).toArray ((if pi then u else ty) :: stk)) (putCtx σ4 (ctxAt (d + n) fv σ3.store.ctx)) := by
  cases pi
  · have hv' : σ.store.viewE? t = some (.lam ty b) := hv
    show inferLamsSHF2 k d (f + 1) t n fvs.toArray stk σ =
      under σ3.store.ctx (inferLamsSHF2 k d f b (n + 1) (fvs ++ [fv]).toArray (ty :: stk)) (putCtx σ4 (ctxAt (d + n) fv σ3.store.ctx))
    rw [lams_unfold]
    simp only [bok (viewE_run hv'), bok h1, bok h2, bok h3, bok (viewE_run h4), List.push_toArray]
    exact withOpenF2_eq hs hw hT h5
  · have hv' : σ.store.viewE? t = some (.forallE ty b) := hv
    show inferPisHF2 k d (f + 1) t n fvs.toArray stk σ =
      under σ3.store.ctx (inferPisHF2 k d f b (n + 1) (fvs ++ [fv]).toArray (u :: stk)) (putCtx σ4 (ctxAt (d + n) fv σ3.store.ctx))
    rw [pis_unfold]
    simp only [bok (viewE_run hv'), bok h1, bok h2, bok h3, bok (viewE_run h4), List.push_toArray]
    exact withOpenF2_eq hs hw hT h5

/-- The leaf of the arm. -/
def leafH (pi : Bool) (k : KnotH) (d : Nat) (t : Handle) (n : Nat) (fvs : Array Handle) (stk : List Handle) :
    RM Handle :=
  if pi then inferPisLeafHF2 k d t n fvs stk else inferLamsLeafSHF2 k d t n fvs stk

/-- At the end of the count the telescope is at its leaf. -/
theorem tele_leaf {pi : Bool} {n : Nat} {t : Handle} {fvs : Array Handle} {stk : List Handle} {σ : RState} :
    teleH pi k d 0 t n fvs stk σ = leafH pi k d t n fvs stk σ := by
  cases pi <;> rfl

/-- **The ∀ leaf**: instantiate, infer, whnf, a sort; then the `imax` fold and the sort. -/
theorem pis_leaf {n : Nat} {t ob bt wbt v : Handle} {fvs : Array Handle} {stk : List Handle}
    {σ σ1 σ2 σ3 : RState}
    (h1 : instListRevHF2 t fvs 0 σ = .ok (ob, σ1))
    (h2 : k.infer (d + n) ob σ1 = .ok (bt, σ2))
    (h3 : k.whnf (d + n) bt σ2 = .ok (wbt, σ3))
    (h4 : σ3.store.viewE? wbt = some (.sort v)) :
    leafH true k d t n fvs stk σ = pisTail stk v σ3 := by
  show inferPisLeafHF2 k d t n fvs stk σ = _
  rw [pisLeaf_unfold]
  simp only [bok h1, bok h2, bok h3, bok (viewE_run h4)]
  all_goals rfl

/-- One step of the λ fold: the closed domain of
binder `j` (`lamDomSHF2`), then the pi node. -/
theorem lamsOut_step {fvs : Array Handle} {j : Nat} {a cur tyAbs node : Handle} {rest : List Handle}
    {σ σ1 σ2 : RState}
    (h1 : lamDomSHF2 d fvs a j σ = .ok (tyAbs, σ1))
    (h2 : mkEF2 (.forallE tyAbs cur) σ1 = .ok (node, σ2)) :
    inferLamsOutSHF2 d fvs (a :: rest) j cur σ = inferLamsOutSHF2 d fvs rest (j - 1) node σ2 := by
  rw [lamsOut_cons]
  simp only [bok h1, bok h2]

theorem lamDom_short {fvs : Array Handle} {a : Handle} {j : Nat} {σ : RState}
    (hc : strictCutS σ.store a j = true) : lamDomSHF2 d fvs a j σ = .ok (a, σ) := by
  unfold lamDomSHF2
  simp [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind, hc, pure, StateT.pure,
    Except.pure]

/-- The slow path of `infer_body__lout` (`infer_body__lslow`): the type of the fvar `fvs[j]`, closed over
the variables before it. -/
theorem lamDom_slow {fvs : Array Handle} {a fv tyo : Handle} {j i : Nat} {σ : RState}
    (hc : strictCutS σ.store a j = false) (hj : fvs[j]? = some fv) (hv : σ.store.viewE? fv = some (.fvar i tyo)) :
    lamDomSHF2 d fvs a j σ = closeHF2 d (fvs.toList.take j) tyo 0 σ := by
  have hvr := viewE_run hv
  unfold lamDomSHF2
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure]
  simp only [Except.bind, hc, Bool.false_eq_true, ↓reduceIte, hj, hvr]
  simp only [StateT.bind, hvr, bind, Except.bind]

/-- One step of the ∀ fold. -/
theorem pisTail_step {u v v' : Handle} {rest : List Handle} {σ σ1 : RState}
    (h1 : mkLF2 (.imax u v) σ = .ok (v', σ1)) : pisTail (u :: rest) v σ = pisTail rest v' σ1 := by
  show ((inferPisOutHF2 (u :: rest) v) >>= fun iv => mkEF2 (.sort iv)) σ = _
  rw [pisOut_cons, bind_assoc, bok h1]
  rfl

theorem pisTail_done {v : Handle} {σ : RState} : pisTail [] v σ = mkEF2 (.sort v) σ := rfl

end Steps

/-! ## The stack list in the text's order -/

/-- The model's `stk` after `n` binders is the text's `stk[0..n)` reversed; the fold reads it from `j = n - 1`
down: `(ss.take (j + 1)).reverse = ss[j] :: (ss.take j).reverse`. -/
theorem take_succ_rev {ss : List Handle} {j : Nat} (hj : j < ss.length) :
    (ss.take (j + 1)).reverse = ss[j] :: (ss.take j).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj]
  simp

theorem cons_rev (s : Handle) (ss : List Handle) : s :: ss.reverse = (ss ++ [s]).reverse := by
  simp

/-! ## The text's arithmetic -/

/-- `andq $-16`. -/
theorem and_m16_toNat (y : BitVec 64) : (y &&& 18446744073709551600#64).toNat = 16 * (y.toNat / 16) := by
  rw [BitVec.toNat_and]
  have hm : (18446744073709551600#64).toNat = (2 ^ 60 - 1) <<< 4 := by decide
  rw [hm, and_mask]
  have := y.isLt
  omega

end

end ConLecheX86.F2.Prove.F7.Infer.Body.Bind
