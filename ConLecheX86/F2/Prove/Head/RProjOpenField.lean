import ConLecheX86.F2.Prove.Head.RProjOpenPv
import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.Env.TableLemmas

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (LiveE)
open ConLecheX86.Prove.Env (kindOf c5Of tableAt u32At EnvImg CRecOK)
open ConLecheX86.F2.Prove.Env (nw EnvRep)

namespace ConLecheX86.F2.Prove.Head.POpen

variable {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg}

theorem found (hr : EnvRep st V img e) {T : Handle} {v : NodeN} (hT : st.node? T = some (.n v)) (hne : nw img.us T ≠ 0) :
    ∃ c, V.base.findH st T = some c ∧ V.findV st T = some c ∧ CRecOK e.ews e.et (nw img.us T) c ∧
      (V.base.findTableH st T = if kindOf e.ews (nw img.us T) = 4 ∧ c5Of e.ews (nw img.us T) ≠ 0 then some (tableAt e.ews (c5Of e.ews (nw img.us T)) c)
        else none) ∧ (kindOf e.ews (nw img.us T) = 4 → c5Of e.ews (nw img.us T) ≠ 0 → c5Of e.ews (nw img.us T) + 2 ≤ e.ews.length) := by
  obtain ⟨k, c, hc, hoff, hfind, hname, htab⟩ := ConLecheX86.F2.Prove.Env.findTableV_of_nw hr hT rfl hne
  have hovl : V.ovl.find? (fun c => c.cv.name == T) = none := by
    rw [List.find?_eq_none]
    intro c' hc' hp
    have hn : c'.cv.name = T := by simpa using hp
    have := hr.ovl_nw hc'
    rw [hn] at this
    exact hne this
  have hfv : V.findV st T = V.base.findH st T := by unfold EnvV.findV; rw [hovl]
  refine ⟨c, hfv ▸ hfind, hfind, hr.crec k c _ hc hoff, ?_, fun h4 h5 => by
    have := hr.tables_in k c _ hc hoff h4 h5
    have h6 := hr.et_le; unfold ConLecheX86.Prove.Env.tableWords at this; omega⟩
  rw [← htab]
  unfold EnvT.findTableH EnvV.findTableV
  rw [hfv]

/-- **The tests of the text** at the constructor's name `nm`, the structure's name `S`: `m` levels, `n` arguments, the field `i`. -/
def Fits (us : List (BitVec 32)) (ws : List (BitVec 64)) (S i nm m n : Nat) : Prop :=
  nw us nm ≠ 0 ∧ kindOf ws (nw us nm) = 5 ∧ nw us S ≠ 0 ∧ kindOf ws (nw us S) = 4 ∧
    m = u32At ws (fld (ws.getD (nw us S + 1) 0) 32 32) 0 ∧ c5Of ws (nw us S) ≠ 0 ∧ fld (ws.getD (c5Of ws (nw us S)) 0) 0 32 = nm ∧
    n = fld (ws.getD (c5Of ws (nw us S) + 1) 0) 0 32 + fld (ws.getD (c5Of ws (nw us S)) 0) 32 32 ∧ i < fld (ws.getD (c5Of ws (nw us S)) 0) 32 32

/-- The constructor's type, as the text reads it. -/
def tyOf (us : List (BitVec 32)) (ws : List (BitVec 64)) (nm : Nat) : Nat := fld (ws.getD (nw us nm + 2) 0) 0 32

/-- The number of the parameters, as the text reads it. -/
def npOf (us : List (BitVec 32)) (ws : List (BitVec 64)) (S : Nat) : Nat := fld (ws.getD (c5Of ws (nw us S) + 1) 0) 0 32

section
variable {σ : RState} {S nm us : Handle} {i m n : Nat} {v₁ v₂ : NodeN}

theorem lsLen_run {u m : Nat} (hu : σ.store.lsLen? u = some m) : Red.lsLen u σ = .ok (m, σ) := by
  simp [Red.lsLen, Red.readS, hu, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind]

theorem link_zero (hr : EnvRep σ.store V img e) {T : Handle} {v : NodeN} (hT : σ.store.node? T = some (.n v)) (h : nw img.us T = 0) :
    V.base.findH σ.store T = none := ConLecheX86.F2.Prove.Env.findH_none hr hT h

theorem ctorField_eq (hl : σ.store.lsLen? us = some m) :
    ctorField V S i nm us n σ = .ok ((match V.base.findH σ.store nm, V.base.findH σ.store S, V.base.findTableH σ.store S with
      | some (.ctorInfo cvC _ _ _), some (.indInfo cvS _), some T =>
        if m = cvS.lps.length ∧ T.ctor = nm ∧ n = T.numParams + T.numFields ∧ i < T.numFields ∧ (Red.peelPisS σ.store n cvC.type).isSome then
          some (T.numParams + i) else none
      | _, _, _ => none), σ) := by
  unfold ctorField
  rw [runBind (show linkC V nm σ = .ok (V.base.findH σ.store nm, σ) from rfl), runBind (show linkC V S σ = .ok (V.base.findH σ.store S, σ) from rfl),
    runBind (show linkT V S σ = .ok (V.base.findTableH σ.store S, σ) from rfl)]
  generalize V.base.findH σ.store nm = o1
  generalize V.base.findH σ.store S = o2
  generalize V.base.findTableH σ.store S = o3
  have key : ∀ (cvC : CValH) (cvS : CValH) (T : ProjTableH), (do
      if (← Red.lsLen us) = cvS.lps.length ∧ T.ctor = nm ∧ n = T.numParams + T.numFields ∧ i < T.numFields ∧
          (Red.peelPisS (← get).store n cvC.type).isSome then
        pure (some (T.numParams + i))
      else pure none : RM (Option Nat)) σ = .ok (if m = cvS.lps.length ∧ T.ctor = nm ∧ n = T.numParams + T.numFields ∧ i < T.numFields ∧
        (Red.peelPisS σ.store n cvC.type).isSome then some (T.numParams + i) else none, σ) := by
    intro cvC cvS T
    rw [runBind (lsLen_run hl), runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)]
    split <;> rfl
  rcases o1 with _ | c1
  · rfl
  rcases o2 with _ | c2
  · cases c1 <;> rfl
  rcases o3 with _ | T
  · cases c1 <;> cases c2 <;> rfl
  cases c1 <;> cases c2 <;> first | rfl | exact key _ _ _

/-- The tests hold: the constructor's type is left to look at. -/
theorem ctorField_yes (hr : EnvRep σ.store V img e) (h1 : σ.store.node? nm = some (.n v₁)) (h2 : σ.store.node? S = some (.n v₂))
    (hl : σ.store.lsLen? us = some m) (hF : Fits img.us e.ews S i nm m n) :
    ctorField V S i nm us n σ = .ok (if (Red.peelPisS σ.store n (tyOf img.us e.ews nm)).isSome then some (npOf img.us e.ews S + i) else none, σ) ∧
      ∃ c, V.findV σ.store nm = some c ∧ c.cv.type = tyOf img.us e.ews nm := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := hF
  obtain ⟨c1, g1, g1', r1, -, -⟩ := found hr h1 f1
  obtain ⟨c2, g2, -, r2, t2, -⟩ := found hr h2 f3
  rw [ite_eq_left ⟨f4, f6⟩] at t2
  rw [ctorField_eq hl, g1, g2, t2]
  rw [r1.kind] at f2
  rw [r2.kind] at f4
  have hty : c1.cv.type = tyOf img.us e.ews nm := r1.2.2.2.1.symm
  have hlps : u32At e.ews (fld (e.ews.getD (nw img.us S + 1) 0) 32 32) 0 = c2.cv.lps.length := r2.2.2.1.2.1
  refine ⟨?_, c1, g1', hty⟩
  cases c1 <;> simp [ConLecheX86.Prove.Env.ckOf] at f2
  cases c2 <;> simp [ConLecheX86.Prove.Env.ckOf] at f4
  rename_i cv1 _ _ _ cv2 _
  have hty' : cv1.type = tyOf img.us e.ews nm := hty
  have hlps' : m = cv2.lps.length := f5.trans hlps
  dsimp only
  rw [hty']
  by_cases hp : (Red.peelPisS σ.store n (tyOf img.us e.ews nm)).isSome = true
  · rw [ite_eq_left hp, ite_eq_left ⟨hlps', f7, f8, f9, hp⟩]; rfl
  · rw [ite_eq_right hp, ite_eq_right (fun h => hp h.2.2.2.2)]

/-- A test fails. -/
theorem ctorField_no (hr : EnvRep σ.store V img e) (h1 : σ.store.node? nm = some (.n v₁)) (h2 : σ.store.node? S = some (.n v₂))
    (hl : σ.store.lsLen? us = some m) (hF : ¬ Fits img.us e.ews S i nm m n) : ctorField V S i nm us n σ = .ok (none, σ) := by
  rw [ctorField_eq hl]
  by_cases f1 : nw img.us nm = 0
  · rw [link_zero hr h1 f1]
  by_cases f3 : nw img.us S = 0
  · rw [link_zero hr h2 f3]
    split <;> first | rfl | (rename_i h _; exact absurd h (by simp))
  obtain ⟨c1, g1, g1', r1, -, -⟩ := found hr h1 f1
  obtain ⟨c2, g2, -, r2, t2, -⟩ := found hr h2 f3
  rw [g1, g2, t2]
  have hlps : u32At e.ews (fld (e.ews.getD (nw img.us S + 1) 0) 32 32) 0 = c2.cv.lps.length := r2.2.2.1.2.1
  split
  · rename_i cvC _ _ _ cvS _ T e1 e2 e3
    cases e1; cases e2
    by_cases hk : kindOf e.ews (nw img.us S) = 4 ∧ c5Of e.ews (nw img.us S) ≠ 0
    · rw [ite_eq_left hk] at e3
      cases e3
      rw [ite_eq_right]
      rintro ⟨q1, q2, q3, q4, -⟩
      exact hF ⟨f1, r1.kind, f3, hk.1, q1.trans hlps.symm, hk.2, q2, q3, q4⟩
    · rw [ite_eq_right hk] at e3; exact absurd e3 (by simp)
  · rfl

/-! ## The rest of the step at the head of the spine -/

variable {P : WmP} {s : MS} {z cur : Handle} {ee : Nat} {acc : List Handle}

/-- The head is no constant. -/
theorem rest_other (hfn : Red.appFnS σ.store z = some cur) {v : NodeE} (hv : σ.store.viewE? cur = some v) (hn : ∀ c us, v ≠ .const c us) :
    openRest P s S i z ee σ = openBuild P s σ := by
  unfold openRest
  rw [runBind (ConLecheX86.Link.Red.appFn_ok.2 ⟨hfn, rfl⟩), runBind (view_run hv)]
  cases v <;> first | rfl | (exact absurd rfl (hn _ _))

/-- What the field found gives. -/
def openAt (P : WmP) (s : MS) (ee : Nat) (acc : List Handle) : Option Nat → RM Next
  | some j => if s.c = 0 then pure (.hand, s) else
      match acc[j]? with
      | some f => pure (.disp, { s with t := f, e := ee, c := s.c - 1 })
      | none => throw .exhausted
  | none => openBuild P s

theorem rest_const (hfn : Red.appFnS σ.store z = some cur) (hv : σ.store.viewE? cur = some (.const nm us)) (ha : Red.appArgsAccS σ.store z [] = some acc)
    {o : Option Nat} (hc : ctorField P.fe S i nm us acc.length σ = .ok (o, σ)) :
    openRest P s S i z ee σ = openAt P s ee acc o σ := by
  unfold openRest
  rw [runBind (ConLecheX86.Link.Red.appFn_ok.2 ⟨hfn, rfl⟩), runBind (view_run hv)]
  dsimp only
  rw [runBind (ConLecheX86.Link.Red.appArgs_ok.2 ⟨ha, rfl⟩), runBind hc]
  cases o <;> rfl

theorem rest_no (hfn : Red.appFnS σ.store z = some cur) (hv : σ.store.viewE? cur = some (.const nm us)) (ha : Red.appArgsAccS σ.store z [] = some acc)
    (hr : EnvRep σ.store P.fe img e) (h1 : σ.store.node? nm = some (.n v₁)) (h2 : σ.store.node? S = some (.n v₂))
    (hl : σ.store.lsLen? us = some m) (hF : ¬ Fits img.us e.ews S i nm m acc.length) : openRest P s S i z ee σ = openBuild P s σ :=
  rest_const hfn hv ha (ctorField_no hr h1 h2 hl hF)

theorem rest_yes (hfn : Red.appFnS σ.store z = some cur) (hv : σ.store.viewE? cur = some (.const nm us)) (ha : Red.appArgsAccS σ.store z [] = some acc)
    (hr : EnvRep σ.store P.fe img e) (h1 : σ.store.node? nm = some (.n v₁)) (h2 : σ.store.node? S = some (.n v₂))
    (hl : σ.store.lsLen? us = some m) (hF : Fits img.us e.ews S i nm m acc.length) :
    openRest P s S i z ee σ = (if (Red.peelPisS σ.store acc.length (tyOf img.us e.ews nm)).isSome then
          (if s.c = 0 then pure (.hand, s) else
            match acc[npOf img.us e.ews S + i]? with
            | some f => pure (.disp, { s with t := f, e := ee, c := s.c - 1 })
            | none => throw .exhausted : RM Next)
          else openBuild P s) σ := by
  rw [rest_const hfn hv ha (ctorField_yes hr h1 h2 hl hF).1]
  split <;> rfl

end

end ConLecheX86.F2.Prove.Head.POpen
