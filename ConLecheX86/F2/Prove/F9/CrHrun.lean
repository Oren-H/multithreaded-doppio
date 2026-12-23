import ConLecheX86.F2.Prove.F9.CrRun
import ConLecheX86.M4a.WalksLink
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.WalkPureAux
open ConLecheX86.Link.Ind

namespace ConLecheX86.F2.Prove.F9.CrHrun
open_if_ns ConLecheX86.Prove.F9.CrHrun

/-! ## 1. The function on handles -/

/-- **The constants test on handles** at the view `V` and the literal flags `nl`, `sl`: M4b's walk
(`constsResolveFGoSh` / `constsResolveSh`) without its memo. A node whose child is not below it, or a handle with
no expression node, answers `false` (neither occurs in a well-formed store). -/
def crV (st : Store) (V : EnvV) (nl : Bool) (sl : Bool × Bool) (h : Handle) : Bool :=
  match st.viewE? h with
  | some (.bvar _) => true
  | some (.sort _) => true
  | some (.natLit _) => nl
  | some (.strLit w) => litFlagAt sl w
  | some (.const n _) => (V.findV st n).isSome
  | some (.fvar _ ty) => if _h1 : ty < h then crV st V nl sl ty else false
  | some (.app f a) =>
    if _h1 : f < h then if _h2 : a < h then crV st V nl sl f && crV st V nl sl a else false else false
  | some (.lam ty b) =>
    if _h1 : ty < h then if _h2 : b < h then crV st V nl sl ty && crV st V nl sl b else false else false
  | some (.forallE ty b) =>
    if _h1 : ty < h then if _h2 : b < h then crV st V nl sl ty && crV st V nl sl b else false else false
  | some (.letE ty v b) =>
    if _h1 : ty < h then if _h2 : v < h then if _h3 : b < h then
      crV st V nl sl ty && crV st V nl sl v && crV st V nl sl b else false else false else false
  | some (.proj s _ e) => if _h1 : e < h then (V.findV st s).isSome && crV st V nl sl e else false
  | none => false
termination_by h

section Eqns

variable {st : Store} {V : EnvV} {nl : Bool} {sl : Bool × Bool} {h : Handle}

theorem crV_bvar {i : Nat} (hv : st.viewE? h = some (.bvar i)) : crV st V nl sl h = true := by
  rw [crV]; simp only [hv]

theorem crV_sort {u : Handle} (hv : st.viewE? h = some (.sort u)) : crV st V nl sl h = true := by
  rw [crV]; simp only [hv]

theorem crV_natLit {n : Nat} (hv : st.viewE? h = some (.natLit n)) : crV st V nl sl h = nl := by
  rw [crV]; simp only [hv]

theorem crV_strLit {x : Handle} (hv : st.viewE? h = some (.strLit x)) : crV st V nl sl h = litFlagAt sl x := by
  rw [crV]; simp only [hv]

theorem crV_const {n us : Handle} (hv : st.viewE? h = some (.const n us)) :
    crV st V nl sl h = (V.findV st n).isSome := by
  rw [crV]; simp only [hv]

theorem crV_fvar {i : Nat} {ty : Handle} (hv : st.viewE? h = some (.fvar i ty)) (h1 : ty < h) :
    crV st V nl sl h = crV st V nl sl ty := by
  rw [crV]; simp only [hv, h1, ↓reduceDIte]

theorem crV_app {f a : Handle} (hv : st.viewE? h = some (.app f a)) (h1 : f < h) (h2 : a < h) :
    crV st V nl sl h = (crV st V nl sl f && crV st V nl sl a) := by
  rw [crV]; simp only [hv, h1, h2, ↓reduceDIte]

theorem crV_lam {ty b : Handle} (hv : st.viewE? h = some (.lam ty b)) (h1 : ty < h) (h2 : b < h) :
    crV st V nl sl h = (crV st V nl sl ty && crV st V nl sl b) := by
  rw [crV]; simp only [hv, h1, h2, ↓reduceDIte]

theorem crV_forallE {ty b : Handle} (hv : st.viewE? h = some (.forallE ty b)) (h1 : ty < h) (h2 : b < h) :
    crV st V nl sl h = (crV st V nl sl ty && crV st V nl sl b) := by
  rw [crV]; simp only [hv, h1, h2, ↓reduceDIte]

theorem crV_letE {ty v b : Handle} (hv : st.viewE? h = some (.letE ty v b)) (h1 : ty < h) (h2 : v < h)
    (h3 : b < h) : crV st V nl sl h = (crV st V nl sl ty && crV st V nl sl v && crV st V nl sl b) := by
  rw [crV]; simp only [hv, h1, h2, h3, ↓reduceDIte]

theorem crV_proj {s : Handle} {i : Nat} {e : Handle} (hv : st.viewE? h = some (.proj s i e)) (h1 : e < h) :
    crV st V nl sl h = ((V.findV st s).isSome && crV st V nl sl e) := by
  rw [crV]; simp only [hv, h1, ↓reduceDIte]

theorem crV_proj_nf {s : Handle} {i : Nat} {e : Handle} (hv : st.viewE? h = some (.proj s i e))
    (hn : (V.findV st s).isSome = false) : crV st V nl sl h = false := by
  rw [crV]; simp only [hv]
  split
  · rw [hn]; rfl
  · rfl

end Eqns

/-- A child at least 3 words below its parent is below it. -/
theorem lt3 {c h : Nat} (hc : c + 3 ≤ h) : c < h := by omega

/-! ## 2. M4a's walk answers `crV` (the R bits trusted at a boundary view) -/

/-- Every handle of the set resolves. -/
def VisV (st : Store) (V : EnvV) (nl : Bool) (sl : Bool × Bool) (vis : HSet) : Prop :=
  ∀ k, vis.contains k = true → crV st V nl sl k = true

theorem VisV.ins {st : Store} {V : EnvV} {nl : Bool} {sl : Bool × Bool} {vis : HSet} (hv : VisV st V nl sl vis) {h : Handle}
    (hh : crV st V nl sl h = true) : VisV st V nl sl (vis.insert h) := by
  intro k hk
  rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hk
  rcases hk with rfl | hk
  · exact hh
  · exact hv k hk

/-- **M4a's constants walk answers `crV`**, from a visited set and a base set of resolving handles; the visited
set it leaves holds only resolving handles. -/
theorem crGo_val {st : Store} {V : EnvV} {nl : Bool} {sl : Bool × Bool} {base : HSet} (hbase : VisV st V nl sl base) :
    ∀ (h : Handle) (vis vis' : HSet) (b : Bool), VisV st V nl sl vis →
      crGo st V nl sl base h vis = some (b, vis') → b = crV st V nl sl h ∧ VisV st V nl sl vis' := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro vis vis' b hvis hrun
  rw [crGo] at hrun
  by_cases hc : (base.contains h || vis.contains h) = true
  · simp only [hc, ite_true, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    rcases Bool.or_eq_true_iff.mp hc with hc | hc
    · exact ⟨(hbase h hc).symm, hvis⟩
    · exact ⟨(hvis h hc).symm, hvis⟩
  simp only [hc, Bool.false_eq_true, ite_false] at hrun
  cases hv : st.viewE? h with
  | none => rw [hv] at hrun; cases hrun
  | some w =>
  rw [hv] at hrun
  cases w with
  | bvar i =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨(crV_bvar hv).symm, hvis.ins (crV_bvar hv)⟩
  | sort u =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨(crV_sort hv).symm, hvis.ins (crV_sort hv)⟩
  | natLit n =>
    have e := crV_natLit (V := V) (nl := nl) (sl := sl) hv
    by_cases hl : nl = true
    · simp only [hl, ite_true, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨(e.trans hl).symm, hvis.ins (e.trans hl)⟩
    · simp only [hl, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨(e.trans (Bool.eq_false_iff.mpr hl)).symm, hvis⟩
  | strLit x =>
    have e := crV_strLit (V := V) (nl := nl) (sl := sl) hv
    cases hfl : litFlagAt sl x with
    | true =>
      simp only [hfl, ite_true, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨by rw [e, hfl], hvis.ins (by rw [e, hfl])⟩
    | false =>
      simp only [hfl, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨by rw [e, hfl], hvis⟩
  | const n us =>
    have e := crV_const (V := V) (nl := nl) (sl := sl) hv
    by_cases hf : (V.findV st n).isSome = true
    · simp only [hf, ite_true, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      rw [hf] at e
      exact ⟨e.symm, hvis.ins e⟩
    · simp only [hf, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      rw [Bool.not_eq_true] at hf
      rw [hf] at e
      exact ⟨e.symm, hvis⟩
  | fvar i ty =>
    by_cases h1 : ty < h
    · simp only [h1, dite_true] at hrun
      have := ConLecheX86.Link.seqW1 (Inv := VisV st V nl sl)
        (fun b s hr => ih ty h1 vis s b hvis hr)
        (fun s hs hp => hs.ins (by rw [crV_fvar hv h1]; exact hp)) hrun
      rw [crV_fvar hv h1]; exact this
    · simp only [h1, dite_false] at hrun; cases hrun
  | app f a =>
    by_cases h1 : f < h
    · by_cases h2 : a < h
      · simp only [h1, h2, dite_true] at hrun
        have := ConLecheX86.Link.seqW2 (Inv := VisV st V nl sl)
          (fun b s hr => ih f h1 vis s b hvis hr)
          (fun s hs b s' hr => ih a h2 s s' b hs hr)
          (fun s hs hp hq => hs.ins (by rw [crV_app hv h1 h2, hp, hq]; rfl)) hrun
        rw [crV_app hv h1 h2]; exact this
      · simp only [h1, h2, dite_true, dite_false] at hrun; cases hrun
    · simp only [h1, dite_false] at hrun; cases hrun
  | lam ty bd =>
    by_cases h1 : ty < h
    · by_cases h2 : bd < h
      · simp only [h1, h2, dite_true] at hrun
        have := ConLecheX86.Link.seqW2 (Inv := VisV st V nl sl)
          (fun b s hr => ih ty h1 vis s b hvis hr)
          (fun s hs b s' hr => ih bd h2 s s' b hs hr)
          (fun s hs hp hq => hs.ins (by rw [crV_lam hv h1 h2, hp, hq]; rfl)) hrun
        rw [crV_lam hv h1 h2]; exact this
      · simp only [h1, h2, dite_true, dite_false] at hrun; cases hrun
    · simp only [h1, dite_false] at hrun; cases hrun
  | forallE ty bd =>
    by_cases h1 : ty < h
    · by_cases h2 : bd < h
      · simp only [h1, h2, dite_true] at hrun
        have := ConLecheX86.Link.seqW2 (Inv := VisV st V nl sl)
          (fun b s hr => ih ty h1 vis s b hvis hr)
          (fun s hs b s' hr => ih bd h2 s s' b hs hr)
          (fun s hs hp hq => hs.ins (by rw [crV_forallE hv h1 h2, hp, hq]; rfl)) hrun
        rw [crV_forallE hv h1 h2]; exact this
      · simp only [h1, h2, dite_true, dite_false] at hrun; cases hrun
    · simp only [h1, dite_false] at hrun; cases hrun
  | letE ty w bd =>
    by_cases h1 : ty < h
    · by_cases h2 : w < h
      · by_cases h3 : bd < h
        · simp only [h1, h2, h3, dite_true] at hrun
          have := ConLecheX86.Link.seqW3 (Inv := VisV st V nl sl)
            (fun b s hr => ih ty h1 vis s b hvis hr)
            (fun s hs b s' hr => ih w h2 s s' b hs hr)
            (fun s hs b s' hr => ih bd h3 s s' b hs hr)
            (fun s hs hp hq ht => hs.ins (by rw [crV_letE hv h1 h2 h3, hp, hq, ht]; rfl)) hrun
          rw [crV_letE hv h1 h2 h3]; exact this
        · simp only [h1, h2, h3, dite_true, dite_false] at hrun; cases hrun
      · simp only [h1, h2, dite_true, dite_false] at hrun; cases hrun
    · simp only [h1, dite_false] at hrun; cases hrun
  | proj sn i x =>
    by_cases hf : (V.findV st sn).isSome = true
    · by_cases h1 : x < h
      · simp only [hf, ite_true, h1, dite_true] at hrun
        have := ConLecheX86.Link.seqW1 (Inv := VisV st V nl sl)
          (fun b s hr => ih x h1 vis s b hvis hr)
          (fun s hs hp => hs.ins (by rw [crV_proj hv h1, hf, hp]; rfl)) hrun
        rw [crV_proj hv h1, hf, Bool.true_and]; exact this
      · simp only [hf, ite_true, h1, dite_false] at hrun; cases hrun
    · simp only [hf, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      rw [Bool.not_eq_true] at hf
      exact ⟨(crV_proj_nf hv hf).symm, hvis⟩

/-- **M4a's `constsResolveH` answers `crV`** when every R-marked handle resolves at a boundary view. -/
theorem constsResolveH_val {st : Store} {V : EnvV} {nl : Bool} {sl : Bool × Bool} {h : Handle} {b : Bool}
    (hR : V.ovl = [] → ∀ k, st.resBit k = true → crV st V nl sl k = true)
    (hrun : constsResolveH st V nl sl h = some b) : b = crV st V nl sl h := by
  unfold constsResolveH at hrun
  obtain ⟨⟨b', vis'⟩, hr, hb⟩ := Option.map_eq_some_iff.mp hrun
  have hbase : VisV st V nl sl (crBase st V) := by
    unfold crBase
    by_cases ho : V.ovl.isEmpty = true
    · simp only [ho, ↓reduceIte]
      exact fun k hk => hR (List.isEmpty_iff.mp ho) k hk
    · simp only [ho, Bool.false_eq_true, ↓reduceIte]
      intro k hk; simp at hk
  have hvis0 : VisV st V nl sl ({} : HSet) := by intro k hk; simp at hk
  have := (crGo_val hbase h {} vis' b' hvis0 hr).1
  rw [← hb]; exact this

/-! ## 3. M4b's walk answers `crV` and leaves the state -/

section M4b

variable {σ : Type} [IndCtx σ]

/-- The memo of M4b's walk holds `crV`'s answers (flags at the view's well-known names). -/
def MemoV (st : Store) (V : EnvV) (m : Std.HashMap Handle Bool) : Prop :=
  ∀ k r, m[k]? = some r → r = crV st V (natLitH st V V.wk) (litFlagsH st V V.wk) k

theorem MemoV.ins {st : Store} {V : EnvV} {m : Std.HashMap Handle Bool} (hm : MemoV st V m) (h : Handle) :
    MemoV st V (m.insert h (crV st V (natLitH st V V.wk) (litFlagsH st V V.wk) h)) := by
  intro k r hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hkh
    have hk' : h = k := by simpa using hkh
    subst hk'
    cases hk
    rfl
  · exact hm k r hk

theorem memoV_empty (st : Store) (V : EnvV) : MemoV st V (∅ : Std.HashMap Handle Bool) := by
  intro k r h
  rw [Std.HashMap.getElem?_empty] at h
  cases h

/-- `constsResolveSh` at a node that is not compound answers `crV` and leaves the state. -/
theorem crSh_leaf_val (hsg : ∀ (s : σ), IndCtx.setStore s (IndCtx.store s) = s) {s : σ} {fe : EnvV}
    (hwf : (IndCtx.store s).WF) (hwk : WkOK (IndCtx.store s) fe.wk) {fuel : Nat} (hf : 0 < fuel)
    {h : Handle} {w : NodeE} (hv : (IndCtx.store s).viewE? h = some w)
    (hleaf : match w with
      | .bvar _ | .sort _ | .natLit _ | .strLit _ | .const _ _ => True
      | _ => False) :
    (Ind.constsResolveShF2 (σ := σ) fe fuel h) s =
      .ok (crV (IndCtx.store s) fe (natLitH (IndCtx.store s) fe fe.wk) (litFlagsH (IndCtx.store s) fe fe.wk) h,
        s) := by
  have hwn := fun (k : WkN) => CrRun.internWk_fixed (wk := fe.wk) hsg hwf hwk k
  have e3 : (Ind.internNameF2 natName : AM σ Handle) s = .ok (fe.wk.get .natName, s) := hwn .natName
  have e4 : (Ind.internNameF2 natZeroName : AM σ Handle) s = .ok (fe.wk.get .natZeroName, s) :=
    hwn .natZeroName
  have e5 : (Ind.internNameF2 natSuccName : AM σ Handle) s = .ok (fe.wk.get .natSuccName, s) :=
    hwn .natSuccName
  obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  rw [Ind.constsResolveShF2.eq_2]
  simp only [CrRun.bind_apply, CrRun.view_fixed hv, ok_bind]
  cases w with
  | bvar _ => rw [crV_bvar hv]; rfl
  | sort _ => rw [crV_sort hv]; rfl
  | const _ _ =>
    rw [crV_const hv]
    simp only [CrRun.bind_apply, CrRun.find_fixed, ok_bind] <;> rfl
  | natLit _ =>
    rw [crV_natLit hv]
    simp only [CrRun.bind_apply, e3, e4, e5, CrRun.find_fixed, ok_bind] <;> rfl
  | strLit w =>
    rw [crV_strLit hv]
    have hn : ∀ ks : List WkN, ((ks.map WkN.name).mapM (Ind.internNameF2 (σ := σ))) s =
        .ok (ks.map fe.wk.get, s) := fun ks => by
      induction ks with
      | nil => rfl
      | cons k ks ih =>
        rw [List.map_cons, List.mapM_cons]
        simp only [CrRun.bind_apply, hwn k, ok_bind, ih]; rfl
    have hf : ∀ hs : List Handle, (hs.mapM fun h => (fe.find? h : AM σ (Option CInfoH))) s =
        .ok (hs.map (fe.findV (IndCtx.store s)), s) := fun hs => by
      induction hs with
      | nil => rfl
      | cons h hs ih =>
        rw [List.mapM_cons]
        simp only [CrRun.bind_apply, CrRun.find_fixed, ok_bind, ih]; rfl
    by_cases hm : w < byteMark
    · have e : Ind.strNamesSh = ([.natName, .natZeroName, .natSuccName, .byteArrayName, .byteArrayMkName, .arrayName,
          .arrayMkName, .uint8Name, .uint8OfNatName, .listName, .listNilName, .listConsName, .stringName,
          .stringOfByteArrayName, .charOfNatName] : List WkN).map WkN.name := rfl
      simp only [hm, ↓reduceIte, CrRun.bind_apply, e, hn, ok_bind]
      erw [hf]
      simp only [ok_bind, litFlagAt, litFlagsH, hm, ↓reduceIte, strLitH, byteLitH, natLitH, List.map_cons, List.map_nil,
        List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc] <;> rfl
    · have e : Ind.byteNamesSh = ([.natName, .natZeroName, .natSuccName, .byteArrayName, .byteArrayMkName, .arrayName,
          .arrayMkName, .uint8Name, .uint8OfNatName, .listName, .listNilName, .listConsName] : List WkN).map
          WkN.name := rfl
      simp only [hm, ↓reduceIte, CrRun.bind_apply, e, hn, ok_bind]
      erw [hf]
      simp only [ok_bind, litFlagAt, litFlagsH, hm, ↓reduceIte, byteLitH, natLitH, List.map_cons, List.map_nil,
        List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc] <;> rfl
  | fvar _ _ => exact absurd hleaf not_false
  | app _ _ => exact absurd hleaf not_false
  | lam _ _ => exact absurd hleaf not_false
  | forallE _ _ => exact absurd hleaf not_false
  | letE _ _ _ => exact absurd hleaf not_false
  | proj _ _ _ => exact absurd hleaf not_false

/-- **The memoized walk answers `crV` and leaves the state**, at every expression node of a well-formed store
whose handle is below the fuel's reach, with a memo of `crV`'s answers. -/
theorem crFGo_val (hsg : ∀ (s : σ), IndCtx.setStore s (IndCtx.store s) = s) {s : σ} {fe : EnvV}
    (hwf : (IndCtx.store s).WF) (hwk : WkOK (IndCtx.store s) fe.wk) :
    ∀ (fuel : Nat) (h : Handle) (m : Std.HashMap Handle Bool),
      ((IndCtx.store s).viewE? h).isSome = true → h < 3 * fuel → MemoV (IndCtx.store s) fe m →
      ∃ m', MemoV (IndCtx.store s) fe m' ∧
        (Ind.constsResolveFGoShF2 (σ := σ) fe m fuel h) s =
          .ok ((crV (IndCtx.store s) fe (natLitH (IndCtx.store s) fe fe.wk) (litFlagsH (IndCtx.store s) fe fe.wk) h,
            m'), s)
  | 0, _, _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, h, m, hvs, hlt, hm => by
    obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hvs
    have hk := kids hwf hv
    have fl := fun {c : Nat} (hc : c + 3 ≤ h) => fuel_lt hc hlt
    have leaf := fun {w' : NodeE} (hv' : (IndCtx.store s).viewE? h = some w')
        (hl : match w' with
          | .bvar _ | .sort _ | .natLit _ | .strLit _ | .const _ _ => True
          | _ => False) =>
      crSh_leaf_val hsg hwf hwk (fuel := coreWalkFuel) (by unfold coreWalkFuel; omega) hv' hl
    rw [Ind.constsResolveFGoShF2.eq_2]
    simp only [CrRun.bind_apply, CrRun.view_fixed hv, ok_bind]
    cases w with
    | bvar _ => exact ⟨m, hm, by simp only [CrRun.bind_apply, leaf hv trivial, ok_bind] <;> rfl⟩
    | sort _ => exact ⟨m, hm, by simp only [CrRun.bind_apply, leaf hv trivial, ok_bind] <;> rfl⟩
    | natLit _ => exact ⟨m, hm, by simp only [CrRun.bind_apply, leaf hv trivial, ok_bind] <;> rfl⟩
    | strLit _ => exact ⟨m, hm, by simp only [CrRun.bind_apply, leaf hv trivial, ok_bind] <;> rfl⟩
    | const _ _ => exact ⟨m, hm, by simp only [CrRun.bind_apply, leaf hv trivial, ok_bind] <;> rfl⟩
    | fvar _ ty =>
      obtain ⟨hty, hty3⟩ := hk
      cases hmh : m[h]? with
      | some r => exact ⟨m, hm, by rw [← hm h r hmh] <;> rfl⟩
      | none =>
        obtain ⟨m1, hm1, r1⟩ := crFGo_val hsg hwf hwk fuel ty m hty (fl hty3) hm
        refine ⟨_, hm1.ins h, ?_⟩
        rw [crV_fvar hv (lt3 hty3)]
        simp only [CrRun.bind_apply, r1, ok_bind] <;> rfl
    | app f a =>
      obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
      cases hmh : m[h]? with
      | some r => exact ⟨m, hm, by rw [← hm h r hmh] <;> rfl⟩
      | none =>
        obtain ⟨m1, hm1, r1⟩ := crFGo_val hsg hwf hwk fuel f m hf (fl hf3) hm
        obtain ⟨m2, hm2, r2⟩ := crFGo_val hsg hwf hwk fuel a m1 ha (fl ha3) hm1
        refine ⟨_, hm2.ins h, ?_⟩
        rw [crV_app hv (lt3 hf3) (lt3 ha3)]
        simp only [CrRun.bind_apply, r1, ok_bind, r2] <;> rfl
    | lam t b =>
      obtain ⟨⟨ht, ht3⟩, ⟨hb, hb3⟩⟩ := hk
      cases hmh : m[h]? with
      | some r => exact ⟨m, hm, by rw [← hm h r hmh] <;> rfl⟩
      | none =>
        obtain ⟨m1, hm1, r1⟩ := crFGo_val hsg hwf hwk fuel t m ht (fl ht3) hm
        obtain ⟨m2, hm2, r2⟩ := crFGo_val hsg hwf hwk fuel b m1 hb (fl hb3) hm1
        refine ⟨_, hm2.ins h, ?_⟩
        rw [crV_lam hv (lt3 ht3) (lt3 hb3)]
        simp only [CrRun.bind_apply, r1, ok_bind, r2] <;> rfl
    | forallE t b =>
      obtain ⟨⟨ht, ht3⟩, ⟨hb, hb3⟩⟩ := hk
      cases hmh : m[h]? with
      | some r => exact ⟨m, hm, by rw [← hm h r hmh] <;> rfl⟩
      | none =>
        obtain ⟨m1, hm1, r1⟩ := crFGo_val hsg hwf hwk fuel t m ht (fl ht3) hm
        obtain ⟨m2, hm2, r2⟩ := crFGo_val hsg hwf hwk fuel b m1 hb (fl hb3) hm1
        refine ⟨_, hm2.ins h, ?_⟩
        rw [crV_forallE hv (lt3 ht3) (lt3 hb3)]
        simp only [CrRun.bind_apply, r1, ok_bind, r2] <;> rfl
    | letE t v b =>
      obtain ⟨⟨ht, ht3⟩, ⟨hv', hv3⟩, ⟨hb, hb3⟩⟩ := hk
      cases hmh : m[h]? with
      | some r => exact ⟨m, hm, by rw [← hm h r hmh] <;> rfl⟩
      | none =>
        obtain ⟨m1, hm1, r1⟩ := crFGo_val hsg hwf hwk fuel t m ht (fl ht3) hm
        obtain ⟨m2, hm2, r2⟩ := crFGo_val hsg hwf hwk fuel v m1 hv' (fl hv3) hm1
        obtain ⟨m3, hm3, r3⟩ := crFGo_val hsg hwf hwk fuel b m2 hb (fl hb3) hm2
        refine ⟨_, hm3.ins h, ?_⟩
        rw [crV_letE hv (lt3 ht3) (lt3 hv3) (lt3 hb3)]
        simp only [CrRun.bind_apply, r1, ok_bind, r2, r3] <;> rfl
    | proj sn i x =>
      obtain ⟨hx, hx3⟩ := hk
      cases hmh : m[h]? with
      | some r => exact ⟨m, hm, by rw [← hm h r hmh] <;> rfl⟩
      | none =>
        obtain ⟨m1, hm1, r1⟩ := crFGo_val hsg hwf hwk fuel x m hx (fl hx3) hm
        refine ⟨_, hm1.ins h, ?_⟩
        rw [crV_proj hv (lt3 hx3)]
        simp only [CrRun.bind_apply, r1, ok_bind, CrRun.find_fixed] <;> rfl

/-- **`constsResolveFFast` answers `crV` and leaves the state.** -/
theorem crFFast_val (hsg : ∀ (s : σ), IndCtx.setStore s (IndCtx.store s) = s) {s : σ} {fe : EnvV}
    {e : Handle} (hwf : (IndCtx.store s).WF) (hwk : WkOK (IndCtx.store s) fe.wk)
    (hvs : ((IndCtx.store s).viewE? e).isSome = true) :
    (Ind.constsResolveFFastF2 (σ := σ) fe e) s =
      .ok (crV (IndCtx.store s) fe (natLitH (IndCtx.store s) fe fe.wk) (litFlagsH (IndCtx.store s) fe fe.wk) e, s) := by
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hvs
  obtain ⟨m', -, r⟩ := crFGo_val hsg hwf hwk coreWalkFuel e ∅ hvs (lt_fuel (CrRun.lt32 hwf hv))
    (memoV_empty _ _)
  rw [Ind.constsResolveFFastF2]
  simp only [CrRun.bind_apply, r, ok_bind] <;> rfl

end M4b

/-- **`constsResolveFFast` at `RState`** (the tier's context): it answers `crV` and the state is as it was. -/
theorem crFFast_val_T (T : ConLecheX86.F2.Prove.F11.TierI) {s : RState} {fe : EnvV} {e : Handle}
    (hwf : s.store.WF) (hwk : WkOK s.store fe.wk) (hvs : (s.store.viewE? e).isSome = true) :
    @Ind.constsResolveFFastF2 RState T.I fe e s =
      .ok (crV s.store fe (natLitH s.store fe fe.wk) (litFlagsH s.store fe fe.wk) e, s) := by
  have h := @crFFast_val RState T.I (CrRun.hsg_T T) s fe e (by rw [T.store_eq]; exact hwf)
    (by rw [T.store_eq]; exact hwk) (by rw [T.store_eq]; exact hvs)
  rw [T.store_eq] at h
  exact h

/-! ## 4. The R bits' fact, `hrun`, and `consts_resolve_meets` without `hrun` -/

variable [X86WP.XHost]

/-- **The R bits' fact** (the one fact `KRep` does not give): at a boundary view (`fe.ovl = []`) every handle whose
R bit is set resolves at the view, with the literal flags at the view's well-known names. M4a's `ResOK env st` in handle form, without a con-leche `Env`. -/
def RBitsOK (fe : EnvV) (st : Store) : Prop :=
  fe.ovl = [] → ∀ h, st.resBit h = true → crV st fe (natLitH st fe fe.wk) (litFlagsH st fe fe.wk) h = true

omit [X86WP.XHost] in
/-- `hrun` at one state: a well-formed store, `WkOK`, the R bits' fact. -/
theorem hrun_core (T : ConLecheX86.F2.Prove.F11.TierI) {fe : EnvV} {σ : RState} {h : Handle} {b : Bool} (hwf : σ.store.WF)
    (hwk : WkOK σ.store fe.wk) (hR : RBitsOK fe σ.store) (hl : ConLecheX86.Prove.F7.LiveE σ.store h)
    (hb : constsResolveH σ.store fe (natLitH σ.store fe fe.wk) (litFlagsH σ.store fe fe.wk) h = some b) :
    @Ind.constsResolveFFastF2 RState T.I fe h σ = .ok (b, σ) := by
  rw [crFFast_val_T T hwf hwk hl, ← constsResolveH_val hR hb]

end ConLecheX86.F2.Prove.F9.CrHrun
