import ConLecheX86.F2.Prove.F1.Gap.Tail
import ConLecheX86.F2.Prove.F1.Lines

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum
open ConLecheX86.Link.Renum
open ConLecheX86.Prove.F1.RenumLines (lineStepR linesR linesR_cons linesR_append)
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F1.Apply

namespace ConLecheX86.F2.Prove.F1.Gap

section
variable {p : PState} {f h : Nat → Nat}

/-- A declaration record whose renumbered form makes a declaration makes the same one. -/
theorem declOfH_ids_rev (hn : ∀ i, lk p.names (f i) = lk p.names i) (he : ∀ i, lk p.exprs (h i) = lk p.exprs i)
    (d : DeclRec) {dh : DeclH} (hd : declOfH p (declIds f h d) = .ok dh) : declOfH p d = .ok dh := by
  cases d with
  | ax cv u => rw [← hd]; simp only [declIds, declOfH, cvH_ids hn he]
  | defn cv v hi s => rw [← hd]; simp only [declIds, declOfH, cvH_ids hn he, he]
  | thm cv v => rw [← hd]; simp only [declIds, declOfH, cvH_ids hn he, he]
  | opaq cv v u => rw [← hd]; simp only [declIds, declOfH, cvH_ids hn he, he]
  | quot cv k => rw [← hd]; simp only [declIds, declOfH, cvH_ids hn he]
  | ind ts cs rs =>
    have hb := validateIndH_ids hn he ts cs rs
    unfold declIds declOfH at hd
    dsimp only at hd
    cases hv : validateIndH p (ts.map (typeIds f h)) (cs.map (ctorIds f h)) (rs.map (recIds f h)) with
    | error e => rw [hv] at hd; cases hd
    | ok x =>
      obtain ⟨cs2, n'⟩ := x
      obtain ⟨⟨cs1, n⟩, h1, h2, h3⟩ := hb.ok_right hv
      dsimp only at h2 h3
      subst h2 h3
      rw [hv] at hd
      unfold declOfH
      dsimp only
      rw [h1]
      exact (indBlockH_ids hn he ts cs1 rs n).symm.trans hd

end

/-- An id bound without a gap is the next one. -/
theorem bind_dense {n i k : Nat} (h : (IdRen.dense n).bind i = .dense k) : i = n := by
  have h1 : (if i = i then some n else (IdRen.dense n).get i) = if i < k then some i else none := congrArg (fun m => m.get i) h
  rw [ite_eq_left rfl] at h1
  split at h1
  · exact (Option.some.inj h1).symm
  · cases h1

/-- **One record.** -/
theorem step_of_stepR {room : Room} {p p' : PState} {m m' : RenMap} {r : LineRec} {n : Nat} (hm : DenseAt p m) (hm' : m' = denseOf p')
    (h : stepR (applyLineMF2 room) (p, m) r n = .ok (p', m')) : applyLineMF2 room p r n = .ok p' := by
  obtain ⟨rfl, h1, h2, h3⟩ := hm
  have hn := fun i => lk_dense h1 i
  have hl := fun i => lk_dense h2 i
  have he := fun i => lk_dense h3 i
  unfold stepR at h
  dsimp only at h
  cases hr : renLine (.dense p.names.size p.levels.size p.exprs.size) r with
  | none => rw [hr] at h; cases h
  | some y =>
    obtain ⟨r1, m1⟩ := y
    rw [hr] at h
    dsimp only at h
    cases ha : applyLineMF2 room p r1 n with
    | error e => rw [ha] at h; cases h
    | ok p1 =>
      rw [ha] at h
      obtain ⟨rfl, rfl⟩ : p1 = p' ∧ m1 = m' := by cases h; exact ⟨rfl, rfl⟩
      have hp := applyLineM_placedF2 ha
      unfold applyLineMF2 at ha ⊢
      rw [ite_eq_left hp] at ha
      cases r with
      | header => cases hr; rw [ite_eq_left hp]; exact ha
      | name i x =>
        unfold renLine RenMap.dense at hr
        dsimp only at hr
        split at hr
        · cases hr
          have hi : i = p.names.size := bind_dense (congrArg RenMap.names hm')
          subst hi
          rw [ite_eq_left (show LineRec.placed (n == 0) (.name p.names.size x) = true from hp)]
          exact (nameEntry_idsF2 hn _ x).symm.trans ha
        · cases hr
      | level i x =>
        unfold renLine RenMap.dense at hr
        dsimp only at hr
        split at hr
        · cases hr
          have hi : i = p.levels.size := bind_dense (congrArg RenMap.levels hm')
          subst hi
          rw [ite_eq_left (show LineRec.placed (n == 0) (.level p.levels.size x) = true from hp)]
          exact (levelEntry_idsF2 hn hl _ x).symm.trans ha
        · cases hr
      | expr i x =>
        unfold renLine RenMap.dense at hr
        dsimp only at hr
        split at hr
        · cases hr
          have hi : i = p.exprs.size := bind_dense (congrArg RenMap.exprs hm')
          subst hi
          rw [ite_eq_left (show LineRec.placed (n == 0) (.expr p.exprs.size x) = true from hp)]
          exact (exprEntry_idsF2 hn hl he _ x).symm.trans ha
        · cases hr
      | decl d =>
        cases hr
        rw [ite_eq_left (show LineRec.placed (n == 0) (.decl d) = true from hp)]
        dsimp only at ha ⊢
        cases hd : declOfH p (declIds (RenMap.dense p.names.size p.levels.size p.exprs.size).names.word
            (RenMap.dense p.names.size p.levels.size p.exprs.size).exprs.word d) with
        | error e => rw [hd] at ha; cases ha
        | ok dh => rw [hd] at ha; rw [declOfH_ids_rev (f := (IdRen.dense p.names.size).word) (h := (IdRen.dense p.exprs.size).word) hn he d hd]; exact ha

/-- **One line.** -/
theorem lineStep_of_lineStepR {room : Room} {p p' : PState} {m m' : RenMap} {l : List UInt8} (hm : DenseAt p m) (hm' : m' = denseOf p')
    (h : lineStepR (applyLineMF2 room) (p, m) l = .ok (p', m')) : Lines.lineStep room p l = .ok p' := by
  unfold lineStepR at h
  unfold Lines.lineStep
  cases hr : lineRecord l with
  | none => rw [hr] at h; cases h
  | some r => rw [hr] at h; exact step_of_stepR hm hm' h

/-- One line more at the end. -/
theorem linesR_take {app : Applier} {x y z : PState × RenMap} {ls : List (List UInt8)} {j : Nat} (hj : j < ls.length) (h : linesR app x (ls.take j) = .ok y)
    (h1 : lineStepR app y ls[j] = .ok z) : linesR app x (ls.take (j + 1)) = .ok z := by
  rw [List.take_succ_eq_append_getElem hj, linesR_append, h]
  dsimp only
  rw [linesR_cons, h1]; rfl

/-- The maps of a parse state are dense. -/
theorem GapOK.denseAt {p : PState} {m : RenMap} {img : StoreImg2} {ids : ConLecheX86.Prove.F1.Apply.IdImg} (h : GapOK p m img ids false) : DenseAt p m :=
  ⟨h.dense.2, Nat.le_trans h.nm.size_le h.cap, Nat.le_trans h.lv.size_le h.cap, Nat.le_trans h.ex.size_le h.cap⟩

/-- A handle that decodes is not 0. -/
theorem LiveVals.of {p : PState} {img : StoreImg2} (h : StoreImgOK2 p.st img) (h1 : ConLecheX86.Link.Parse.AllDec p.st.decodeN p.names)
    (h2 : ConLecheX86.Link.Parse.AllDec p.st.decodeL p.levels) (h3 : ConLecheX86.Link.Parse.AllDec p.st.decodeE p.exprs) : LiveVals p := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨_, hv⟩ := ConLecheX86.Prove.F1.Apply.live_of_decodeN (h1 _ (Array.getElem_mem hj)); exact node_pos h hv
  · obtain ⟨_, hv⟩ := ConLecheX86.Prove.F1.Apply.live_of_decodeL (h2 _ (Array.getElem_mem hj)); exact node_pos h hv
  · obtain ⟨_, hv⟩ := live_of_decodeE (h3 _ (Array.getElem_mem hj)); exact node_pos h hv

/-- What a fast way leaves is the law with the mark 0. -/
theorem GapOK.ofImg {p : PState} {img : StoreImg2} {ids : ConLecheX86.Prove.F1.Apply.IdImg} (h : ConLecheX86.F2.Prove.F1.Apply.ImgOK p img ids) : GapOK p (denseOf p) img ids false :=
  .of_dense h (.of h.st h.nmDec h.lvDec h.exDec)

end ConLecheX86.F2.Prove.F1.Gap
