import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P4BlockModel

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.G4.P4.BlockModel
open_if_ns ConLecheX86.Prove.F11.G4.P4.BlockModel
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P4

set_option linter.unusedSectionVars false

variable {σ : Type} [IndCtx σ]

/-! ## `classReadRecCls` -/

theorem ok_classReadRecCls (nP : Nat) (mp : List Nat) :
    ∀ recs : List RecShape, Ok (classReadRecClsF2 (σ := σ) nP mp recs)
      (fun o => ∀ cs, o = some cs → cs.length = recs.length ∧ ∀ c ∈ cs, c < mp.length)
  | [] => by
    rw [classReadRecClsF2]
    exact ok_pure (by intro cs h; cases h; exact ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩)
  | rc :: rest => by
    rw [classReadRecClsF2]
    refine ok_bind' fun _ => ok_bind' fun o => ?_
    split
    · exact ok_pure (by intro cs h; cases h)
    · refine ok_bind' fun o2 => ?_
      split
      · exact ok_pure (by intro cs h; cases h)
      · split
        · exact ok_pure (by intro cs h; cases h)
        · rename_i c hc
          refine ok_bind (ok_classReadRecCls nP mp rest) fun o3 ho3 => ?_
          split
          · exact ok_pure (by intro cs h; cases h)
          · rename_i cs'
            obtain ⟨hl, hlt⟩ := ho3 cs' rfl
            refine ok_pure ?_
            intro cs h
            cases h
            refine ⟨by simp [hl], ?_⟩
            intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · exact classOfMotiveVar_lt hc
            · exact hlt x hx

/-! ## `classReadMinor`, `classReadSlot` -/

theorem ok_classReadMinor (nP : Nat) (mp : List Nat) (d : Nat) (dom : Handle) :
    Ok (classReadMinorF2 (σ := σ) nP mp d dom)
      (fun o => ∀ c C ihs, o = some (.minor c C ihs) → ∀ q ∈ ihs, q.2 < mp.length) := by
  unfold classReadMinorF2
  repeat' (first
    | exact ok_failDanglingE
    | exact ok_fail
    | (refine ok_bind (ok_filterMapM _ (fun b : Nat × Nat => b.2 < mp.length) ?hf _) fun ihs hihs => ok_pure ?hp
       case hp => intro c C ihs' h; cases h; exact hihs
       intro x)
    | (refine ok_pure ?_
       first
         | (intro c C ihs h; cases h; done)
         | (intro b hb; cases hb; done)
         | (intro b hb; split at hb
            · cases hb; exact classOfMotiveVar_lt ‹_›
            · cases hb))
    | (refine ok_bind' fun _ => ?_)
    | split)
theorem ok_classReadSlot (p : BlockShape) (fe : EnvV) (np : Nat) (mp : List Nat) (d : Nat) (dom : Handle) :
    Ok (classReadSlotF2 (σ := σ) p fe np mp d dom)
      (fun o => ∀ c C ihs, o = some (.minor c C ihs) → ∀ q ∈ ihs, q.2 < mp.length) := by
  unfold classReadSlotF2
  repeat' (first
    | exact ok_failDanglingE
    | exact ok_fail
    | exact ok_classReadMinor np mp d dom
    | (refine ok_pure ?_; intro c C ihs h; cases h; done)
    | (refine ok_bind' fun _ => ?_)
    | split)

theorem ok_classReadSlots (p : BlockShape) (fe : EnvV) (np : Nat) :
    ∀ (n : Nat) (mp : List Nat) (d : Nat) (e : Handle),
    Ok (classReadSlotsF2 (σ := σ) p fe np n mp d e) (fun o => ∀ sls, o = some sls → SlotsOK mp.length sls)
  | 0, mp, d, e => by
    rw [classReadSlotsF2]
    exact ok_pure (by intro sls h; cases h; exact slotsOK_nil _)
  | n + 1, mp, d, e => by
    rw [classReadSlotsF2]
    refine ok_bind' fun _ => ?_
    split
    · refine ok_bind' fun _ => ?_
      split
      · exact ok_failDanglingE
      · refine ok_bind (ok_classReadSlot p fe np mp d _) fun o ho => ?_
        rcases o with _ | slot
        · exact ok_pure (by intro sls h; cases h)
        · refine ok_bind' fun _ => ok_bind' fun _ => ?_
          cases slot with
          | motive key =>
            refine ok_bind (ok_classReadSlots p fe np n _ (d + 1) _) fun o2 ho2 => ?_
            rcases o2 with _ | rest
            · exact ok_pure (by intro sls h; cases h)
            · refine ok_pure ?_
              intro sls h; cases h
              have := ho2 rest rfl
              simp only [List.length_append, List.length_singleton] at this
              exact slotsOK_motive this
          | minor c0 C0 ihs0 =>
            refine ok_bind (ok_classReadSlots p fe np n _ (d + 1) _) fun o2 ho2 => ?_
            rcases o2 with _ | rest
            · exact ok_pure (by intro sls h; cases h)
            · refine ok_pure ?_
              intro sls h; cases h
              exact slotsOK_minor (ho c0 C0 ihs0 rfl) (ho2 rest rfl)
    · exact ok_pure (by intro sls h; cases h)

/-! ## `classRead` -/

theorem ok_classRead (p : BlockShape) (fe : EnvV) (nP : Nat) (recs : List RecShape) :
    Ok (classReadF2 (σ := σ) p fe nP recs) (fun o => ∀ rd, o = some rd → RdFacts recs rd) := by
  unfold classReadF2
  split
  · exact ok_pure (by intro rd h; cases h)
  · refine ok_bind' fun o1 => ?_
    split
    · exact ok_pure (by intro rd h; cases h)
    · refine ok_bind (ok_classReadSlots p fe nP _ [] nP _) fun o2 ho2 => ?_
      rcases o2 with _ | slots
      · exact ok_pure (by intro rd h; cases h)
      · refine ok_bind (ok_classReadRecCls nP _ _) fun o3 ho3 => ?_
        rcases o3 with _ | recCls
        · exact ok_pure (by intro rd h; cases h)
        · refine ok_pure ?_
          intro rd h; cases h
          obtain ⟨hl, hlt⟩ := ho3 recCls rfl
          have hmp := motPos_length slots
          have hsl := ho2 slots rfl
          refine ⟨hl, fun c hc => lt_of_lt_of_eq (hlt c hc) hmp, ?_⟩
          intro c C ihs hm q hq
          have := hsl c C ihs hm q hq
          simpa using this

theorem ok_classMajors (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (pfvs : List Handle) :
    ∀ keys : List ClassKey, Ok (classMajorsF2 (σ := σ) mode fe p pfvs keys) (fun ms => ms.length = keys.length)
  | [] => by rw [classMajorsF2]; exact ok_pure rfl
  | k :: keys => by
    rw [classMajorsF2]
    refine ok_bind' fun _ => ok_bind' fun _ => ok_bind' fun _ => ok_bind' fun _ => ?_
    refine ok_bind (ok_classMajors mode fe p pfvs keys) fun ms hms => ok_pure ?_
    simp [hms]

theorem ok_checkBlockClasses (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (params : List Handle) :
    Ok (checkBlockClassesF2 (σ := σ) mode fe p params)
      (fun v => G4T.ClassesCtors.IhRange v.1 v.2.length ∧ v.1.recCls.length = p.recs.length ∧
        ∀ c ∈ v.1.recCls, c < v.2.length) := by
  unfold checkBlockClassesF2
  refine ok_bind (ok_classRead p fe p.nP p.recs) fun o ho => ?_
  rcases o with _ | rd
  · exact ok_fail
  · obtain ⟨hl, hlt, hih⟩ := ho rd rfl
    refine ok_bind (ok_mapM_length _ _) fun keys hk => ok_bind (ok_classMajors mode fe p params keys) fun ms hms => ?_
    split
    · refine ok_pure ?_
      have e : ms.length = (ClassRead.classes rd.slots).length := by rw [hms, hk]
      exact ⟨by rw [e]; exact hih, hl, fun c hc => by rw [e]; exact hlt c hc⟩
    · exact ok_fail

theorem checkBlockClasses_facts {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {params : List Handle}
    {s s' : σ} {v : ClassRead × List TargetMajor} (h : checkBlockClassesF2 mode fe p params s = .ok (v, s')) :
    G4T.ClassesCtors.IhRange v.1 v.2.length ∧ v.1.recCls.length = p.recs.length ∧ ∀ c ∈ v.1.recCls, c < v.2.length :=
  ok_checkBlockClasses mode fe p params s v s' h

end ConLecheX86.F2.Prove.F11.G4.P4.BlockModel
