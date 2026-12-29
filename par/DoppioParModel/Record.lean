import ConLecheX86.Hand.M4a.FinalR
import DoppioParModel.Range

/-!
# Writing a declaration down unchecked, in the working model

`recordM` is the model of `rg_decl_kind__before` in `checker/par/asm/rg_decl_kind.s`: what a worker does with a record before its
range. A theorem, an ordinary definition and an ordinary opaque go straight to the install; every other record, a
definition or an opaque with a name that the checker knows, and a record with a name that is already declared go through
the release's check by kind. The last one is refused there. The install must not see it: its proof is about new names, and
for a name that it has already written down it would leave memory that stands for no environment.

`recordM_link` says why this is right: IF con-leche accepts the record, with an environment that has the property
`StoredResT`, THEN the install leaves the state at the boundary that the full check would have left. What the full check
finds out by itself has to come from this hypothesis:

* the name is new, the environment behind the record is the one before it with the one constant pushed: from con-leche's
  acceptance (`kind_pushes_fresh`);
* the terms that are written down resolve, `Char.ofNat` asked at a string literal: from `StoredResT`. con-leche's
  acceptance does not give this, because con-leche takes a string literal before `Char.ofNat`. This is what the property
  `J` of `DoppioPar/Recombine.lean` is for.

Everything else that the invariant of the state needs is asked of the state at run time, behind this record as behind every
other (`factsOkH`, the assembly's `env_facts_ok`).
-/

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link

namespace Doppio.Par

variable {C : CoreI} {KOK : Env → Env → EnvV → C.CS → Prop}

/-- **What a worker does with a record before its range.** `full` is the release's check by kind. The state's cursor goes
on over the record's terms (`markM`), as `rg_drv_fold` moves it, whatever `rg_decl_kind` did. -/
def recordM (C : CoreI) (full : DeclH → AM C Unit) (x : DeclH) : AM C Unit := fun σ =>
  match x with
  | .thmDecl cv v =>
    if σ.env.declared (C.store σ.core) cv.name then full x σ else installH C (.thmInfo cv) (markM C cv v σ)
  | .defnDecl cv v hint =>
    if σ.env.declared (C.store σ.core) cv.name then full x σ
    else if natOpNameH σ.wk cv.name then full x σ else installH C (.defnInfo cv v hint) (markM C cv v σ)
  | .opaqueDecl cv v =>
    if σ.env.declared (C.store σ.core) cv.name then full x σ
    else if reduceOpNamesH σ.wk cv.name then full x σ else installH C (.axiomInfo cv) (markM C cv v σ)
  | .axiomDecl _ | .quotDecl _ _ | .indDecl _ _ => full x σ

/-- What the state behind a record is, as the arms' links say it (`ArmOK`), with con-leche's environment `E'` given. -/
def ArmEnd (C : CoreI) (KOK : Env → Env → EnvV → C.CS → Prop) (σ σ' : DS C) (E' : Env) : Prop :=
  BInv C KOK σ' E' ∧ σ'.pins = σ.pins ∧ σ'.wk = σ.wk ∧ (C.store σ.core).Ext (C.store σ'.core)

/-- **The install alone, of a record that con-leche accepts and that installs the one constant `ci`.** -/
theorem install_link (hC : CoreSpec C KOK) {σ σ' : DS C} {P E' : Env} {d : Declaration} {c : CInfoH}
    {ci : ConstantInfo} (hB : BInv C KOK σ P) (hci : (C.store σ.core).decCI c = some ci)
    (hcs : declConstants d = [ci]) (hts : declTables d = [])
    (hpure : checkDeclKind (pureOps .verified) σ.pins P d = .ok E') (hJ : Kept.StoredResT E')
    (h : installH C c σ = .ok ((), σ'))
    (hbn : basisNamesOk d = true) (hf : Kept.factsOkH (C.store σ'.core) σ.env σ'.env σ.wk = true) :
    ArmEnd C KOK σ σ' E' := by
  obtain ⟨hpush, -, hfresh⟩ := Kept.kind_pushes_fresh hpure
  rw [hcs, hts] at hpush
  rw [hcs] at hfresh
  obtain rfl : E' = push1 P ci := by simpa [push1, Env.pushDelta] using hpush
  obtain ⟨P', hB', hpins, hwk, hx, hk⟩ :=
    installH_finish C hC (c4 := σ.core) hB hB.kok (Store.Ext.refl _) hci (hfresh ci (List.mem_singleton_self ci)) hpure
      (fun _ => hJ.consts ci (List.mem_cons_self ..)) h hf hbn
  obtain rfl : push1 P ci = P' := Except.ok.inj (hpure.symm.trans hk)
  exact ⟨hB', hpins, hwk, hx⟩

/-- **The link of `recordM`**: from the boundary invariant at `P`, a record that decodes to `d`, con-leche's acceptance of
`d` at `P` with the environment `E'`, and `StoredResT E'`: an accepted run of `recordM` ends at the boundary of `E'`, or it
is a run of the release's check by kind. -/
theorem recordM_link (hC : CoreSpec C KOK) {full : DeclH → AM C Unit} {σ σ' : DS C} {P E' : Env} {x : DeclH}
    {d : Declaration} (hB : BInv C KOK σ P) (hd : (C.store σ.core).decD x = some d)
    (h : recordM C full x σ = .ok ((), σ')) (hbn : basisNamesOk d = true)
    (hf : Kept.factsOkH (C.store σ'.core) σ.env σ'.env σ.wk = true)
    (hpure : checkDeclKind (pureOps .verified) σ.pins P d = .ok E') (hJ : Kept.StoredResT E') :
    ArmEnd C KOK σ σ' E' ∨ full x σ = .ok ((), σ') := by
  cases x with
  | thmDecl cv v =>
    unfold recordM at h
    dsimp only at h
    split at h
    · exact .inr h
    · obtain ⟨vv, e, hcv, he, rfl⟩ := decD_thm hd
      have hci : (C.store σ.core).decCI (.thmInfo cv) = some (.thmInfo vv) := by simp [Store.decCI, hcv]
      exact .inl (install_link hC (σ := markM C cv v σ) (markM_link C hB cv v).1 hci rfl rfl hpure hJ h hbn hf)
  | defnDecl cv v hint =>
    unfold recordM at h
    dsimp only at h
    split at h
    · exact .inr h
    split at h
    · exact .inr h
    · obtain ⟨vv, e, hcv, he, rfl⟩ := decD_defn hd
      have hci : (C.store σ.core).decCI (.defnInfo cv v hint) = some (.defnInfo vv e hint) := by
        simp [Store.decCI, hcv, he]
      exact .inl (install_link hC (σ := markM C cv v σ) (markM_link C hB cv v).1 hci rfl rfl hpure hJ h hbn hf)
  | opaqueDecl cv v =>
    unfold recordM at h
    dsimp only at h
    split at h
    · exact .inr h
    split at h
    · exact .inr h
    · obtain ⟨vv, e, hcv, he, rfl⟩ := decD_opaque hd
      have hci : (C.store σ.core).decCI (.axiomInfo cv) = some (.axiomInfo vv) := by simp [Store.decCI, hcv]
      exact .inl (install_link hC (σ := markM C cv v σ) (markM_link C hB cv v).1 hci rfl rfl hpure hJ h hbn hf)
  | axiomDecl cv => exact .inr h
  | quotDecl k cv => exact .inr h
  | indDecl b nP => exact .inr h

/-- The empty environment has the property. -/
theorem storedResT_empty : Kept.StoredResT Env.empty :=
  ⟨fun _ hc => (nomatch hc), fun _ ht => (nomatch ht)⟩

end Doppio.Par
