import ConLecheX86.F2.Prove.F1.Gap.FarStep

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech
open ConLeche.Frontend (LineRec)
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum
open ConLecheX86.Prove.F1.Apply (IdImg)
open ConLecheX86.Prove.Twin (IdKeep)
open ConLecheX86.Hand.Prove.F1.Far (FarImg slots)

namespace ConLecheX86.F2.Prove.F1.Gap

variable {m r r' : RenMap} {ids ids' : IdImg} {g g' : Bool} {cs : Chunks} {F : FarImg} {fs : Fars} {L Lp L' : LineRec}

/-- **The line `L` by places is `Lp`.** -/
def SameLine (m r : RenMap) (cap : Nat) (fs : Fars) : LineRec → LineRec → Prop
  | .name i a, .name p b => (Own fs.names i p ∨ cap ≤ p) ∧ nameIds r.names.word b = nameIds m.names.word a
  | .level i a, .level p b => (Own fs.levels i p ∨ cap ≤ p) ∧ levelIds r.names.word r.levels.word b = levelIds m.names.word m.levels.word a
  | .expr i a, .expr p b => (Own fs.exprs i p ∨ cap ≤ p) ∧ 
      exprIds r.names.word r.levels.word r.exprs.word (dropB b) = exprIds m.names.word m.levels.word m.exprs.word (dropB a)
  | .decl a, .decl b => declIds r.names.word r.exprs.word b = declIds m.names.word m.exprs.word a
  | .header, .header => True
  | _, _ => False

/-- The same record, but for a binder name. -/
def EqB : LineRec → LineRec → Prop
  | .expr i a, .expr j b => i = j ∧ dropB a = dropB b
  | a, b => a = b

theorem EqB.refl (L : LineRec) : EqB L L := by cases L <;> first | rfl | exact ⟨rfl, rfl⟩

/-- A table without a far number says nothing of the bounds. -/
theorem listOK_swap {N n : Nat} {U : List (Option ((Nat × Nat) × Nat))} {f f' : Nat → Far} (h : ListOK hm N U f n) (h0 : ∀ κ, (f κ).seen = []) (h1 : ∀ κ, (f' κ).seen = []) :
    ListOK hm N U f' n :=
  ⟨h.tab, h.cnt, fun s κ i v hs => absurd (h.sound s κ i v hs).1 (by rw [h0]; exact List.not_mem_nil), fun κ i hi => absurd hi (by rw [h1]; exact List.not_mem_nil)⟩

theorem turn_unseen (ids : IdImg) (κ : Nat) : (farAt (turnFars ids) κ).seen = [] := by
  unfold farAt turnFars
  split; · rfl
  split; · rfl
  split <;> rfl

theorem kinds {κ : Nat} (h1 : 1 ≤ κ) (h3 : κ ≤ 3) : κ = 1 ∨ κ = 2 ∨ κ = 3 := by omega

/-- With no gap the clause says of the line's own number that it is its own place. -/
theorem own_turn {f : Far} {i p n : Nat} (h : Own f i p) (hb : f = ⟨n + 1, []⟩) : p = i ∧ i ≤ n := by
  subst hb
  obtain ⟨h1, h2⟩ := h
  have : i < n + 1 := h1.resolve_right List.not_mem_nil
  exact ⟨by rw [h2, place_near this], by omega⟩

theorem farOK_of {m' : RenMap} {p' : PState} {img' : ConLecheX86.Prove.Store.StoreImg2} (h : FarOK m r ids g cs F fs) (hG : GapOK p' r' img' ids' g') (hcap : ids'.cap = ids.cap)
    (hp : PlacedMap fs m' r') (hg : g = true → g' = true) (hf : g = false → g' = false ∧ m' = r') : ∃ fs', FarOK m' r' ids' g' cs F fs' := by
  have hle : ∀ κ, 1 ≤ κ → κ ≤ 3 → cntAt ids' κ ≤ ids'.cap := fun κ h1 h3 => by
    rcases kinds h1 h3 with rfl | rfl | rfl
    · exact hG.nm.le
    · exact hG.lv.le
    · exact hG.ex.le
  cases g with
  | true =>
    have e := hg rfl; subst e
    exact ⟨fs, hp, (fun e => nomatch e), fun _ κ h1 h3 => by rw [hcap]; exact h.on rfl κ h1 h3, h.count, hle, hG.cap, by rw [hcap]; exact h.size, h.ent⟩
  | false =>
    obtain ⟨e, rfl⟩ := hf rfl; subst e
    obtain ⟨-, -, hfs⟩ := h.off rfl
    subst hfs
    obtain ⟨n1, c1⟩ := hG.nm.dense rfl
    obtain ⟨n2, c2⟩ := hG.lv.dense rfl
    obtain ⟨n3, c3⟩ := hG.ex.dense rfl
    have hn : ∀ κ, 1 ≤ κ → κ ≤ 3 → ∀ i, cntAt ids' κ ≤ i → (renAt m' κ).get i = none := fun κ h1 h3 i hi => by
      rcases kinds h1 h3 with rfl | rfl | rfl
      · show m'.names.get i = none; rw [n1]; exact ite_eq_right (by have : ids'.nn ≤ i := hi; omega)
      · show m'.levels.get i = none; rw [n2]; exact ite_eq_right (by have : ids'.nl ≤ i := hi; omega)
      · show m'.exprs.get i = none; rw [n3]; exact ite_eq_right (by have : ids'.ne ≤ i := hi; omega)
    refine ⟨turnFars ids', ⟨.start fun i hi => hn 1 (by omega) (by omega) i (Nat.le_of_succ_le hi), .start fun i hi => hn 2 (by omega) (by omega) i (Nat.le_of_succ_le hi),
      .start fun i hi => hn 3 (by omega) (by omega) i (Nat.le_of_succ_le hi)⟩, fun _ => ⟨rfl, hn, rfl⟩, (fun e => nomatch e), fun κ h1 h3 => ?_, hle, hG.cap, ?_, h.ent⟩
    · rw [turn_unseen, h.count κ h1 h3, turn_unseen]
    · obtain ⟨e, n, he, hl, hmk, hk, hr⟩ := h.size
      exact ⟨e, n, he, hl, hmk, listOK_swap hk (turn_unseen ids) (turn_unseen ids'), hr.imp_right fun ⟨a, b, _⟩ => ⟨a, b, fun e => nomatch e⟩⟩

/-- **A LINE APPLIED BY PLACES.** -/
theorem FarOK.line {p p' : PState} {img img' : ConLecheX86.Prove.Store.StoreImg2} (h : FarOK m r ids g cs F fs) (hG0 : GapOK p r img ids g) (hs : SameLine m r ids.cap fs L Lp)
    (hr : renLine r Lp = some (L', r')) (hG : GapOK p' r' img' ids' g') (hk : IdKeep ids ids') (hmk : MarkOK ids g g' Lp) :
    ∃ M m' fs', renLine m L = some (M, m') ∧ EqB M L' ∧ FarOK m' r' ids' g' cs F fs' := by
  have low : ∀ {A : Array Handle} {a : IdRen} {c : List (BitVec 32)} {n q : Nat}, KindOK A (a.bind q) c n ids'.cap g' → q < ids.cap := fun {A a c n q} hK => by
    have := (hK.bound q a.next (show (if q = q then some a.next else a.get q) = some a.next from ite_eq_left rfl)).1
    rw [hk.cap] at this; exact this
  cases L <;> cases Lp <;> try exact absurd hs (fun e => e)
  ·
    rename_i i a q b
    obtain ⟨ho, hb⟩ := hs
    have hr0 := hr
    simp only [renLine] at hr
    split at hr
    · rename_i hfree
      cases hr
      have ho := ho.resolve_right (Nat.not_le.mpr (low hG.nm))
      obtain ⟨m', h1, h2⟩ := renLine_name h.placed ho hb hr0
      obtain ⟨fs', h3⟩ := farOK_of h hG hk.cap h2 hmk.1 (fun e => by
        subst e
        obtain ⟨rfl, -, hfs⟩ := h.off rfl
        obtain ⟨rfl, hle⟩ := own_turn ho (by rw [hfs]; rfl)
        have hdue : q = ids.nn := Nat.le_antisymm hle (Nat.not_lt.mp fun hlt => by
          have := hG0.nm.below q hlt
          rw [(ConLecheX86.Link.Renum.free_iff.mp hfree).1] at this; exact absurd this (by decide))
        refine ⟨hmk.2 rfl hdue, ?_⟩
        simp only [renLine] at h1
        rw [ite_eq_left hfree] at h1
        exact (congrArg Prod.snd (Option.some.inj h1)).symm)
      exact ⟨_, m', fs', h1, .refl _, h3⟩
    · cases hr
  ·
    rename_i i a q b
    obtain ⟨ho, hb⟩ := hs
    have hr0 := hr
    simp only [renLine] at hr
    split at hr
    · rename_i hfree
      cases hr
      have ho := ho.resolve_right (Nat.not_le.mpr (low hG.lv))
      obtain ⟨m', h1, h2⟩ := renLine_level h.placed ho hb hr0
      obtain ⟨fs', h3⟩ := farOK_of h hG hk.cap h2 hmk.1 (fun e => by
        subst e
        obtain ⟨rfl, -, hfs⟩ := h.off rfl
        obtain ⟨rfl, hle⟩ := own_turn ho (by rw [hfs]; rfl)
        have hdue : q = ids.nl := Nat.le_antisymm hle (Nat.not_lt.mp fun hlt => by
          have := hG0.lv.below q hlt
          rw [(ConLecheX86.Link.Renum.free_iff.mp hfree).1] at this; exact absurd this (by decide))
        refine ⟨hmk.2 rfl hdue, ?_⟩
        simp only [renLine] at h1
        rw [ite_eq_left hfree] at h1
        exact (congrArg Prod.snd (Option.some.inj h1)).symm)
      exact ⟨_, m', fs', h1, .refl _, h3⟩
    · cases hr
  ·
    rename_i i a q b
    obtain ⟨ho, hb⟩ := hs
    have hr0 := hr
    simp only [renLine] at hr
    split at hr
    · rename_i hfree
      cases hr
      have ho := ho.resolve_right (Nat.not_le.mpr (low hG.ex))
      obtain ⟨c, c', j, m', h1, hc, hcc, h2⟩ := renLine_expr h.placed ho hb hr0
      obtain ⟨fs', h3⟩ := farOK_of h hG hk.cap h2 hmk.1 (fun e => by
        subst e
        obtain ⟨rfl, -, hfs⟩ := h.off rfl
        obtain ⟨rfl, hle⟩ := own_turn ho (by rw [hfs]; rfl)
        have hdue : q = ids.ne := Nat.le_antisymm hle (Nat.not_lt.mp fun hlt => by
          have := hG0.ex.below q hlt
          rw [(ConLecheX86.Link.Renum.free_iff.mp hfree).1] at this; exact absurd this (by decide))
        refine ⟨hmk.2 rfl hdue, ?_⟩
        simp only [renLine] at h1
        rw [ite_eq_left hfree] at h1
        exact (congrArg Prod.snd (Option.some.inj h1)).symm)
      cases hc; exact ⟨_, m', fs', h1, ⟨rfl, hcc⟩, h3⟩
    · cases hr
  ·
    obtain ⟨m', h1, h2⟩ := renLine_decl h.placed hs hr
    obtain ⟨fs', h3⟩ := farOK_of h hG hk.cap h2 hmk.1 (fun e => by
      subst e
      obtain ⟨rfl, -, -⟩ := h.off rfl
      refine ⟨hmk.2 rfl trivial, ?_⟩
      simp only [renLine] at h1 hr
      exact (congrArg Prod.snd (Option.some.inj h1)).symm.trans (congrArg Prod.snd (Option.some.inj hr)))
    exact ⟨_, m', fs', h1, .refl _, h3⟩
  ·
    simp only [renLine] at hr ⊢
    cases hr
    obtain ⟨fs', h3⟩ := farOK_of h hG hk.cap h.placed hmk.1 (fun e => by
      subst e
      exact ⟨hmk.2 rfl trivial, (h.off rfl).1⟩)
    exact ⟨_, m, fs', rfl, .refl _, h3⟩

end ConLecheX86.F2.Prove.F1.Gap
