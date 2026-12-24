import ConLecheX86.F2.Prove.F1.Gap.IdPack
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR1C16TB

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store
open ConLeche
open ConLeche.Frontend (LinePayload IdxKey LineRec NameRec LevelRec ExprRec)
open ConLecheX86.Prove.F1 (line bytesU decodeLineMember decodeLineMembers)
open ConLecheX86.Prove.F1.PgLine (keyAct keyCode natPl pairPl dlm_append_pj halves_pk)
open ConLecheX86.Prove.F1 (PgTables.keysW PgTables.keysAddr PgTables.keysW_length)
open ConLecheX86.F2.Prove.F1.Gap

namespace ConLecheX86.F2.Prove.F1.Gap.PgL

/-! ## The payload and the index -/

theorem samePl_absent {i : GIds} {p : LinePayload} (h : SamePl i p .absent) : p = .absent := by
  cases p <;> first | rfl | exact absurd h (fun e => e)

/-- **A payload key's value**: the text's member decodes, whatever the index, to a payload that is `pl'` by places. -/
theorem DecG.snoc {i : GIds} {kvs : List (String × ConLeche.Json)} {idx : Option (IdxKey × Nat)} {pl pl' plN : LinePayload} {k : String} {v : ConLeche.Json} (h : DecG i kvs idx pl)
    (hpl : pl = .absent) (hd : ∀ j, decodeLineMember k v j .absent = .ok (j, plN)) (hs : SamePl i plN pl') : DecG i (kvs ++ [(k, v)]) idx pl' := by
  obtain ⟨jN, pN, h1, h2, h3⟩ := h
  subst hpl
  cases samePl_absent h3
  exact ⟨jN, plN, by rw [dlm_append_pj, h1]; exact hd jN, h2, hs⟩

/-- What a cut keeps says that the line stands in the pieces of the image that the cut has. -/
theorem KeepG.has {V : Tables2} {cap : Nat} {pre : Array DeclH} [XHost] {x : RArgs V cap pre} {wi : GImg} (h : KeepG V cap pre x wi) : LineIn wi.ids.cs x.base x.L := by
  rw [h.2.1.cs]; exact h.2.2

/-! ## The record -/

theorem samePl_code {i : GIds} {p q : LinePayload} (h : SamePl i p q) : ConLecheX86.Prove.F1.PgLine.plCode q = ConLecheX86.Prove.F1.PgLine.plCode p := by
  have hn : ∀ (f : Nat → Nat) (a : NameRec), ConLecheX86.Prove.F1.PgLine.plCode (.name (nameIds f a)) = ConLecheX86.Prove.F1.PgLine.plCode (.name a) := fun f a => by cases a <;> rfl
  have hl : ∀ (f g : Nat → Nat) (a : LevelRec), ConLecheX86.Prove.F1.PgLine.plCode (.level (levelIds f g a)) = ConLecheX86.Prove.F1.PgLine.plCode (.level a) := fun f g a => by cases a <;> rfl
  have he : ∀ (f g k : Nat → Nat) (a : ExprRec), ConLecheX86.Prove.F1.PgLine.plCode (.expr (exprIds f g k (dropB a))) = ConLecheX86.Prove.F1.PgLine.plCode (.expr a) := fun f g k a => by cases a <;> rfl
  have hd : ∀ (f k : Nat → Nat) (a : ConLeche.Frontend.DeclRec), ConLecheX86.Prove.F1.PgLine.plCode (.decl (declIds f k a)) = ConLecheX86.Prove.F1.PgLine.plCode (.decl a) := fun f k a => by cases a <;> rfl
  cases p <;> cases q <;> first
    | rfl
    | exact absurd h (fun e => e)
    | exact (hn _ _).symm.trans ((congrArg (fun r => ConLecheX86.Prove.F1.PgLine.plCode (.name r)) h).trans (hn _ _))
    | exact (hl _ _ _).symm.trans ((congrArg (fun r => ConLecheX86.Prove.F1.PgLine.plCode (.level r)) h).trans (hl _ _ _))
    | exact (he _ _ _ _).symm.trans ((congrArg (fun r => ConLecheX86.Prove.F1.PgLine.plCode (.expr r)) h).trans (he _ _ _ _))
    | exact (hd _ _ _).symm.trans ((congrArg (fun r => ConLecheX86.Prove.F1.PgLine.plCode (.decl r)) h).trans (hd _ _ _))

theorem sameIdx_code {i : GIds} {a b : Option (IdxKey × Nat)} (h : SameIdx i a b) : ConLecheX86.Prove.F1.PgLine.idxCode b = ConLecheX86.Prove.F1.PgLine.idxCode a := by
  rcases a with _ | ⟨k, n⟩ <;> rcases b with _ | ⟨k', q⟩ <;> first
    | rfl
    | exact absurd h (fun e => e)
    | (obtain ⟨rfl, -⟩ := h; cases k <;> rfl)

/-- **The record by places**: the index key and the payload match, so the two records are one line (`SameLine`). -/
theorem sameLine_of {i : GIds} {jN j : Option (IdxKey × Nat)} {pN p : LinePayload} (h1 : SameIdx i jN j) (h2 : SamePl i pN p) (hne : ConLecheX86.Prove.F1.PgLine.plCode p ≠ 0)
    (hc : ConLecheX86.Prove.F1.PgLine.idxCode j = ConLecheX86.Prove.F1.PgLine.clsOf (ConLecheX86.Prove.F1.PgLine.plCode p)) :
    SameLine i.m i.r i.cap i.fs (ConLecheX86.Prove.F1.PgLine.recOf pN jN) (ConLecheX86.Prove.F1.PgLine.recOf p j) := by
  rcases jN with _ | ⟨k, n⟩ <;> rcases j with _ | ⟨k', q⟩ <;> try exact absurd h1 (fun e => e)
  · cases pN <;> cases p <;> first
      | exact absurd h2 (fun e => e)
      | exact absurd rfl hne
      | exact h2
      | (rename_i r; cases r <;> simp [ConLecheX86.Prove.F1.PgLine.idxCode, ConLecheX86.Prove.F1.PgLine.clsOf, ConLecheX86.Prove.F1.PgLine.plCode] at hc)
  · obtain ⟨rfl, ho⟩ := h1
    cases pN <;> cases p <;> cases k <;> first
      | exact absurd h2 (fun e => e)
      | exact absurd rfl hne
      | exact ⟨ho, h2⟩
      | (simp [ConLecheX86.Prove.F1.PgLine.idxCode, ConLecheX86.Prove.F1.PgLine.clsOf, ConLecheX86.Prove.F1.PgLine.plCode] at hc; done)
      | (rename_i r; cases r <;> simp [ConLecheX86.Prove.F1.PgLine.idxCode, ConLecheX86.Prove.F1.PgLine.clsOf, ConLecheX86.Prove.F1.PgLine.plCode] at hc)

/-- The line's text is the object of `kvs`, whose members are `idx` and `pl` by places, and the two match: the line's record, and that it is theirs. -/
theorem DecG.record {i : GIds} {kvs : List (String × ConLeche.Json)} {idx : Option (IdxKey × Nat)} {pl : LinePayload} {L : List (BitVec 8)} (h : DecG i kvs idx pl)
    (ht : ConLeche.Json.parseText (line L) = some (.obj kvs)) (hne : ConLecheX86.Prove.F1.PgLine.plCode pl ≠ 0)
    (hc : ConLecheX86.Prove.F1.PgLine.idxCode idx = ConLecheX86.Prove.F1.PgLine.clsOf (ConLecheX86.Prove.F1.PgLine.plCode pl)) :
    ∃ M, ConLeche.Frontend.lineRecord (line L) = some M ∧ SameLine i.m i.r i.cap i.fs M (ConLecheX86.Prove.F1.PgLine.recOf pl idx) := by
  obtain ⟨jN, pN, h1, h2, h3⟩ := h
  exact ⟨_, ConLecheX86.Prove.F1.PgLine.lineRecord_pj ht h1 (by rw [← samePl_code h3]; exact hne) (by rw [← samePl_code h3, ← sameIdx_code h2]; exact hc), sameLine_of h2 h3 hne hc⟩

/-! ## One number, two numbers -/

theorem kind_l : ∀ r ∈ List.range 27, keyAct r = 2 →
    (keyCode r = 7 ∧ keyKind r = 0) ∨ (keyCode r = 8 ∧ keyKind r = 2) ∨ (keyCode r = 3 ∧ keyKind r = 2) ∨ (keyCode r = 6 ∧ keyKind r = 1) := by decide +kernel

/-- **A value of one number**: by its place where the row's kind says that it is an id, else itself. -/
theorem SamePl.nat {i : GIds} {r v q : Nat} (hr : r < 27) (ha : keyAct r = 2) (h : SameNum i (keyKind r) v q) : SamePl i (natPl (keyCode r) v) (natPl (keyCode r) q) := by
  obtain ⟨h0, h1⟩ := h
  rcases kind_l r (List.mem_range.mpr hr) ha with ⟨hc, hk⟩ | ⟨hc, hk⟩ | ⟨hc, hk⟩ | ⟨hc, hk⟩ <;> rw [hk] at h0 h1 <;> rw [hc]
  · cases h0 rfl; exact rfl
  · exact congrArg ExprRec.sort (h1 (by decide)).word
  · exact congrArg LevelRec.succ (h1 (by decide)).word
  · exact congrArg LevelRec.param (h1 (by decide)).word

/-- **A value of two levels.** -/
theorem SamePl.pair {i : GIds} {r a b p q : Nat} (h1 : Stands i.m.levels i.r.levels a p) (h2 : Stands i.m.levels i.r.levels b q) :
    SamePl i (pairPl (keyCode r) a b) (pairPl (keyCode r) p q) := by
  unfold pairPl
  split
  · show LevelRec.max _ _ = LevelRec.max _ _; rw [h1.word, h2.word]
  · show LevelRec.imax _ _ = LevelRec.imax _ _; rw [h1.word, h2.word]

/-! ## The row's kind -/

variable [XHost]

/-- The load of the kind in a line key's row (`movl 28(%rbp)`, `rbp` the row's address). -/
theorem wpS_keykind {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {M F : SepProp} {r : Nat} (hr : r < 27)
    (hM : M ⊢ (PgTables.keysAddr ↦₆₄ᵣ* PgTables.keysW) ∗ F) {a : BitVec 64} (ha : a = PgTables.keysAddr + BitVec.ofNat 64 (32 * r))
    (h : X86WP.MemRd (Satisfies M) (a + 28#64) .W32 (BitVec.ofNat 32 (keyKind r)) → wpS pr Q E s (Satisfies M)) : wpS pr Q E s (Satisfies M) := by
  have hl := PgTables.keysW_length
  obtain ⟨-, a2⟩ := halves_pk (4 * r + 3) hM (by omega)
  have e : a + 28#64 = PgTables.keysAddr + BitVec.ofNat 64 (8 * (4 * r + 3) + 4) := by
    rw [ha, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [← e] at a2
  exact h a2

omit [XHost] in
/-- The kind is at most 2. -/
theorem keyKind_le {r : Nat} (hr : r < 27) (ha : keyAct r = 2) : keyKind r ≤ 2 := by
  rcases kind_l r (List.mem_range.mpr hr) ha with ⟨-, hk⟩ | ⟨-, hk⟩ | ⟨-, hk⟩ | ⟨-, hk⟩ <;> omega

end ConLecheX86.F2.Prove.F1.Gap.PgL
