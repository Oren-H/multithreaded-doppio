import ConLecheX86.Hand.PinTie.Defs

namespace ConLecheX86.Hand.PinTie

open ConLecheX86.Model.Pins

/-- An item of a cut dump: a line, or the entries of a run of entry lines. -/
abbrev It := List UInt8 ⊕ List PEnt

/-- The entries of a run of lines, each an entry line with a comma after it. -/
def entsL : Lines → Option (List PEnt)
  | [] => some []
  | l :: ls =>
    if l == lit "]}" then none
    else match rdEntryLine l with
      | some (e, true) => (entsL ls).map (e :: ·)
      | _ => none

/-! ## The scanner's functions on items -/

/-- `rdEntries` on items. -/
def rdEntriesT : List It → Option (List PEnt × List It)
  | [] => none
  | .inr es :: is => (rdEntriesT is).map fun (es', r) => (es ++ es', r)
  | .inl l :: is =>
    if l == lit "]}" then some ([], is)
    else match rdEntryLine l with
      | some (e, true) => (rdEntriesT is).map fun (es, r) => (e :: es, r)
      | some (e, false) =>
        match is with
        | .inl l' :: is' => if l' == lit "]}" then some ([e], is') else none
        | _ => none
      | none => none

/-- `rdBlob` on items. -/
def rdBlobT : List It → Option (PBlob × List It)
  | .inl l :: is => do
    let xs ← strip (lit "\x7b\"root\":") l
    let (r, xs) ← rdRef xs
    let xs ← strip (lit ",\"entries\":[") xs
    if xs.isEmpty then
      let (es, is) ← rdEntriesT is
      pure (⟨r, es⟩, is)
    else none
  | _ => none

/-- `rdProofs` on items. -/
def rdProofsT : Nat → List It → Option (List PBlob × List It)
  | 0, _ => none
  | n + 1, is => do
    let (b, is) ← rdBlobT is
    match is with
    | .inl l :: is' =>
      if l == lit "," then (rdProofsT n is').map fun (bs, r) => (b :: bs, r)
      else if l == lit "],\"typePins\":[" then some ([b], is')
      else none
    | _ => none

/-- `rdTypePins` on items. -/
def rdTypePinsT : Nat → List It → Option (List (String × PBlob) × List It)
  | n + 1, .inl l :: is => do
    let s ← rdStrLine "\x7b\"name\":" ",\"type\":" l
    let (b, is) ← rdBlobT is
    match is with
    | .inl l' :: is' =>
      if l' == lit "}," then (rdTypePinsT n is').map fun (ps, r) => ((s, b) :: ps, r)
      else if l' == lit "}" then
        match is' with
        | .inl l'' :: is'' => if l'' == lit "]" then some ([(s, b)], is'') else none
        | _ => none
      else none
    | _ => none
  | _, _ => none

/-- The proofs of an operation object, on items. -/
def opProofsT (fuel : Nat) : List It → Option (List PBlob × List It)
  | .inl l :: is' =>
    if l == lit ",\"proofs\":[" then
      match is' with
      | .inl l' :: is'' => if l' == lit "],\"typePins\":[" then some ([], is'') else rdProofsT fuel is'
      | _ => none
    else none
  | _ => none

/-- The type pins of an operation object, on items. -/
def opTypePinsT (fuel : Nat) : List It → Option (List (String × PBlob) × List It)
  | .inl l :: is' => if l == lit "]" then some ([], is') else rdTypePinsT fuel (.inl l :: is')
  | _ => none

/-- `rdOp` on items. -/
def rdOpT (fuel : Nat) : List It → Option (POp × List It)
  | .inl l0 :: .inl l1 :: .inl l2 :: .inl l3 :: .inl l4 :: is =>
    if l0 != lit "\x7b" then none
    else (rdStrLine "\"op\":" "," l1).bind fun op =>
      (rdStrLine "\"pinName\":" "," l2).bind fun _ =>
      (rdStrLine "\"proofsName\":" "," l3).bind fun _ =>
      if l4 != lit "\"pin\":" then none
      else (rdBlobT is).bind fun (pin, is) =>
        (opProofsT fuel is).bind fun (proofs, is) =>
        (opTypePinsT fuel is).bind fun (tps, is) => some (⟨op, pin, proofs, tps⟩, is)
  | _ => none

/-- `rdOps` on items. -/
def rdOpsT : Nat → List It → Option (List POp)
  | 0, _ => none
  | n + 1, is => do
    let (o, is) ← rdOpT (n + 1) is
    match is with
    | .inl l :: is' =>
      if l == lit "}," then (rdOpsT n is').map (o :: ·)
      else if l == lit "}" then
        match is' with
        | [.inl a, .inl b] => if a == lit "]" && b == lit "}" then some [o] else none
        | _ => none
      else none
    | _ => none

/-- `rdHeader` on items. -/
def rdHeaderT (tc : Option String) : List It → Option (Option String × List It)
  | .inl l :: is =>
    if l == lit "\"ops\":[" then some (tc, is)
    else
      match tc with
      | some _ => rdHeaderT tc is
      | none => rdHeaderT (rdStrLine "\"toolchain\":" "," l) is
  | _ => none

/-- The number of line items. -/
def nLn : List It → Nat
  | [] => 0
  | .inl _ :: is => nLn is + 1
  | .inr _ :: is => nLn is

/-- **The scanner on the items of a cut dump**, with fuel `N` where there are as many lines. -/
def scanIt (N : Nat) : List It → Option PDump
  | .inl l0 :: .inl l1 :: is =>
    if l0 != lit "\x7b" then none
    else if l1 != lit "\"format\":\"con-leche-natop-pins/4\"," then none
    else (rdHeaderT none is).bind fun (tc, is) => tc.bind fun tc =>
      if Nat.ble N (nLn is) then (rdOpsT N is).bind fun ops => some ⟨tc, ops⟩ else none
  | _ => none

/-! ## Items and lines -/

/-- The items read the lines. -/
inductive Rel : List It → Lines → Prop
  | nil : Rel [] []
  | ln {l : List UInt8} {is : List It} {ls : Lines} : Rel is ls → Rel (.inl l :: is) (l :: ls)
  | en {L : Lines} {es : List PEnt} {is : List It} {ls : Lines} : entsL L = some es → Rel is ls →
      Rel (.inr es :: is) (L ++ ls)

theorem Rel.cons_inv {l : List UInt8} {is : List It} {ls : Lines} (h : Rel (.inl l :: is) ls) :
    ∃ ls', ls = l :: ls' ∧ Rel is ls' := by
  cases h with
  | ln h => exact ⟨_, rfl, h⟩

theorem Rel.nLn_le {is : List It} {ls : Lines} (h : Rel is ls) : nLn is ≤ ls.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | ln _ ih => simp only [nLn, List.length_cons]; omega
  | en _ _ ih => simp only [nLn, List.length_append]; omega

theorem rdEntries_append : ∀ {L : Lines} {es : List PEnt} (ls : Lines), entsL L = some es →
    rdEntries (L ++ ls) = (rdEntries ls).map fun (es', r) => (es ++ es', r)
  | [], es, ls, h => by
    simp only [entsL, Option.some.injEq] at h
    subst h
    simp only [List.nil_append]
    cases rdEntries ls <;> rfl
  | l :: L, es, ls, h => by
    simp only [entsL] at h
    split at h
    · exact nomatch h
    · rename_i hl
      split at h
      · rename_i e he
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨es', h', rfl⟩ := h
        simp only [List.cons_append, rdEntries, he, rdEntries_append ls h', ite_eq_right hl]
        cases rdEntries ls <;> rfl
      · exact nomatch h

theorem rdEntriesT_ok : ∀ {is : List It} {ls : Lines} {v : List PEnt} {r : List It},
    rdEntriesT is = some (v, r) → Rel is ls → ∃ r', rdEntries ls = some (v, r') ∧ Rel r r'
  | [], _, _, _, h, _ => nomatch h
  | .inr es :: is, ls, v, r, h, hr => by
    cases hr with
    | en he hr =>
      simp only [rdEntriesT, Option.map_eq_some_iff] at h
      obtain ⟨⟨es', r₁⟩, h', heq⟩ := h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨r', h1, h2⟩ := rdEntriesT_ok h' hr
      exact ⟨r', by rw [rdEntries_append _ he, h1]; rfl, h2⟩
  | .inl l :: is, ls, v, r, h, hr => by
    replace hr := hr.cons_inv
    obtain ⟨ls, rfl, hr⟩ := hr
    simp only [rdEntriesT] at h
    simp only [rdEntries]
    split at h
    · rename_i hl
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨ls, by rw [ite_eq_left hl], hr⟩
    · rename_i hl
      rw [ite_eq_right hl]
      split at h
      · rename_i e he
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨es', r₁⟩, h', heq⟩ := h
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        obtain ⟨r', h1, h2⟩ := rdEntriesT_ok h' hr
        exact ⟨r', by simp only [he, h1]; rfl, h2⟩
      · rename_i e he
        split at h
        · replace hr := hr.cons_inv
          obtain ⟨ls, rfl, hr⟩ := hr
          split at h
          · rename_i hl'
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨ls, by simp only [he, ite_eq_left hl'], hr⟩
          · exact nomatch h
        · exact nomatch h
      · exact nomatch h

theorem rdBlobT_ok {is : List It} {ls : Lines} {v : PBlob} {r : List It} (h : rdBlobT is = some (v, r))
    (hr : Rel is ls) : ∃ r', rdBlob ls = some (v, r') ∧ Rel r r' := by
  unfold rdBlobT at h
  split at h
  · replace hr := hr.cons_inv
    obtain ⟨ls, rfl, hr⟩ := hr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨xs, h1, ⟨r0, ys⟩, h2, zs, h3, h⟩ := h
    split at h
    · rename_i hz
      simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨es, is'⟩, h4, rfl, rfl⟩ := h
      obtain ⟨r', h5, h6⟩ := rdEntriesT_ok h4 hr
      exact ⟨r', by simp only [rdBlob, h1, h2, h3, h5, Option.bind_eq_bind, Option.bind_some, ite_eq_left hz,
        Option.pure_def], h6⟩
    · exact nomatch h
  · exact nomatch h

theorem rdProofsT_ok : ∀ {n m : Nat} {is : List It} {ls : Lines} {v : List PBlob} {r : List It},
    rdProofsT n is = some (v, r) → Rel is ls → n ≤ m → ∃ r', rdProofs m ls = some (v, r') ∧ Rel r r'
  | 0, _, _, _, _, _, h, _, _ => nomatch h
  | n + 1, 0, _, _, _, _, _, _, hm => absurd hm (by omega)
  | n + 1, m + 1, is, ls, v, r, h, hr, hm => by
    simp only [rdProofsT, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨b, is₁⟩, h1, h⟩ := h
    obtain ⟨ls₁, h2, hr₁⟩ := rdBlobT_ok h1 hr
    split at h
    · rename_i hsp
      replace hsp : is₁ = _ := hsp
      subst hsp
      obtain ⟨ls₂, rfl, hr₂⟩ := hr₁.cons_inv
      split at h
      · rename_i hl
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨bs, r₁⟩, h3, rfl, rfl⟩ := h
        obtain ⟨r', h4, h5⟩ := rdProofsT_ok (m := m) h3 hr₂ (by omega)
        exact ⟨r', by simp only [rdProofs, h2, Option.bind_eq_bind, Option.bind_some, ite_eq_left hl, h4,
          Option.map_some], h5⟩
      · rename_i hl
        split at h
        · rename_i hl'
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨ls₂, by simp only [rdProofs, h2, Option.bind_eq_bind, Option.bind_some, ite_eq_right hl, ite_eq_left hl'],
            hr₂⟩
        · exact nomatch h
    · exact nomatch h

theorem rdTypePinsT_ok : ∀ {n m : Nat} {is : List It} {ls : Lines} {v : List (String × PBlob)} {r : List It},
    rdTypePinsT n is = some (v, r) → Rel is ls → n ≤ m → ∃ r', rdTypePins m ls = some (v, r') ∧ Rel r r'
  | 0, _, _, _, _, _, h, _, _ => by unfold rdTypePinsT at h; exact nomatch h
  | n + 1, 0, _, _, _, _, _, _, hm => absurd hm (by omega)
  | n + 1, m + 1, is, ls, v, r, h, hr, hm => by
    unfold rdTypePinsT at h
    split at h
    · rename_i n' l is₀ hn
      obtain rfl : n = n' := by omega
      replace hr := hr.cons_inv
      obtain ⟨ls, rfl, hr⟩ := hr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨s, h0, ⟨b, is₁⟩, h1, h⟩ := h
      obtain ⟨ls₁, h2, hr₁⟩ := rdBlobT_ok h1 hr
      split at h
      · rename_i hsp
        replace hsp : is₁ = _ := hsp
        subst hsp
        obtain ⟨ls₂, rfl, hr₂⟩ := hr₁.cons_inv
        split at h
        · rename_i hl
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨⟨bs, r₁⟩, h3, rfl, rfl⟩ := h
          obtain ⟨r', h4, h5⟩ := rdTypePinsT_ok (m := m) h3 hr₂ (by omega)
          exact ⟨r', by simp only [rdTypePins, h0, h2, Option.bind_eq_bind, Option.bind_some, ite_eq_left hl, h4,
            Option.map_some], h5⟩
        · rename_i hl
          split at h
          · rename_i hl'
            split at h
            · obtain ⟨ls₃, rfl, hr₃⟩ := hr₂.cons_inv
              split at h
              · rename_i hl''
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                exact ⟨ls₃, by simp only [rdTypePins, h0, h2, Option.bind_eq_bind, Option.bind_some, ite_eq_right hl,
                  ite_eq_left hl', ite_eq_left hl''], hr₃⟩
              · exact nomatch h
            · exact nomatch h
          · exact nomatch h
      · exact nomatch h
    · exact nomatch h

/-- The proofs of an operation object, on lines (the middle of `rdOp`). -/
def opProofs (fuel : Nat) (ls : Lines) : Option (List PBlob × Lines) :=
  match ls with
  | l :: ls' =>
    if l == lit ",\"proofs\":[" then
      match ls' with
      | l' :: ls'' => if l' == lit "],\"typePins\":[" then some ([], ls'') else rdProofs fuel ls'
      | [] => none
    else none
  | [] => none

/-- The type pins of an operation object, on lines (the end of `rdOp`). -/
def opTypePins (fuel : Nat) (ls : Lines) : Option (List (String × PBlob) × Lines) :=
  match ls with
  | l :: ls' => if l == lit "]" then some ([], ls') else rdTypePins fuel ls
  | [] => none

theorem opProofsT_ok {n m : Nat} {is : List It} {ls : Lines} {v : List PBlob} {r : List It}
    (h : opProofsT n is = some (v, r)) (hr : Rel is ls) (hm : n ≤ m) :
    ∃ r', opProofs m ls = some (v, r') ∧ Rel r r' := by
  unfold opProofsT at h
  split at h
  · replace hr := hr.cons_inv
    obtain ⟨ls, rfl, hr⟩ := hr
    split at h
    · rename_i hl
      split at h
      · split at h
        · rename_i hl'
          replace hr := hr.cons_inv
          obtain ⟨ls, rfl, hr⟩ := hr
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨ls, by simp only [opProofs, ite_eq_left hl, ite_eq_left hl'], hr⟩
        · rename_i hl'
          obtain ⟨r', h1, h2⟩ := rdProofsT_ok h hr hm
          replace hr := hr.cons_inv
          obtain ⟨ls, rfl, hr⟩ := hr
          exact ⟨r', by simp only [opProofs, ite_eq_left hl, ite_eq_right hl', h1], h2⟩
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

theorem opTypePinsT_ok {n m : Nat} {is : List It} {ls : Lines} {v : List (String × PBlob)} {r : List It}
    (h : opTypePinsT n is = some (v, r)) (hr : Rel is ls) (hm : n ≤ m) :
    ∃ r', opTypePins m ls = some (v, r') ∧ Rel r r' := by
  unfold opTypePinsT at h
  split at h
  · split at h
    · rename_i hl
      replace hr := hr.cons_inv
      obtain ⟨ls, rfl, hr⟩ := hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨ls, by simp only [opTypePins, ite_eq_left hl], hr⟩
    · rename_i hl
      obtain ⟨r', h1, h2⟩ := rdTypePinsT_ok h hr hm
      replace hr := hr.cons_inv
      obtain ⟨ls, rfl, hr⟩ := hr
      exact ⟨r', by simp only [opTypePins, ite_eq_right hl, h1], h2⟩
  · exact nomatch h

theorem rdOpT_ok {n m : Nat} {is : List It} {ls : Lines} {v : POp} {r : List It}
    (h : rdOpT n is = some (v, r)) (hr : Rel is ls) (hm : n ≤ m) : ∃ r', rdOp m ls = some (v, r') ∧ Rel r r' := by
  unfold rdOpT at h
  split at h
  · replace hr := hr.cons_inv
    obtain ⟨ls, rfl, hr⟩ := hr
    replace hr := hr.cons_inv
    obtain ⟨ls, rfl, hr⟩ := hr
    replace hr := hr.cons_inv
    obtain ⟨ls, rfl, hr⟩ := hr
    replace hr := hr.cons_inv
    obtain ⟨ls, rfl, hr⟩ := hr
    replace hr := hr.cons_inv
    obtain ⟨ls, rfl, hr⟩ := hr
    split at h
    · exact nomatch h
    rename_i hl0
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨op, h1, x2, h2, x3, h3, h⟩ := h
    split at h
    · exact nomatch h
    rename_i hl4
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨pin, is₁⟩, h4, ⟨proofs, is₂⟩, h5, ⟨tps, is₃⟩, h6, rfl, rfl⟩ := h
    obtain ⟨ls₁, g4, hr₁⟩ := rdBlobT_ok h4 hr
    obtain ⟨ls₂, g5, hr₂⟩ := opProofsT_ok h5 hr₁ hm
    obtain ⟨ls₃, g6, hr₃⟩ := opTypePinsT_ok h6 hr₂ hm
    refine ⟨ls₃, ?_, hr₃⟩
    simp only [rdOp, ite_eq_right hl0, h1, h2, h3, ite_eq_right hl4, g4, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]
    unfold opProofs at g5
    split at g5
    · split at g5
      · rename_i hp
        split at g5
        · split at g5
          · rename_i hp'
            simp only [Option.some.injEq, Prod.mk.injEq] at g5
            obtain ⟨rfl, rfl⟩ := g5
            simp only [ite_eq_left hp, ite_eq_left hp']
            unfold opTypePins at g6
            split at g6
            · split at g6
              · rename_i hq
                simp only [Option.some.injEq, Prod.mk.injEq] at g6
                obtain ⟨rfl, rfl⟩ := g6
                simp only [ite_eq_left hq]
              · rename_i hq
                simp only [ite_eq_right hq, g6, Option.bind_some]
            · exact nomatch g6
          · rename_i hp'
            simp only [ite_eq_left hp, ite_eq_right hp', g5, Option.bind_some]
            unfold opTypePins at g6
            split at g6
            · split at g6
              · rename_i hq
                simp only [Option.some.injEq, Prod.mk.injEq] at g6
                obtain ⟨rfl, rfl⟩ := g6
                simp only [ite_eq_left hq]
              · rename_i hq
                simp only [ite_eq_right hq, g6, Option.bind_some]
            · exact nomatch g6
        · exact nomatch g5
      · exact nomatch g5
    · exact nomatch g5
  · exact nomatch h

theorem rdOpsT_ok : ∀ {n m : Nat} {is : List It} {ls : Lines} {v : List POp},
    rdOpsT n is = some v → Rel is ls → n ≤ m → rdOps m ls = some v
  | 0, _, _, _, _, h, _, _ => nomatch h
  | n + 1, 0, _, _, _, _, _, hm => absurd hm (by omega)
  | n + 1, m + 1, is, ls, v, h, hr, hm => by
    simp only [rdOpsT, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨o, is₁⟩, h1, h⟩ := h
    obtain ⟨ls₁, h2, hr₁⟩ := rdOpT_ok h1 hr hm
    split at h
    · rename_i hsp
      replace hsp : is₁ = _ := hsp
      subst hsp
      obtain ⟨ls₂, rfl, hr₂⟩ := hr₁.cons_inv
      split at h
      · rename_i hl
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨os, h3, rfl⟩ := h
        have h4 := rdOpsT_ok (m := m) h3 hr₂ (by omega)
        simp only [rdOps, h2, Option.bind_eq_bind, Option.bind_some, ite_eq_left hl, h4, Option.map_some]
      · rename_i hl
        split at h
        · rename_i hl'
          split at h
          · rename_i a b
            obtain ⟨ls₃, rfl, hr₃⟩ := hr₂.cons_inv
            obtain ⟨ls₄, rfl, hr₄⟩ := hr₃.cons_inv
            cases hr₄
            split at h
            · rename_i hab
              simp only [Bool.and_eq_true, beq_iff_eq] at hab
              have hab' : ([a, b] == [lit "]", lit "}"]) = true := by rw [hab.1, hab.2]; exact beq_self_eq_true _
              simp only [rdOps, h2, Option.bind_eq_bind, Option.bind_some, ite_eq_right hl, ite_eq_left hl', ite_eq_left hab', h]
            · exact nomatch h
          · exact nomatch h
        · exact nomatch h
    · exact nomatch h

theorem rdHeaderT_ok : ∀ {is : List It} {tc : Option String} {ls : Lines} {v : Option String} {r : List It},
    rdHeaderT tc is = some (v, r) → Rel is ls → ∃ r', rdHeader tc ls = some (v, r') ∧ Rel r r'
  | [], _, _, _, _, h, _ => by unfold rdHeaderT at h; exact nomatch h
  | .inr _ :: _, _, _, _, _, h, _ => by unfold rdHeaderT at h; exact nomatch h
  | .inl l :: is, tc, ls, v, r, h, hr => by
    replace hr := hr.cons_inv
    obtain ⟨ls, rfl, hr⟩ := hr
    simp only [rdHeaderT] at h
    simp only [rdHeader]
    split at h
    · rename_i hl
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨ls, by rw [ite_eq_left hl], hr⟩
    · rename_i hl
      rw [ite_eq_right hl]
      cases tc with
      | some s => exact rdHeaderT_ok h hr
      | none => exact rdHeaderT_ok h hr

/-! ## The pieces -/

/-- A piece of a dump: its bytes, and the lines or the entries they are. -/
inductive Tok where
  | lns (b : List UInt8) (ls : Lines)
  | ents (b : List UInt8) (es : List PEnt)

/-- The bytes of the pieces. -/
def bytesOf : List Tok → List UInt8
  | [] => []
  | .lns b _ :: ts => b ++ bytesOf ts
  | .ents b _ :: ts => b ++ bytesOf ts

/-- The items of the pieces. -/
def itemsOf : List Tok → List It
  | [] => []
  | .lns _ ls :: ts => ls.map .inl ++ itemsOf ts
  | .ents _ es :: ts => .inr es :: itemsOf ts

/-- The entries of a run of entry lines, from its bytes. -/
def chunkL (b : List UInt8) : Option (List PEnt) := (splitLines b).bind entsL

/-- Every piece's reading is right. -/
def TokOK : List Tok → Prop
  | [] => True
  | .lns b ls :: ts => splitLines b = some ls ∧ TokOK ts
  | .ents b es :: ts => chunkL b = some es ∧ TokOK ts

theorem go_acc : ∀ (b : List UInt8) (acc : Lines) (cur : List UInt8),
    splitLines.go acc cur b = (splitLines.go [] cur b).map (acc.reverse ++ ·)
  | [], acc, cur => by
    simp only [splitLines.go]
    split <;> simp
  | x :: xs, acc, cur => by
    simp only [splitLines.go]
    split
    · rw [go_acc xs (cur.reverse :: acc) [], go_acc xs [cur.reverse] []]
      cases splitLines.go [] [] xs <;> simp
    · exact go_acc xs acc (x :: cur)

theorem go_append (b : List UInt8) : ∀ (a : List UInt8) (cur : List UInt8) {La : Lines},
    splitLines.go [] cur a = some La →
    splitLines.go [] cur (a ++ b) = (splitLines.go [] [] b).map (La ++ ·)
  | [], cur, La, h => by
    simp only [splitLines.go] at h
    split at h
    · rename_i hc
      simp only [List.reverse_nil, Option.some.injEq] at h
      subst h
      rw [List.isEmpty_iff.mp hc]
      cases hb : splitLines.go [] [] b <;> simp [hb]
    · exact nomatch h
  | x :: xs, cur, La, h => by
    simp only [splitLines.go, List.cons_append] at h ⊢
    split at h
    · rename_i hx
      rw [ite_eq_left hx]
      rw [go_acc] at h ⊢
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨L', h', rfl⟩ := h
      rw [go_append b xs [] h']
      cases splitLines.go [] [] b <;> simp
    · rename_i hx
      rw [ite_eq_right hx]
      exact go_append b xs (x :: cur) h

theorem splitLines_append {a b : List UInt8} {La Lb : Lines} (ha : splitLines a = some La)
    (hb : splitLines b = some Lb) : splitLines (a ++ b) = some (La ++ Lb) := by
  unfold splitLines at ha hb ⊢
  rw [go_append b a [] ha, hb]; rfl

theorem Rel.lines : ∀ (ls : Lines) {is : List It} {L : Lines}, Rel is L → Rel (ls.map .inl ++ is) (ls ++ L)
  | [], _, _, h => h
  | _ :: ls, _, _, h => .ln (Rel.lines ls h)

theorem lines_of_toks : ∀ {ts : List Tok}, TokOK ts → ∃ L, splitLines (bytesOf ts) = some L ∧ Rel (itemsOf ts) L
  | [], _ => ⟨[], rfl, .nil⟩
  | .lns b ls :: ts, h => by
    obtain ⟨L, h1, h2⟩ := lines_of_toks h.2
    exact ⟨ls ++ L, splitLines_append h.1 h1, h2.lines ls⟩
  | .ents b es :: ts, h => by
    obtain ⟨L, h1, h2⟩ := lines_of_toks h.2
    obtain ⟨Lb, h3, h4⟩ := Option.bind_eq_some_iff.mp h.1
    exact ⟨Lb ++ L, splitLines_append h3 h1, .en h4 h2⟩

/-- **The scanner's value on a dump, from its pieces.** -/
theorem scan_of_toks {N : Nat} {ts : List Tok} {d : PDump} (hok : TokOK ts) (h : scanIt N (itemsOf ts) = some d) :
    scanDumpL (bytesOf ts) = some d := by
  obtain ⟨L, h1, hr⟩ := lines_of_toks hok
  unfold scanIt at h
  split at h
  · rename_i l0 l1 is hi
    rw [hi] at hr
    replace hr := hr.cons_inv
    obtain ⟨ls, rfl, hr⟩ := hr
    replace hr := hr.cons_inv
    obtain ⟨ls, rfl, hr⟩ := hr
    split at h
    · exact nomatch h
    rename_i hl0
    split at h
    · exact nomatch h
    rename_i hl1
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨tc, is₁⟩, h2, tc', rfl, h⟩ := h
    obtain ⟨ls₁, h3, hr₁⟩ := rdHeaderT_ok h2 hr
    split at h
    · rename_i hN
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ops, h4, rfl⟩ := h
      have h5 := rdOpsT_ok (m := ls₁.length + 1) h4 hr₁ (by
        have h6 := hr₁.nLn_le
        have h7 : N ≤ nLn is₁ := Nat.le_of_ble_eq_true hN
        omega)
      simp only [scanDumpL, h1, Option.bind_eq_bind, Option.bind_some, ite_eq_right hl0, ite_eq_right hl1, h3, h5,
        Option.pure_def]
    · exact nomatch h
  · exact nomatch h

end ConLecheX86.Hand.PinTie
