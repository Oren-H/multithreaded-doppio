-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M6.PinsScan
public import ConLecheX86.M4a.NoStr

@[expose] public section

namespace ConLecheX86.Model.Pins

open ConLeche ConLecheX86.Model
open ConLecheX86.Link (noStrE)

/-- The entry is not a string literal. -/
def noStrEnt : PEnt → Bool
  | .lstr _ => false
  | _ => true

/-- No entry of the blob is a string literal. -/
def noStrBlob (bl : PBlob) : Bool := bl.ents.all noStrEnt

/-- No entry of any blob of the operation is a string literal. -/
def noStrOp (o : POp) : Bool := noStrBlob o.pin && o.proofs.all noStrBlob && o.typePins.all fun p => noStrBlob p.2

/-- No entry of any blob of the dump is a string literal. -/
def noStrDump (d : PDump) : Bool := d.ops.all noStrOp

theorem opt2_eq_some {α β γ : Type} {f : α → β → γ} {a : Option α} {b : Option β} {c : γ}
    (h : opt2 f a b = some c) : ∃ x y, a = some x ∧ b = some y ∧ f x y = c := by
  cases a <;> cases b <;> simp only [opt2, reduceCtorEq, Option.some.injEq] at h
  exact ⟨_, _, rfl, rfl, h⟩

theorem opt3_eq_some {α β γ δ : Type} {f : α → β → γ → δ} {a : Option α} {b : Option β} {c : Option γ} {d : δ}
    (h : opt3 f a b c = some d) : ∃ x y z, a = some x ∧ b = some y ∧ c = some z ∧ f x y z = d := by
  cases a <;> cases b <;> cases c <;> simp only [opt3, reduceCtorEq, Option.some.injEq] at h
  exact ⟨_, _, _, rfl, rfl, rfl, h⟩

theorem mem_of_mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r →
    ∀ y ∈ r, ∃ x ∈ l, f x = some y
  | [], r, h, y, hy => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact nomatch hy
  | a :: l, r, h, y, hy => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, r', hr', rfl⟩ := h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a, List.mem_cons_self, hb⟩
    · obtain ⟨x, hx, he⟩ := mem_of_mapM_some hr' y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, he⟩

/-- The terms among a table's values hold no string literal. -/
def TabNoStr (tab : Array PVal) : Prop := ∀ (i : Nat) (x : Expr), tab[i]? = some (PVal.e x) → noStrE x = true

theorem getE_noStr {tab : Array PVal} (ht : TabNoStr tab) {r : PRef} {x : Expr} (h : getE tab r = some x) :
    noStrE x = true := by
  cases r with
  | idx i =>
    simp only [getE] at h
    split at h
    · rename_i y hy
      simp only [Option.some.injEq] at h
      subst h; exact ht i _ hy
    · exact nomatch h
  | anon | lzero => exact nomatch h

theorem entE_noStr {tab : Array PVal} (ht : TabNoStr tab) {en : PEnt} (hn : noStrEnt en = true) {x : Expr}
    (h : entE tab en = some (.e x)) : noStrE x = true := by
  cases en with
  | lstr s => exact nomatch hn
  | ns | nn | ls | lp =>
    simp only [entE, Option.map_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h; exact nomatch h
  | lM | lI =>
    obtain ⟨_, _, -, -, h⟩ := opt2_eq_some h; exact nomatch h
  | b i | ln v =>
    simp only [entE, Option.some.injEq, PVal.e.injEq] at h
    subst h; rfl
  | f i ty =>
    simp only [entE, Option.map_eq_some_iff, PVal.e.injEq] at h
    obtain ⟨y, hy, rfl⟩ := h
    simp only [noStrE]; exact getE_noStr ht hy
  | s u =>
    simp only [entE, Option.map_eq_some_iff, PVal.e.injEq] at h
    obtain ⟨y, hy, rfl⟩ := h; rfl
  | c n us =>
    obtain ⟨_, _, -, -, h⟩ := opt2_eq_some h
    simp only [PVal.e.injEq] at h
    subst h; rfl
  | a f a | lam f a | fa f a =>
    obtain ⟨y, z, hy, hz, h⟩ := opt2_eq_some h
    simp only [PVal.e.injEq] at h
    subst h
    simp only [noStrE, getE_noStr ht hy, getE_noStr ht hz, Bool.and_self]
  | le ty v b =>
    obtain ⟨y, z, w, hy, hz, hw, h⟩ := opt3_eq_some h
    simp only [PVal.e.injEq] at h
    subst h
    simp only [noStrE, getE_noStr ht hy, getE_noStr ht hz, getE_noStr ht hw, Bool.and_self]
  | p sn i e =>
    obtain ⟨y, z, -, hz, h⟩ := opt2_eq_some h
    simp only [PVal.e.injEq] at h
    subst h
    simp only [noStrE]; exact getE_noStr ht hz

theorem tabE_noStr : ∀ {es : List PEnt} {tab tab' : Array PVal}, TabNoStr tab → es.all noStrEnt = true →
    tabE tab es = some tab' → TabNoStr tab'
  | [], _, _, ht, _, h => by
    simp only [tabE, Option.some.injEq] at h
    subst h; exact ht
  | en :: es, tab, tab', ht, hn, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hn
    simp only [tabE, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    refine tabE_noStr (fun i x hx => ?_) hn.2 h
    rw [Array.getElem?_push] at hx
    split at hx
    · simp only [Option.some.injEq] at hx
      subst hx; exact entE_noStr ht hn.1 hv
    · exact ht i x hx

/-- **The value of a blob without a string literal entry has no string literal.** -/
theorem blobE_noStr {bl : PBlob} (hn : noStrBlob bl = true) {x : Expr} (h : blobE bl = some x) :
    noStrE x = true := by
  simp only [blobE, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨tab, ht, hx⟩ := h
  exact getE_noStr (tabE_noStr (fun i x hx => by rw [Array.getElem?_empty] at hx; exact nomatch hx) hn ht) hx

/-- **The value of a dump without a string literal entry has no string literal.** -/
theorem setE_noStr {d : PDump} (hn : noStrDump d = true) {ps : NatOpPinSet} (h : setE d = some ps) :
    PinNoStr ps := by
  simp only [setE, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ops, hops, pins, hpins, proofs, hproofs, tps, htps, h⟩ := h
  have ho : ∀ o ∈ ops, noStrBlob o.pin = true ∧ (∀ b ∈ o.proofs, noStrBlob b = true) ∧
      ∀ p ∈ o.typePins, noStrBlob p.2 = true := by
    intro o hm
    obtain ⟨nm, -, hf⟩ := mem_of_mapM_some hops o hm
    have := List.all_eq_true.mp hn o (List.mem_of_find?_eq_some hf)
    simp only [noStrOp, Bool.and_eq_true, List.all_eq_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hP : ∀ e ∈ pins, noStrE e = true := by
    intro e he
    obtain ⟨o, hm, hb⟩ := mem_of_mapM_some hpins e he
    exact blobE_noStr (ho o hm).1 hb
  have hQ : ∀ e ∈ proofs.flatten, noStrE e = true := by
    intro e he
    obtain ⟨l, hl, he⟩ := List.mem_flatten.mp he
    obtain ⟨o, hm, hl⟩ := mem_of_mapM_some hproofs l hl
    obtain ⟨bl, hbl, hb⟩ := mem_of_mapM_some hl e he
    exact blobE_noStr ((ho o hm).2.1 bl hbl) hb
  have hT : ∀ q ∈ tps.flatten, noStrE q.2 = true := by
    intro q hq
    obtain ⟨l, hl, hq⟩ := List.mem_flatten.mp hq
    obtain ⟨o, hm, hl⟩ := mem_of_mapM_some htps l hl
    obtain ⟨p, hp, hb⟩ := mem_of_mapM_some hl q hq
    obtain ⟨n, x, -, hx, rfl⟩ := opt2_eq_some hb
    exact blobE_noStr ((ho o hm).2.2 p hp) hx
  unfold mkSet at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    intro e he
    unfold pinTerms at he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact hP e (List.mem_append_left [_] he)
      · refine hQ e ?_
        simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
      refine hT q ?_
      simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using hq
  · exact nomatch h

end ConLecheX86.Model.Pins
