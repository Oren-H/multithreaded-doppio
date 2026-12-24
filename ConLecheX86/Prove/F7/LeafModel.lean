-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.M3a.Spine
import ConLecheX86.M1.LinkHC
import ConLecheX86.Prove.Kept.ResWalkLemmas
import ConLecheX86.Prove.Walk.Memo

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Walk

set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F7.IotaB.Leaf

/-! ## The leaves as handles -/

/-- **The fvar leaves of `h`, as node handles**: `fvarLeavesS`'s recursion, returning the fvar node itself (then
the leaves of its annotation) where `fvarLeavesS` returns its pair. -/
def Lf (st : Store) (h : Handle) : List Handle :=
  if !st.hasFV h then [] else
  match st.viewE? h with
  | some (.fvar _ ty) => if hc : ty < h then h :: Lf st ty else []
  | some (.app f a) => if hc : f < h ∧ a < h then Lf st f ++ Lf st a else []
  | some (.lam ty b) => if hc : ty < h ∧ b < h then Lf st ty ++ Lf st b else []
  | some (.forallE ty b) => if hc : ty < h ∧ b < h then Lf st ty ++ Lf st b else []
  | some (.letE ty v b) =>
    if hc : ty < h ∧ v < h ∧ b < h then Lf st ty ++ Lf st v ++ Lf st b else []
  | some (.proj _ _ e) => if hc : e < h then Lf st e else []
  | _ => []
termination_by h
decreasing_by all_goals first | exact hc | exact hc.1 | exact hc.2.1 | exact hc.2.2 | exact hc.2

/-- The pair `(index, annotation)` of an fvar node. -/
def pairOf (st : Store) (l : Handle) : Nat × Handle :=
  match st.viewE? l with
  | some (.fvar i ty) => (i, ty)
  | _ => (0, 0)

theorem Lf_nofv {st : Store} {h : Handle} (hf : st.hasFV h = false) : Lf st h = [] := by
  rw [Lf]; simp [hf]

theorem Lf_fvar_eq {st : Store} {h : Handle} {i ty : Nat} (hf : st.hasFV h = true)
    (hv : st.viewE? h = some (.fvar i ty)) (hc : ty < h) : Lf st h = h :: Lf st ty := by
  rw [Lf]; simp [hf, hv, hc]

theorem Lf_bin_eq {st : Store} {h : Handle} {v : NodeE} {f a : Handle} (hf : st.hasFV h = true)
    (hv : st.viewE? h = some v) (hb : ConLecheX86.Prove.Kept.Fresh.Bin v f a) (h1 : f < h) (h2 : a < h) :
    Lf st h = Lf st f ++ Lf st a := by
  rcases hb with rfl | rfl | rfl <;> (rw [Lf]; simp [hf, hv, h1, h2])

theorem Lf_let_eq {st : Store} {h ty w b : Handle} (hf : st.hasFV h = true)
    (hv : st.viewE? h = some (.letE ty w b)) (h1 : ty < h) (h2 : w < h) (h3 : b < h) :
    Lf st h = Lf st ty ++ Lf st w ++ Lf st b := by
  rw [Lf]; simp [hf, hv, h1, h2, h3]

theorem Lf_proj_eq {st : Store} {h sn : Handle} {i : Nat} {e : Handle} (hf : st.hasFV h = true)
    (hv : st.viewE? h = some (.proj sn i e)) (h1 : e < h) : Lf st h = Lf st e := by
  rw [Lf]; simp [hf, hv, h1]

/-- Any other node (bvar, sort, const, literal) has no leaves. -/
theorem Lf_other {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (h2 : ∀ i ty, v ≠ .fvar i ty) (h5 : ∀ f a, v ≠ .app f a) (h6 : ∀ f a, v ≠ .lam f a)
    (h7 : ∀ f a, v ≠ .forallE f a) (h8 : ∀ t w b, v ≠ .letE t w b) (h11 : ∀ sn i e, v ≠ .proj sn i e) :
    Lf st h = [] := by
  rw [Lf]
  cases v with
  | fvar i ty => exact absurd rfl (h2 i ty)
  | app f a => exact absurd rfl (h5 f a)
  | lam f a => exact absurd rfl (h6 f a)
  | forallE f a => exact absurd rfl (h7 f a)
  | letE t w b => exact absurd rfl (h8 t w b)
  | proj sn i e => exact absurd rfl (h11 sn i e)
  | _ => simp [hv]

/-- **Every leaf is an fvar node.** -/
theorem Lf_fvar (st : Store) : ∀ (h l : Handle), l ∈ Lf st h → ∃ i ty, st.viewE? l = some (.fvar i ty) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro l hl
    rw [Lf] at hl
    by_cases hf : st.hasFV h = true
    · simp only [hf, Bool.not_true, Bool.false_eq_true, ite_false] at hl
      cases hv : st.viewE? h with
      | none => rw [hv] at hl; simp at hl
      | some v =>
        rw [hv] at hl
        cases v with
        | fvar i ty =>
          simp only at hl
          split at hl
          · rename_i hc
            rcases List.mem_cons.mp hl with rfl | hl
            · exact ⟨i, ty, hv⟩
            · exact ih ty hc l hl
          · simp at hl
        | app f a =>
          simp only at hl; split at hl
          · rename_i hc
            rcases List.mem_append.mp hl with hl | hl
            · exact ih f hc.1 l hl
            · exact ih a hc.2 l hl
          · simp at hl
        | lam f a =>
          simp only at hl; split at hl
          · rename_i hc
            rcases List.mem_append.mp hl with hl | hl
            · exact ih f hc.1 l hl
            · exact ih a hc.2 l hl
          · simp at hl
        | forallE f a =>
          simp only at hl; split at hl
          · rename_i hc
            rcases List.mem_append.mp hl with hl | hl
            · exact ih f hc.1 l hl
            · exact ih a hc.2 l hl
          · simp at hl
        | letE t w b =>
          simp only at hl; split at hl
          · rename_i hc
            rcases List.mem_append.mp hl with hl | hl
            · rcases List.mem_append.mp hl with hl | hl
              · exact ih t hc.1 l hl
              · exact ih w hc.2.1 l hl
            · exact ih b hc.2.2 l hl
          · simp at hl
        | proj sn i e =>
          simp only at hl; split at hl
          · rename_i hc; exact ih e hc l hl
          · simp at hl
        | _ => simp at hl
    · simp [show st.hasFV h = false by simpa using hf] at hl

/-- **The model's pair list is the handle list's pairs**, for a decoded handle. -/
theorem fvarLeavesS_eq (st : Store) : ∀ (h : Handle), (st.decodeE h).isSome = true →
    fvarLeavesS st h = some ((Lf st h).map (pairOf st)) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro hd
    by_cases hf : st.hasFV h = true
    · obtain ⟨v, hv⟩ := ConLecheX86.Prove.Kept.Fresh.viewE_of_decodeE hd
      rw [fvarLeavesS, Lf]
      simp only [hf, Bool.not_true, Bool.false_eq_true, ite_false, hv]
      cases v with
      | fvar i ty =>
        obtain ⟨h1, d1⟩ := ConLecheX86.Prove.Kept.Fresh.dec_fvar hv hd
        simp only [h1, dite_true, ih ty h1 d1, Option.map_some, List.map_cons]
        simp [pairOf, hv]
      | app f a =>
        obtain ⟨h1, h2, d1, d2⟩ := ConLecheX86.Prove.Kept.Fresh.dec_bin hv (Or.inl rfl) hd
        simp [h1, h2, ih f h1 d1, ih a h2 d2, opt2]
      | lam f a =>
        obtain ⟨h1, h2, d1, d2⟩ := ConLecheX86.Prove.Kept.Fresh.dec_bin hv (Or.inr (Or.inl rfl)) hd
        simp [h1, h2, ih f h1 d1, ih a h2 d2, opt2]
      | forallE f a =>
        obtain ⟨h1, h2, d1, d2⟩ := ConLecheX86.Prove.Kept.Fresh.dec_bin hv (Or.inr (Or.inr rfl)) hd
        simp [h1, h2, ih f h1 d1, ih a h2 d2, opt2]
      | letE t w b =>
        obtain ⟨h1, h2, h3, d1, d2, d3⟩ := ConLecheX86.Prove.Kept.Fresh.dec_let hv hd
        simp [h1, h2, h3, ih t h1 d1, ih w h2 d2, ih b h3 d3, opt3]
      | proj sn i e =>
        obtain ⟨h1, -, -, d1⟩ := ConLecheX86.Prove.Kept.Fresh.dec_proj hv hd
        simp [h1, ih e h1 d1]
      | bvar _ => rfl
      | sort _ => rfl
      | const _ _ => rfl
      | natLit _ => rfl
      | strLit _ => rfl
    · have hf' : st.hasFV h = false := by simpa using hf
      rw [fvarLeavesS, Lf]
      simp [hf']

/-- Membership by pair is membership by handle, on lists of fvar nodes (hash-consing: `viewE_inj`). -/
theorem mem_pairs_iff {st : Store} (hwf : st.WF) {L : List Handle}
    (hL : ∀ l ∈ L, ∃ i ty, st.viewE? l = some (.fvar i ty)) {l : Handle} {i ty : Nat}
    (hl : st.viewE? l = some (.fvar i ty)) : pairOf st l ∈ L.map (pairOf st) ↔ l ∈ L := by
  constructor
  · intro hm
    obtain ⟨l', hl', he⟩ := List.mem_map.mp hm
    obtain ⟨i', ty', hv'⟩ := hL l' hl'
    have hp : pairOf st l' = (i', ty') := by simp [pairOf, hv']
    have hp2 : pairOf st l = (i, ty) := by simp [pairOf, hl]
    rw [hp, hp2] at he
    cases he
    rw [← ConLecheX86.Link.viewE_inj hwf hv' hl]
    exact hl'
  · intro hm
    exact List.mem_map_of_mem hm

/-- **`leafGuardS` is the subset test on the handle leaves**, for decoded `fab`, `base` of a well-formed store. -/
theorem leafGuardS_eq {st : Store} (hwf : st.WF) {fab base : Handle} (hf : (st.decodeE fab).isSome = true)
    (hb : (st.decodeE base).isSome = true) :
    leafGuardS st fab base = some (decide (∀ l ∈ Lf st fab, l ∈ Lf st base)) := by
  unfold leafGuardS
  by_cases hfv : st.hasFV fab = true
  · simp only [hfv, Bool.not_true, Bool.false_eq_true, ite_false, fvarLeavesS_eq st base hb,
      fvarLeavesS_eq st fab hf, Option.some.injEq]
    rw [List.all_map]
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, decide_eq_true_iff]
    apply forall_congr'
    intro l
    apply imp_congr_right
    intro hl
    obtain ⟨i, ty, hv⟩ := Lf_fvar st fab l hl
    simp only [Function.comp, List.contains_iff_mem]
    exact mem_pairs_iff hwf (Lf_fvar st base) hv
  · have hfv' : st.hasFV fab = false := by simpa using hfv
    simp [hfv', Lf_nofv hfv']

/-! ## The state block as a value -/

structure Blk where
  F : List (BitVec 32)
  c : Nat

/-- The leaves `F[0..c)`. -/
def Blk.cs (b : Blk) : List Handle := (b.F.take b.c).map BitVec.toNat

/-- **The leaves `L` are handled** in the block `b`: mode 0 (collect): every one is collected, or it is among the leaves `A` that are known already; mode 1 (mark):
none of them is missing. -/
def Done (A : List Handle) : Bool → Blk → List Handle → Prop
  | false, b, L => ∀ l ∈ L, l ∈ b.cs ∨ l ∈ A
  | true, b, L => ∀ l ∈ L, l ∉ b.cs

/-- The block's invariant: 1024 cells, `c ≤ 1024`, no repeat among the first `c`. -/
def BlkOK (_m : Bool) (b : Blk) : Prop :=
  b.F.length = 1024 ∧ b.c ≤ 1024 ∧ b.cs.Nodup

/-- **The block only gained leaves of `L`**: mode 0: the collected set grew by elements of `L`; mode 1: the
missing set lost elements of `L`. -/
def Grows : Bool → Blk → Blk → List Handle → Prop
  | false, b, b', L => (∀ l ∈ b.cs, l ∈ b'.cs) ∧ (∀ l ∈ b'.cs, l ∈ b.cs ∨ l ∈ L)
  | true, b, b', L => (∀ l ∈ b'.cs, l ∈ b.cs) ∧ (∀ l ∈ b.cs, l ∈ b'.cs ∨ l ∈ L)

theorem Done.mono {A : List Handle} {m : Bool} {b b' : Blk} {L L0 : List Handle} (hg : Grows m b b' L) (hd : Done A m b L0) :
    Done A m b' L0 := by
  cases m
  · exact fun l hl => (hd l hl).imp_left (hg.1 l)
  · exact fun l hl hc => hd l hl (hg.1 l hc)

/-- **Nothing is missing**: then the leaves of every node are handled, whatever the walk has seen. The marking walk may end there. -/
theorem Done.all {A : List Handle} {b : Blk} (h : b.c = 0) (L : List Handle) : Done A true b L := by
  intro l _ hc
  exact absurd hc (by simp [Blk.cs, h])

theorem Done.nil {A : List Handle} (m : Bool) (b : Blk) : Done A m b [] := by
  cases m <;> simp [Done]

theorem Done.append {A : List Handle} {m : Bool} {b : Blk} {L1 L2 : List Handle} (h1 : Done A m b L1) (h2 : Done A m b L2) :
    Done A m b (L1 ++ L2) := by
  cases m
  · intro l hl; rcases List.mem_append.mp hl with hl | hl; exact h1 l hl; exact h2 l hl
  · intro l hl; rcases List.mem_append.mp hl with hl | hl; exact h1 l hl; exact h2 l hl

theorem Done.cons {A : List Handle} {m : Bool} {b : Blk} {l : Handle} {L : List Handle} (h1 : Done A m b [l]) (h2 : Done A m b L) :
    Done A m b (l :: L) := by
  have := Done.append h1 h2
  simpa using this

theorem Grows.refl (m : Bool) (b : Blk) (L : List Handle) : Grows m b b L := by
  cases m <;> exact ⟨fun _ h => h, fun _ h => Or.inl h⟩

theorem Grows.monoL {m : Bool} {b b' : Blk} {L L' : List Handle} (hg : Grows m b b' L)
    (hL : ∀ l ∈ L, l ∈ L') : Grows m b b' L' := by
  cases m
  · exact ⟨hg.1, fun l h => (hg.2 l h).imp_right (hL l)⟩
  · exact ⟨hg.1, fun l h => (hg.2 l h).imp_right (hL l)⟩

theorem Grows.trans {m : Bool} {b b1 b2 : Blk} {L : List Handle} (h1 : Grows m b b1 L) (h2 : Grows m b1 b2 L) :
    Grows m b b2 L := by
  cases m
  · refine ⟨fun l h => h2.1 l (h1.1 l h), fun l h => ?_⟩
    rcases h2.2 l h with h | h
    · exact h1.2 l h
    · exact Or.inr h
  · refine ⟨fun l h => h1.1 l (h2.1 l h), fun l h => ?_⟩
    rcases h1.2 l h with h | h
    · exact h2.2 l h
    · exact Or.inr h

/-! ## The leaf steps -/

theorem cs_mem_iff {b : Blk} (hlen : b.F.length = 1024) (hc : b.c ≤ 1024) {l : Handle} :
    l ∈ b.cs ↔ ∃ j, j < b.c ∧ (b.F.getD j 0#32).toNat = l := by
  unfold Blk.cs
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx
    simp only [List.length_take] at hj
    refine ⟨j, by omega, ?_⟩
    rw [List.getElem_take] at hjx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, hjx]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨b.F.getD j 0#32, ?_, rfl⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have : j < (b.F.take b.c).length := by simp; omega
    have h2 := List.getElem_mem this
    rwa [List.getElem_take] at h2

/-- Mode 0, the scan found `e` at `j < c`: nothing changes, `e` is collected. -/
theorem step0_found {A : List Handle} {b : Blk} (hok : BlkOK false b) {e j : Nat} (hj : j < b.c)
    (he : (b.F.getD j 0#32).toNat = e) : Done A false b [e] := by
  intro l hl
  simp only [List.mem_singleton] at hl
  subst hl
  exact Or.inl ((cs_mem_iff hok.1 hok.2.1).mpr ⟨j, hj, he⟩)

/-- Mode 0, `e` not among `F[0..c)` and `c < 1024`: `e` appended. -/
theorem step0_append {A : List Handle} {b : Blk} (hok : BlkOK false b) {e : Nat} (he32 : e < 2 ^ 32)
    (hne : ∀ j, j < b.c → (b.F.getD j 0#32).toNat ≠ e) (hc : b.c < 1024) :
    let b' : Blk := { F := b.F.set b.c (BitVec.ofNat 32 e), c := b.c + 1 }
    BlkOK false b' ∧ Grows false b b' [e] ∧ Done A false b' [e] := by
  intro b'
  obtain ⟨hlen, hc1, hnd⟩ := hok
  have hlen' : b'.F.length = 1024 := by simp [b', hlen]
  have hcs : b'.cs = b.cs ++ [e] := by
    simp only [Blk.cs, b']
    rw [List.take_succ]
    have hl : b.c < (b.F.set b.c (BitVec.ofNat 32 e)).length := by simp; omega
    rw [List.getElem?_eq_getElem hl, List.getElem_set_self]
    have : (b.F.set b.c (BitVec.ofNat 32 e)).take b.c = b.F.take b.c := by
      apply List.ext_getElem (by simp)
      intro n h1 h2
      simp only [List.length_take, List.length_set] at h1
      simp only [List.getElem_take, List.getElem_set]
      split <;> first | omega | rfl
    rw [this]
    simp [Nat.mod_eq_of_lt he32]
  have hnot : e ∉ b.cs := by
    intro hm
    obtain ⟨j, hj, hje⟩ := (cs_mem_iff hlen hc1).mp hm
    exact hne j hj hje
  refine ⟨⟨hlen', by simp [b']; omega, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hcs, List.nodup_append]
    refine ⟨hnd, by simp, ?_⟩
    intro a ha x hx
    simp only [List.mem_singleton] at hx
    subst hx
    intro hae; subst hae; exact hnot ha
  · intro l hl; rw [hcs]; exact List.mem_append_left _ hl
  · intro l hl
    rw [hcs] at hl
    rcases List.mem_append.mp hl with h | h
    · exact Or.inl h
    · exact Or.inr h
  · intro l hl
    simp only [List.mem_singleton] at hl
    subst hl
    exact Or.inl (by rw [hcs]; simp)

/-- The first `c` cells are without repeats exactly when different places hold different leaves. -/
theorem cs_nodup_iff {b : Blk} (hlen : b.F.length = 1024) (hc : b.c ≤ 1024) :
    b.cs.Nodup ↔ ∀ i j, i < b.c → j < b.c → i < j → (b.F.getD i 0#32).toNat ≠ (b.F.getD j 0#32).toNat := by
  unfold Blk.cs
  have hl : ((b.F.take b.c).map BitVec.toNat).length = b.c := by simp; omega
  have hg : ∀ i, (h : i < ((b.F.take b.c).map BitVec.toNat).length) → ((b.F.take b.c).map BitVec.toNat)[i] = (b.F.getD i 0#32).toNat := by
    intro i h
    have h1 : i < b.F.length := by rw [hl] at h; omega
    simp [List.getD, List.getElem?_eq_getElem h1]
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij
    have := h i j (by omega) (by omega) hij
    rwa [hg, hg] at this
  · intro h i j hi hj hij
    rw [hg, hg]
    exact h i j (by omega) (by omega) hij

/-- Mode 1, `e` not among `F[0..c)`: it is not missing. -/
theorem step1_none {A : List Handle} {b : Blk} (hok : BlkOK true b) {e : Nat} (hne : ∀ j, j < b.c → (b.F.getD j 0#32).toNat ≠ e) : Done A true b [e] := by
  intro l hl hcs
  simp only [List.mem_singleton] at hl
  subst hl
  obtain ⟨j, hj, hje⟩ := (cs_mem_iff hok.1 hok.2.1).mp hcs
  exact hne j hj hje

/-- The block without the cell `j`: the last cell in its place. -/
def Blk.drop (b : Blk) (j : Nat) : Blk := ⟨b.F.set j (b.F.getD (b.c - 1) 0#32), b.c - 1⟩

/-- Mode 1, the scan found `e` at `j`, the last of the missing leaves: nothing is missing, whatever the cells hold. -/
theorem step1_last {A : List Handle} {b : Blk} (hok : BlkOK true b) {e j : Nat} (hj : j < b.c) (he : (b.F.getD j 0#32).toNat = e) (h1 : b.c = 1) :
    BlkOK true ⟨b.F, 0⟩ ∧ Grows true b ⟨b.F, 0⟩ [e] ∧ Done A true ⟨b.F, 0⟩ [e] := by
  have h0 : (⟨b.F, 0⟩ : Blk).cs = [] := by simp [Blk.cs]
  refine ⟨⟨hok.1, by simp, by rw [h0]; exact List.nodup_nil⟩, ⟨fun l h => absurd h (by rw [h0]; exact List.not_mem_nil), fun l h => ?_⟩, Done.all rfl _⟩
  obtain ⟨k, hk, hkl⟩ := (cs_mem_iff hok.1 hok.2.1).mp h
  have : k = j := by omega
  subst this
  exact Or.inr (by rw [← hkl, he]; exact List.mem_singleton.mpr rfl)

theorem step1_hit {A : List Handle} {b : Blk} (hok : BlkOK true b) {e j : Nat} (hj : j < b.c) (he : (b.F.getD j 0#32).toNat = e) :
    BlkOK true (b.drop j) ∧ Grows true b (b.drop j) [e] ∧ Done A true (b.drop j) [e] := by
  obtain ⟨hlen, hc1, hnd⟩ := hok
  have hlen' : (b.drop j).F.length = 1024 := by simp [Blk.drop, hlen]
  have hc' : (b.drop j).c = b.c - 1 := rfl
  have hg : ∀ k, (b.drop j).F.getD k 0#32 = if k = j then b.F.getD (b.c - 1) 0#32 else b.F.getD k 0#32 := by
    intro k
    show (b.F.set j _).getD k 0#32 = _
    by_cases h : k = j
    · subst h
      rw [if_pos rfl]
      simp [List.getD, List.getElem?_set_self (by omega : k < b.F.length)]
    · rw [if_neg h]
      simp [List.getD, List.getElem?_set_ne (Ne.symm h)]
  rw [cs_nodup_iff hlen hc1] at hnd
  have hdiff : ∀ p q, p < b.c → q < b.c → p ≠ q → (b.F.getD p 0#32).toNat ≠ (b.F.getD q 0#32).toNat := by
    intro p q hp hq hpq
    rcases Nat.lt_or_gt_of_ne hpq with h | h
    · exact hnd p q hp hq h
    · exact fun h' => hnd q p hq hp h h'.symm
  refine ⟨⟨hlen', by rw [hc']; omega, ?_⟩, ⟨fun l h => ?_, fun l h => ?_⟩, fun l hl h => ?_⟩
  · rw [cs_nodup_iff hlen' (by rw [hc']; omega), hc']
    intro p q hp hq hpq
    rw [hg p, hg q]
    split <;> split
    · omega
    · exact hdiff _ _ (by omega) (by omega) (by omega)
    · exact hdiff _ _ (by omega) (by omega) (by omega)
    · exact hdiff _ _ (by omega) (by omega) (by omega)
  · rw [cs_mem_iff hlen' (by rw [hc']; omega), hc'] at h
    obtain ⟨k, hk, hkl⟩ := h
    rw [hg k] at hkl
    rw [cs_mem_iff hlen hc1]
    split at hkl
    · exact ⟨b.c - 1, by omega, hkl⟩
    · exact ⟨k, by omega, hkl⟩
  · rw [cs_mem_iff hlen hc1] at h
    obtain ⟨k, hk, hkl⟩ := h
    by_cases hkj : k = j
    · subst hkj; exact Or.inr (by rw [← hkl, he]; exact List.mem_singleton.mpr rfl)
    · refine Or.inl ?_
      rw [cs_mem_iff hlen' (by rw [hc']; omega), hc']
      by_cases hkc : k = b.c - 1
      · exact ⟨j, by omega, by rw [hg j, if_pos rfl, ← hkc]; exact hkl⟩
      · exact ⟨k, by omega, by rw [hg k, if_neg hkj]; exact hkl⟩
  · simp only [List.mem_singleton] at hl
    subst hl
    rw [cs_mem_iff hlen' (by rw [hc']; omega), hc'] at h
    obtain ⟨k, hk, hkl⟩ := h
    rw [hg k] at hkl
    split at hkl
    · exact hdiff _ _ (by omega) (by omega) (by omega) (hkl.trans he.symm)
    · exact hdiff _ _ (by omega) (by omega) (by omega) (hkl.trans he.symm)

/-! ## The answer -/

/-- **The answer**: `b1` holds leaves of `Lfab`, and every leaf of `Lfab` that it does not hold is known to be in `Lbase` (`A`); behind the marking walk over `Lbase` nothing is missing exactly
when `Lfab ⊆ Lbase`. -/
theorem answer_iff {A A' : List Handle} {Lfab Lbase : List Handle} {b1 b2 : Blk} (hcs1 : ∀ l ∈ b1.cs, l ∈ Lfab) (hd1 : Done A false b1 Lfab) (hA : ∀ l ∈ A, l ∈ Lbase)
    (hok2 : BlkOK true b2) (hd2 : Done A' true b2 Lbase) (hg2 : Grows true b1 b2 Lbase) : b2.c = 0 ↔ ∀ l ∈ Lfab, l ∈ Lbase := by
  constructor
  · intro h0 l hl
    rcases hd1 l hl with h | h
    · exact (hg2.2 l h).resolve_left (by simp [Blk.cs, h0])
    · exact hA l h
  · intro hsub
    rcases Nat.eq_zero_or_pos b2.c with h | h
    · exact h
    · have hm : (b2.F.getD 0 0#32).toNat ∈ b2.cs := (cs_mem_iff hok2.1 hok2.2.1).mpr ⟨0, h, rfl⟩
      exact absurd hm (hd2 _ (hsub _ (hcs1 _ (hg2.1 _ hm))))

/-- **Nothing collected**: every leaf is known. -/
theorem answer_none {A Lfab Lbase : List Handle} {b1 : Blk} (hd1 : Done A false b1 Lfab) (hA : ∀ l ∈ A, l ∈ Lbase) (h0 : b1.c = 0) : ∀ l ∈ Lfab, l ∈ Lbase := by
  intro l hl
  rcases hd1 l hl with h | h
  · exact absurd h (by simp [Blk.cs, h0])
  · exact hA l h

/-! ## The memo invariant of the walk (T14 kind 12) -/

/-- The T14 kind of `leaf_guard` (R0 `WM_OFF_LEAF` = 12 * C_WALK_BYTES = 12582912). -/
abbrev leafKind : Nat := 12

def MemoLE (st : Store) (A : List Handle) (m : Bool) (b : Blk) (gen : BitVec 32) (ws : List (BitVec 64)) (e : Nat) : Prop :=
  ∀ i, i < kSlots → wGen ws (kslot leafKind i) = gen → (wKey ws (kslot leafKind i)).toNat ≤ e →
    Done A m b (Lf st (wKey ws (kslot leafKind i)).toNat)

theorem MemoLE.all {st : Store} {A : List Handle} {b : Blk} {gen : BitVec 32} (h : b.c = 0) (ws : List (BitVec 64)) (e : Nat) : MemoLE st A true b gen ws e :=
  fun _ _ _ _ => Done.all h _

def KeepAbove (gen : BitVec 32) (ws ws' : List (BitVec 64)) (e : Nat) : Prop :=
  ∀ i, i < kSlots → wGen ws' (kslot leafKind i) = gen → e < (wKey ws' (kslot leafKind i)).toNat →
    wGen ws (kslot leafKind i) = gen ∧ wKey ws (kslot leafKind i) = wKey ws' (kslot leafKind i)

theorem KeepAbove.refl (gen : BitVec 32) (ws : List (BitVec 64)) (e : Nat) : KeepAbove gen ws ws e :=
  fun _ _ hg _ => ⟨hg, rfl⟩

/-- A hit at the slot of `e` (key `e`, live): `e`'s leaves are done. -/
theorem memo_hit_done {A : List Handle} {st : Store} {m : Bool} {b : Blk} {gen : BitVec 32} {ws : List (BitVec 64)} {e : Nat}
    (hm : MemoLE st A m b gen ws e) {i : Nat} (hi : i < kSlots) (hk : wKey ws (kslot leafKind i) = BitVec.ofNat 64 e)
    (he : e < 2 ^ 64) (hg : wGen ws (kslot leafKind i) = gen) : Done A m b (Lf st e) := by
  have := hm i hi hg (by rw [hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he]; exact Nat.le_refl e)
  rwa [hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he] at this

/-- **The invariant at a parent `p` after its put** (into the slot `i0`): live keys below `p` are done; live keys
above `p` were live before the put (in `ws0`), with the same key. -/
def ParInv (st : Store) (A : List Handle) (m : Bool) (gen : BitVec 32) (ws0 : List (BitVec 64)) (p : Nat) (b : Blk)
    (ws : List (BitVec 64)) : Prop :=
  (∀ i, i < kSlots → wGen ws (kslot leafKind i) = gen → (wKey ws (kslot leafKind i)).toNat < p →
    Done A m b (Lf st (wKey ws (kslot leafKind i)).toNat)) ∧
  KeepAbove gen ws0 ws p

/-- `ParInv` right after the put of `(p, gen, r)` into slot `i0` of kind 12. -/
theorem parInv_put {A : List Handle} {st : Store} {m : Bool} {b : Blk} {gen : BitVec 32} {ws : List (BitVec 64)} {p : Nat}
    (hm : MemoLE st A m b gen ws p) (hlen : ws.length = aWords) {i0 : Nat} (hi0 : i0 < kSlots) (hp : p < 2 ^ 64)
    (r : BitVec 32) : ParInv st A m gen ws p b (wPut ws (kslot leafKind i0) (BitVec.ofNat 64 p) gen r) := by
  have hj : 2 * kslot leafKind i0 + 1 < ws.length := by
    rw [hlen]; simp only [kslot, kSlots, aWords, kWords, leafKind] at *; omega
  refine ⟨fun i hi hg hlt => ?_, fun i hi hg hlt => ?_⟩
  · by_cases e : i = i0
    · subst e
      rw [wKey_wPut_same _ _ _ _ _ hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp] at hlt
      omega
    · have ne : kslot leafKind i ≠ kslot leafKind i0 := by simp only [kslot]; omega
      rw [wGen_wPut_ne _ _ _ _ ne] at hg
      rw [wKey_wPut_ne _ _ _ _ ne] at hlt ⊢
      exact hm i hi hg (by omega)
  · by_cases e : i = i0
    · subst e
      rw [wKey_wPut_same _ _ _ _ _ hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp] at hlt
      omega
    · have ne : kslot leafKind i ≠ kslot leafKind i0 := by simp only [kslot]; omega
      rw [wGen_wPut_ne _ _ _ _ ne] at hg
      rw [wKey_wPut_ne _ _ _ _ ne]
      exact ⟨hg, rfl⟩

/-- `ParInv` gives the PRE of a child `c < p`. -/
theorem ParInv.pre {A : List Handle} {st : Store} {m : Bool} {gen : BitVec 32} {ws0 : List (BitVec 64)} {p : Nat} {b : Blk}
    {ws : List (BitVec 64)} (h : ParInv st A m gen ws0 p b ws) {c : Nat} (hc : c < p) : MemoLE st A m b gen ws c :=
  fun i hi hg hle => h.1 i hi hg (by omega)

/-- **`ParInv` after a child's walk** (the child's post: its leaves done, every live key at most `c` done, the
live keys above `c` kept, the block grown by leaves). -/
theorem ParInv.step {A : List Handle} {st : Store} {m : Bool} {gen : BitVec 32} {ws0 : List (BitVec 64)} {p : Nat} {b : Blk}
    {ws : List (BitVec 64)} (h : ParInv st A m gen ws0 p b ws) {c : Nat} {L : List Handle} {b' : Blk}
    {ws' : List (BitVec 64)} (hcp : c < p) (hg : Grows m b b' L) (hm' : MemoLE st A m b' gen ws' c)
    (hk : KeepAbove gen ws ws' c) : ParInv st A m gen ws0 p b' ws' := by
  refine ⟨fun i hi hgen hlt => ?_, fun i hi hgen hlt => ?_⟩
  · by_cases hle : (wKey ws' (kslot leafKind i)).toNat ≤ c
    · exact hm' i hi hgen hle
    · obtain ⟨h1, h2⟩ := hk i hi hgen (by omega)
      rw [← h2] at hlt ⊢
      exact Done.mono hg (h.1 i hi h1 hlt)
  · by_cases hle : (wKey ws' (kslot leafKind i)).toNat ≤ c
    · omega
    · obtain ⟨h1, h2⟩ := hk i hi hgen (by omega)
      obtain ⟨h3, h4⟩ := h.2 i hi h1 (by rw [h2]; exact hlt)
      exact ⟨h3, h4.trans h2⟩

/-- `ParInv` across a leaf step (the area unchanged, the block grown). -/
theorem ParInv.grow {A : List Handle} {st : Store} {m : Bool} {gen : BitVec 32} {ws0 : List (BitVec 64)} {p : Nat} {b b' : Blk}
    {ws : List (BitVec 64)} (h : ParInv st A m gen ws0 p b ws) {L : List Handle} (hg : Grows m b b' L) :
    ParInv st A m gen ws0 p b' ws :=
  ⟨fun i hi hgen hlt => Done.mono hg (h.1 i hi hgen hlt), h.2⟩

/-- **The post at the parent** from `ParInv` and its own leaves done. -/
theorem ParInv.post {A : List Handle} {st : Store} {m : Bool} {gen : BitVec 32} {ws0 : List (BitVec 64)} {p : Nat} {b : Blk}
    {ws : List (BitVec 64)} (h : ParInv st A m gen ws0 p b ws) (hd : Done A m b (Lf st p)) :
    MemoLE st A m b gen ws p ∧ KeepAbove gen ws0 ws p := by
  refine ⟨fun i hi hgen hle => ?_, h.2⟩
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact h.1 i hi hgen hlt
  · rw [heq]; exact hd

/-- All leaves of `h` are leaves of `base`. -/
def Under (st : Store) (base h : Handle) : Prop := ∀ l ∈ Lf st h, l ∈ Lf st base

theorem Under.refl (st : Store) (base : Handle) : Under st base base := fun _ h => h

/-- The children that the look goes on to. -/
def kids : NodeE → List Handle
  | .fvar _ ty => [ty]
  | .app f a => [a, f]
  | .lam ty b | .forallE ty b => [ty, b]
  | .letE ty v b => [ty, v, b]
  | .proj _ _ e => [e]
  | _ => []

/-- **A child of a node that holds a free variable.** -/
theorem Under.kid {st : Store} {base h c : Handle} {v : NodeE} (hu : Under st base h) (hd : (st.decodeE h).isSome = true) (hf : st.hasFV h = true) (hv : st.viewE? h = some v)
    (hc : c ∈ kids v) : Under st base c := by
  intro l hl
  refine hu l ?_
  cases v with
  | fvar i ty =>
    obtain ⟨h1, -⟩ := ConLecheX86.Prove.Kept.Fresh.dec_fvar hv hd
    simp only [kids, List.mem_singleton] at hc
    subst hc
    rw [Lf_fvar_eq hf hv h1]; exact List.mem_cons_of_mem _ hl
  | app f a =>
    obtain ⟨h1, h2, -, -⟩ := ConLecheX86.Prove.Kept.Fresh.dec_bin hv (Or.inl rfl) hd
    simp only [kids, List.mem_cons, List.not_mem_nil, or_false] at hc
    rw [Lf_bin_eq hf hv (Or.inl rfl) h1 h2, List.mem_append]
    rcases hc with rfl | rfl
    · exact Or.inr hl
    · exact Or.inl hl
  | lam f a =>
    obtain ⟨h1, h2, -, -⟩ := ConLecheX86.Prove.Kept.Fresh.dec_bin hv (Or.inr (Or.inl rfl)) hd
    simp only [kids, List.mem_cons, List.not_mem_nil, or_false] at hc
    rw [Lf_bin_eq hf hv (Or.inr (Or.inl rfl)) h1 h2, List.mem_append]
    rcases hc with rfl | rfl
    · exact Or.inl hl
    · exact Or.inr hl
  | forallE f a =>
    obtain ⟨h1, h2, -, -⟩ := ConLecheX86.Prove.Kept.Fresh.dec_bin hv (Or.inr (Or.inr rfl)) hd
    simp only [kids, List.mem_cons, List.not_mem_nil, or_false] at hc
    rw [Lf_bin_eq hf hv (Or.inr (Or.inr rfl)) h1 h2, List.mem_append]
    rcases hc with rfl | rfl
    · exact Or.inl hl
    · exact Or.inr hl
  | letE t w b =>
    obtain ⟨h1, h2, h3, -, -, -⟩ := ConLecheX86.Prove.Kept.Fresh.dec_let hv hd
    simp only [kids, List.mem_cons, List.not_mem_nil, or_false] at hc
    rw [Lf_let_eq hf hv h1 h2 h3, List.mem_append, List.mem_append]
    rcases hc with rfl | rfl | rfl
    · exact Or.inl (Or.inl hl)
    · exact Or.inl (Or.inr hl)
    · exact Or.inr hl
  | proj sn i e =>
    obtain ⟨h1, -, -, -⟩ := ConLecheX86.Prove.Kept.Fresh.dec_proj hv hd
    simp only [kids, List.mem_singleton] at hc
    subst hc
    rw [Lf_proj_eq hf hv h1]; exact hl
  | _ => simp [kids] at hc

def Marks (st : Store) (base : Handle) (gen : BitVec 32) (ws : List (BitVec 64)) : Prop :=
  ∀ i, i < kSlots → wGen ws (kslot leafKind i) = gen → Under st base (wKey ws (kslot leafKind i)).toNat

/-- One mark more. -/
theorem Marks.put {st : Store} {base : Handle} {gen : BitVec 32} {ws : List (BitVec 64)} (h : Marks st base gen ws) (hlen : ws.length = aWords) {p : Nat} (hu : Under st base p)
    (hp : p < 2 ^ 64) {i0 : Nat} (hi0 : i0 < kSlots) (r : BitVec 32) : Marks st base gen (wPut ws (kslot leafKind i0) (BitVec.ofNat 64 p) gen r) := by
  have hj : 2 * kslot leafKind i0 + 1 < ws.length := by
    rw [hlen]; simp only [kslot, kSlots, aWords, kWords, leafKind] at *; omega
  intro i hi hg
  by_cases e : i = i0
  · subst e
    rw [wKey_wPut_same _ _ _ _ _ hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp]
    exact hu
  · have ne : kslot leafKind i ≠ kslot leafKind i0 := by simp only [kslot]; omega
    rw [wGen_wPut_ne _ _ _ _ ne] at hg
    rw [wKey_wPut_ne _ _ _ _ ne]
    exact h i hi hg

/-- **The collecting walk may start behind the look**: a marked node's leaves are known. -/
theorem Marks.memoLE {st : Store} {base : Handle} {gen : BitVec 32} {ws : List (BitVec 64)} (h : Marks st base gen ws) (b : Blk) (e : Nat) :
    MemoLE st (Lf st base) false b gen ws e :=
  fun i hi hg _ l hl => Or.inr (h i hi hg l hl)

end ConLecheX86.Prove.F7.IotaB.Leaf
