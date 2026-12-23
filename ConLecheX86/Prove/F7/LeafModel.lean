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

/-- The state block: the 1024 u32 cells `F`, the count `c`, the mark count `found`. -/
structure Blk where
  F : List (BitVec 32)
  c : Nat
  found : Nat

/-- The collected leaves `F[0..c)`. -/
def Blk.cs (b : Blk) : List Handle := (b.F.take b.c).map BitVec.toNat
/-- The marked leaves `F[0..found)`. -/
def Blk.fs (b : Blk) : List Handle := (b.F.take b.found).map BitVec.toNat

/-- **The leaves `L` are handled** in the block `b`: mode 0 (collect): every one is collected; mode 1 (mark):
every collected one is marked. -/
def Done : Bool → Blk → List Handle → Prop
  | false, b, L => ∀ l ∈ L, l ∈ b.cs
  | true, b, L => ∀ l ∈ L, l ∈ b.cs → l ∈ b.fs

/-- The block's invariant: 1024 cells, `found ≤ c ≤ 1024`, no repeat among the collected leaves; mode 0 marks
nothing. -/
def BlkOK (m : Bool) (b : Blk) : Prop :=
  b.F.length = 1024 ∧ b.c ≤ 1024 ∧ b.found ≤ b.c ∧ b.cs.Nodup ∧ (m = false → b.found = 0)

/-- **The block only gained leaves of `L`**: mode 0: the collected set grew by elements of `L`; mode 1: the
collected set is the same, the marked set grew by elements of `L`. -/
def Grows : Bool → Blk → Blk → List Handle → Prop
  | false, b, b', L => (∀ l ∈ b.cs, l ∈ b'.cs) ∧ (∀ l ∈ b'.cs, l ∈ b.cs ∨ l ∈ L) ∧ b'.found = b.found
  | true, b, b', L => b'.c = b.c ∧ (∀ l, l ∈ b'.cs ↔ l ∈ b.cs) ∧ (∀ l ∈ b.fs, l ∈ b'.fs) ∧
      (∀ l ∈ b'.fs, l ∈ b.fs ∨ l ∈ L)

theorem Done.mono {m : Bool} {b b' : Blk} {L L0 : List Handle} (hg : Grows m b b' L) (hd : Done m b L0) :
    Done m b' L0 := by
  cases m
  · exact fun l hl => hg.1 l (hd l hl)
  · exact fun l hl hc => hg.2.2.1 l (hd l hl ((hg.2.1 l).mp hc))

theorem Done.nil (m : Bool) (b : Blk) : Done m b [] := by
  cases m <;> simp [Done]

theorem Done.append {m : Bool} {b : Blk} {L1 L2 : List Handle} (h1 : Done m b L1) (h2 : Done m b L2) :
    Done m b (L1 ++ L2) := by
  cases m
  · intro l hl; rcases List.mem_append.mp hl with hl | hl; exact h1 l hl; exact h2 l hl
  · intro l hl; rcases List.mem_append.mp hl with hl | hl; exact h1 l hl; exact h2 l hl

theorem Done.cons {m : Bool} {b : Blk} {l : Handle} {L : List Handle} (h1 : Done m b [l]) (h2 : Done m b L) :
    Done m b (l :: L) := by
  have := Done.append h1 h2
  simpa using this

theorem Grows.refl (m : Bool) (b : Blk) (L : List Handle) : Grows m b b L := by
  cases m
  · exact ⟨fun _ h => h, fun _ h => Or.inl h, rfl⟩
  · exact ⟨rfl, fun _ => Iff.rfl, fun _ h => h, fun _ h => Or.inl h⟩

theorem Grows.monoL {m : Bool} {b b' : Blk} {L L' : List Handle} (hg : Grows m b b' L)
    (hL : ∀ l ∈ L, l ∈ L') : Grows m b b' L' := by
  cases m
  · exact ⟨hg.1, fun l h => (hg.2.1 l h).imp_right (hL l), hg.2.2⟩
  · exact ⟨hg.1, hg.2.1, hg.2.2.1, fun l h => (hg.2.2.2 l h).imp_right (hL l)⟩

theorem Grows.trans {m : Bool} {b b1 b2 : Blk} {L : List Handle} (h1 : Grows m b b1 L) (h2 : Grows m b1 b2 L) :
    Grows m b b2 L := by
  cases m
  · refine ⟨fun l h => h2.1 l (h1.1 l h), fun l h => ?_, h2.2.2.trans h1.2.2⟩
    rcases h2.2.1 l h with h | h
    · exact h1.2.1 l h
    · exact Or.inr h
  · refine ⟨h2.1.trans h1.1, fun l => (h2.2.1 l).trans (h1.2.1 l), fun l h => h2.2.2.1 l (h1.2.2.1 l h),
      fun l h => ?_⟩
    rcases h2.2.2.2 l h with h | h
    · exact h1.2.2.2 l h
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

theorem fs_mem_iff {b : Blk} (hlen : b.F.length = 1024) (hf : b.found ≤ 1024) {l : Handle} :
    l ∈ b.fs ↔ ∃ j, j < b.found ∧ (b.F.getD j 0#32).toNat = l :=
  cs_mem_iff (b := ⟨b.F, b.found, b.found⟩) hlen hf

/-- Mode 0, the scan found `e` at `j < c`: nothing changes, `e` is collected. -/
theorem step0_found {b : Blk} (hok : BlkOK false b) {e j : Nat} (hj : j < b.c)
    (he : (b.F.getD j 0#32).toNat = e) : Done false b [e] := by
  intro l hl
  simp only [List.mem_singleton] at hl
  subst hl
  exact (cs_mem_iff hok.1 hok.2.1).mpr ⟨j, hj, he⟩

/-- Mode 0, `e` not among `F[0..c)` and `c < 1024`: `e` appended. -/
theorem step0_append {b : Blk} (hok : BlkOK false b) {e : Nat} (he32 : e < 2 ^ 32)
    (hne : ∀ j, j < b.c → (b.F.getD j 0#32).toNat ≠ e) (hc : b.c < 1024) :
    let b' : Blk := { F := b.F.set b.c (BitVec.ofNat 32 e), c := b.c + 1, found := b.found }
    BlkOK false b' ∧ Grows false b b' [e] ∧ Done false b' [e] := by
  intro b'
  obtain ⟨hlen, hc1, hf, hnd, hm⟩ := hok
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
  refine ⟨⟨hlen', by simp [b']; omega, by simp [b']; omega, ?_, fun _ => hm rfl⟩, ⟨?_, ?_, rfl⟩, ?_⟩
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
    rw [hcs]; simp

/-- Mode 1, `e` not among `F[found..c)`: nothing changes, `e` (if collected) is marked. -/
theorem step1_none {b : Blk} (hok : BlkOK true b) {e : Nat}
    (hne : ∀ j, b.found ≤ j → j < b.c → (b.F.getD j 0#32).toNat ≠ e) : Done true b [e] := by
  intro l hl hcs
  simp only [List.mem_singleton] at hl
  subst hl
  obtain ⟨hlen, hc1, hf, -, -⟩ := hok
  obtain ⟨j, hj, hje⟩ := (cs_mem_iff hlen hc1).mp hcs
  have hjf : j < b.found := Nat.lt_of_not_le (fun hn => hne j hn hj hje)
  have hb' : (⟨b.F, b.found, b.found⟩ : Blk).cs = b.fs := rfl
  rw [← hb']
  exact (cs_mem_iff (b := ⟨b.F, b.found, b.found⟩) hlen (by simp; omega)).mpr ⟨j, hjf, hje⟩

/-- The swap of the cells `p` and `q` (`p ≤ q`), in the text's order: `F[q] := F[p]`, then `F[p] := e`
(`e = F[q]`). -/
def swapF (F : List (BitVec 32)) (p q : Nat) (e : BitVec 32) : List (BitVec 32) :=
  (F.set q (F.getD p 0#32)).set p e

theorem swapF_length (F : List (BitVec 32)) (p q : Nat) (e : BitVec 32) : (swapF F p q e).length = F.length := by
  simp [swapF]

theorem swapF_getD {F : List (BitVec 32)} {p q : Nat} {e : BitVec 32} (hp : p < F.length) (hq : q < F.length)
    (he : F.getD q 0#32 = e) (k : Nat) :
    (swapF F p q e).getD k 0#32 = F.getD (if k = p then q else if k = q then p else k) 0#32 := by
  unfold swapF
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hkp : k = p
  · subst hkp
    simp only [List.length_set, hp, if_true, Option.getD_some]
    rw [← he, List.getD_eq_getElem?_getD]
  · rw [if_neg (Ne.symm hkp), if_neg hkp]
    by_cases hkq : k = q
    · subst hkq
      simp only [hq, if_true, Option.getD_some, List.getD_eq_getElem?_getD]
    · rw [if_neg (Ne.symm hkq), if_neg hkq]

/-- No repeat among the collected leaves, by indices. -/
theorem cs_nodup_iff {b : Blk} (hlen : b.F.length = 1024) (hc : b.c ≤ 1024) :
    b.cs.Nodup ↔ ∀ p q, p < b.c → q < b.c → p < q → (b.F.getD p 0#32).toNat ≠ (b.F.getD q 0#32).toNat := by
  unfold Blk.cs
  rw [List.Nodup, List.pairwise_iff_getElem]
  simp only [List.length_map, List.length_take, List.getElem_map, List.getElem_take]
  constructor
  · intro h p q hp hq hpq
    have := h p q (by omega) (by omega) hpq
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  · intro h p q hp hq hpq
    have := h p q (by omega) (by omega) hpq
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this

/-- The block after the mark step's swap at `j`. -/
def Blk.swap (b : Blk) (j e : Nat) : Blk :=
  { F := swapF b.F b.found j (BitVec.ofNat 32 e), c := b.c, found := b.found + 1 }

/-- The transposition of `found` and `j` on indices. -/
def sigma (p j k : Nat) : Nat := if k = p then j else if k = j then p else k

theorem sigma_lt {p j c k : Nat} (hp : p < c) (hj : j < c) (hk : k < c) : sigma p j k < c := by
  unfold sigma; split <;> (try split) <;> omega

theorem sigma_inj {p j k k' : Nat} (h : sigma p j k = sigma p j k') : k = k' := by
  unfold sigma at h; split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega

theorem sigma_sigma (p j k : Nat) : sigma p j (sigma p j k) = k := by
  unfold sigma; split <;> split <;> (try split) <;> (try split) <;> omega

theorem step1_hit {b : Blk} (hok : BlkOK true b) {e j : Nat} (hj1 : b.found ≤ j) (hj : j < b.c)
    (he : (b.F.getD j 0#32).toNat = e) :
    BlkOK true (b.swap j e) ∧ Grows true b (b.swap j e) [e] ∧ Done true (b.swap j e) [e] := by
  obtain ⟨hlen, hc1, hf, hnd, -⟩ := hok
  have he' : b.F.getD j 0#32 = BitVec.ofNat 32 e := by
    rw [← he, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlen' : (b.swap j e).F.length = 1024 := by
    unfold Blk.swap; rw [swapF_length, hlen]
  have hc' : (b.swap j e).c = b.c := rfl
  have hfd' : (b.swap j e).found = b.found + 1 := rfl
  have hg : ∀ k, ((b.swap j e).F.getD k 0#32) = b.F.getD (sigma b.found j k) 0#32 :=
    swapF_getD (by omega) (by omega) he'
  have hcs : ∀ l, l ∈ (b.swap j e).cs ↔ l ∈ b.cs := by
    intro l
    rw [cs_mem_iff hlen' (by rw [hc']; omega), cs_mem_iff hlen hc1, hc']
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨sigma b.found j k, sigma_lt (by omega) hj hk, by rw [hg k]⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨sigma b.found j k, sigma_lt (by omega) hj hk, ?_⟩
      rw [hg, sigma_sigma b.found j k]
  have hfs : ∀ l, l ∈ (b.swap j e).fs ↔ l ∈ b.fs ∨ l = e := by
    intro l
    rw [fs_mem_iff hlen' (by rw [hfd']; omega), fs_mem_iff hlen (by omega), hfd']
    constructor
    · rintro ⟨k, hk, hkl⟩
      rw [hg] at hkl
      by_cases hkf : k = b.found
      · right; rw [hkf] at hkl; rw [← hkl, ← he]; simp [sigma]
      · left; exact ⟨k, by omega, by rw [← hkl]; simp [sigma, hkf, show k ≠ j by omega]⟩
    · rintro (⟨k, hk, hkl⟩ | hle)
      · refine ⟨k, by omega, ?_⟩
        rw [hg, ← hkl]; simp [sigma, show k ≠ b.found by omega, show k ≠ j by omega]
      · refine ⟨b.found, by omega, ?_⟩
        rw [hg, hle, ← he]; simp [sigma]
  refine ⟨⟨hlen', by rw [hc']; omega, by rw [hc', hfd']; omega, ?_, fun h => absurd h (by decide)⟩,
    ⟨hc', hcs, fun l h => (hfs l).mpr (Or.inl h), fun l h => ?_⟩, ?_⟩
  ·
    rw [cs_nodup_iff hlen hc1] at hnd
    rw [cs_nodup_iff hlen' (by rw [hc']; omega), hc']
    intro p q hp hq hpq
    rw [hg p, hg q]
    have hne : sigma b.found j p ≠ sigma b.found j q := fun h => by have := sigma_inj h; omega
    have h1 := sigma_lt (p := b.found) (by omega) hj hp
    have h2 := sigma_lt (p := b.found) (by omega) hj hq
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hnd _ _ h1 h2 h
    · exact fun heq => hnd _ _ h2 h1 h heq.symm
  · rcases (hfs l).mp h with h | h
    · exact Or.inl h
    · exact Or.inr (by simp [h])
  · intro l hl _
    simp only [List.mem_singleton] at hl
    exact (hfs l).mpr (Or.inr hl)

/-! ## The answer -/

theorem nodup_length_le {α : Type} [DecidableEq α] : ∀ {L : List α} (P : List α), L.Nodup → (∀ x ∈ L, x ∈ P) →
    L.length ≤ P.length
  | [], _, _, _ => Nat.zero_le _
  | a :: L, P, hnd, hs => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ P := hs a (List.mem_cons_self ..)
    have h' : ∀ x ∈ L, x ∈ P.erase a := by
      intro x hx
      have hxa : x ≠ a := fun e => hnd.1 (e ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hs x (List.mem_cons_of_mem _ hx))
    have := nodup_length_le (P.erase a) hnd.2 h'
    rw [List.length_erase_of_mem ha] at this
    have hp : 0 < P.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

theorem cs_length {b : Blk} (hlen : b.F.length = 1024) (hc : b.c ≤ 1024) : b.cs.length = b.c := by
  simp [Blk.cs, hlen]; omega

theorem fs_length {b : Blk} (hlen : b.F.length = 1024) (hf : b.found ≤ b.c) (hc : b.c ≤ 1024) :
    b.fs.length = b.found := by
  simp [Blk.fs, hlen]; omega

/-- **The answer**: after the collect walk on `fab` (block `b1`: exactly `Lf fab`, no repeats) and the mark walk
on `base` from `found = 0` (block `b2`: the same collected set, the marked ones are leaves of `base`, every
collected leaf of `base` marked), `found = c` iff every leaf of `fab` is a leaf of `base`. -/
theorem answer_iff {Lfab Lbase : List Handle} {b1 b2 : Blk}
    (hcs1 : ∀ l, l ∈ b1.cs ↔ l ∈ Lfab) (hok2 : BlkOK true b2) (hd2 : Done true b2 Lbase)
    (hcs2 : ∀ l, l ∈ b2.cs ↔ l ∈ b1.cs) (hfs2 : ∀ l ∈ b2.fs, l ∈ Lbase) :
    b2.found = b2.c ↔ ∀ l ∈ Lfab, l ∈ Lbase := by
  obtain ⟨hlen, hc, hf, hnd, -⟩ := hok2
  constructor
  · intro heq l hl
    have h1 : l ∈ b2.cs := (hcs2 l).mpr ((hcs1 l).mpr hl)
    have h2 : b2.fs = b2.cs := by unfold Blk.fs Blk.cs; rw [heq]
    exact hfs2 l (h2 ▸ h1)
  · intro hsub
    have hall : ∀ x ∈ b2.cs, x ∈ b2.fs := fun x hx =>
      hd2 x (hsub x ((hcs1 x).mp ((hcs2 x).mp hx))) hx
    have := nodup_length_le b2.fs hnd hall
    rw [cs_length hlen hc, fs_length hlen hf hc] at this
    omega

/-! ## The memo invariant of the walk (T14 kind 12) -/

/-- The T14 kind of `leaf_guard` (R0 `WM_OFF_LEAF` = 12 * C_WALK_BYTES = 12582912). -/
abbrev leafKind : Nat := 12

def MemoLE (st : Store) (m : Bool) (b : Blk) (gen : BitVec 32) (ws : List (BitVec 64)) (e : Nat) : Prop :=
  ∀ i, i < kSlots → wGen ws (kslot leafKind i) = gen → (wKey ws (kslot leafKind i)).toNat ≤ e →
    Done m b (Lf st (wKey ws (kslot leafKind i)).toNat)

def KeepAbove (gen : BitVec 32) (ws ws' : List (BitVec 64)) (e : Nat) : Prop :=
  ∀ i, i < kSlots → wGen ws' (kslot leafKind i) = gen → e < (wKey ws' (kslot leafKind i)).toNat →
    wGen ws (kslot leafKind i) = gen ∧ wKey ws (kslot leafKind i) = wKey ws' (kslot leafKind i)

theorem KeepAbove.refl (gen : BitVec 32) (ws : List (BitVec 64)) (e : Nat) : KeepAbove gen ws ws e :=
  fun _ _ hg _ => ⟨hg, rfl⟩

/-- A hit at the slot of `e` (key `e`, live): `e`'s leaves are done. -/
theorem memo_hit_done {st : Store} {m : Bool} {b : Blk} {gen : BitVec 32} {ws : List (BitVec 64)} {e : Nat}
    (hm : MemoLE st m b gen ws e) {i : Nat} (hi : i < kSlots) (hk : wKey ws (kslot leafKind i) = BitVec.ofNat 64 e)
    (he : e < 2 ^ 64) (hg : wGen ws (kslot leafKind i) = gen) : Done m b (Lf st e) := by
  have := hm i hi hg (by rw [hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he]; exact Nat.le_refl e)
  rwa [hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he] at this

/-- **The invariant at a parent `p` after its put** (into the slot `i0`): live keys below `p` are done; live keys
above `p` were live before the put (in `ws0`), with the same key. -/
def ParInv (st : Store) (m : Bool) (gen : BitVec 32) (ws0 : List (BitVec 64)) (p : Nat) (b : Blk)
    (ws : List (BitVec 64)) : Prop :=
  (∀ i, i < kSlots → wGen ws (kslot leafKind i) = gen → (wKey ws (kslot leafKind i)).toNat < p →
    Done m b (Lf st (wKey ws (kslot leafKind i)).toNat)) ∧
  KeepAbove gen ws0 ws p

/-- `ParInv` right after the put of `(p, gen, r)` into slot `i0` of kind 12. -/
theorem parInv_put {st : Store} {m : Bool} {b : Blk} {gen : BitVec 32} {ws : List (BitVec 64)} {p : Nat}
    (hm : MemoLE st m b gen ws p) (hlen : ws.length = aWords) {i0 : Nat} (hi0 : i0 < kSlots) (hp : p < 2 ^ 64)
    (r : BitVec 32) : ParInv st m gen ws p b (wPut ws (kslot leafKind i0) (BitVec.ofNat 64 p) gen r) := by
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
theorem ParInv.pre {st : Store} {m : Bool} {gen : BitVec 32} {ws0 : List (BitVec 64)} {p : Nat} {b : Blk}
    {ws : List (BitVec 64)} (h : ParInv st m gen ws0 p b ws) {c : Nat} (hc : c < p) : MemoLE st m b gen ws c :=
  fun i hi hg hle => h.1 i hi hg (by omega)

/-- **`ParInv` after a child's walk** (the child's post: its leaves done, every live key at most `c` done, the
live keys above `c` kept, the block grown by leaves). -/
theorem ParInv.step {st : Store} {m : Bool} {gen : BitVec 32} {ws0 : List (BitVec 64)} {p : Nat} {b : Blk}
    {ws : List (BitVec 64)} (h : ParInv st m gen ws0 p b ws) {c : Nat} {L : List Handle} {b' : Blk}
    {ws' : List (BitVec 64)} (hcp : c < p) (hg : Grows m b b' L) (hm' : MemoLE st m b' gen ws' c)
    (hk : KeepAbove gen ws ws' c) : ParInv st m gen ws0 p b' ws' := by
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
theorem ParInv.grow {st : Store} {m : Bool} {gen : BitVec 32} {ws0 : List (BitVec 64)} {p : Nat} {b b' : Blk}
    {ws : List (BitVec 64)} (h : ParInv st m gen ws0 p b ws) {L : List Handle} (hg : Grows m b b' L) :
    ParInv st m gen ws0 p b' ws :=
  ⟨fun i hi hgen hlt => Done.mono hg (h.1 i hi hgen hlt), h.2⟩

/-- **The post at the parent** from `ParInv` and its own leaves done. -/
theorem ParInv.post {st : Store} {m : Bool} {gen : BitVec 32} {ws0 : List (BitVec 64)} {p : Nat} {b : Blk}
    {ws : List (BitVec 64)} (h : ParInv st m gen ws0 p b ws) (hd : Done m b (Lf st p)) :
    MemoLE st m b gen ws p ∧ KeepAbove gen ws0 ws p := by
  refine ⟨fun i hi hgen hle => ?_, h.2⟩
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact h.1 i hi hgen hlt
  · rw [heq]; exact hd

end ConLecheX86.Prove.F7.IotaB.Leaf
