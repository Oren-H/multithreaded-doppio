import ConLecheX86.Hand.Lp.Mask
import ConLecheX86.Prove.F9.LpSpec

open Kraken.X64

namespace ConLecheX86.Hand.Lp

open ConLecheX86.Model

/-! ## 1. Used names -/

/-- The union of two optional name lists (`none` if either is `none`). -/
def cat2 (a b : Option (List Handle)) : Option (List Handle) := a.bind fun x => b.map (x ++ ·)

/-- The union of the used names of a list of handles, left to right. -/
def uAll (U : Handle → Option (List Handle)) : List Handle → Option (List Handle)
  | [] => some []
  | c :: cs => cat2 (U c) (uAll U cs)

/-- The children of a node whose used names make the node's, in the walk's order. -/
def kidsU : Node → List Handle
  | .e (.fvar _ ty) => [ty]
  | .e (.sort u) => [u]
  | .e (.const _ us) => [us]
  | .e (.app f a) => [f, a]
  | .e (.lam ty b) => [ty, b]
  | .e (.forallE ty b) => [ty, b]
  | .e (.letE ty v b) => [ty, v, b]
  | .e (.proj _ _ e) => [e]
  | .l (.succ u) => [u]
  | .l (.max u v) => [u, v]
  | .l (.imax u v) => [u, v]
  | .ls us => us
  | _ => []

/-- A node's used names from its children's: a level parameter uses its name, every other node the union of its
children's. -/
def stepU (U : Handle → Option (List Handle)) : Node → Option (List Handle)
  | .l (.param n) => some [n]
  | v => uAll U (kidsU v)

/-- **`U` gives the used names of every node of an expression, level or level-list kind**: the union of the
children's below a node whose `hasLP` bit is set, and none below one whose bit is clear. -/
def UsedSpec (st : Store) (U : Handle → Option (List Handle)) : Prop :=
  ∀ h v, st.node? h = some v → ConLecheX86.Prove.F9.Lp.LpKind v →
    U h = if st.hasLP h then stepU U v else some []

theorem cat2_nil_left (o : Option (List Handle)) : cat2 (some []) o = o := by
  cases o <;> rfl

theorem cat2_nil_right (o : Option (List Handle)) : cat2 o (some []) = o := by
  cases o <;> simp [cat2]

theorem cat2_assoc (a b c : Option (List Handle)) : cat2 (cat2 a b) c = cat2 a (cat2 b c) := by
  cases a <;> cases b <;> cases c <;> simp [cat2]

theorem uAll_append (U : Handle → Option (List Handle)) :
    ∀ cs ds : List Handle, uAll U (cs ++ ds) = cat2 (uAll U cs) (uAll U ds)
  | [], ds => by simp [uAll, cat2_nil_left]
  | c :: cs, ds => by
    rw [List.cons_append, uAll, uAll, uAll_append U cs ds, cat2_assoc]

theorem uAll_single (U : Handle → Option (List Handle)) (c : Handle) : uAll U [c] = U c := by
  rw [uAll, uAll, cat2_nil_right]

theorem uAll_snoc (U : Handle → Option (List Handle)) (cs : List Handle) (c : Handle) :
    uAll U (cs ++ [c]) = cat2 (uAll U cs) (U c) := by
  rw [uAll_append, uAll_single]

/-- At a node whose `hasLP` bit is clear, `U` is the empty set. -/
theorem UsedSpec.cut {st : Store} {U : Handle → Option (List Handle)} (hs : UsedSpec st U) {h : Handle}
    {v : Node} (hv : st.node? h = some v) (hk : ConLecheX86.Prove.F9.Lp.LpKind v) (hlp : st.hasLP h = false) :
    U h = some [] := by
  rw [hs h v hv hk, hlp]; rfl

/-- At a node whose `hasLP` bit is set, `U` is `stepU`. -/
theorem UsedSpec.step {st : Store} {U : Handle → Option (List Handle)} (hs : UsedSpec st U) {h : Handle}
    {v : Node} (hv : st.node? h = some v) (hk : ConLecheX86.Prove.F9.Lp.LpKind v) (hlp : st.hasLP h = true) :
    U h = stepU U v := by
  rw [hs h v hv hk, hlp]; rfl

/-! ## 2. The claim of a mask word -/

/-- **The claim of a mask word `m` for the optional set `o` over the dictionary `D`**: when bit 63 of `m` is
clear, `o` is a set of dictionary names whose mask is `m`. -/
def Claim (D : List Handle) (o : Option (List Handle)) (m : BitVec 64) : Prop :=
  m.getMsbD 0 = false → ∃ N, o = some N ∧ m.toNat = maskOf D N ∧ ∀ n ∈ N, n ∈ D

theorem Claim.of_msb {D : List Handle} {o : Option (List Handle)} {m : BitVec 64} (h : m.getMsbD 0 = true) :
    Claim D o m := fun h' => by rw [h] at h'; cases h'

/-- The empty set's claim: the word 0. -/
theorem Claim.nil (D : List Handle) : Claim D (some []) 0#64 :=
  fun _ => ⟨[], rfl, by rw [maskOf_nil_right]; rfl, fun _ h => by cases h⟩

/-- The claim of a union: the OR of the two words. -/
theorem Claim.cat {D : List Handle} {o₁ o₂ : Option (List Handle)} {m₁ m₂ : BitVec 64} (h₁ : Claim D o₁ m₁)
    (h₂ : Claim D o₂ m₂) : Claim D (cat2 o₁ o₂) (m₁ ||| m₂) := by
  intro hb
  rw [BitVec.getMsbD_or, Bool.or_eq_false_iff] at hb
  obtain ⟨N₁, e₁, hm₁, hs₁⟩ := h₁ hb.1
  obtain ⟨N₂, e₂, hm₂, hs₂⟩ := h₂ hb.2
  subst e₁ e₂
  refine ⟨N₁ ++ N₂, rfl, toNat_or_mask hm₁ hm₂, fun n hn => ?_⟩
  rcases List.mem_append.mp hn with h | h
  · exact hs₁ n h
  · exact hs₂ n h

/-- A claim holds over a longer injective dictionary. -/
theorem Claim.mono {D E : List Handle} {o : Option (List Handle)} {m : BitVec 64} (h : Claim D o m)
    (hnd : (D ++ E).Nodup) : Claim (D ++ E) o m := by
  intro hb
  obtain ⟨N, e, hm, hs⟩ := h hb
  refine ⟨N, e, ?_, fun n hn => List.mem_append_left _ (hs n hn)⟩
  rw [hm, maskOf_append_dict]
  intro n hn hE
  exact (List.nodup_append.mp hnd).2.2 n (hs n hn) n hE rfl

/-- A claim holds over every injective dictionary that extends it. -/
theorem Claim.prefix {D D' : List Handle} {o : Option (List Handle)} {m : BitVec 64} (h : Claim D o m)
    (hp : D <+: D') (hnd : D'.Nodup) : Claim D' o m := by
  obtain ⟨E, rfl⟩ := hp
  exact h.mono hnd

/-! ## 3. The table's invariant over a used-name function -/

/-- The claim of one slot with key word `k` and mask word `m`: a nonzero key is a node of the store, and the
mask's claim holds for the key's used names. -/
def SlotOKU (st : Store) (U : Handle → Option (List Handle)) (D : List Handle)
    (k m : BitVec 64) : Prop :=
  k ≠ 0 → st.nodes[k.toNat]? ≠ none ∧ Claim D (U k.toNat) m

/-- The invariant of the dictionary `D` and the table's words `ws` (slot `i`: key `ws[2i]`, mask `ws[2i+1]`). -/
def LpInvU (st : Store) (U : Handle → Option (List Handle)) (D : List Handle)
    (ws : List (BitVec 64)) : Prop :=
  D.length ≤ 63 ∧ D.Nodup ∧ ∀ (i : Nat) (hi : 2 * i + 1 < ws.length), SlotOKU st U D ws[2 * i] ws[2 * i + 1]

namespace LpInvU

variable {st : Store} {U : Handle → Option (List Handle)} {D : List Handle}
  {ws : List (BitVec 64)}

/-- A table of zero words holds the invariant with any short injective dictionary. -/
theorem zero (hD : D.length ≤ 63) (hnd : D.Nodup) (n : Nat) : LpInvU st U D (List.replicate n 0) :=
  ⟨hD, hnd, fun _ _ hk => (hk (by simp)).elim⟩

/-- A new dictionary name keeps the invariant: every kept mask is unchanged. -/
theorem add {n : Handle} (hinv : LpInvU st U D ws) (hn : n ∉ D) (hlen : D.length < 63) :
    LpInvU st U (D ++ [n]) ws := by
  obtain ⟨_, hnd, hs⟩ := hinv
  have hnd' : (D ++ [n]).Nodup := by
    refine List.nodup_append.mpr ⟨hnd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_singleton] at hb
    subst hb; subst hab
    exact hn ha
  refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega, hnd', fun i hi hk => ?_⟩
  obtain ⟨hnode, hm⟩ := hs i hi hk
  exact ⟨hnode, hm.mono hnd'⟩

/-- A slot with a nonzero key gives the claim of its mask for the key's used names. -/
theorem hit (hinv : LpInvU st U D ws) {i : Nat} (hi : 2 * i + 1 < ws.length) (hk : ws[2 * i] ≠ 0) :
    Claim D (U ws[2 * i].toNat) ws[2 * i + 1] :=
  (hinv.2.2 i hi hk).2

/-- Writing a slot whose claim holds keeps the invariant. -/
theorem write_slot (hinv : LpInvU st U D ws) (i : Nat) {k m : BitVec 64}
    (hs : SlotOKU st U D k m) : LpInvU st U D ((ws.set (2 * i) k).set (2 * i + 1) m) := by
  obtain ⟨hD, hnd, hsl⟩ := hinv
  refine ⟨hD, hnd, fun j hj => ?_⟩
  simp only [List.length_set] at hj
  by_cases hij : i = j
  · subst hij
    have h1 : ¬ (2 * i + 1 = 2 * i) := by omega
    simp only [List.getElem_set, h1, ite_false, ite_true]
    exact hs
  · have h1 : ¬ (2 * i + 1 = 2 * j) := by omega
    have h2 : ¬ (2 * i = 2 * j) := by omega
    have h3 : ¬ (2 * i + 1 = 2 * j + 1) := by omega
    have h4 : ¬ (2 * i = 2 * j + 1) := by omega
    simp only [List.getElem_set, h1, h2, h3, h4, ite_false]
    exact hsl j hj

/-- **`.write`.** Slot `i` := (key `k`, mask `m`), with `k` a node of the store and the claim of `m` for `k`'s
used names. -/
theorem write (hinv : LpInvU st U D ws) (i : Nat) {k m : BitVec 64}
    (hn : st.nodes[k.toNat]? ≠ none) (hm : Claim D (U k.toNat) m) :
    LpInvU st U D ((ws.set (2 * i) k).set (2 * i + 1) m) :=
  hinv.write_slot i (fun _ => ⟨hn, hm⟩)

theorem length_le (hinv : LpInvU st U D ws) : D.length ≤ 63 := hinv.1

theorem nodup (hinv : LpInvU st U D ws) : D.Nodup := hinv.2.1

end LpInvU

/-! ## 4. The dictionary words -/

/-- The 64 dictionary words hold the names of `D` at their indices (the words from `D.length` on are free). -/
def DictOK (D : List Handle) (dw : List (BitVec 32)) : Prop :=
  dw.length = 64 ∧ ∀ (j : Nat) (hj : j < D.length), (dw.getD j 0#32).toNat = D[j]

/-- A new name at index `D.length`. -/
theorem DictOK.add {D : List Handle} {dw : List (BitVec 32)} (hd : DictOK D dw) {n : Handle} (hn : n < 2 ^ 32)
    (hl : D.length < 64) : DictOK (D ++ [n]) (dw.set D.length (BitVec.ofNat 32 n)) := by
  obtain ⟨hlen, hj⟩ := hd
  refine ⟨by rw [List.length_set, hlen], fun j hjl => ?_⟩
  simp only [List.length_append, List.length_cons, List.length_nil] at hjl
  rw [List.getD_eq_getElem?_getD]
  by_cases hjD : j = D.length
  · subst hjD
    rw [List.getElem?_set_self (by omega), Option.getD_some, List.getElem_append_right (by omega)]
    simp only [Nat.sub_self, List.getElem_cons_zero, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hn
  · rw [List.getElem?_set_ne (Ne.symm hjD), ← List.getD_eq_getElem?_getD, hj j (by omega),
      List.getElem_append_left (by omega)]

/-- The name at index `j < D.length` read from the words. -/
theorem DictOK.get {D : List Handle} {dw : List (BitVec 32)} (hd : DictOK D dw) {j : Nat} (hj : j < D.length) :
    (dw.getD j 0#32).toNat = D[j] := hd.2 j hj

end ConLecheX86.Hand.Lp
