import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.Prove.F11.GenView
import X86WP.Heap.Narrow
import X86WP.Heap.Bridge

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.Prove.F11.G4.P6

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdFits)

/-! ## Words from bytes -/

/-! ## A CCT: a copy out, a copy back -/

/-- The body of `CctRO` at the words `cw`. -/
def CctROw [XHost] (X : BitVec 64) (x : ClassCtor) (cw : List (BitVec 64)) : SepProp :=
  ⌜CctOK x cw ∧ RdOK X 24 ∧ RdOK (cctKinds cw) (8 * x.kinds.length)⌝ ∗
    (X ↦₆₄ᵣ* cw) ∗ (cctKinds cw ↦₆₄ᵣ* x.kinds.map kindWord)

variable [XHost]

theorem cctRO_eq (X : BitVec 64) (x : ClassCtor) : CctRO X x = ∃∗ cw, CctROw X x cw := rfl

theorem roPlain_cctRO (X : BitVec 64) (x : ClassCtor) : ROPlain (CctRO X x) :=
  ROPlain.sepExists fun _ =>
    (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (ROPlain.pointsToWords64RO _ _))

/-- The address of CCT `j` of the CCTL at `as[c]` (`CCTL_FIRST` = 8, `CCT_BYTES` = 24). -/
def cctAt (as : List (BitVec 64)) (c j : Nat) : BitVec 64 :=
  as.getD c 0#64 + 8#64 + BitVec.ofNat 64 (24 * j)

omit [XHost] in
theorem addr24_step (b : BitVec 64) (j : Nat) :
    b + 24#64 + BitVec.ofNat 64 (24 * j) = b + BitVec.ofNat 64 (24 * (j + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem cctArr_split : ∀ (j : Nat) (b : BitVec 64) (xs : List ClassCtor) (hj : j < xs.length),
    cctArrRO b xs = (cctArrRO b (xs.take j) ∗ (CctRO (b + BitVec.ofNat 64 (24 * j)) xs[j] ∗
      cctArrRO (b + BitVec.ofNat 64 (24 * (j + 1))) (xs.drop (j + 1))))
  | 0, b, x :: xs, _ => by
    simp only [cctArrRO, List.take_zero, emp_sepConj, List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero]
    congr 1
    · congr 1; exact (BitVec.add_zero b).symm
  | j + 1, b, x :: xs, hj => by
    rw [cctArrRO, cctArr_split j (b + 24#64) xs (by simpa using hj)]
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, cctArrRO, addr24_step]
    rw [sepConj_assoc]

theorem cctls_split : ∀ (c : Nat) (as : List (BitVec 64)) (xss : List (List ClassCtor)) (ha : c < as.length)
    (hx : c < xss.length),
    cctlsRO as xss = (cctlsRO (as.take c) (xss.take c) ∗ (CctlRO as[c] xss[c] ∗
      cctlsRO (as.drop (c + 1)) (xss.drop (c + 1))))
  | 0, a :: as, xs :: xss, _, _ => by
    simp only [cctlsRO, List.take_zero, emp_sepConj, List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero]
  | c + 1, a :: as, xs :: xss, ha, hx => by
    rw [cctlsRO, cctls_split c as xss (by simpa using ha) (by simpa using hx)]
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, cctlsRO]
    rw [sepConj_assoc]

omit [XHost] in
theorem getD_of_lt {α : Type} (l : List α) (d : α) {i : Nat} (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-! ## A whole CCTL lent read-only (the scan by name reads every CCT of the class) -/

theorem roPlain_cctArr : ∀ (b : BitVec 64) (xs : List ClassCtor), ROPlain (cctArrRO b xs)
  | _, [] => ROPlain.emp
  | b, x :: xs => (roPlain_cctRO b x).sepConj (roPlain_cctArr (b + 24#64) xs)

theorem roPlain_cctl (a : BitVec 64) (xs : List ClassCtor) : ROPlain (CctlRO a xs) :=
  (ROPlain.pure _).sepConj ((ROPlain.pointsTo64RO _ _).sepConj (roPlain_cctArr _ _))

theorem cctls_split' {as : List (BitVec 64)} {xss : List (List ClassCtor)} {c : Nat} (ha : c < as.length)
    (hx : c < xss.length) :
    cctlsRO as xss = (CctlRO (as.getD c 0#64) (xss.getD c []) ∗
      (cctlsRO (as.take c) (xss.take c) ∗ cctlsRO (as.drop (c + 1)) (xss.drop (c + 1)))) := by
  rw [cctls_split c as xss ha hx, getD_of_lt _ _ ha, getD_of_lt _ _ hx]; ac_rfl

/-- **Lend a CCTL** (a state): `G_CTORS` opened, its words `as` kept as a read-only copy (the pin) and a copy of the
CCTL of class `c`, the G staying whole. -/
theorem sat_ctors_lend {m : Mem 64} {A : BitVec 64} {xss : List (List ClassCtor)} {c : Nat} {F : SepProp}
    (hx : c < xss.length) (h : m ⊨ CtorsRO A xss ∗ F) :
    ∃ as : List (BitVec 64), as.length = xss.length ∧ RdOK A (8 * as.length) ∧
      m ⊨ CtorsRO A xss ∗ ((A ↦₆₄ᵣ* as) ∗ (CctlRO (as.getD c 0#64) (xss.getD c []) ∗ F)) := by
  unfold CtorsRO at h
  rw [sepExists_sepConj] at h
  obtain ⟨hh, ⟨as, hp⟩, hk⟩ := h
  dsimp only at hp
  have h1 : m ⊨ (⌜as.length = xss.length ∧ RdOK A (8 * as.length)⌝ ∗ (A ↦₆₄ᵣ* as) ∗ cctlsRO as xss) ∗ F :=
    ⟨hh, hp, hk⟩
  have hp' : as.length = xss.length ∧ RdOK A (8 * as.length) := by
    obtain ⟨_, ⟨_, _, -, -, p₁, -⟩, -⟩ := h1
    rw [pure_sepConj] at p₁; exact p₁.1
  refine ⟨as, hp'.1, hp'.2, ?_⟩
  have ha : c < as.length := hp'.1 ▸ hx
  rw [cctls_split' ha hx] at h1
  have h2 := Satisfies.mono (sepConj_mono_left (sepConj_mono_right (sepConj_mono
    (Lend.dup (ROPlain.pointsToWords64RO A as)) (sepConj_mono_left (Lend.dup (roPlain_cctl _ _)))))) h1
  unfold CtorsRO
  rw [sepExists_sepConj]
  refine Satisfies.mono (entails_trans ?_ (sepExists_intro as)) h2
  try dsimp only
  rw [cctls_split' ha hx]
  exact Entails.of_eq (by ac_rfl)

/-! ## At the level of a G -/

/-- The parts of a G other than `G_CTORS`. -/
def groRest (a : BitVec 64) (g : ClassGen) (q : GGhost) : SepProp :=
  ⌜GOK g q.gw ∧ RdOK a 64 ∧ q.rd.slots = g.slots ∧ RdFits q.rd q.Ps ∧ RdOK (gRD q.gw) 24 ∧
      RdOK q.SA (24 * q.rd.slots.length)⌝ ∗ (a ↦₆₄ᵣ* q.gw) ∗
    HsRO (gParams q.gw) g.params ∗ msRO (gMS q.gw) g.cls ∗ HsRO (gFormers q.gw) g.formerTys ∗
    RdRO (gRD q.gw) q.rd g.cls.length q.SA q.RC q.Ps ∗ HsRO (gPre q.gw) g.pre

theorem gro_eq (a : BitVec 64) (g : ClassGen) (q : GGhost) :
    GRO a g q = (CtorsRO (gCtors q.gw) g.ctors ∗ groRest a g q) := by
  unfold GRO GROw groRest; ac_rfl

/-- **Lend the CCTL of class `c` of a G** (a state): the pin (`G_CTORS`'s words `as`) and the CCTL as read-only
copies, the G staying whole. -/
theorem sat_gro_lend {m : Mem 64} {a : BitVec 64} {g : ClassGen} {q : GGhost} {c : Nat} {F : SepProp}
    (hx : c < g.ctors.length) (h : m ⊨ GRO a g q ∗ F) :
    ∃ as : List (BitVec 64), as.length = g.ctors.length ∧ RdOK (gCtors q.gw) (8 * as.length) ∧
      m ⊨ GRO a g q ∗ ((gCtors q.gw ↦₆₄ᵣ* as) ∗ (CctlRO (as.getD c 0#64) (g.ctors.getD c []) ∗ F)) := by
  rw [gro_eq, sepConj_assoc] at h
  obtain ⟨as, h1, h2, h3⟩ := sat_ctors_lend hx h
  refine ⟨as, h1, h2, ?_⟩
  rw [gro_eq]; xsep h3

/-- The CCTL at `a` without its CCT `j`. -/
def cctlHole (a : BitVec 64) (xs : List ClassCtor) (j : Nat) : SepProp :=
  ⌜RdOK a 8 ∧ xs.length < 2 ^ 64⌝ ∗ (a ↦₆₄ᵣ BitVec.ofNat 64 xs.length) ∗
    (cctArrRO (a + 8#64) (xs.take j) ∗ cctArrRO (a + 8#64 + BitVec.ofNat 64 (24 * (j + 1))) (xs.drop (j + 1)))

/-- **A CCTL opened at its CCT `j`.** -/
theorem cctl_focus {a : BitVec 64} {xs : List ClassCtor} {j : Nat} (hj : j < xs.length) :
    CctlRO a xs = (CctRO (a + 8#64 + BitVec.ofNat 64 (24 * j)) (xs.getD j default) ∗ cctlHole a xs j) := by
  rw [CctlRO, cctArr_split j _ xs hj, cctlHole, getD_of_lt _ _ hj]; ac_rfl

end ConLecheX86.Prove.F11.G4.P6
