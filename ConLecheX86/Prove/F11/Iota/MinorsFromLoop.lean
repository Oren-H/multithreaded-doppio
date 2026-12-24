import ConLecheX86.Prove.F11.Iota.MinorsFromCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Iota.MinorsFrom

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota
open ConLecheX86.Prove.F11.G4.P2 (wpS_sat_ex wpS_sat_pure wpS_sat_ent callEntry_r14' callEntry_rdi
  callEntry_rdi' callEntry_r15' end_any')

/-- `xcallKW hc with y (frame := f)`: a call to an `ibKW` function (`wpS_callKW`), the goals named by its
hypotheses (as `xcallI`). -/
syntax "xcallKW " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallKW $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F11.wpS_callKW _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

variable [XHost] (T : TierI)

omit [XHost] in
/-- A bound variable's index fits its 16-bit field. -/
theorem bvar_fits {st : Store} (hwf : st.WF) {h : Handle} {m : Nat} (hv : st.viewE? h = some (.bvar m)) :
    m < 2 ^ 16 := by
  obtain ⟨ent, he, hn⟩ := node?_eq_some (ConLecheX86.Prove.F11.WalkPureAux.node_of_viewE hv)
  have := hwf.fits h ent he
  rw [hn] at this
  simpa [Node.fits] using this

omit [XHost] in
/-- The buffer after `movl %ebx,(%rcx,%rax,4)` at `rax = |L|`: the found index appended. -/
theorem csv_snoc (cs : List (BitVec 32)) (L : List Nat) (q : Nat) (hL : L.length < cs.length)
    (hcsv : ∀ j (hj : j < L.length), (cs.getD j 0#32).toNat = L[j]) (X : BitVec 32) (hX : X.toNat = q) :
    ∀ j (hj : j < (L ++ [q]).length), ((cs.set L.length X).getD j 0#32).toNat = (L ++ [q])[j] := by
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  rw [List.getD_eq_getElem?_getD]
  by_cases hjL : j < L.length
  · rw [List.getElem?_set_ne (by lia), ← List.getD_eq_getElem?_getD, List.getElem_append_left hjL]
    exact hcsv j hjL
  · have hjq : j = L.length := by lia
    subst hjq
    rw [List.getElem?_set_self hL, Option.getD_some, List.getElem_append_right (Nat.le_refl _)]
    simp [hX]

omit [XHost] in
/-- The compare `cmpq 8(%r15,%rdx,8),%rax` with `rax = t + (q - mot - 1)`: the index word of a bvar node. -/
theorem idx_eq_iff (A Bx Bp : BitVec 64) (t q mot m : Nat) (hA : A.toNat = t) (hBx : Bx.toNat = q)
    (hBp : Bp.toNat = mot) (hlt : mot < q) (ht : t ≤ 4000000000) (hq : q < 2 ^ 32) (hm : m < 2 ^ 16) :
    A + (Bx - Bp - 1#64) = BitVec.ofNat 64 m ↔ m = t + (q - 1 - mot) := by
  have hv : (A + (Bx - Bp - 1#64)).toNat = t + (q - 1 - mot) := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  constructor
  · intro h
    have h' := congrArg BitVec.toNat h
    rw [hv, BitVec.toNat_ofNat] at h'
    lia
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [hv, BitVec.toNat_ofNat]
    lia

/-! ## The result -/

end ConLecheX86.Prove.F11.Iota.MinorsFrom

namespace ConLecheX86.Prove.F11.Iota.MinorsFrom

end ConLecheX86.Prove.F11.Iota.MinorsFrom
