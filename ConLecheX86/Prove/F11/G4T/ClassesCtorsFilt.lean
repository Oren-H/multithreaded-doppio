import ConLecheX86.Prove.F11.G4T.ClassesCtorsEntry
import ConLecheX86.Pilot.WordArrays

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T.ClassesCtors

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4T.Code.IbClassesCtors (code code_eq_text)
open ConLecheX86.WordArrays (wordsRO_splitB pointsToWords64_append)

/-! ## The filter's addresses, one entry at a time -/

/-- `esAddrs` over one more entry. -/
theorem esAddrs_take_succ {as : List (BitVec 64)} {nfs : List NestCtorNf} {C : Handle} {i : Nat}
    (hi : i < nfs.length) (hl : as.length = nfs.length) :
    esAddrs (as.take (i + 1)) (nfs.take (i + 1)) C =
      esAddrs (as.take i) (nfs.take i) C ++ (if nfs[i].ctor == C then [as.getD i 0#64] else []) := by
  have hia : i < as.length := by omega
  simp only [esAddrs]
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hia, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some]
  rw [List.zip_append (by simp; omega)]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.filter_append, List.map_append]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hia, Option.getD_some]
  by_cases h : nfs[i].ctor == C <;> simp [List.filter, h]

/-- `esAddrs` is at most as long as the entries. -/
theorem esAddrs_length_le (as : List (BitVec 64)) (nfs : List NestCtorNf) (C : Handle) :
    (esAddrs as nfs C).length ≤ nfs.length := by
  simp only [esAddrs, List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp only [List.length_zip]; exact Nat.min_le_right _ _)

/-! ## Opening the memory assertion inside a block -/

variable [XHost]

/-- The NFS cells around cell `c`. -/
theorem cc_nfsCells_split (as : List (BitVec 64)) (es : List NestCtorNf) (c : Nat) (hc : c < es.length)
    (hl : as.length = es.length) :
    nfsCellsRO as es = nfsCellsRO (as.take c) (es.take c) ∗ (NfsRO (as.getD c 0#64) es[c] ∗
      nfsCellsRO (as.drop (c + 1)) (es.drop (c + 1))) := by
  induction c generalizing as es with
  | zero =>
    match as, es, hc, hl with
    | [], [], hc, _ => exact absurd hc (Nat.not_lt_zero _)
    | [], _ :: _, _, hl => exact absurd hl (by simp)
    | _ :: _, [], hc, _ => exact absurd hc (Nat.not_lt_zero _)
    | a :: as, e :: es, _, _ =>
      simp only [nfsCellsRO, List.take_zero, List.getD_cons_zero, List.getElem_cons_zero, List.drop_succ_cons,
        List.drop_zero, emp_sepConj]
  | succ c ih =>
    match as, es, hc, hl with
    | [], [], hc, _ => exact absurd hc (Nat.not_lt_zero _)
    | [], _ :: _, _, hl => exact absurd hl (by simp)
    | _ :: _, [], hc, _ => exact absurd hc (Nat.not_lt_zero _)
    | a :: as, e :: es, hc, hl =>
      simp only [List.length_cons] at hc hl
      simp only [nfsCellsRO, List.take_succ_cons, List.getD_cons_succ, List.getElem_cons_succ, List.drop_succ_cons]
      rw [ih as es (by omega) (by omega), sepConj_assoc]

/-- A fact of a factor `X` of the memory assertion (`X ⊢ ⌜φ⌝ ∗ X`: the factor keeps it), taken without consuming. -/
theorem cc_fact {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P X F : SepProp} (hP : P ⊢ X ∗ F) (hX : X ⊢ ⌜φ⌝ ∗ X)
    (h : φ → wpS p Q E s (SepProp.Satisfies P)) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hx, -⟩ := SepProp.Satisfies.mono (entails_trans hP (sepConj_mono_left hX)) hm
  rw [sepConj_assoc, pure_sepConj] at hx
  exact h hx.1 m hm

/-- A CS array keeps the fact that its words stand for the constructors. -/
theorem cc_csRO_keep {C : BitVec 64} {cs : List (CValH × Nat)} {Loc : BitVec 64 → List Handle → Prop} :
    CsRO C cs Loc ⊢ ⌜∃ cw, CsRep cs cw⌝ ∗ CsRO C cs Loc := by
  intro h hp
  rw [pure_sepConj]
  refine ⟨?_, hp⟩
  obtain ⟨cw, hx⟩ := hp
  dsimp only at hx
  rw [pure_sepConj] at hx
  exact ⟨cw, hx.1.1⟩

/-- Open an NFS cell of the memory assertion: its words `nw`, with their facts. -/
theorem cc_open_nfs {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {c : BitVec 64} {e : NestCtorNf} (hP : P ⊢ NfsRO c e ∗ F)
    (h : ∀ nw, NfsOK e nw → RdOK c 40 →
      wpS p Q E s (SepProp.Satisfies (((c ↦₆₄ᵣ* nw) ∗ HsRO (nw.getD 2 0#64) e.ds) ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have h1 := SepProp.Satisfies.mono hP hm
  simp only [NfsRO, sepExists_sepConj] at h1
  obtain ⟨hh, ⟨nw, hx⟩, hk⟩ := h1
  dsimp only at hx
  rw [sepConj_assoc, pure_sepConj] at hx
  exact h nw hx.1.1 hx.1.2 m ⟨hh, hx.2, hk⟩

variable (T : TierI)

end ConLecheX86.Prove.F11.G4T.ClassesCtors
