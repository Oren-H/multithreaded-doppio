import ConLecheX86.Hand.Prove.F7.DomMatch.GoFacts
import ConLecheX86.M3a.InstRevLink

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Hand.Prove.F7.DomMatch.Go

/-- **The term `h` fits the range at the cursor `d`.** -/
def Fits (x : GoA) (h d : Nat) : Prop :=
  (∀ v ∈ x.cs, lbrCut x.st v.toNat 0 = true) ∧ ∀ E, x.st.decodeE h = some E → E.looseBVarsBounded (d + x.cs.length) = true

theorem fits_app {x : GoA} {h f a d : Nat} (hwf : x.st.WF) (hd : (x.st.decodeE h).isSome) (hv : x.st.viewE? h = some (.app f a)) (hF : Fits x h d) :
    Fits x f d ∧ Fits x a d := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  have hb := hF.2 E hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE
  have hE' : opt2 Expr.app (x.st.decodeE f) (x.st.decodeE a) = some E := hE
  rw [ConLecheX86.Link.opt2_eq_some] at hE'
  obtain ⟨ef, ea, hf, ha, rfl⟩ := hE'
  simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
  exact ⟨⟨hF.1, fun E' h' => by rw [hf] at h'; cases h'; exact hb.1⟩, ⟨hF.1, fun E' h' => by rw [ha] at h'; cases h'; exact hb.2⟩⟩

/-- A lambda or an arrow: its type at the cursor, its body one further. -/
theorem fits_bin {x : GoA} {h ty b d : Nat} (hwf : x.st.WF) (hd : (x.st.decodeE h).isSome)
    (hv : x.st.viewE? h = some (.lam ty b) ∨ x.st.viewE? h = some (.forallE ty b)) (hF : Fits x h d) : Fits x ty d ∧ Fits x b (d + 1) := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  have hb := hF.2 E hE
  have e : d + 1 + x.cs.length = d + x.cs.length + 1 := by omega
  rcases hv with hv | hv
  · rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE
    have hE' : opt2 Expr.lam (x.st.decodeE ty) (x.st.decodeE b) = some E := hE
    rw [ConLecheX86.Link.opt2_eq_some] at hE'
    obtain ⟨et, eb, ht, hbd, rfl⟩ := hE'
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    exact ⟨⟨hF.1, fun E' h' => by rw [ht] at h'; cases h'; exact hb.1⟩, ⟨hF.1, fun E' h' => by rw [hbd] at h'; cases h'; rw [e]; exact hb.2⟩⟩
  · rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE
    have hE' : opt2 Expr.forallE (x.st.decodeE ty) (x.st.decodeE b) = some E := hE
    rw [ConLecheX86.Link.opt2_eq_some] at hE'
    obtain ⟨et, eb, ht, hbd, rfl⟩ := hE'
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    exact ⟨⟨hF.1, fun E' h' => by rw [ht] at h'; cases h'; exact hb.1⟩, ⟨hF.1, fun E' h' => by rw [hbd] at h'; cases h'; rw [e]; exact hb.2⟩⟩

/-- **A variable past the cursor has its place in the range.** -/
theorem fits_bvar {x : GoA} {h i d : Nat} (hwf : x.st.WF) (hv : x.st.viewE? h = some (.bvar i)) (hF : Fits x h d) (hdi : d ≤ i) : i - d < x.cs.length := by
  have hb := hF.2 (.bvar i) (by rw [ConLecheX86.Link.decodeE_of_view hwf hv])
  simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb
  omega

end ConLecheX86.Hand.Prove.F7.DomMatch.Go
