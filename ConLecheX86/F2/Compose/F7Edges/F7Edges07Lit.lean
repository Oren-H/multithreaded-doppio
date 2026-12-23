import ConLecheX86.Prove.F7.LitOkModel
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.ReduceNatC
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Bridge.LitKnot
import ConLecheX86.F2.Prove.F7.SlcLink

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLeche

namespace ConLecheX86.F2.Compose.F7Edges07

open ConLecheX86.Prove.F7 (KSig N1)
open ConLecheX86.F2.Prove.F7 (KView KImg KRep rmC litOkK litByteK)

theorem namesAt_nat_of_hOKW {st : Store} {fe : EnvV} {hs : List (BitVec 32)}
    (hH : ConLecheX86.Prove.View.HOKW fe st hs) :
    ConLecheX86.Prove.F7.LitOk.NamesAt st hs ConLecheX86.Prove.F7.LitOk.natSlots := by
  intro p hp
  have h3 : (hs.getD 3 0#32).toNat = fe.wk.get .natName := (hH.wk .natName).2
  have h4 : (hs.getD 4 0#32).toNat = fe.wk.get .natZeroName := (hH.wk .natZeroName).2
  have h5 : (hs.getD 5 0#32).toNat = fe.wk.get .natSuccName := (hH.wk .natSuccName).2
  have w3 := hH.wkOK .natName
  have w4 := hH.wkOK .natZeroName
  have w5 := hH.wkOK .natSuccName
  simp only [ConLecheX86.Prove.F7.LitOk.natSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h
  · subst h
    simp only [ConLecheX86.Prove.F7.LitOk.slotH]
    rw [h3]
    exact w3
  · subst h
    simp only [ConLecheX86.Prove.F7.LitOk.slotH]
    rw [h4]
    exact w4
  · subst h
    simp only [ConLecheX86.Prove.F7.LitOk.slotH]
    rw [h5]
    exact w5

theorem natLitV_run (fe : EnvV) (s : RState) :
    ConLecheX86.Model.M3c.natLitV fe s = .ok (natLitH s.store fe fe.wk, s) := rfl

theorem rmC_refine_rep [XHost] {V : KView} {α₁ α₂ β : Type}
    {sig₁ : KSig α₁ β} {sig₂ : KSig α₂ β}
    {m₁ : α₁ → EnvV → Bool → RM β} {m₂ : α₂ → EnvV → Bool → RM β}
    {n : Nat} {entry : Int64} (g : α₁ → α₂)
    (hregs : ∀ σ x t, sig₁.regs σ x t → sig₂.regs σ (g x) t)
    (hcells : ∀ x, sig₁.xcells x = sig₂.xcells (g x))
    (hxacc : ∀ x, sig₁.xacc x → sig₂.xacc (g x))
    (hneed : sig₂.need ≤ sig₁.need)
    (hm : ∀ (x : α₁) (fe : EnvV) (e : Bool) (xi : KImg V) (σ : RState), KRep V fe xi σ →
      m₂ (g x) fe e σ = m₁ x fe e σ)
    (hres : ∀ v σ' s, sig₂.res v σ' s → sig₁.res v σ' s)
    (h : (rmC V sig₂ m₂ n).Meets 0 entry) :
    (rmC V sig₁ m₁ n).Meets 0 entry := by
  refine h.refine ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, hr, hrep, hφ, hφ2, hlim, hlo⟩ := hargs
  refine ⟨{ y with a := g y.a }, emp, ?_, ?_, ?_, ?_, fun _ h => h, fun _ _ h => h⟩
  · simp only [rmC, sepConj_emp, hcells]
    exact entails_refl _
  · refine ⟨h14, h15, hregs _ _ _ hr, hrep, hφ, hφ2, hlim, ?_⟩
    dsimp only at hlo ⊢
    omega
  · obtain ⟨hk, hx, ha⟩ := hacc
    exact ⟨hk, hxacc _ hx, ha⟩
  · intro s
    simp only [rmC, sepConj_emp, hcells, pure_sepConj, sepExists]
    rintro hh ⟨v, σ', x', φ', ⟨hok, hrs, hrep', hgeom, hext, hle, hext_pk⟩, hmem⟩
    exact ⟨v, σ', x', φ',
      ⟨by rw [← hm y.a y.fe y.e y.x y.σ hrep]; exact hok, hres _ _ _ hrs, hrep', hgeom, hext, hle, hext_pk⟩, hmem⟩

theorem litNatK_of_litOkK [XHost] {V : KView} {nd : Nat}
    (hRun : ∀ {s : RState} {fe : EnvV} {hs : List (BitVec 32)}, s.store.WF →
      ConLecheX86.Prove.View.HOKW fe s.store hs →
      (Red.natLitHF2 fe).run s = .ok (natLitH s.store fe fe.wk, s))
    (hH : ∀ (fe : EnvV) (xi : KImg V) (σ : RState), KRep V fe xi σ →
      ConLecheX86.Prove.View.HOKW fe σ.store xi.hs ∧ σ.store.WF)
    (h : (litOkK V nd).Meets 0 (Kraken.Labels.label! "lit_ok")) :
    (ConLecheX86.F2.Prove.F7.ReduceNat.litNatK V nd).Meets 0 (Kraken.Labels.label! "lit_ok") := by
  refine rmC_refine_rep (g := fun (_ : Unit) => (⟨1⟩ : N1)) ?hregs ?hcells ?hxacc ?hneed ?hm ?hres h
  case hcells => intro x; rfl
  case hxacc => intro x hx; exact hx
  case hneed => exact Nat.le_refl _
  case hres => intro v σ' s hs; exact hs
  case hregs =>
    intro σ x t hr
    exact ⟨hr, Or.inl rfl⟩
  case hm =>
    intro x fe e xi σ hrep
    obtain ⟨hh, hwf⟩ := hH fe xi σ hrep
    show (Red.natLitHF2 fe).run σ = ConLecheX86.Model.M3c.natLitV fe σ
    rw [hRun hwf hh, natLitV_run]

/-- **`lit_ok` at the mask 4** from its knot form at every mask: the flag of a byte array literal. -/
theorem litByteK_of_litOkK [XHost] {V : KView} {nd : Nat} {entry : Int64} (h : (litOkK V nd).Meets 0 entry) :
    (litByteK V nd).Meets 0 entry := by
  refine rmC_refine_rep (g := fun (_ : Unit) => (⟨4⟩ : N1)) ?hregs ?hcells ?hxacc ?hneed ?hm ?hres h
  case hcells => intro x; rfl
  case hxacc => intro x hx; exact hx
  case hneed => exact Nat.le_refl _
  case hres => intro v σ' s hs; exact hs
  case hregs =>
    intro σ x t hr
    exact ⟨hr, Or.inr (Or.inr rfl)⟩
  case hm =>
    intro x fe e xi σ hrep
    rfl

theorem redNatLitHF2_run_eq_natLitH
    (hnameH : ∀ {s : RState} {n : ConLeche.Name} {h : Handle}, s.store.WF → s.store.decodeN h = some n →
      (Red.nameHF2 n).run s = .ok (h, s))
    {s : RState} {fe : EnvV} {hs : List (BitVec 32)}
    (hwf : s.store.WF) (hH : ConLecheX86.Prove.View.HOKW fe s.store hs) :
    (Red.natLitHF2 fe).run s = .ok (natLitH s.store fe fe.wk, s) := by
  have h3 : (hs.getD 3 0#32).toNat = fe.wk.get .natName := (hH.wk .natName).2
  have h4 : (hs.getD 4 0#32).toNat = fe.wk.get .natZeroName := (hH.wk .natZeroName).2
  have h5 : (hs.getD 5 0#32).toNat = fe.wk.get .natSuccName := (hH.wk .natSuccName).2
  rw [ConLecheX86.F2.Compose.Bridge.LitKnot.natLitHF2_run hnameH hwf (namesAt_nat_of_hOKW hH)]
  congr 1
  simp only [ConLecheX86.Prove.F7.LitOk.found, ConLecheX86.Prove.F7.LitOk.natSlots,
    ConLecheX86.Prove.F7.LitOk.slotH, List.all_cons, List.all_nil, Bool.and_true,
    h3, h4, h5, natLitH, Bool.and_assoc]

end ConLecheX86.F2.Compose.F7Edges07
