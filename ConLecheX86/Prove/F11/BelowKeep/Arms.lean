import ConLecheX86.Prove.F11.BelowKeep.Tier
import ConLecheX86.Prove.F11.BelowKeep.Bodies
import ConLecheX86.Prove.F11.BelowKeep.Levels
import ConLecheX86.Compose.TierF11

open Kraken.X64

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot

namespace ConLecheX86.Prove.F11.BelowKeep.ArmsKeep

local notation "CW" => knotCore m3Bodies
local notation "KW" => ConLecheX86.Compose.Tier.theColdM3

/-! ## The hypotheses: the pin arms and the quotient record -/

/-- The structural Nat operation's pin extends the store. -/
def NatOpKeep : Prop :=
  ∀ {wk : Wk} {V : EnvV} {ci : CInfoH} {σ σ' : RState} {u : Unit},
    ConLecheX86.Compose.Tier.theColdM3.natOpArmH wk V ci σ = .ok (u, σ') → ExtTop σ.store σ'.store

/-- The check of a certified byte array operation extends the store (`byteOpArmH_extTop`). -/
def ByteOpKeep : Prop :=
  ∀ {wk : Wk} {V : EnvV} {ci : CInfoH} {σ σ' : RState} {u : Unit},
    ConLecheX86.Compose.Tier.theColdM3.byteOpArmH wk V ci σ = .ok (u, σ') → ExtTop σ.store σ'.store

def OfListKeep : Prop :=
  ∀ {pins : List NatOpPinSet} {pst : Pins.PinSt} {inl : Handle × Handle} {wk : Wk} {V : EnvV} {ci : CInfoH}
    {σ : RState} {p : Pins.PinSt} {σ' : RState},
    ConLecheX86.Compose.Tier.theColdM3.ofListGateH pins pst inl wk V ci σ = .ok (p, σ') → ExtTop σ.store σ'.store

/-- The Nat.div/mod pin extends the store. -/
def DivModKeep : Prop :=
  ∀ {pins : List NatOpPinSet} {pst : Pins.PinSt} {inl : Handle × Handle} {wk : Wk} {V : EnvV} {ci : CInfoH}
    {σ : RState} {p : Pins.PinSt} {σ' : RState},
    ConLecheX86.Compose.Tier.theColdM3.divModPinH pins pst inl wk V ci σ = .ok (p, σ') → ExtTop σ.store σ'.store

/-- The reduction pin extends the store. -/
def ReduceKeep : Prop :=
  ∀ {wk : Wk} {V : EnvV} {ci : CInfoH} {x : Handle} {σ : RState} {u : Unit} {σ' : RState},
    ConLecheX86.Compose.Tier.theColdM3.reducePinH wk V ci x σ = .ok (u, σ') → ExtTop σ.store σ'.store

/-- The interned quotient record extends the store. -/
def QuotAtKeep : Prop :=
  ∀ (st : Store) (k : QuotKind) (cv : CValH) (c : CInfoH) (st' : Store),
    ConLecheX86.Compose.Tier.theColdM3.quotAtH st k cv = some (c, st') → ExtTop st st'

/-! ## The writers -/

/-- **A core run that extends the store, lifted** (every core). -/
theorem liftC_extTop {C : CoreI} {α : Type} {m : WM C.CS α} {σ σ' : DS C} {a : α}
    (hm : ∀ (c : C.CS) (a : α) (c' : C.CS), m c = .ok (a, c') → ExtTop (C.store c) (C.store c'))
    (h : liftC C m σ = .ok (a, σ')) : ExtTop (C.store σ.core) (C.store σ'.core) := by
  unfold liftC at h
  split at h
  next a' c' hmc =>
    cases h
    exact hm _ _ _ hmc
  next => cases h

/-- **A core run that extends the store and gives the next pin state, lifted** (every core). -/
theorem pinC_extTop {C : CoreI} {m : WM C.CS Pins.PinSt} {σ σ' : DS C}
    (hm : ∀ (c : C.CS) (p : Pins.PinSt) (c' : C.CS), m c = .ok (p, c') → ExtTop (C.store c) (C.store c'))
    (h : pinC C m σ = .ok ((), σ')) : ExtTop (C.store σ.core) (C.store σ'.core) := by
  unfold pinC at h
  split at h
  next p c' hmc =>
    cases h
    exact hm _ _ _ hmc
  next => cases h

/-- **The install of one constant extends the store**: it writes the name word (`setDecl`) and the two literal bits
(`setLitRes`) only; nodes, index, `top` and `cap` are those of the store before. -/
theorem installH_extTop {c : CInfoH} {σ σ' : DS CW} (h : installH CW c σ = .ok ((), σ')) :
    ExtTop σ.core.store σ'.core.store := by
  simp only [installH, Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  show ExtTop σ.core.store (if _ then _ else _)
  split
  · exact ExtTop.of_same rfl rfl rfl rfl rfl
  · exact ExtTop.of_same rfl rfl rfl rfl rfl

/-- **`installBasisDecl` extends the store**: a check of the name, then the install. -/
theorem installBasisH_extTop {c : CInfoH} {σ σ' : DS CW} (h : installBasisH CW c σ = .ok ((), σ')) :
    ExtTop σ.core.store σ'.core.store := by
  unfold installBasisH at h
  split at h
  · cases h
  · exact installH_extTop h

/-! ## The arms -/

/-- **`checkConstantVal` at the boundary view extends the store** (`TierLaw.ccvAt_extTop_knotCore`, lifted). -/
theorem checkConstantValM_extTop {cv : CValH} {a b c : Bool} {σ σ' : DS CW}
    (h : checkConstantValM CW KW cv a b c σ = .ok ((), σ')) : ExtTop σ.core.store σ'.core.store := by
  unfold checkConstantValM at h
  exact liftC_extTop (fun c0 u c1 hc => TierLaw.ccvAt_extTop_knotCore KW
    (fun fe => Bodies.knotKeepsX_m3 fe knotFuel false) _ cv a b c c0 u c1 hc) h

/-- **The value checks extend the store**: pure reads of the store, `resolveAt` (state unchanged), then the
knot's `infer` and `defeq` at `knotFuel`. -/
theorem valueM_extTop {cv : CValH} {v : Handle} {σ σ' : DS CW} (h : valueM CW KW cv v σ = .ok ((), σ')) :
    ExtTop σ.core.store σ'.core.store := by
  unfold valueM at h
  dsimp only at h
  repeat' split at h
  all_goals try cases h
  all_goals
    have e0 := KeepsFlagsTier.resolveAt_state ‹Arms.resolveAt _ _ _ _ _ = .ok _›
    subst e0
    exact ((Bodies.knotKeepsX_m3 (EnvV.ofT σ.env σ.wk) knotFuel false).infer _ _ _ _ _
        ‹(knotCore m3Bodies).infer _ _ _ _ = .ok _›).trans
      ((Bodies.knotKeepsX_m3 (EnvV.ofT σ.env σ.wk) knotFuel false).defeq _ _ _ _ _ _
        ‹(knotCore m3Bodies).defeq _ _ _ _ _ = .ok _›)

/-- **A theorem's type is a proposition: the check extends the store**: the knot's `infer` and `ensureSort`, the
zero level interned (one `Store.intern`), the level compare. -/
theorem propM_extTop {cv : CValH} {σ σ' : DS CW} (h : propM CW cv σ = .ok ((), σ')) :
    ExtTop σ.core.store σ'.core.store := by
  unfold propM at h
  dsimp only at h
  repeat' split at h
  all_goals try cases h
  all_goals
    have e1 := (Bodies.knotKeepsX_m3 (EnvV.ofT σ.env σ.wk) knotFuel false).infer _ _ _ _ _
      ‹(knotCore m3Bodies).infer _ _ _ _ = .ok _›
    have e2 := TierLaw.kExtKeep_ensureSortK (Bodies.knotKeepsX_m3 (EnvV.ofT σ.env σ.wk) knotFuel false) _ _ _ _ _
      ‹(knotCore m3Bodies).ensureSort _ _ _ _ = .ok _›
    have e3 := intern_extTop (v := .l .zero) ‹Store.mkLZero _ = some _›
    have e4 := Levels.isEquivLH_dkX _ _ _ _ _ ‹(knotCore m3Bodies).isEquivL _ _ _ = .ok _›
    exact e1.trans (e2.trans (e3.trans e4))

/-- **`checkQuotRecord` extends the store**: pure checks, the interned record (`QuotAtKeep`), the install. -/
theorem quotM_extTop (hq : QuotAtKeep) {k : QuotKind} {cv : CValH} {σ σ' : DS CW}
    (h : quotM CW KW k cv σ = .ok ((), σ')) : ExtTop σ.core.store σ'.core.store := by
  unfold quotM at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | exact (hq _ _ _ _ _ ‹ConLecheX86.Compose.Tier.theColdM3.quotAtH _ _ _ = some _›).trans
        (installBasisH_extTop h)

/-- **The `.defnDecl` arm extends the store.** -/
theorem defnM_extTop (hN : NatOpKeep) (hB : ByteOpKeep) (hD : DivModKeep) (hO : OfListKeep) {cv : CValH} {v : Handle} {hint : ReducibilityHint}
    {σ σ' : DS CW} (h : defnM CW KW cv v hint σ = .ok ((), σ')) : ExtTop σ.core.store σ'.core.store := by
  unfold defnM at h
  split at h
  next => cases h
  next σ1 h1 =>
    split at h
    next => cases h
    next σ2 h2 =>
      dsimp only at h
      split at h
      next => cases h
      next σ3 h3 =>
        split at h
        next => cases h
        next σ4 h4 =>
          split at h
          next => cases h
          next σ5 h5 =>
            split at h
            next => cases h
            next σ6 h6 =>
              have e3 : ExtTop σ2.core.store σ3.core.store := by
                split at h3
                · exact liftC_extTop (fun _ _ _ hc => hN hc) h3
                · cases h3; exact ExtTop.refl _
              have e4 : ExtTop σ3.core.store σ4.core.store := by
                split at h4
                · exact liftC_extTop (fun _ _ _ hc => hB hc) h4
                · cases h4; exact ExtTop.refl _
              have e5 : ExtTop σ4.core.store σ5.core.store := by
                split at h5
                · exact pinC_extTop (fun _ _ _ hc => hD hc) h5
                · cases h5; exact ExtTop.refl _
              have e6 : ExtTop σ5.core.store σ6.core.store := by
                split at h6
                · exact pinC_extTop (fun _ _ _ hc => hO hc) h6
                · cases h6; exact ExtTop.refl _
              exact (checkConstantValM_extTop h1).trans
                ((valueM_extTop h2).trans (e3.trans (e4.trans (e5.trans (e6.trans (installH_extTop h))))))

/-- **The `.thmDecl` arm extends the store.** -/
theorem thmM_extTop {cv : CValH} {v : Handle} {σ σ' : DS CW} (h : thmM CW KW cv v σ = .ok ((), σ')) :
    ExtTop σ.core.store σ'.core.store := by
  unfold thmM at h
  split at h
  next => cases h
  next σ1 h1 =>
    split at h
    next => cases h
    next σ2 h2 =>
      split at h
      next => cases h
      next σ3 h3 =>
        exact (checkConstantValM_extTop h1).trans
          ((propM_extTop h2).trans ((valueM_extTop h3).trans (installH_extTop h)))

/-- **The `.opaqueDecl` arm extends the store.** -/
theorem opaqueM_extTop (hR : ReduceKeep) {cv : CValH} {v : Handle} {σ σ' : DS CW}
    (h : opaqueM CW KW cv v σ = .ok ((), σ')) : ExtTop σ.core.store σ'.core.store := by
  unfold opaqueM at h
  split at h
  next => cases h
  next σ1 h1 =>
    split at h
    next => cases h
    next σ2 h2 =>
      dsimp only at h
      split at h
      next => cases h
      next σ3 h3 =>
        have e3 : ExtTop σ2.core.store σ3.core.store := by
          split at h3
          · exact liftC_extTop (fun _ _ _ hc => hR hc) h3
          · cases h3; exact ExtTop.refl _
        exact (checkConstantValM_extTop h1).trans
          ((valueM_extTop h2).trans (e3.trans (installH_extTop h)))

/-- **The `.axiomDecl` arm extends the store**: the quotient record, or `checkConstantVal` and the pinned
axioms' installs (or nothing, for `sorryAx`). -/
theorem axiomM_extTop (hq : QuotAtKeep) {cv : CValH} {σ σ' : DS CW} (h : axiomM CW KW cv σ = .ok ((), σ')) :
    ExtTop σ.core.store σ'.core.store := by
  unfold axiomM at h
  split at h
  next => exact quotM_extTop hq h
  next =>
    split at h
    next => cases h
    next σ1 h1 =>
      have e1 := checkConstantValM_extTop h1
      dsimp only at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact e1)
        | exact e1.trans (installH_extTop h)

end ConLecheX86.Prove.F11.BelowKeep.ArmsKeep
