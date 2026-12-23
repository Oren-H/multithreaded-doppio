import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.M3a.RedBase
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.Walk.LiftModel

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Link
open ConLecheX86.Prove.Walk

namespace ConLecheX86.F2.Prove.F11.TargetAbs
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.TargetAbs

open_if_ns ConLecheX86.F2.Prove.F11

/-- Every hole is an expression node of the store. -/
def HolesLive (holes : List Handle) (st : Store) : Prop := ∀ c ∈ holes, (st.decodeE c).isSome

theorem HolesLive.ext {holes : List Handle} {st st' : Store} (hl : HolesLive holes st) (hx : Ext st st') :
    HolesLive holes st' := fun c hc => isSome_ext hx (hl c hc)

/-- The const arm's value is the visited node or a hole: it decodes. -/
theorem constVal_dec {names : List Handle} {lvls : Handle} {holes : List Handle} {st : Store} {h n us : Handle}
    (hl : HolesLive holes st) (hd : (st.decodeE h).isSome) :
    (st.decodeE (constVal names lvls holes h n us)).isSome := by
  unfold constVal
  split
  · split
    · rename_i t _
      split
      · rename_i x hx
        exact hl x (List.mem_of_getElem? hx)
      · exact hd
    · exact hd
  · exact hd

/-! ## The run facts of `taw` -/

theorem taw_grows (names : List Handle) (lvls : Handle) (holes : List Handle) :
    ∀ (h : Handle) (st : Store) (r : Handle) (st1 : Store), st.WF → HolesLive holes st →
    (st.decodeE h).isSome → taw names lvls holes h st = some (r, st1) → ConLecheX86.F2.Prove.Walk.GrowsTo st r st1 := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro st r st1 hwf hl hd hrun
  obtain ⟨v, hv⟩ := view_of_isSome hd
  rw [taw, hv] at hrun
  cases v with
  | bvar _ => cases hrun; exact ConLecheX86.F2.Prove.Walk.GrowsTo.refl hwf hd
  | fvar _ _ => cases hrun; exact ConLecheX86.F2.Prove.Walk.GrowsTo.refl hwf hd
  | sort _ => cases hrun; exact ConLecheX86.F2.Prove.Walk.GrowsTo.refl hwf hd
  | natLit _ => cases hrun; exact ConLecheX86.F2.Prove.Walk.GrowsTo.refl hwf hd
  | strLit _ => cases hrun; exact ConLecheX86.F2.Prove.Walk.GrowsTo.refl hwf hd
  | const n us => cases hrun; exact ConLecheX86.F2.Prove.Walk.GrowsTo.refl hwf (constVal_dec hl hd)
  | app f a =>
    obtain ⟨kf, ka⟩ := ConLecheX86.F2.Prove.Walk.kids_app hwf hv
    simp only at hrun
    split at hrun
    · rename_i hc
      cases h1 : taw names lvls holes f st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨f', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        obtain ⟨w1, x1, d1⟩ := ih f hc.1 st f' st₁ hwf hl kf h1
        cases h2 : taw names lvls holes a st₁ with
        | none => rw [h2] at hrun; cases hrun
        | some p2 =>
          obtain ⟨a', st₂⟩ := p2
          rw [h2] at hrun
          simp only at hrun
          obtain ⟨w2, x2, d2⟩ := ih a hc.2 st₁ a' st₂ w1 (hl.ext x1) (isSome_ext x1 ka) h2
          obtain ⟨w3, x3, d3⟩ := ConLecheX86.F2.Prove.Walk.GrowsTo.intern w2 hrun ⟨isSome_ext x2 d1, d2⟩
          exact ⟨w3, (x1.trans x2).trans x3, d3⟩
    · cases hrun
  | lam t b =>
    obtain ⟨kt, kb⟩ := ConLecheX86.F2.Prove.Walk.kids_lam hwf hv
    simp only at hrun
    split at hrun
    · rename_i hc
      cases h1 : taw names lvls holes t st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨t', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        obtain ⟨w1, x1, d1⟩ := ih t hc.1 st t' st₁ hwf hl kt h1
        cases h2 : taw names lvls holes b st₁ with
        | none => rw [h2] at hrun; cases hrun
        | some p2 =>
          obtain ⟨b', st₂⟩ := p2
          rw [h2] at hrun
          simp only at hrun
          obtain ⟨w2, x2, d2⟩ := ih b hc.2 st₁ b' st₂ w1 (hl.ext x1) (isSome_ext x1 kb) h2
          obtain ⟨w3, x3, d3⟩ := ConLecheX86.F2.Prove.Walk.GrowsTo.intern w2 hrun ⟨isSome_ext x2 d1, d2⟩
          exact ⟨w3, (x1.trans x2).trans x3, d3⟩
    · cases hrun
  | forallE t b =>
    obtain ⟨kt, kb⟩ := ConLecheX86.F2.Prove.Walk.kids_forallE hwf hv
    simp only at hrun
    split at hrun
    · rename_i hc
      cases h1 : taw names lvls holes t st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨t', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        obtain ⟨w1, x1, d1⟩ := ih t hc.1 st t' st₁ hwf hl kt h1
        cases h2 : taw names lvls holes b st₁ with
        | none => rw [h2] at hrun; cases hrun
        | some p2 =>
          obtain ⟨b', st₂⟩ := p2
          rw [h2] at hrun
          simp only at hrun
          obtain ⟨w2, x2, d2⟩ := ih b hc.2 st₁ b' st₂ w1 (hl.ext x1) (isSome_ext x1 kb) h2
          obtain ⟨w3, x3, d3⟩ := ConLecheX86.F2.Prove.Walk.GrowsTo.intern w2 hrun ⟨isSome_ext x2 d1, d2⟩
          exact ⟨w3, (x1.trans x2).trans x3, d3⟩
    · cases hrun
  | letE t u b =>
    obtain ⟨kt, ku, kb⟩ := ConLecheX86.F2.Prove.Walk.kids_letE hwf hv
    simp only at hrun
    split at hrun
    · rename_i hc
      cases h1 : taw names lvls holes t st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨t', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        obtain ⟨w1, x1, d1⟩ := ih t hc.1 st t' st₁ hwf hl kt h1
        cases h2 : taw names lvls holes u st₁ with
        | none => rw [h2] at hrun; cases hrun
        | some p2 =>
          obtain ⟨u', st₂⟩ := p2
          rw [h2] at hrun
          simp only at hrun
          obtain ⟨w2, x2, d2⟩ := ih u hc.2.1 st₁ u' st₂ w1 (hl.ext x1) (isSome_ext x1 ku) h2
          cases h3 : taw names lvls holes b st₂ with
          | none => rw [h3] at hrun; cases hrun
          | some p3 =>
            obtain ⟨b', st₃⟩ := p3
            rw [h3] at hrun
            simp only at hrun
            obtain ⟨w3, x3, d3⟩ :=
              ih b hc.2.2 st₂ b' st₃ w2 ((hl.ext x1).ext x2) (isSome_ext (x1.trans x2) kb) h3
            obtain ⟨w4, x4, d4⟩ := ConLecheX86.F2.Prove.Walk.GrowsTo.intern w3 hrun
              ⟨isSome_ext (x2.trans x3) d1, isSome_ext x3 d2, d3⟩
            exact ⟨w4, ((x1.trans x2).trans x3).trans x4, d4⟩
    · cases hrun
  | proj s i x =>
    obtain ⟨ks, kx⟩ := ConLecheX86.F2.Prove.Walk.kids_proj hwf hv
    simp only at hrun
    split at hrun
    · rename_i hc
      cases h1 : taw names lvls holes x st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨x', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        obtain ⟨w1, x1, d1⟩ := ih x hc st x' st₁ hwf hl kx h1
        obtain ⟨w2, x2, d2⟩ := ConLecheX86.F2.Prove.Walk.GrowsTo.intern w1 hrun ⟨isSomeN_ext x1 ks, d1⟩
        exact ⟨w2, x1.trans x2, d2⟩
    · cases hrun

/-- A run that succeeded starts at a node. -/
theorem taw_start {names : List Handle} {lvls : Handle} {holes : List Handle} {h : Handle} {st : Store}
    {p : Handle × Store} (hwf : st.WF) (hrun : taw names lvls holes h st = some p) : (st.decodeE h).isSome := by
  rw [taw] at hrun
  cases hv : st.viewE? h with
  | none => rw [hv] at hrun; cases hrun
  | some v => exact ConLecheX86.F2.Prove.Walk.decodeE_isSome_view hwf hv

theorem taw_rewalk (names : List Handle) (lvls : Handle) (holes : List Handle) :
    ∀ (h : Handle) (st : Store) (r : Handle) (st1 : Store), st.WF → HolesLive holes st →
    (st.decodeE h).isSome → taw names lvls holes h st = some (r, st1) →
    ∀ st2 : Store, Ext st1 st2 → st2.WF → taw names lvls holes h st2 = some (r, st2) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro st r st1 hwf hl hd hrun st2 hx2 hwf2
  have hg := taw_grows names lvls holes h st r st1 hwf hl hd hrun
  have hx02 : Ext st st2 := hg.2.1.trans hx2
  obtain ⟨v, hv⟩ := view_of_isSome hd
  have hv2 := hx02.viewE? hv
  rw [taw, hv] at hrun
  rw [taw, hv2]
  cases v with
  | bvar _ => cases hrun; rfl
  | fvar _ _ => cases hrun; rfl
  | sort _ => cases hrun; rfl
  | natLit _ => cases hrun; rfl
  | strLit _ => cases hrun; rfl
  | const n us => cases hrun; rfl
  | app f a =>
    obtain ⟨kf, ka⟩ := ConLecheX86.F2.Prove.Walk.kids_app hwf hv
    simp only at hrun ⊢
    split at hrun
    · rename_i hc
      rw [dite_eq_left hc]
      cases h1 : taw names lvls holes f st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨f', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        have g1 := taw_grows names lvls holes f st f' st₁ hwf hl kf h1
        cases h2 : taw names lvls holes a st₁ with
        | none => rw [h2] at hrun; cases hrun
        | some p2 =>
          obtain ⟨a', st₂⟩ := p2
          rw [h2] at hrun
          simp only at hrun
          have g2 := taw_grows names lvls holes a st₁ a' st₂ g1.1 (hl.ext g1.2.1) (isSome_ext g1.2.1 ka) h2
          have x3 := ConLecheX86.F2.Prove.Walk.internE_ext g2.1 hrun
          rw [ih f hc.1 st f' st₁ hwf hl kf h1 st2 ((g2.2.1.trans x3).trans hx2) hwf2]
          simp only
          rw [ih a hc.2 st₁ a' st₂ g1.1 (hl.ext g1.2.1) (isSome_ext g1.2.1 ka) h2 st2 (x3.trans hx2) hwf2]
          simp only
          exact ConLecheX86.F2.Prove.Walk.internE_found hwf2 hx2 (ConLecheX86.F2.Prove.Walk.internE_node g2.1 hrun)
    · cases hrun
  | lam t b =>
    obtain ⟨kt, kb⟩ := ConLecheX86.F2.Prove.Walk.kids_lam hwf hv
    simp only at hrun ⊢
    split at hrun
    · rename_i hc
      rw [dite_eq_left hc]
      cases h1 : taw names lvls holes t st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨t', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        have g1 := taw_grows names lvls holes t st t' st₁ hwf hl kt h1
        cases h2 : taw names lvls holes b st₁ with
        | none => rw [h2] at hrun; cases hrun
        | some p2 =>
          obtain ⟨b', st₂⟩ := p2
          rw [h2] at hrun
          simp only at hrun
          have g2 := taw_grows names lvls holes b st₁ b' st₂ g1.1 (hl.ext g1.2.1) (isSome_ext g1.2.1 kb) h2
          have x3 := ConLecheX86.F2.Prove.Walk.internE_ext g2.1 hrun
          rw [ih t hc.1 st t' st₁ hwf hl kt h1 st2 ((g2.2.1.trans x3).trans hx2) hwf2]
          simp only
          rw [ih b hc.2 st₁ b' st₂ g1.1 (hl.ext g1.2.1) (isSome_ext g1.2.1 kb) h2 st2 (x3.trans hx2) hwf2]
          simp only
          exact ConLecheX86.F2.Prove.Walk.internE_found hwf2 hx2 (ConLecheX86.F2.Prove.Walk.internE_node g2.1 hrun)
    · cases hrun
  | forallE t b =>
    obtain ⟨kt, kb⟩ := ConLecheX86.F2.Prove.Walk.kids_forallE hwf hv
    simp only at hrun ⊢
    split at hrun
    · rename_i hc
      rw [dite_eq_left hc]
      cases h1 : taw names lvls holes t st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨t', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        have g1 := taw_grows names lvls holes t st t' st₁ hwf hl kt h1
        cases h2 : taw names lvls holes b st₁ with
        | none => rw [h2] at hrun; cases hrun
        | some p2 =>
          obtain ⟨b', st₂⟩ := p2
          rw [h2] at hrun
          simp only at hrun
          have g2 := taw_grows names lvls holes b st₁ b' st₂ g1.1 (hl.ext g1.2.1) (isSome_ext g1.2.1 kb) h2
          have x3 := ConLecheX86.F2.Prove.Walk.internE_ext g2.1 hrun
          rw [ih t hc.1 st t' st₁ hwf hl kt h1 st2 ((g2.2.1.trans x3).trans hx2) hwf2]
          simp only
          rw [ih b hc.2 st₁ b' st₂ g1.1 (hl.ext g1.2.1) (isSome_ext g1.2.1 kb) h2 st2 (x3.trans hx2) hwf2]
          simp only
          exact ConLecheX86.F2.Prove.Walk.internE_found hwf2 hx2 (ConLecheX86.F2.Prove.Walk.internE_node g2.1 hrun)
    · cases hrun
  | letE t u b =>
    obtain ⟨kt, ku, kb⟩ := ConLecheX86.F2.Prove.Walk.kids_letE hwf hv
    simp only at hrun ⊢
    split at hrun
    · rename_i hc
      rw [dite_eq_left hc]
      cases h1 : taw names lvls holes t st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨t', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        have g1 := taw_grows names lvls holes t st t' st₁ hwf hl kt h1
        cases h2 : taw names lvls holes u st₁ with
        | none => rw [h2] at hrun; cases hrun
        | some p2 =>
          obtain ⟨u', st₂⟩ := p2
          rw [h2] at hrun
          simp only at hrun
          have g2 := taw_grows names lvls holes u st₁ u' st₂ g1.1 (hl.ext g1.2.1) (isSome_ext g1.2.1 ku) h2
          cases h3 : taw names lvls holes b st₂ with
          | none => rw [h3] at hrun; cases hrun
          | some p3 =>
            obtain ⟨b', st₃⟩ := p3
            rw [h3] at hrun
            simp only at hrun
            have g3 := taw_grows names lvls holes b st₂ b' st₃ g2.1 ((hl.ext g1.2.1).ext g2.2.1)
              (isSome_ext (g1.2.1.trans g2.2.1) kb) h3
            have x4 := ConLecheX86.F2.Prove.Walk.internE_ext g3.1 hrun
            rw [ih t hc.1 st t' st₁ hwf hl kt h1 st2
              (((g2.2.1.trans g3.2.1).trans x4).trans hx2) hwf2]
            simp only
            rw [ih u hc.2.1 st₁ u' st₂ g1.1 (hl.ext g1.2.1) (isSome_ext g1.2.1 ku) h2 st2
              ((g3.2.1.trans x4).trans hx2) hwf2]
            simp only
            rw [ih b hc.2.2 st₂ b' st₃ g2.1 ((hl.ext g1.2.1).ext g2.2.1)
              (isSome_ext (g1.2.1.trans g2.2.1) kb) h3 st2 (x4.trans hx2) hwf2]
            simp only
            exact ConLecheX86.F2.Prove.Walk.internE_found hwf2 hx2 (ConLecheX86.F2.Prove.Walk.internE_node g3.1 hrun)
    · cases hrun
  | proj s i x =>
    obtain ⟨ks, kx⟩ := ConLecheX86.F2.Prove.Walk.kids_proj hwf hv
    simp only at hrun ⊢
    split at hrun
    · rename_i hc
      rw [dite_eq_left hc]
      cases h1 : taw names lvls holes x st with
      | none => rw [h1] at hrun; cases hrun
      | some p1 =>
        obtain ⟨x', st₁⟩ := p1
        rw [h1] at hrun
        simp only at hrun
        have g1 := taw_grows names lvls holes x st x' st₁ hwf hl kx h1
        have x2 := ConLecheX86.F2.Prove.Walk.internE_ext g1.1 hrun
        rw [ih x hc st x' st₁ hwf hl kx h1 st2 (x2.trans hx2) hwf2]
        simp only
        exact ConLecheX86.F2.Prove.Walk.internE_found hwf2 hx2 (ConLecheX86.F2.Prove.Walk.internE_node g1.1 hrun)
    · cases hrun

theorem AbsP.mono {names : List Handle} {lvls : Handle} {holes : List Handle} {st st2 : Store}
    {key : BitVec 64} {res : BitVec 32} (hp : AbsP names lvls holes st key res) (hwf : st.WF)
    (hl : HolesLive holes st) (hx : Ext st st2) (hwf2 : st2.WF) : AbsP names lvls holes st2 key res := by
  intro e he hk
  have h1 := hp e he hk
  exact taw_rewalk names lvls holes e st _ st hwf hl (taw_start hwf h1) h1 st2 hx hwf2

/-- A run's own result is a right slot at every larger well-formed store. -/
theorem AbsP.of_run {names : List Handle} {lvls : Handle} {holes : List Handle} {st st1 st2 : Store} {e : Handle}
    {r : Handle} (hwf : st.WF) (hl : HolesLive holes st) (hrun : taw names lvls holes e st = some (r, st1))
    (hx : Ext st1 st2) (hwf2 : st2.WF) (he : e < 2 ^ 32) (hr : r < 2 ^ 32) :
    AbsP names lvls holes st2 (BitVec.ofNat 64 e) (BitVec.ofNat 32 r) := by
  intro e' he' hk
  have hee : e' = e := by
    have := congrArg BitVec.toNat hk
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (show (e : Nat) < 2 ^ 64 from Nat.lt_trans he (by decide)),
      Nat.mod_eq_of_lt (show (e' : Nat) < 2 ^ 64 from Nat.lt_trans he' (by decide))] at this
    exact this.symm
  subst hee
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show (r : Nat) < 2 ^ 32 from hr)]
  exact taw_rewalk names lvls holes e' st r st1 hwf hl (taw_start hwf hrun) hrun st2 hx hwf2

/-! ## The model's run at a tier context: the policy and the fuel -/

/-- The model's memo holds memo-free values only: every entry is a stable visit at the store. -/
def MV (names : List Handle) (lvls : Handle) (holes : List Handle) (memo : Std.HashMap Handle Handle)
    (st : Store) : Prop :=
  ∀ k r, memo[k]? = some r → taw names lvls holes k st = some (r, st)

theorem MV.mono {names : List Handle} {lvls : Handle} {holes : List Handle} {memo : Std.HashMap Handle Handle}
    {st st2 : Store} (hm : MV names lvls holes memo st) (hwf : st.WF) (hl : HolesLive holes st)
    (hx : Ext st st2) (hwf2 : st2.WF) : MV names lvls holes memo st2 := by
  intro k r hk
  have h1 := hm k r hk
  exact taw_rewalk names lvls holes k st r st hwf hl (taw_start hwf h1) h1 st2 hx hwf2

theorem MV.ins {names : List Handle} {lvls : Handle} {holes : List Handle} {memo : Std.HashMap Handle Handle}
    {st : Store} (hm : MV names lvls holes memo st) {h r : Handle}
    (hr : taw names lvls holes h st = some (r, st)) : MV names lvls holes (memo.insert h r) st := by
  intro k r' hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i e; cases hk; rw [← eq_of_beq e]; exact hr
  · exact hm k r' hk

theorem MV.empty (names : List Handle) (lvls : Handle) (holes : List Handle) (st : Store) :
    MV names lvls holes (∅ : Std.HashMap Handle Handle) st := by
  intro k r hk
  rw [Std.HashMap.getElem?_empty] at hk
  cases hk

variable (T : TierI)

/-- An intern at the tier context: the store's `internE`, the state's store replaced. -/
theorem internE_runF2 {σ : RState} {v : NodeE} {r : Handle} {st' : Store} (hc : (Node.e v).chunk2 = false)
    (h : σ.store.internE2 v = some (r, st')) :
    (@internEF2 RState T.I v).run σ = .ok (r, { σ with store := st' }) := by
  rw [ConLecheX86.F2.Prove.F11.tier_internE T]
  unfold Red.mkEF2
  have h2 : σ.store.intern2 (.e v) = some (r, st') := h
  simp only [Red.runW, StateT.run, Store.internE2, h, h2, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    Except.pure, set, StateT.set, Except.bind]

/-- **The model's walk at a tier context IS the memo-free walk** (handle and store), for every memo that holds
memo-free values and every fuel above a third of the handle. -/
theorem targetAbsGo_run (names : List Handle) (lvls : Handle) (holes : List Handle) :
    ∀ (fuel : Nat) (h : Handle) (σ : RState) (memo : Std.HashMap Handle Handle) (r : Handle) (st1 : Store),
    σ.store.WF → HolesLive holes σ.store → (σ.store.decodeE h).isSome → h < 3 * fuel →
    MV names lvls holes memo σ.store → taw names lvls holes h σ.store = some (r, st1) →
    ∃ memo', MV names lvls holes memo' st1 ∧
      (@targetAbsGoF2 RState T.I names lvls holes memo fuel h).run σ = .ok ((r, memo'), { σ with store := st1 })
  | 0, h, σ, memo, r, st1, _, _, _, hlt, _, _ => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, h, σ, memo, r, st1, hwf, hl, hd, hlt, hm, hrun => by
    letI : IndCtx RState := T.I
    obtain ⟨v, hv⟩ := view_of_isSome hd
    have hv' : (IndCtx.store σ).viewE? h = some v := by rw [T.store_eq]; exact hv
    have hk := WalkPureAux.kids hwf hv
    have fl := fun {c : Nat} (hc : c + 3 ≤ h) => WalkPureAux.fuel_lt hc hlt
    have hg := taw_grows names lvls holes h σ.store r st1 hwf hl hd hrun
    have hrun' := hrun
    rw [taw, hv] at hrun'
    rw [targetAbsGoF2.eq_2, StateT.run_bind, WalkPureAux.view_run hv', WalkPureAux.ok_bind]
    cases v with
    | bvar _ => cases hrun'; exact ⟨memo, hm, rfl⟩
    | fvar _ _ => cases hrun'; exact ⟨memo, hm, rfl⟩
    | sort _ => cases hrun'; exact ⟨memo, hm, rfl⟩
    | natLit _ => cases hrun'; exact ⟨memo, hm, rfl⟩
    | strLit _ => cases hrun'; exact ⟨memo, hm, rfl⟩
    | const n us =>
      cases hrun'
      refine ⟨memo, hm, ?_⟩
      unfold constVal
      dsimp only
      cases hu : (us == lvls) with
      | false => simp only [hu, Bool.false_eq_true, ite_false]; rfl
      | true =>
        simp only [hu, ite_true]
        cases hf : names.findIdx? (· == n) with
        | none => rfl
        | some t =>
          simp only
          cases hh : holes[t]? with
          | none => rfl
          | some x => rfl
    | app f a =>
      obtain ⟨⟨_, kf3⟩, ⟨_, ka3⟩⟩ := hk
      obtain ⟨kf, ka⟩ := ConLecheX86.F2.Prove.Walk.kids_app hwf hv
      dsimp only
      cases hmh : memo[h]? with
      | some r0 =>
        have e := (hm h r0 hmh).symm.trans hrun
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨memo, hm, rfl⟩
      | none =>
        simp only at hrun'
        rw [dite_eq_left ⟨WalkPureAux.lt3 kf3, WalkPureAux.lt3 ka3⟩] at hrun'
        cases h1 : taw names lvls holes f σ.store with
        | none => rw [h1] at hrun'; cases hrun'
        | some p1 =>
          obtain ⟨f', st₁⟩ := p1
          rw [h1] at hrun'
          simp only at hrun'
          have g1 := taw_grows names lvls holes f σ.store f' st₁ hwf hl kf h1
          cases h2 : taw names lvls holes a st₁ with
          | none => rw [h2] at hrun'; cases hrun'
          | some p2 =>
            obtain ⟨a', st₂⟩ := p2
            rw [h2] at hrun'
            simp only at hrun'
            have g2 := taw_grows names lvls holes a st₁ a' st₂ g1.1 (hl.ext g1.2.1) (isSome_ext g1.2.1 ka) h2
            have x3 := ConLecheX86.F2.Prove.Walk.internE_ext g2.1 hrun'
            obtain ⟨m1, hm1, r1⟩ := targetAbsGo_run names lvls holes fuel f σ memo f' st₁ hwf hl kf (fl kf3) hm h1
            obtain ⟨m2, hm2, r2⟩ := targetAbsGo_run names lvls holes fuel a { σ with store := st₁ } m1 a' st₂
              g1.1 (hl.ext g1.2.1) (isSome_ext g1.2.1 ka) (fl ka3) hm1 h2
            have r3 := internE_runF2 T (σ := { σ with store := st₂ }) rfl hrun'
            refine ⟨m2.insert h r, (hm2.mono g2.1 ((hl.ext g1.2.1).ext g2.2.1) x3 hg.1).ins
              (taw_rewalk names lvls holes h σ.store r st1 hwf hl hd hrun st1 (Ext.refl _) hg.1), ?_⟩
            simp only [StateT.run_bind, r1, r2, WalkPureAux.ok_bind, StateT.run_pure, WalkPureAux.pure_ok,
              internAppEF2]
            rw [r3]
            rfl
    | lam f a =>
      obtain ⟨⟨_, kf3⟩, ⟨_, ka3⟩⟩ := hk
      obtain ⟨kf, ka⟩ := ConLecheX86.F2.Prove.Walk.kids_lam hwf hv
      dsimp only
      cases hmh : memo[h]? with
      | some r0 =>
        have e := (hm h r0 hmh).symm.trans hrun
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨memo, hm, rfl⟩
      | none =>
        simp only at hrun'
        rw [dite_eq_left ⟨WalkPureAux.lt3 kf3, WalkPureAux.lt3 ka3⟩] at hrun'
        cases h1 : taw names lvls holes f σ.store with
        | none => rw [h1] at hrun'; cases hrun'
        | some p1 =>
          obtain ⟨f', st₁⟩ := p1
          rw [h1] at hrun'
          simp only at hrun'
          have g1 := taw_grows names lvls holes f σ.store f' st₁ hwf hl kf h1
          cases h2 : taw names lvls holes a st₁ with
          | none => rw [h2] at hrun'; cases hrun'
          | some p2 =>
            obtain ⟨a', st₂⟩ := p2
            rw [h2] at hrun'
            simp only at hrun'
            have g2 := taw_grows names lvls holes a st₁ a' st₂ g1.1 (hl.ext g1.2.1) (isSome_ext g1.2.1 ka) h2
            have x3 := ConLecheX86.F2.Prove.Walk.internE_ext g2.1 hrun'
            obtain ⟨m1, hm1, r1⟩ := targetAbsGo_run names lvls holes fuel f σ memo f' st₁ hwf hl kf (fl kf3) hm h1
            obtain ⟨m2, hm2, r2⟩ := targetAbsGo_run names lvls holes fuel a { σ with store := st₁ } m1 a' st₂
              g1.1 (hl.ext g1.2.1) (isSome_ext g1.2.1 ka) (fl ka3) hm1 h2
            have r3 := internE_runF2 T (σ := { σ with store := st₂ }) rfl hrun'
            refine ⟨m2.insert h r, (hm2.mono g2.1 ((hl.ext g1.2.1).ext g2.2.1) x3 hg.1).ins
              (taw_rewalk names lvls holes h σ.store r st1 hwf hl hd hrun st1 (Ext.refl _) hg.1), ?_⟩
            simp only [StateT.run_bind, r1, r2, WalkPureAux.ok_bind, StateT.run_pure, WalkPureAux.pure_ok,
              internLamEF2]
            rw [r3]
            rfl
    | forallE f a =>
      obtain ⟨⟨_, kf3⟩, ⟨_, ka3⟩⟩ := hk
      obtain ⟨kf, ka⟩ := ConLecheX86.F2.Prove.Walk.kids_forallE hwf hv
      dsimp only
      cases hmh : memo[h]? with
      | some r0 =>
        have e := (hm h r0 hmh).symm.trans hrun
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨memo, hm, rfl⟩
      | none =>
        simp only at hrun'
        rw [dite_eq_left ⟨WalkPureAux.lt3 kf3, WalkPureAux.lt3 ka3⟩] at hrun'
        cases h1 : taw names lvls holes f σ.store with
        | none => rw [h1] at hrun'; cases hrun'
        | some p1 =>
          obtain ⟨f', st₁⟩ := p1
          rw [h1] at hrun'
          simp only at hrun'
          have g1 := taw_grows names lvls holes f σ.store f' st₁ hwf hl kf h1
          cases h2 : taw names lvls holes a st₁ with
          | none => rw [h2] at hrun'; cases hrun'
          | some p2 =>
            obtain ⟨a', st₂⟩ := p2
            rw [h2] at hrun'
            simp only at hrun'
            have g2 := taw_grows names lvls holes a st₁ a' st₂ g1.1 (hl.ext g1.2.1) (isSome_ext g1.2.1 ka) h2
            have x3 := ConLecheX86.F2.Prove.Walk.internE_ext g2.1 hrun'
            obtain ⟨m1, hm1, r1⟩ := targetAbsGo_run names lvls holes fuel f σ memo f' st₁ hwf hl kf (fl kf3) hm h1
            obtain ⟨m2, hm2, r2⟩ := targetAbsGo_run names lvls holes fuel a { σ with store := st₁ } m1 a' st₂
              g1.1 (hl.ext g1.2.1) (isSome_ext g1.2.1 ka) (fl ka3) hm1 h2
            have r3 := internE_runF2 T (σ := { σ with store := st₂ }) rfl hrun'
            refine ⟨m2.insert h r, (hm2.mono g2.1 ((hl.ext g1.2.1).ext g2.2.1) x3 hg.1).ins
              (taw_rewalk names lvls holes h σ.store r st1 hwf hl hd hrun st1 (Ext.refl _) hg.1), ?_⟩
            simp only [StateT.run_bind, r1, r2, WalkPureAux.ok_bind, StateT.run_pure, WalkPureAux.pure_ok,
              internForallEEF2]
            rw [r3]
            rfl
    | letE t u b =>
      obtain ⟨⟨_, kt3⟩, ⟨_, ku3⟩, ⟨_, kb3⟩⟩ := hk
      obtain ⟨kt, ku, kb⟩ := ConLecheX86.F2.Prove.Walk.kids_letE hwf hv
      dsimp only
      cases hmh : memo[h]? with
      | some r0 =>
        have e := (hm h r0 hmh).symm.trans hrun
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨memo, hm, rfl⟩
      | none =>
        simp only at hrun'
        rw [dite_eq_left ⟨WalkPureAux.lt3 kt3, WalkPureAux.lt3 ku3, WalkPureAux.lt3 kb3⟩] at hrun'
        cases h1 : taw names lvls holes t σ.store with
        | none => rw [h1] at hrun'; cases hrun'
        | some p1 =>
          obtain ⟨t', st₁⟩ := p1
          rw [h1] at hrun'
          simp only at hrun'
          have g1 := taw_grows names lvls holes t σ.store t' st₁ hwf hl kt h1
          cases h2 : taw names lvls holes u st₁ with
          | none => rw [h2] at hrun'; cases hrun'
          | some p2 =>
            obtain ⟨u', st₂⟩ := p2
            rw [h2] at hrun'
            simp only at hrun'
            have g2 := taw_grows names lvls holes u st₁ u' st₂ g1.1 (hl.ext g1.2.1) (isSome_ext g1.2.1 ku) h2
            cases h3 : taw names lvls holes b st₂ with
            | none => rw [h3] at hrun'; cases hrun'
            | some p3 =>
              obtain ⟨b', st₃⟩ := p3
              rw [h3] at hrun'
              simp only at hrun'
              have g3 := taw_grows names lvls holes b st₂ b' st₃ g2.1 ((hl.ext g1.2.1).ext g2.2.1)
                (isSome_ext (g1.2.1.trans g2.2.1) kb) h3
              have x4 := ConLecheX86.F2.Prove.Walk.internE_ext g3.1 hrun'
              obtain ⟨m1, hm1, r1⟩ :=
                targetAbsGo_run names lvls holes fuel t σ memo t' st₁ hwf hl kt (fl kt3) hm h1
              obtain ⟨m2, hm2, r2⟩ := targetAbsGo_run names lvls holes fuel u { σ with store := st₁ } m1 u' st₂
                g1.1 (hl.ext g1.2.1) (isSome_ext g1.2.1 ku) (fl ku3) hm1 h2
              obtain ⟨m3, hm3, r3⟩ := targetAbsGo_run names lvls holes fuel b { σ with store := st₂ } m2 b' st₃
                g2.1 ((hl.ext g1.2.1).ext g2.2.1) (isSome_ext (g1.2.1.trans g2.2.1) kb) (fl kb3) hm2 h3
              have r4 := internE_runF2 T (σ := { σ with store := st₃ }) rfl hrun'
              refine ⟨m3.insert h r, (hm3.mono g3.1 (((hl.ext g1.2.1).ext g2.2.1).ext g3.2.1) x4 hg.1).ins
                (taw_rewalk names lvls holes h σ.store r st1 hwf hl hd hrun st1 (Ext.refl _) hg.1), ?_⟩
              simp only [StateT.run_bind, r1, r2, r3, WalkPureAux.ok_bind, StateT.run_pure,
                WalkPureAux.pure_ok, internLetEEF2]
              rw [r4]
              rfl
    | proj sn i x =>
      obtain ⟨_, kx3⟩ := hk
      obtain ⟨ks, kx⟩ := ConLecheX86.F2.Prove.Walk.kids_proj hwf hv
      dsimp only
      cases hmh : memo[h]? with
      | some r0 =>
        have e := (hm h r0 hmh).symm.trans hrun
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨memo, hm, rfl⟩
      | none =>
        simp only at hrun'
        rw [dite_eq_left (WalkPureAux.lt3 kx3)] at hrun'
        cases h1 : taw names lvls holes x σ.store with
        | none => rw [h1] at hrun'; cases hrun'
        | some p1 =>
          obtain ⟨x', st₁⟩ := p1
          rw [h1] at hrun'
          simp only at hrun'
          have g1 := taw_grows names lvls holes x σ.store x' st₁ hwf hl kx h1
          have x2 := ConLecheX86.F2.Prove.Walk.internE_ext g1.1 hrun'
          obtain ⟨m1, hm1, r1⟩ := targetAbsGo_run names lvls holes fuel x σ memo x' st₁ hwf hl kx (fl kx3) hm h1
          have r2 := internE_runF2 T (σ := { σ with store := st₁ }) rfl hrun'
          refine ⟨m1.insert h r, (hm1.mono g1.1 (hl.ext g1.2.1) x2 hg.1).ins
            (taw_rewalk names lvls holes h σ.store r st1 hwf hl hd hrun st1 (Ext.refl _) hg.1), ?_⟩
          simp only [StateT.run_bind, r1, WalkPureAux.ok_bind, StateT.run_pure, WalkPureAux.pure_ok,
            internProjEF2]
          rw [r2]
          rfl

theorem targetAbs_run (names : List Handle) (lvls : Handle) (holes : List Handle) {σ : RState} {e : Handle}
    {r : Handle} {st' : Store} (hwf : σ.store.WF) (hl : HolesLive holes σ.store) (hd : (σ.store.decodeE e).isSome)
    (he : e < 2 ^ 32) (hrun : taw names lvls holes e σ.store = some (r, st')) :
    (@targetAbsF2 RState T.I names lvls holes e).run σ = .ok (r, { σ with store := st' }) := by
  obtain ⟨m, -, hm⟩ := targetAbsGo_run T names lvls holes coreWalkFuel e σ {} r st' hwf hl hd
    (WalkPureAux.lt_fuel he) (MV.empty names lvls holes σ.store) hrun
  simp only [ConLecheX86.Model.Ind.targetAbsF2, StateT.run_bind, hm, WalkPureAux.ok_bind, StateT.run_pure, WalkPureAux.pure_ok]

end ConLecheX86.F2.Prove.F11.TargetAbs
