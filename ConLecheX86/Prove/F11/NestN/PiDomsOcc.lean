import ConLecheX86.Prove.F11.NestN.Forms
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.Store.StoreLemmas
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.NestN

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace PD

/-! ## The model -/

section ModelGen

variable {σ : Type} [IndCtx σ]

/-- The tag of a node. -/
def tagV : NodeE → ETag
  | .bvar _ => .bvar | .fvar _ _ => .fvar | .sort _ => .sort | .const _ _ => .const | .app _ _ => .app
  | .lam _ _ => .lam | .forallE _ _ => .forallE | .letE _ _ _ => .letE | .natLit _ => .lit | .strLit _ => .lit
  | .proj _ _ _ => .proj

theorem tagOf_apply (h : Handle) (s : σ) :
    (Ind.tagOf h : AM σ ETag) s = match (IndCtx.store s).viewE? h with
      | some v => .ok (tagV v, s)
      | none => (failDanglingE : AM σ ETag) s := by
  unfold Ind.tagOf
  show (match (IndCtx.store s).viewE? h with
    | some (.bvar _) => pure .bvar
    | some (.fvar _ _) => pure .fvar
    | some (.sort _) => pure .sort
    | some (.const _ _) => pure .const
    | some (.app _ _) => pure .app
    | some (.lam _ _) => pure .lam
    | some (.forallE _ _) => pure .forallE
    | some (.letE _ _ _) => pure .letE
    | some (.natLit _) | some (.strLit _) => pure .lit
    | some (.proj _ _ _) => pure .proj
    | none => failDanglingE : AM σ ETag) s = _
  generalize (IndCtx.store s).viewE? h = o
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl

theorem viewBind_apply (h : Handle) (s : σ) :
    (viewBind h : AM σ (Option (Handle × Handle))) s =
      .ok (match (IndCtx.store s).viewE? h with
        | some (.lam t b) | some (.forallE t b) => some (t, b) | _ => none, s) := by
  show (match (IndCtx.store s).viewE? h with
    | some (.lam t b) | some (.forallE t b) => pure (some (t, b)) | _ => pure none : AM σ _) s = _
  generalize (IndCtx.store s).viewE? h = o
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl

end ModelGen

section Model

variable (I : IndCtx RState)

theorem pd_yes {hs : List Handle} {lo hi n : Nat} {e d b : Handle} {σ σ' : RState}
    (hv : (I.store σ).viewE? e = some (.forallE d b)) (hn : @nestOcc RState I hs lo hi d σ = .ok (true, σ')) :
    @piDomsOcc RState I hs lo hi (n + 1) e σ = .ok (true, σ') := by
  have ht : (@Ind.tagOf RState I e) σ = .ok (.forallE, σ) := by
    rw [@tagOf_apply RState I, hv]; rfl
  have hb : (@viewBind RState I e) σ = .ok (some (d, b), σ) := by
    rw [@viewBind_apply RState I, hv]
  rw [piDomsOcc.eq_2, RM.bind_ok ht]
  try dsimp only
  rw [if_pos (show (ETag.forallE == ETag.forallE) = true by decide), RM.bind_ok hb]
  try dsimp only
  rw [RM.bind_ok hn]
  rfl

theorem pd_no {hs : List Handle} {lo hi n : Nat} {e d b : Handle} {σ σ' : RState}
    (hv : (I.store σ).viewE? e = some (.forallE d b)) (hn : @nestOcc RState I hs lo hi d σ = .ok (false, σ')) :
    @piDomsOcc RState I hs lo hi (n + 1) e σ = @piDomsOcc RState I hs lo hi n b σ' := by
  have ht : (@Ind.tagOf RState I e) σ = .ok (.forallE, σ) := by
    rw [@tagOf_apply RState I, hv]; rfl
  have hb : (@viewBind RState I e) σ = .ok (some (d, b), σ) := by
    rw [@viewBind_apply RState I, hv]
  rw [piDomsOcc.eq_2, RM.bind_ok ht]
  try dsimp only
  rw [if_pos (show (ETag.forallE == ETag.forallE) = true by decide), RM.bind_ok hb]
  try dsimp only
  rw [RM.bind_ok hn]
  rfl

/-- A node that is no `forallE`: `false`. -/
theorem pd_other {hs : List Handle} {lo hi n : Nat} {e : Handle} {w : NodeE} {σ : RState}
    (hv : (I.store σ).viewE? e = some w) (hw : ∀ d b, w ≠ .forallE d b) :
    @piDomsOcc RState I hs lo hi (n + 1) e σ = .ok (false, σ) := by
  have ht : (@Ind.tagOf RState I e) σ = .ok (tagV w, σ) := by
    rw [@tagOf_apply RState I, hv]
  have hne : (tagV w == ETag.forallE) = false := by
    cases w <;> first | rfl | exact absurd rfl (hw _ _)
  rw [piDomsOcc.eq_2, RM.bind_ok ht]
  try dsimp only
  rw [hne]
  rfl

def Done (hs : List Handle) (lo hi m : Nat) (e : Handle) (σ0 : RState) (j : Nat) (ej : Handle) (σj : RState) :
    Prop :=
  ∀ v σ', @piDomsOcc RState I hs lo hi (m - j) ej σj = .ok (v, σ') →
    @piDomsOcc RState I hs lo hi m e σ0 = .ok (v, σ')

variable {I}

theorem Done.zero (hs : List Handle) (lo hi m : Nat) (e : Handle) (σ0 : RState) :
    Done I hs lo hi m e σ0 0 e σ0 := by
  intro v σ' h; simpa using h

theorem Done.step {hs : List Handle} {lo hi m : Nat} {e : Handle} {σ0 : RState} {j : Nat} {ej d b : Handle}
    {σj σ' : RState} (hj : j < m) (hd : Done I hs lo hi m e σ0 j ej σj)
    (hv : (I.store σj).viewE? ej = some (.forallE d b))
    (hn : @nestOcc RState I hs lo hi d σj = .ok (false, σ')) :
    Done I hs lo hi m e σ0 (j + 1) b σ' := by
  intro v σ'' h
  apply hd
  obtain ⟨n, hn'⟩ : ∃ n, m - j = n + 1 := ⟨m - j - 1, by lia⟩
  have e1 : m - (j + 1) = n := by lia
  rw [hn', pd_no I hv hn, ← e1]
  exact h

theorem Done.yes {hs : List Handle} {lo hi m : Nat} {e : Handle} {σ0 : RState} {j : Nat} {ej d b : Handle}
    {σj σ' : RState} (hj : j < m) (hd : Done I hs lo hi m e σ0 j ej σj)
    (hv : (I.store σj).viewE? ej = some (.forallE d b))
    (hn : @nestOcc RState I hs lo hi d σj = .ok (true, σ')) :
    @piDomsOcc RState I hs lo hi m e σ0 = .ok (true, σ') := by
  apply hd
  obtain ⟨n, hn'⟩ : ∃ n, m - j = n + 1 := ⟨m - j - 1, by lia⟩
  rw [hn']
  exact pd_yes I hv hn

theorem Done.last {hs : List Handle} {lo hi m : Nat} {e : Handle} {σ0 : RState} {j : Nat} {ej : Handle}
    {σj : RState} (hj : m ≤ j) (hd : Done I hs lo hi m e σ0 j ej σj) :
    @piDomsOcc RState I hs lo hi m e σ0 = .ok (false, σj) := by
  apply hd
  rw [show m - j = 0 by lia]
  rfl

theorem Done.other {hs : List Handle} {lo hi m : Nat} {e : Handle} {σ0 : RState} {j : Nat} {ej : Handle}
    {w : NodeE} {σj : RState} (hj : j < m) (hd : Done I hs lo hi m e σ0 j ej σj)
    (hv : (I.store σj).viewE? ej = some w) (hw : ∀ d b, w ≠ .forallE d b) :
    @piDomsOcc RState I hs lo hi m e σ0 = .ok (false, σj) := by
  apply hd
  obtain ⟨n, hn'⟩ : ∃ n, m - j = n + 1 := ⟨m - j - 1, by lia⟩
  rw [hn']
  exact pd_other I hv hw

end Model

/-! ## Small facts -/

/-- The tag byte 7 is a `forallE` node. -/
theorem pi_of_tag {v : NodeE} (h : ConLecheX86.Prove.Store.tagOf (.e v) = 7) : ∃ d b, v = .forallE d b := by
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf] at h ⊢

theorem tag_of_pi {d b : Handle} : ConLecheX86.Prove.Store.tagOf (.e (.forallE d b)) = 7 := rfl

/-- The top 8 bytes of a stack area. -/
theorem split8 {lo r q : BitVec 64} (hq : r = q + 8#64) (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion q 8 ∗ memRegion lo (q.toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e1 : r - BitVec.ofNat 64 8 = q := by rw [hq]; exact BitVec.add_sub_cancel _ _
  have e2 : r.toNat - 8 = q.toNat := by
    have hr := r.isLt
    have : q = r - 8#64 := by rw [hq]; exact (BitVec.add_sub_cancel _ _).symm
    rw [this, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
  rw [e1, e2]

/-- **The frame of the entry**: the 7 words below `r`, the area below them. -/
theorem frame7 {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
        (memRegion (r - 48#64) 8 ∗ (memRegion (r - 56#64) 8 ∗ memRegion lo ((r - 56#64).toNat - lo.toNat))))))) := by
  have hr := r.isLt
  have hk : ∀ c : Nat, c ≤ 56 → (r - BitVec.ofNat 64 c).toNat = r.toNat - c := by
    intro c hc; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [split8 (q := r - 8#64) (BitVec.sub_add_cancel _ _).symm (by lia)]
  rw [split8 (q := r - 16#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 8 (by lia)]; lia)]
  rw [split8 (q := r - 24#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 16 (by lia)]; lia)]
  rw [split8 (q := r - 32#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 24 (by lia)]; lia)]
  rw [split8 (q := r - 40#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 32 (by lia)]; lia)]
  rw [split8 (q := r - 48#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 40 (by lia)]; lia)]
  rw [split8 (q := r - 56#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hk 48 (by lia)]; lia)]

/-- **The frame at the return**, from the loop's `rsp` `p` (the entry's `p + 56`). -/
theorem frame7s {lo p : BitVec 64} (h : lo.toNat + 56 ≤ (p + 56#64).toNat) :
    memRegion lo ((p + 56#64).toNat - lo.toNat) = memRegion (p + 48#64) 8 ∗ (memRegion (p + 40#64) 8 ∗
      (memRegion (p + 32#64) 8 ∗ (memRegion (p + 24#64) 8 ∗ (memRegion (p + 16#64) 8 ∗
        (memRegion (p + 8#64) 8 ∗ (memRegion p 8 ∗ memRegion lo (p.toNat - lo.toNat))))))) := by
  rw [frame7 h]
  have e1 : p + 56#64 - 8#64 = p + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : p + 56#64 - 16#64 = p + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : p + 56#64 - 24#64 = p + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : p + 56#64 - 32#64 = p + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : p + 56#64 - 40#64 = p + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : p + 56#64 - 48#64 = p + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : p + 56#64 - 56#64 = p := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6, e7]

theorem ext_trans {a b c : Store} (h1 : a.Ext b) (h2 : b.Ext c) : a.Ext c :=
  ⟨fun h e he => h2.nodes h e (h1.nodes h e he), Nat.le_trans h1.top h2.top, h2.cap.trans h1.cap, h2.ctx.trans h1.ctx⟩

/-! ## The cuts -/

variable [XHost] (T : TierI)

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))`. -/
syntax "pdrop " term : tactic
macro_rules
  | `(tactic| pdrop $h) => `(tactic|
      (have h0 := ConLecheX86.Prove.F7.any_frame $h
       repeat (first
         | with_reducible exact h0
         | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

end PD

section Result

variable [XHost] (T : TierI)

end Result

end ConLecheX86.Prove.F11.NestN
