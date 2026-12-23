import ConLecheX86.Prove.F11.Drv.BlockDeclKeepShared
import ConLecheX86.Prove.F11.Blk.InstallDeclKeep

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ConLecheX86.Prove.F11.Drv.DkInds

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.DeclKeepA
open ConLecheX86.Prove.F11.Drv.DeclKeepRM
open ConLecheX86.Prove.F11.Drv.DeclKeepShared

variable (T : TierI)

/-! ## The type formers -/

theorem dk_checkSumTele (n : Nat) (cv : CValH) : DK (@checkSumTele RState T.I n cv) := by
  unfold checkSumTele; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_checkSumTele)

theorem dk_checkBlockTele (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (nP : Nat)
    (ms : MemberShape) : DK (@checkBlockTele RState T.I mode fe nP ms) := by
  unfold checkBlockTele; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_checkBlockTele)

theorem dk_checkBlockTeles (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (nP : Nat) :
    ∀ ms : List MemberShape, DK (@checkBlockTeles RState T.I mode fe nP ms) := by
  intro ms
  induction ms with
  | nil => unfold checkBlockTeles; dkA
  | cons m rest ih => unfold checkBlockTeles; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_checkBlockTeles)

/-! ## The members' agreement -/

theorem dk_checkBlockDomsAt (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (off : Nat)
    (fvs doms : List Handle) : ∀ j : Nat, DK (@checkBlockDomsAt RState T.I mode fe off fvs doms j) := by
  intro j
  induction j with
  | zero => unfold checkBlockDomsAt; dkA
  | succ j ih => unfold checkBlockDomsAt; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_checkBlockDomsAt)

theorem dk_checkBlockAgree (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (nP : Nat)
    (cvTa₀ : CValH) (s₀ : Handle) :
    ∀ cvs : List (CValH × Handle), DK (@checkBlockAgree RState T.I mode fe nP cvTa₀ s₀ cvs) := by
  intro cvs
  induction cvs with
  | nil => unfold checkBlockAgree; dkA
  | cons c rest ih => unfold checkBlockAgree; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_checkBlockAgree)

theorem dk_withSort (p : BlockShape) (s : Handle) : DK (@BlockShape.withSort RState T.I p s) := by
  unfold BlockShape.withSort; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_withSort)

theorem dk_blockCapsAtK (p : BlockShape) (mi : Nat) (isRec : Bool) :
    DK (@blockCapsAt RState T.I p mi isRec) :=
  dk_of_declKeep T (@ConLecheX86.Prove.F11.Blk.InstKeep.dk_blockCapsAt RState T.I p mi isRec)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_blockCapsAtK)

theorem dk_bumpLGen : DK (@bumpLGen RState T.I) := by
  intro s v s' h
  have he : (((), T.I.bumpGen s) : Unit × RState) = (v, s') := Except.ok.inj h
  have hs : T.I.bumpGen s = s' := congrArg Prod.snd he
  have hst : s'.store = s.store := by rw [← hs, T.bumpGen_eq]
  exact congrArg (fun st => (st.decl, st.natRes, st.strRes)) hst
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_bumpLGen)

theorem dk_consBlockInds (p₁ : BlockShape) (isRec : Bool) :
    ∀ (cvs : List CValH) (i : Nat) (fe : EnvV), DK (@consBlockInds RState T.I p₁ isRec cvs i fe) := by
  intro cvs
  induction cvs with
  | nil => intro i fe; unfold consBlockInds; dkA
  | cons c rest ih => intro i fe; unfold consBlockInds; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_consBlockInds)

/-! ## Stage 1 -/

/-- **`checkBlockInds`'s model keeps the three declaration words**, at every environment, block and verdict,
given the tier law. This is `h_inds` of `DeclKeep.dk_checkBlockPass` at the law. -/
theorem dk_checkBlockInds (hT : KeepsFlags T) (mode : ConLeche.CheckMode) :
    ∀ (fe : EnvV) (p : BlockShape) (isRec : Bool), DK (@checkBlockInds RState T.I mode fe p isRec) := by
  intro fe p isRec
  unfold checkBlockInds; dkA

end ConLecheX86.Prove.F11.Drv.DkInds
