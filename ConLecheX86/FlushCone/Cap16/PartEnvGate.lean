import ConLecheX86.FlushCone.Cap16.PromoteMach
import ConLecheX86.FlushCone.Cap16.TopValueInv
import ConLecheX86.Prove.Env.Push
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.Prove.Env.InstallQuot
import ConLecheX86.Prove.Env.Fit

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvRep CRecOK crecSize kindOf u32At installImg AgreeBelow)
open ConLecheX86.Prove.Cap16.EnvFrame (TailsIn TileAgree WAgree)

namespace ConLecheX86.Prove.Cap16.EnvGate

/-- **The ENV facts of `cap_promote`'s entry** (`EnvAtBoundary`'s `tails_in`, `fire_at`, `env_word0`, `env_fits` by
`env_fits_of` from `env_fit`,
`name_low`, `thm_word`), at the table `E`, the image `e` and the persistent top `P`. -/
structure EnvFactsG (E : EnvT) (e : EnvImg) (P : Nat) : Prop where
  tails_in : ∀ (k : Nat) (c : CInfoH) (o : Nat), E.consts[k]? = some c → e.off[k]? = some o → TailsIn e.ews o c
  fire_at : ∀ (k o : Nat), e.off[k]? = some o → ConLecheX86.Prove.Cap16.FireAtW e.ews o
  env_word0 : u32At e.ews 0 0 = 0
  env_fit : ConLecheX86.Prove.Env.EnvFit e
  name_low : ∀ (k : Nat) (c : CInfoH), E.consts[k]? = some c → c.cv.name < P
  thm_word : ∀ (k o : Nat), e.off[k]? = some o → kindOf e.ews o = 3 → u32At e.ews (o + 2) 1 < P
  fire_named : ∀ (k o : Nat), e.off[k]? = some o → ConLecheX86.Prove.Env.Laid.FireNamed e.ews o

/-! ## Reading the grown table and offsets -/

/-! ## An old record lies below the old top -/

section
variable {st : Store} {E : EnvT} {wk : Wk} {img : StoreImg} {e : EnvImg}

end

/-- A run of the restatement, as a run of `EnvFrame`. -/
def toE (r : ConLecheX86.Prove.Env.Laid.TRun) : ConLecheX86.Prove.Cap16.EnvFrame.TRun := ⟨r.p, r.n, r.w⟩

theorem fireWalked_laid (ws : List (BitVec 64)) (o : Nat) :
    ConLecheX86.Prove.Env.Laid.FireWalked ws o ↔ ConLecheX86.Prove.Cap16.EnvFrame.FireWalked ws o := Iff.rfl

theorem kTails_laid (ws : List (BitVec 64)) (o : Nat) (c : CInfoH) :
    ConLecheX86.Prove.Env.Laid.KTails ws o c ↔ ConLecheX86.Prove.Cap16.EnvFrame.KTails ws o c := by
  cases c with
  | recInfo v a b d rules =>
    first
      | exact Iff.rfl
      | simp only [ConLecheX86.Prove.Env.Laid.KTails, ConLecheX86.Prove.Cap16.EnvFrame.KTails, fireWords_laid,
          fireExtent_laid, inTile_laid, fireWalked_laid, iff_self]
  | _ => exact Iff.rfl

theorem tailRuns_laid (ws : List (BitVec 64)) (o : Nat) (c : CInfoH) :
    ConLecheX86.Prove.Cap16.EnvFrame.tailRuns ws o c = (ConLecheX86.Prove.Env.Laid.tailRuns ws o c).map toE := by
  cases c with
  | recInfo v a b d rules =>
    by_cases h : ConLecheX86.Prove.Cap16.EnvFrame.FireWalked ws o
    · have h' : ConLecheX86.Prove.Env.Laid.FireWalked ws o := h
      simp only [ConLecheX86.Prove.Cap16.EnvFrame.tailRuns, ConLecheX86.Prove.Env.Laid.tailRuns, ite_eq_left h,
        ite_eq_left h', List.map_cons, List.map_nil]
      rfl
    · have h' : ¬ ConLecheX86.Prove.Env.Laid.FireWalked ws o := h
      simp only [ConLecheX86.Prove.Cap16.EnvFrame.tailRuns, ConLecheX86.Prove.Env.Laid.tailRuns, ite_eq_right h,
        ite_eq_right h', List.map_cons, List.map_nil]
      rfl
  | _ => rfl

theorem tailsApart_laid (ws : List (BitVec 64)) (o : Nat) (c : CInfoH) :
    ConLecheX86.Prove.Env.Laid.TailsApart ws o c ↔ ConLecheX86.Prove.Cap16.EnvFrame.TailsApart ws o c := by
  unfold ConLecheX86.Prove.Env.Laid.TailsApart ConLecheX86.Prove.Cap16.EnvFrame.TailsApart
  rw [tailRuns_laid, List.pairwise_map]
  exact Iff.rfl

theorem tailsIn_laid (ws : List (BitVec 64)) (o : Nat) (c : CInfoH) :
    ConLecheX86.Prove.Env.Laid.TailsIn ws o c ↔ TailsIn ws o c := by
  unfold ConLecheX86.Prove.Env.Laid.TailsIn ConLecheX86.Prove.Cap16.EnvFrame.TailsIn
  rw [kTails_laid, tailsApart_laid]
  exact Iff.rfl

theorem fireAtW_laid (ws : List (BitVec 64)) (o : Nat) :
    ConLecheX86.Prove.Env.Laid.FireAtW ws o ↔ ConLecheX86.Prove.Cap16.FireAtW ws o := Iff.rfl

theorem laidOut_tails {ws : List (BitVec 64)} {o : Nat} {c : CInfoH}
    (h : ConLecheX86.Prove.Env.Laid.LaidOut ws o c) :
    TailsIn ws o c ∧ ConLecheX86.Prove.Cap16.FireAtW ws o :=
  ⟨(tailsIn_laid ws o c).1 h.1, (fireAtW_laid ws o).1 h.2.1⟩

end ConLecheX86.Prove.Cap16.EnvGate
