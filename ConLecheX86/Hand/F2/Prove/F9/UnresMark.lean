import ConLecheX86.F2.Prove.F9.UcTopSpec
import ConLecheX86.M4a.ResWalk

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Uc.CrForm

namespace ConLecheX86.F2.Prove.F9.Uc

/-- The walk for `sorryAx` reads no mark. -/
theorem nsGo_res (st : Store) (r : HSet) (s h : Handle) (vis : HSet) :
    nsGo { st with res := r } s h vis = nsGo st s h vis := by
  induction h using Nat.strongRecOn generalizing vis with
  | ind h ih =>
    rw [nsGo, nsGo]
    simp only [show Store.viewE? { st with res := r } h = st.viewE? h from rfl]
    split
    · rfl
    · split <;> first
        | rfl
        | (repeat' split) <;> first
          | rfl
          | simp (discharger := assumption) only [ih]

/-- The walk for string literals reads no mark. -/
theorem nslGo_res (st : Store) (r : HSet) (h : Handle) (vis : HSet) :
    nslGo { st with res := r } h vis = nslGo st h vis := by
  induction h using Nat.strongRecOn generalizing vis with
  | ind h ih =>
    rw [nslGo, nslGo]
    simp only [show Store.viewE? { st with res := r } h = st.viewE? h from rfl]
    split
    · rfl
    · split <;> first
        | rfl
        | (repeat' split) <;> first
          | rfl
          | simp (discharger := assumption) only [ih]

/-- The class of a failed constants check reads no mark. -/
theorem unresolvedExitH_res (st : Store) (r : HSet) (s : Handle) (ok : Bool) (h : Handle) :
    unresolvedExitH { st with res := r } s ok h = unresolvedExitH st s ok h := by
  simp only [unresolvedExitH, mentionsSorryH, hasStrLitH, nsGo_res, nslGo_res]

/-- **The class of `unres_class` reads no mark**: at the store with any R set it is the class at the store. -/
theorem ucExit_res (x : CArgs) (r : HSet) : ucExit { x with st := { x.st with res := r } } = ucExit x :=
  unresolvedExitH_res x.st r _ _ _

end ConLecheX86.F2.Prove.F9.Uc
