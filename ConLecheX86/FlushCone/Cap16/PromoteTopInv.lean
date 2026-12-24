import ConLecheX86.FlushCone.Cap16.PromoteTopCuts

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvRep CRecOK)
open ConLecheX86.Prove.F7 (LimitCell)
open ConLecheX86.Prove.F5c (StackCells StackFit)
open ConLecheX86.Cap16 (denoteAgree)

namespace ConLecheX86.Prove.Cap16.Top

open ConLecheX86.Prove.Cap16

variable [XHost]

def mapCv (ρ : Handle → Handle) : CInfoH → CInfoH
  | .axiomInfo v => .axiomInfo (v.mapH ρ)
  | .defnInfo v x h => .defnInfo (v.mapH ρ) x h
  | .thmInfo v => .thmInfo (v.mapH ρ)
  | .indInfo v c => .indInfo (v.mapH ρ) c
  | .ctorInfo v nP nF T => .ctorInfo (v.mapH ρ) nP nF T
  | .recInfo v mI rP isK rs => .recInfo (v.mapH ρ) mI rP isK rs

structure Ghost (V : Tables) where
  /-- The store after the fields already promoted. -/
  st : Store
  /-- The store image at that store. -/
  img : StoreImg
  /-- The image of the other tables at that store (`V` is the table family the five callees are stated
  over; at the instantiation it is T_GEN). -/
  vi : V.Img
  /-- The machine image of the environment at that store. -/
  e : EnvImg
  /-- The constant table the ENV bytes stand for at that store (the view's `base`; its overlay is empty from
  the entry to the return). -/
  V : EnvT
  rho : Handle → Handle
  i : Nat

/-- **The scratch tier's words**: the entry image's words past the zone's end. The
makers' arena is the first `pl` words; these follow it, are read and never written. -/
def scrW {V : Tables} (x : PromoArgs V) : List (BitVec 64) := x.img.ws.drop x.pl

def TabRow (ews : List (BitVec 64)) (o : Nat) (row : CInfoH) (t : ProjTableH) : Prop :=
  ConLecheX86.Prove.Env.kindOf ews o = 4 ∧ ConLecheX86.Prove.Env.c5Of ews o ≠ 0 ∧
    ConLecheX86.Prove.Env.tableAt ews (ConLecheX86.Prove.Env.c5Of ews o) row = t

/-- The phase renames the whole row: `cur` is `CInfoH.mapH` (the phase after `cap_promote_proj`, `AtDone`). -/
def IsMapH (cur : (Handle → Handle) → CInfoH → CInfoH) : Prop := ∀ (ρ : Handle → Handle) (c : CInfoH),
  cur ρ c = CInfoH.mapH ρ c

omit [XHost] in
/-- **A run of halves that misses word `o + 5` keeps `c5`**. -/
theorem c5Of_setHalves_out {ws : List (BitVec 64)} {j : Nat} {vs : List (BitVec 32)}
    (hj : j + vs.length ≤ 2 * ws.length) (o : Nat) (h : 2 * (o + 5) + 1 < j ∨ j + vs.length ≤ 2 * (o + 5)) :
    ConLecheX86.Prove.Env.c5Of (ConLecheX86.Prove.Cap16.EnvFrame.setHalves ws j vs) o =
      ConLecheX86.Prove.Env.c5Of ws o := by
  unfold ConLecheX86.Prove.Env.c5Of
  rw [ConLecheX86.Prove.Cap16.EnvFrame.getD_setHalves_out ws j vs hj (o + 5) h]

omit [XHost] in
theorem TabRow.frame {ws ws' : List (BitVec 64)} {lim o : Nat} {c row : CInfoH} {t : ProjTableH}
    (h : TabRow ws o row t) (hc : CRecOK ws lim o c) (ht : ConLecheX86.Prove.Cap16.EnvFrame.TailsIn ws o c)
    (ha : ConLecheX86.Prove.Cap16.EnvFrame.TileAgree ws ws' o)
    (h6 : 6 ≤ ConLecheX86.Prove.Env.crecSize ws o) : TabRow ws' o row t := by
  obtain ⟨h4, h5, hT⟩ := h
  have hw := ConLecheX86.Prove.Cap16.EnvFrame.table_agree hc ht ha h4 h5
  obtain ⟨ek, e5⟩ := ConLecheX86.Prove.Cap16.EnvFrame.kind_c5_frame ha h6
  refine ⟨by rw [ek]; exact h4, by rw [e5]; exact h5, ?_⟩
  rw [e5, ConLecheX86.Prove.Cap16.EnvFrame.tableAt_frame hw]
  exact hT

omit [XHost] in
/-- `AtDone`'s phase renames the whole row. -/
theorem isMapH_mapH : IsMapH CInfoH.mapH := fun _ _ => rfl

omit [XHost] in
/-- `AtArm`'s phase does not (an IND's `all` is kept). -/
theorem not_isMapH_mapCv : ¬ IsMapH mapCv := by
  intro h
  have e := h (fun _ => 1) (.indInfo default { all := [0] })
  simp [mapCv, CInfoH.mapH, IndCapsH.mapH] at e

omit [XHost] in
/-- `AtHead`'s phase does not. -/
theorem not_isMapH_id : ¬ IsMapH (fun _ c => c) := by
  intro h
  have e := h (fun _ => 1) (.indInfo default { all := [0] })
  simp [CInfoH.mapH, IndCapsH.mapH] at e

/-- **The frame of `cap_promote`**: four saved registers and the alignment pad, 40 bytes, so the stack
pointer at every cut from `crec` on is the entry's less 40. -/
def frame : Nat := 40

def Mem {V : Tables} (x : PromoArgs V) (gh : Ghost V) (B S r : BitVec 64) : SepProp :=
  StoreCells B S gh.img ∗ V.cells S gh.vi ∗ LitCell S x.lr ∗ EnvCells S gh.e ∗
    PromoTopCell S x.P ∗ ZoneCells S x.pl x.sb ∗ ScanCell S x.e x.ss ∗ LimitCell S x.lim ∗
    StackCells x.lo r ∗ ScratchCells B x.pl (scrW x)

end ConLecheX86.Prove.Cap16.Top
