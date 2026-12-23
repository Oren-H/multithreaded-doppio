import ConLecheX86.Prove.F11.ReplacePure
import ConLecheX86.Prove.F11.NestState
import ConLecheX86.Prove.F11.RfvPolicy
import ConLecheX86.Prove.F11.View
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.GenMakersVC
import ConLecheX86.Prove.Store.MakerC
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.F5.MkAppNC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.Prove.F11.Rfv

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace

variable [XHost]

/-- The levels a walk of the map `f` runs at (`r12`): a `holeImg` map's own level and those below it; `0` for the
other maps. -/
def LevelOK : FvMap → Nat → Prop
  | .holeImg _ _ n, m => m ≤ n
  | _, m => m = 0

/-! ## The memo of `ib_replace_fvars` (T14 kind 10) -/

/-- The T14 kind of `ib_replace_fvars` (R0 `WM_OFF_RFV` = 10 * C_WALK_BYTES). -/
abbrev rfvKind : Nat := 10

/-- The key of a visit `(h, n)`: `h | n << 32` (`h < 2^32`, `n < 2^32`). -/
def rfvKey (h n : Nat) : BitVec 64 := BitVec.ofNat 64 (h + n * 2 ^ 32)

/-! ## The ghost state and the callees -/

/-- The answer of `ib_fv_map_at` / `ib_nest_hole_img`: `rax` = the handle, `0` for none. -/
def optH : Option Handle → Nat
  | some r => r
  | none => 0

/-- The ends of the cycle: a give-up at `cl_exhausted`. -/
abbrev REnds (t : MachineData) (a : Int64) (s : MachineData) : Prop := GiveUpAt t a s

/-! ## The contracts at the reservation `dd` -/

/-- **What the cycle calls**, as hypotheses (each discharged where the callee is proved). -/
structure RfvCallees (V : Tables) (dm : Nat) : Prop where
  app : MkApp.mkAppC.Meets 0 (Kraken.Labels.label! "st_mk_app")
  lam : mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam")
  pi : mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi")
  keep : TablesKeep V
  letE : (mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let")
  proj : (mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj")
  sort : (mkSortVC V).Meets dm (Kraken.Labels.label! "st_mk_sort")
  const : (mkConstVC V).Meets dm (Kraken.Labels.label! "st_mk_const")
  fvar : (mkFVarVC V).Meets dm (Kraken.Labels.label! "st_mk_fvar")
  lzero : (mkVC V (fun _ _ _ => True) (fun st _ => st.mkLZero) [2]).Meets dm (Kraken.Labels.label! "st_mk_lzero")
  appN : (ConLecheX86.Prove.F5.MkAppN.mkAppNC V).Meets dm (Kraken.Labels.label! "mk_app_n")
  /-- `walk_wrap`, called by the top only -/
  wrap : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")
  decl : ∀ st img vi, V.ok st img vi → DeclWordOK st img.ws
  dm_lt : dm < 2 ^ 32

/-! ## The top: `ib_replace_fvars(rdi map, rsi e)` -/

end ConLecheX86.Prove.F11.Rfv
