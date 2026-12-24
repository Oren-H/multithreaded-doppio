import ConLecheX86.F2.Prove.F11.DabsBSpec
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
import ConLecheX86.F2.Prove.F11.DabsModel
import ConLecheX86.F2.Prove.F11.DabsSpec

open Kraken.X64

open Kraken.X64
set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Link
open ConLecheX86.Prove.Walk
namespace ConLecheX86.F2.Prove.F11.TargetAbsB

open ConLecheX86.F2.Prove.F11.TargetAbs (HolesLive HolesLive.ext MV MV.mono taw taw_rewalk taw_start)

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.TargetAbs
open_if_ns ConLecheX86.F2.Prove.F11
theorem HolesLive.ext {holes : List Handle} {st st' : Store} (hl : HolesLive holes st) (hx : Ext st st') :
    HolesLive holes st' := fun c hc => isSome_ext hx (hl c hc)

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

variable (T : TierI)

end ConLecheX86.F2.Prove.F11.TargetAbsB
