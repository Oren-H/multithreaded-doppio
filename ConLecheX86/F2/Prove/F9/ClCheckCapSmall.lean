import ConLecheX86.F2.Prove.F9.ClCheckCapTierLaw
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.M1.LinkRestrict
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.Prove.F9.ClCheckCapSmall

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F9.Top (FrontGhost FrontOut)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer IfaceWholeLaws)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Prove.F9.ClCheckCap
open_if_ns ConLecheX86.Prove.F9.ClCheckCap
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.ClCheckCap

variable [ConLecheX86.F2.Flush.Tiers.SecondRun]

def retopSt {L2 : Lim2} (A : Nat) (σ : St L2) : St L2 :=
  let st := σ.core.store
  let st' := st.restrict (fun h => decide (h < st.top)) (ConLecheX86.F2.Flush.Tiers.scrBase st.top) A
  { σ with core := { σ.core with store := st' } }

def tierOkSm {L2 : Lim2} (A : Nat) (σ : St L2) : Prop := ConLecheX86.F2.Flush.Tiers.scrBase σ.core.store.top ≤ A

section
variable [XHost] (M : LMap) {L2 : Lim2} (O : Outer L2) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLaws L2 rd room cap preB)

end

def topRoom (M : LMap) (_S B : BitVec 64) : SepProp :=
  ∃∗ wt : List (BitVec 32), ⌜wt.length = M.arenaWords - M.arenaLimit⌝ ∗
    X86WP.Heap.pointsToWords32 (B + BitVec.ofNat 64 (4 * M.arenaLimit)) wt

section
variable [XHost] (M : LMap) {L2 : Lim2} (O : Outer L2) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLaws L2 rd room cap preB)

end

end ConLecheX86.F2.Prove.F9.ClCheckCap
