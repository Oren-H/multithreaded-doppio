import ConLecheX86.F2.Prove.F11.Blk.InstallIBCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.F11.Blk.InstallIBMeas

open Kraken.X64

set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11.Blk.IIns

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Blk

/-! ## `remSteps` -/

variable [XHost] (T : TierI)

variable {a : IArgs T InA} (hb : remSteps a.a.p.members + a.a.p.recs.length < 2 ^ 40)

include hb

/-- `entry → ind 0`: the prologue's fall into the formers' loop. -/
theorem meas_entry_ind (i : Nat) : 2 ^ 150 + (a.a.p.k - i) < 2 ^ 200 := by
  have h1 : a.a.p.k ≤ ConLecheX86.Prove.F11.Blk.IIns.remSteps a.a.p.members := by
    simpa [BlockShape.k] using ConLecheX86.Prove.F11.Blk.IIns.length_le_remSteps a.a.p.members
  have := ConLecheX86.Prove.F11.Blk.IIns.band_150_200
  omega

/-- `ind i → ind (i+1)`: one former made. -/
theorem meas_ind_ind {i : Nat} (hi : i < a.a.p.k) :
    2 ^ 150 + (a.a.p.k - (i + 1)) < 2 ^ 150 + (a.a.p.k - i) := by omega

/-- `ind k → mem 0`: the formers' loop is done, the members' loop begins. -/
theorem meas_ind_mem : 2 ^ 100 + 2 * ConLecheX86.Prove.F11.Blk.IIns.remSteps (a.a.p.members.drop 0) < 2 ^ 150 + (a.a.p.k - a.a.p.k) := by
  have h1 : ConLecheX86.Prove.F11.Blk.IIns.remSteps (a.a.p.members.drop 0) = ConLecheX86.Prove.F11.Blk.IIns.remSteps a.a.p.members := by simp
  have := ConLecheX86.Prove.F11.Blk.IIns.band_100_150
  omega

/-- `mem mi → ctor mi 0`: into a member's constructors. -/
theorem meas_mem_ctor {mi : Nat} (hmi : mi < a.a.p.members.length) :
    2 ^ 100 + 2 * (ConLecheX86.Prove.F11.Blk.IIns.remSteps (a.a.p.members.drop (mi + 1)) + (ConLecheX86.Prove.F11.Blk.IIns.ctorsOf a.a.p mi - 0)) + 1 <
      2 ^ 100 + 2 * ConLecheX86.Prove.F11.Blk.IIns.remSteps (a.a.p.members.drop mi) := by
  have h := ConLecheX86.Prove.F11.Blk.IIns.remSteps_drop_succ a.a.p.members mi hmi
  have hc : ConLecheX86.Prove.F11.Blk.IIns.ctorsOf a.a.p mi = (a.a.p.members.getD mi default).ctors.length := rfl
  omega

/-- `ctor mi ci → ctor mi (ci+1)`: one constructor made. -/
theorem meas_ctor_ctor {mi ci : Nat} (hci : ci < ConLecheX86.Prove.F11.Blk.IIns.ctorsOf a.a.p mi) :
    2 ^ 100 + 2 * (ConLecheX86.Prove.F11.Blk.IIns.remSteps (a.a.p.members.drop (mi + 1)) + (ConLecheX86.Prove.F11.Blk.IIns.ctorsOf a.a.p mi - (ci + 1))) + 1 <
      2 ^ 100 + 2 * (ConLecheX86.Prove.F11.Blk.IIns.remSteps (a.a.p.members.drop (mi + 1)) + (ConLecheX86.Prove.F11.Blk.IIns.ctorsOf a.a.p mi - ci)) + 1 := by
  omega

/-- `ctor mi (last) → mem (mi+1)`: a member's constructors are done. -/
theorem meas_ctor_mem {mi : Nat} :
    2 ^ 100 + 2 * ConLecheX86.Prove.F11.Blk.IIns.remSteps (a.a.p.members.drop (mi + 1)) <
      2 ^ 100 + 2 * (ConLecheX86.Prove.F11.Blk.IIns.remSteps (a.a.p.members.drop (mi + 1)) +
        (ConLecheX86.Prove.F11.Blk.IIns.ctorsOf a.a.p mi - ConLecheX86.Prove.F11.Blk.IIns.ctorsOf a.a.p mi)) + 1 := by
  omega

/-- `mem k → recC 0`: the members' loop is done, the recursors' loop begins. -/
theorem meas_mem_rec (r : Nat) :
    2 ^ 80 + (a.a.p.recs.length - r) < 2 ^ 100 + 2 * ConLecheX86.Prove.F11.Blk.IIns.remSteps (a.a.p.members.drop a.a.p.k) := by
  have h1 : ConLecheX86.Prove.F11.Blk.IIns.remSteps (a.a.p.members.drop a.a.p.k) = 0 := by
    simpa [BlockShape.k] using ConLecheX86.Prove.F11.Blk.IIns.remSteps_drop_length a.a.p.members
  have := ConLecheX86.Prove.F11.Blk.IIns.band_80_100
  omega

/-- `recC r → recC (r+1)`: one recursor fired. -/
theorem meas_rec_rec {r : Nat} (hr : r < a.a.p.recs.length) :
    2 ^ 80 + (a.a.p.recs.length - (r + 1)) < 2 ^ 80 + (a.a.p.recs.length - r) := by omega

end ConLecheX86.F2.Prove.F11.Blk.IIns
