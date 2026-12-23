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
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.Prove.F11.Blk.InstallIBCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11.Blk.IIns

open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Blk

variable [XHost] {W : ConLecheX86.F2.Prove.F7.KView} {K : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK K I.checkConstantVal false}
  {hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)}

/-- **`ib_install` meets `installIC`, given the five regions**, on every host that holds this file's code at
every placement `k`. -/
theorem ib_install_meets_code_of {k : Nat} (hk : XInfixAt code k)
    (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    (hEntry : ∀ (a : IArgs (envTier W K I hI hN) InA) (F : SepProp) (ra : Int64) (t : MachineData),
      (cuts2 (envTier W K I hI hN) CR0 FA nd a F ra t).Region
        ((installIC (envTier W K I hI hN) CR0 FA nd).Outcome 0 a F ra t) .entry)
    (hInd : ∀ (a : IArgs (envTier W K I hI hN) InA) (F : SepProp) (ra : Int64) (t : MachineData)
      (dl : BitVec 64) (isRec : Bool) (i : Nat) (m : Mid (envTier W K I hI hN)),
      (cuts2 (envTier W K I hI hN) CR0 FA nd a F ra t).Region
        ((installIC (envTier W K I hI hN) CR0 FA nd).Outcome 0 a F ra t) (.ind dl isRec i m))
    (hMem : ∀ (a : IArgs (envTier W K I hI hN) InA) (F : SepProp) (ra : Int64) (t : MachineData)
      (dl : BitVec 64) (isRec : Bool) (mi : Nat) (m : Mid (envTier W K I hI hN)),
      (cuts2 (envTier W K I hI hN) CR0 FA nd a F ra t).Region
        ((installIC (envTier W K I hI hN) CR0 FA nd).Outcome 0 a F ra t) (.mem dl isRec mi m))
    (hCtor : ∀ (a : IArgs (envTier W K I hI hN) InA) (F : SepProp) (ra : Int64) (t : MachineData)
      (dl : BitVec 64) (isRec : Bool) (mi ci : Nat) (m : Mid (envTier W K I hI hN)),
      (cuts2 (envTier W K I hI hN) CR0 FA nd a F ra t).Region
        ((installIC (envTier W K I hI hN) CR0 FA nd).Outcome 0 a F ra t) (.ctor dl isRec mi ci m))
    (hRec : ∀ (a : IArgs (envTier W K I hI hN) InA) (F : SepProp) (ra : Int64) (t : MachineData)
      (dl : BitVec 64) (isRec : Bool) (r : Nat) (m : Mid (envTier W K I hI hN)),
      (cuts2 (envTier W K I hI hN) CR0 FA nd a F ra t).Region
        ((installIC (envTier W K I hI hN) CR0 FA nd).Outcome 0 a F ra t) (.recC dl isRec r m)) :
    (installIC (envTier W K I hI hN) CR0 FA nd).Meets 0 (Kraken.Labels.label! "ib_install") := by
  intro a F ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts2 (envTier W K I hI hN) CR0 FA nd a F ra t).runs_label
    (fun
      | .entry => hEntry a F ra t
      | .ind dl isRec i m => hInd a F ra t dl isRec i m
      | .mem dl isRec mi m => hMem a F ra t dl isRec mi m
      | .ctor dl isRec mi ci m => hCtor a F ra t dl isRec mi ci m
      | .recC dl isRec r m => hRec a F ra t dl isRec r m)
    .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.Blk.IIns
