import ConLecheX86.F2.Prove.F11.Iota.PartsAtCuts
import ConLecheX86.Prove.F11.G4T.FormerTy
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFormerTy
import ConLecheX86.F2.Prove.F11.G4T.Common
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsAtCode
import ConLecheX86.F2.Prove.F11.Iota.PartsAtForms
import ConLecheX86.F2.Prove.F11.Iota.PartsAtModel
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevels
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsCode
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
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
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc u32At)
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.F11.G4T.FormerTy (envCells_eb envCells_rb)

namespace ConLecheX86.F2.Prove.F11.Iota.PA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PA

variable [XHost]

/-- **A u32 list of the image, its word list in front.** The cells `hs` at `A` (`EnvU32At`) lie at u32 cell `q` of
one word list `ws` at `b`, the list is readable, and `EnvCells` is that list and the
rest. The address is given as the 64-bit word equation `A = b + 4 * q`: ENV is the last area of the work region,
so `b + 8 * ws.length` may be exactly `2 ^ 64` and the `toNat` form of the same equation does not hold at that
edge. -/
theorem env_u32 {st : Store} {V : EnvV} {img : StoreImg2} {S : BitVec 64} {e : EnvImg} {A : BitVec 64}
    {hs : List Handle} (hrep : EnvRep st V img e) (hacc : EnvAcc e) (h : EnvU32At e A hs) :
    ∃ (b : BitVec 64) (ws : List (BitVec 64)) (lim q : Nat) (G : SepProp),
      A = b + BitVec.ofNat 64 (4 * q) ∧ q + hs.length ≤ 2 * lim ∧ lim ≤ ws.length ∧
      (∀ i (hi : i < hs.length), ConLecheX86.Prove.Env.u32At ws 0 (q + i) = hs[i]) ∧
      b.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ RdOK b (8 * ws.length) ∧ EnvCells S e = (b ↦₆₄* ws) ∗ G := by
  obtain ⟨q, ⟨hA, hq, hv⟩ | ⟨hA, hq, hv⟩⟩ := h
  · exact ⟨e.eb, e.ews, e.et, q, _, hA, hq, hrep.et_le, hv, hrep.eb_geom.2, RdOK.of_wr hacc.1,
      envCells_eb S e⟩
  · exact ⟨e.rb, e.rws, e.rt, q, _, hA, hq, hrep.rt_le, hv, Nat.le_of_lt hrep.rb_geom.2,
      RdOK.of_wr hacc.2.2.2, envCells_rb S e⟩

end ConLecheX86.F2.Prove.F11.Iota.PA
