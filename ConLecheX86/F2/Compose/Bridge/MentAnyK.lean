import ConLecheX86.Compose.Bridge.MentAnyK
import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86.F2.Compose.Bridge.LeafReadersB
import ConLecheX86.F2.Prove.F11.MentionsC
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Pilot.NatAdd
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplaceK
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.Insert
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Prove.Walk.LiftModel
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.View
  ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
  ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Leaf (u32s)
open ConLecheX86.F2.Prove.F11.MentionsGo (mentAnyC MAArgs EntryAfter EntryOK)
open ConLecheX86.Prove.F11.MentionsGo (mentKind names bw)
open ConLecheX86.F2.Compose.Bridge.RfvK (walkW kept_split keptOf keptOK_walk kept_walkLen kept_stamps
  keptOf_wb keptOf_gen keptOf_walk walkCells_noRO units32_noRO)

namespace ConLecheX86.F2.Compose.Bridge.MentAnyK
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge
export ConLecheX86.Compose.Bridge.MentAnyK (names_u32s bw_toNat post_drop2)

variable [XHost]

/-! ## Step 1: the lend -/

/-- What the caller owns of the native's cells: the names. -/
def ownM (x : MAArgs) (t : MachineData) : SepProp := IbList t.regs.rdi.toBitVec x.as

/-- What the caller passes besides: the arena words, the walk words, the stack area. -/
def qM (x : MAArgs) (t : MachineData) : SepProp :=
  (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ ConLecheX86.Prove.F11.WalkCells t.regs.r14.toBitVec x.w.lim x.w.gen x.w.wbase x.w.mws ∗
    memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat)

/-- What the caller keeps of the post: the native's, without the names. -/
def qM' (x : MAArgs) (t _s : MachineData) : SepProp :=
  ∃∗ gen' : BitVec 32, ∃∗ mws' : List (BitVec 64), ⌜EntryAfter mentKind x.w gen' mws'⌝ ∗
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ ConLecheX86.Prove.F11.WalkCells t.regs.r14.toBitVec x.w.lim gen' x.w.wbase mws' ∗
      memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat))

/-- **The lent contract**: `mentAnyC` with the names owned by the caller. -/
theorem lent_meets {d : Nat} {e : Int64} (h : mentAnyC.Meets d e) :
    (lendC mentAnyC ownM qM qM').Meets d e :=
  meets_lend h ownM (fun x t => t.regs.rdi.toBitVec ↦₃₂ᵣ* x.as) qM qM'
    (fun _ _ => ConLecheX86.Prove.F11.lends_words32 _ _)
    (fun x t => by
      simp only [mentAnyC, qM]
      exact X86WP.Heap.Entails.of_eq (by ac_rfl))
    (fun _ _ _ => Lend.post_sepExists fun _ => Lend.post_sepExists fun _ => post_drop2)
    (fun _ _ _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (SepProp.NoRO.sepConj (units32_noRO _ _)
        (SepProp.NoRO.sepConj (walkCells_noRO _ _ _ _ _) (SepProp.NoRO.memRegion _ _))))

/-! ## Step 3: the knot form -/

end ConLecheX86.F2.Compose.Bridge.MentAnyK
