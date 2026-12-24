import ConLecheX86.F2.Prove.F11.MentionsAny
import ConLecheX86.F2.Prove.Walk.DoorLend
import ConLecheX86.Compose.Bridge.MentAnyK
import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86.F2.Compose.Bridge.LeafReadersB
import ConLecheX86.F2.Prove.F11.MentionsC
import ConLecheX86.F2.Prove.F11.ViewK
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Bridge.WTg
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
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.PutView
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
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.View
  ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
  ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Leaf (u32s)
open ConLecheX86.F2.Prove.F11.MentionsGo (mentAnyC MAArgs)
open ConLecheX86.F2.Prove.F11.MentionsAny (AnyDoor Later)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW Again)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt)
open ConLecheX86.Prove.F11.MentionsGo (names bw)
open ConLecheX86.F2.Compose.Bridge.RfvK (walkW keptOf keptOf_wb keptOf_gen keptOf_walk walkCells_noRO units32_noRO)

namespace ConLecheX86.F2.Compose.Bridge.MentAnyK
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge
export ConLecheX86.Compose.Bridge.MentAnyK (names_u32s bw_toNat post_drop2)

variable [XHost]

/-! ## Step 1: the lend -/

/-- What the caller owns of the native's cells: the names. -/
def ownM (x : MAArgs) (t : MachineData) : SepProp := IbList t.regs.rdi.toBitVec x.as

/-- What the caller passes besides: the arena words, the walk words, the stack area. -/
def qM (x : MAArgs) (t : MachineData) : SepProp :=
  (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ KDoorCells t.regs.r14.toBitVec x.w.lim x.w.c ∗
    memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat)

/-- What the caller keeps of the post: the native's, without the names. -/
def qM' (x : MAArgs) (t _s : MachineData) : SepProp :=
  ∃∗ c' : NumSt, ⌜KDoorAfter x.w.c c'⌝ ∗
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ KDoorCells t.regs.r14.toBitVec x.w.lim c' ∗
      memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat))

theorem kdoorCells_noRO (S lim : BitVec 64) (c : NumSt) : (KDoorCells S lim c).NoRO := SepProp.NoRO.sepConj (kwalkCells_noRO _ _ _) (SepProp.NoRO.memRegion _ _)

theorem lent_met {e : Int64} (h : MeetsW mentAnyC AnyDoor 0 e) :
    MeetsW (lendC mentAnyC ownM qM qM') (Again (lendC mentAnyC ownM qM qM') 0 Later (Kraken.Labels.label! "ib_mentions_any_b")) 0 e :=
  h.lend ownM (fun x t => t.regs.rdi.toBitVec ↦₃₂ᵣ* x.as) qM qM'
    (fun _ _ => ConLecheX86.Prove.F11.lends_words32 _ _)
    (fun x t => by
      simp only [mentAnyC, qM]
      exact X86WP.Heap.Entails.of_eq (by ac_rfl))
    (fun _ _ _ => Lend.post_sepExists fun _ => post_drop2)
    (fun _ _ _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (SepProp.NoRO.sepConj (units32_noRO _ _)
        (SepProp.NoRO.sepConj (kdoorCells_noRO _ _ _) (SepProp.NoRO.memRegion _ _))))
    (fun x t => by
      simp only [mentAnyC, qM]
      generalize t.regs.rdi.toBitVec ↦₃₂ᵣ* x.as = L
      refine entails_trans (X86WP.Heap.Entails.of_eq (sepConj_left_comm _ L _)) (entails_trans (X86WP.Heap.Entails.of_eq (sepConj_comm L _)) (sepConj_mono_right (entails_anyHeap _))))
    (fun _ _ => SepProp.NoRO.sepConj (units32_noRO _ _) (SepProp.NoRO.sepConj (kdoorCells_noRO _ _ _) (SepProp.NoRO.memRegion _ _)))
    (fun x t y s hup => by
      obtain ⟨⟨c, -, rfl⟩, hdi, -, -⟩ := hup
      show IbList t.regs.rdi.toBitVec x.as = IbList s.regs.rdi.toBitVec x.as
      rw [hdi])

/-! ## Step 3: the knot form -/

end ConLecheX86.F2.Compose.Bridge.MentAnyK
