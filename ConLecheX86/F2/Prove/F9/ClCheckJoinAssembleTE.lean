import ConLecheX86.F2.Prove.F9.ClCheckJoinAssemble
import ConLecheX86.Prove.F9.PartFrontOutE
import ConLecheX86.F2.Prove.F9.TiersDE
import ConLecheX86.Hand.Own.Claim
import ConLecheX86.F2.Prove.F9.ClCheckCapE

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs SliceOk PureAccepts)
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F9.Top (TopModel FrontGhost FrontOut FrontOutE)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK RO3 GrantAcc zbytes)
open ConLecheX86.Prove.F9.Flush (FlushI)

open ConLecheX86.Prove.F9.ClCheckCap (frontPure)
open ConLecheX86.F2.Prove.F9.ClCheckCap (TierI TierLaw ArenaI tiersCDE tiersCDE_meets tiersDE_pre tiersDE_args tiersDE_acc
  tiersDE_ends tiersDE_post)
open ConLecheX86.F2.Flush.Tiers (CapTiersZMeets)

namespace ConLecheX86.F2.Prove.F9.ClCheckJoin

variable [XHost]

/-- **The frame side at the joined `entry_layout` with a tier's input returned**: an `FrSideJ` and, for its
contract, the post that also hands back `TI a` as cells. -/
structure FrSideTJE (code ro : Program) (M : CallArgs → TopModel) (E : ∀ a, (M a).I.G → Prop) (k0 k1 : Nat) (TI : CallArgs → SepProp) where
  /-- The frame side (its `fr_post` is `fr_postT` with `TI a` dropped into `anyHeap`). -/
  side : FrSideJ code ro M k0 k1
  /-- The post with the tier's input returned as cells. -/
  fr_postT : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
    e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
    e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
    ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → BootOK a → SliceOk a.inp a.b.size →
    a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
    GrantAcc code ro k0 k1 a → side.frC.res (side.frx a) e e' → ConLecheX86.Hand.Own.PinCells.PinsAt a →
    side.frC.post (side.frx a) e e' ∗ side.FrF a ⊢
      (FrontOutE (M a).I (E a) a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e ∗ TI a) ∗ anyHeap

/-- The state block is writable when the work region from `W'` on is. -/
theorem wof_4096 {a : CallArgs} (h : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a)
    (hW : WrOK (Wof a) (ConLecheX86.Prove.F9.ClCheck.Lof a)) : WrOK (Wof a) 4096 := by
  have hL : 4096 ≤ ConLecheX86.Prove.F9.ClCheck.Lof a :=
    Nat.le_trans (by decide : 4096 ≤ ConLecheX86.F2.Model.Layout.W_SMALL_MIN) h
  have h0 := hW.sub 0 4096 (by omega)
  rwa [BitVec.add_zero] at h0

end ConLecheX86.F2.Prove.F9.ClCheckJoin
