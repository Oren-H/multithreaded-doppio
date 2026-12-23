import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.Prove.F11.View
import ConLecheX86.Prove.F11.WalkPure
import X86WP.Core
import AsmRead
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.M4b.Shim

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F11.MentionsGo

open ConLecheX86.Prove.F11

abbrev mentKind : Nat := 1

/-- The name handles of the u32 list. -/
def names (as : List (BitVec 32)) : List Handle := as.map BitVec.toNat

/-- A Boolean as the walk's answer word. -/
def bw (b : Bool) : BitVec 64 := if b then 1#64 else 0#64

/-- **What a live slot of kind 1 holds**: the answer for the key's node, as a u32. -/
def MentSlot (st : Store) (nm : List Handle) (key : BitVec 64) (res : BitVec 32) : Prop :=
  res.setWidth 64 = bw (mentP st nm key.toNat)

variable [XHost]

/-- The ghosts of a call of `ib_mentions_any`: the walk's and the u32 name list. -/
structure MAArgs where
  w : WalkArgs
  as : List (BitVec 32)

/-- What a walk entry leaves of the area: whole, (WG) at the new generation, every kind but `k` live as before. -/
def EntryAfter (k : Nat) (x : WalkArgs) (gen' : BitVec 32) (mws' : List (BitVec 64)) : Prop :=
  mws'.length = aWords ∧ StampsLe gen' mws' ∧ ∀ j, j < 16 → j ≠ k → LiveFrom j x.gen x.mws gen' mws'

/-- What a walk entry asks of the area: whole, (WG), the guard's slack, the area inside the address space. -/
def EntryOK (x : WalkArgs) : Prop :=
  x.mws.length = aWords ∧ StampsLe x.gen x.mws ∧ x.lo.toNat + 48 ≤ x.lim.toNat ∧
    x.wbase.toNat + 8 * aWords ≤ 2 ^ 64

/-- **The contract of `ib_mentions_any`** (`rdi` = the list's address `p`, `rsi` = its length, `rdx` = the term `e`,
below 2^32): the generation bumped (on its wrap the area cleared by `walk_wrap`), `ib_mentions_any_go` at `e`. -/
def mentAnyC : Contract MAArgs where
  pre y t := (t.regs.r15.toBitVec ↦₆₄* y.w.ws) ∗ (t.regs.rdi.toBitVec ↦₃₂ᵣ* y.as) ∗
    WalkCells t.regs.r14.toBitVec y.w.lim y.w.gen y.w.wbase y.w.mws ∗
    memRegion y.w.lo (t.regs.rsp.toBitVec.toNat - y.w.lo.toNat)
  args y t := y.w.st.WF ∧ ArenaOK y.w.st y.w.ws ∧ t.regs.rdx.toBitVec.toNat < 2 ^ 32 ∧
    (y.w.st.viewE? t.regs.rdx.toBitVec.toNat).isSome ∧ EntryOK y.w ∧
    t.regs.rsi.toBitVec = BitVec.ofNat 64 y.as.length ∧ y.as.length < 2 ^ 60 ∧
    y.w.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat
  post y t _ := ∃∗ gen' : BitVec 32, ∃∗ mws' : List (BitVec 64),
    ⌜EntryAfter mentKind y.w gen' mws'⌝ ∗
    ((t.regs.r15.toBitVec ↦₆₄* y.w.ws) ∗ (t.regs.rdi.toBitVec ↦₃₂ᵣ* y.as) ∗
      WalkCells t.regs.r14.toBitVec y.w.lim gen' y.w.wbase mws' ∗
      memRegion y.w.lo (t.regs.rsp.toBitVec.toNat - y.w.lo.toNat))
  res y t s := s.regs.rax.toBitVec = bw (mentP y.w.st (names y.as) t.regs.rdx.toBitVec.toNat)
  ends _ t a s := GiveUpAt t a s
  acc y t := WalkAcc y.w t ∧ RdOK t.regs.rdi.toBitVec (4 * y.as.length)

end ConLecheX86.Prove.F11.MentionsGo

namespace ConLecheX86.Prove.F11.MentionsGo
open ConLecheX86.Model.Ind

end ConLecheX86.Prove.F11.MentionsGo
