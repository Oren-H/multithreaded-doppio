import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.Prove.F11.WalkPure
import X86WP.Core
import AsmRead
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.M4b.Shim
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86Text.F2
import ConLecheX86.Prove.F11.MentionsC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.MentionsGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.MentionsGo

open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

/-- **The contract of `ib_mentions_any_go`** for the handles below `n`, the name list `as` at `p`. -/
def mentGoC (n : Nat) (p : BitVec 64) (as : List (BitVec 32)) : Contract WalkArgs where
  pre x t := (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ (p ↦₃₂ᵣ* as) ∗
    WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.mws ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := x.st.WF2 ∧ ArenaOK2 x.st x.ws ∧ t.regs.rdi.toBitVec.toNat < n ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
    (x.st.viewE? t.regs.rdi.toBitVec.toNat).isSome ∧ WalkOK (MentSlot x.st (names as)) mentKind x ∧
    t.regs.rbx.toBitVec = p ∧ t.regs.rbp.toBitVec = BitVec.ofNat 64 as.length ∧ as.length < 2 ^ 60
  post x t _ := ∃∗ mws' : List (BitVec 64),
    ⌜WalkAfter (MentSlot x.st (names as)) mentKind x mws'⌝ ∗
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ (p ↦₃₂ᵣ* as) ∗
      WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase mws' ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  res x t s := s.regs.rax.toBitVec = bw (mentP x.st (names as) t.regs.rdi.toBitVec.toNat)
  ends _ t a s := GiveUpAt t a s
  acc x t := WalkAcc x t ∧ RdOK p (4 * as.length)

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
  pre y t := (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec y.w.ws) ∗ (t.regs.rdi.toBitVec ↦₃₂ᵣ* y.as) ∗
    WalkCells t.regs.r14.toBitVec y.w.lim y.w.gen y.w.wbase y.w.mws ∗
    memRegion y.w.lo (t.regs.rsp.toBitVec.toNat - y.w.lo.toNat)
  args y t := y.w.st.WF2 ∧ ArenaOK2 y.w.st y.w.ws ∧ t.regs.rdx.toBitVec.toNat < 2 ^ 32 ∧
    (y.w.st.viewE? t.regs.rdx.toBitVec.toNat).isSome ∧ EntryOK y.w ∧
    t.regs.rsi.toBitVec = BitVec.ofNat 64 y.as.length ∧ y.as.length < 2 ^ 60 ∧
    y.w.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat
  post y t _ := ∃∗ gen' : BitVec 32, ∃∗ mws' : List (BitVec 64),
    ⌜EntryAfter mentKind y.w gen' mws'⌝ ∗
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec y.w.ws) ∗ (t.regs.rdi.toBitVec ↦₃₂ᵣ* y.as) ∗
      WalkCells t.regs.r14.toBitVec y.w.lim gen' y.w.wbase mws' ∗
      memRegion y.w.lo (t.regs.rsp.toBitVec.toNat - y.w.lo.toNat))
  res y t s := s.regs.rax.toBitVec = bw (mentP y.w.st (names y.as) t.regs.rdx.toBitVec.toNat)
  ends _ t a s := GiveUpAt t a s
  acc y t := WalkAcc y.w t ∧ RdOK t.regs.rdi.toBitVec (4 * y.as.length)

/-- `ib_mentions_any` meets `mentAnyC`, given `lps_has` and `walk_wrap`. -/
def MentAnyMeets : Prop :=
  ∀ k, XInfixAt ConLecheX86.Text.F2.fn.ib_mentions_any k → ConLecheX86.Prove.F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has") →
    ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap") →
    mentAnyC.Meets 0 (Kraken.Labels.label! "ib_mentions_any")

end ConLecheX86.F2.Prove.F11.MentionsGo
