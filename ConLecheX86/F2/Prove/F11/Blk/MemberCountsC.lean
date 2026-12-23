import ConLecheX86.Prove.F11.Records
import ConLecheX86.Prove.Store.Views
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.M4b.BlockShape
import X86WP.Mech.Contract
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Blk.MemberCountsC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (lo32 hi32)

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

/-- The ghosts of a call of `ib_member_counts`. -/
structure MCArgs (σ : Type) where
  s : σ
  img : StoreImg2
  p : BitVec 64
  hdr : List (BitVec 64)
  ms : List (BitVec 64)
  rs : List (BitVec 64)
  bw : BitVec 64
  names : List Handle
  cvTs : List CValH
  rsM : List (CValH × Nat × Nat × Bool × List RecRuleH)

namespace MCArgs
open_if_ns ConLecheX86.Prove.F11.Blk.MCArgs
variable {σ : Type} (x : MCArgs σ)
abbrev k : Nat := (lo32 x.hdr 0).toNat
abbrev nR : Nat := (lo32 x.hdr 1).toNat
abbrev nPd : Nat := (hi32 x.hdr 1).toNat
abbrev nC : Nat := x.bw.toNat / 2 ^ 16 % 2 ^ 16
abbrev blkA : BitVec 64 := x.hdr.getD 5 0
abbrev msA : BitVec 64 := x.hdr.getD 6 0
abbrev rsA : BitVec 64 := x.hdr.getD 8 0
end MCArgs

/-- The memory of `ib_member_counts`, with the MS array `ms'`. -/
def MCCells {σ : Type} (x : MCArgs σ) (B : BitVec 64) (ms' : List (BitVec 64)) : SepProp :=
  (X86WP.Heap.pointsToWords32 B x.img.us) ∗ (x.p ↦₆₄* x.hdr) ∗ (x.msA ↦₆₄* ms') ∗ (x.rsA ↦₆₄* x.rs) ∗ (x.blkA ↦₆₄ᵣ x.bw)

/-- What the call asks of its ghosts. -/
structure MCOK {σ : Type} [IndCtx σ] (x : MCArgs σ) : Prop where
  wf : (IndCtx.store x.s).WF2
  arena : ArenaOK2 (IndCtx.store x.s) x.img.us
  hdr_len : x.hdr.length = 9
  ms_len : x.ms.length = 5 * x.k
  rs_len : x.rs.length = 6 * x.nR
  cvTs_len : x.cvTs.length = x.k
  rsM_len : x.rsM.length = x.nR
  k_lt : x.k < 2 ^ 16
  nR_lt : x.nR < 2 ^ 16
  types : ∀ m (hm : m < x.cvTs.length), (hi32 x.ms (5 * m)).toNat = x.cvTs[m].type ∧
    ((IndCtx.store x.s).viewE? x.cvTs[m].type).isSome
  recs : ∀ j (hj : j < x.rsM.length), (lo32 x.rs (6 * j + 1)).toNat = x.rsM[j].2.1 ∧
    (hi32 x.rs (6 * j + 1)).toNat = x.rsM[j].2.2.1 ∧
    recTargetOf x.names x.rsM[j].2.1 x.rsM[j].1.type x.s = .ok ((lo32 x.rs (6 * j + 2)).toNat, x.s)

variable [XHost]

/-- **`ib_member_counts(rdi p)`**: on return, the model's `blockMemberCounts` answered `.ok ns` with the state
unchanged, and MS_NIDX[m] = ns[m]; nothing else written; `rdi` kept. A reject is a give-up (claims nothing). -/
def memberCountsC (σ : Type) [IndCtx σ] : Contract (MCArgs σ) where
  pre x t := MCCells x t.regs.r15.toBitVec x.ms
  args x t := t.regs.rdi.toBitVec = x.p ∧ MCOK x
  post x t _ := ∃∗ nsF2 : List Nat,
    ⌜blockMemberCounts x.nPd x.k x.nC x.names x.rsM 0 x.cvTs x.s = .ok (.ok nsF2, x.s)⌝ ∗
      MCCells x t.regs.r15.toBitVec (ConLecheX86.Prove.F11.Blk.msSetNIdx x.ms nsF2)
  res x t s := s.regs.rdi = t.regs.rdi
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := RdOK t.regs.r15.toBitVec (4 * x.img.us.length) ∧ RdOK x.p 72 ∧
    RdOK x.msA (8 * x.ms.length) ∧ WrOK x.msA (8 * x.ms.length) ∧ RdOK x.rsA (8 * x.rs.length) ∧
    RdOK x.blkA 8

end ConLecheX86.F2.Prove.F11.Blk
