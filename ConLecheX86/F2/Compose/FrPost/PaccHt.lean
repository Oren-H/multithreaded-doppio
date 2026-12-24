import ConLecheX86.F2.Tables.FrAccImage
import ConLecheX86.Compose.FrPost.PinsAccEntry
import ConLecheX86.F2.Compose.Bridge.FrAccBiRo
import ConLecheX86.Compose.HostOf
import ConLecheX86.Compose.Values.PartFrAcc
import ConLecheX86.Prove.PinsC16.Compose.FrPost.PinsCells
import ConLecheX86.F2.Prove.F9.RoChunks113
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.PinsC16.Compose.OuterPins

open Kraken.X64

open X86WP
open ConLecheX86.Check
open ConLecheX86.Engine (xhostOf)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.Bridge.FrAccBiRo (dirLen)
open ConLecheX86.Compose.FrPost (pinTabRuns RunsInImage)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK GrantAcc)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St)
open ConLecheX86.F2.Model.Layout (W_PN W_SMALL_MIN)
open ConLecheX86.Compose.Values.PartFrAcc (work_wr)

namespace ConLecheX86.F2.Compose.FrPost.PaccHt

/-! ## (a) The seven tables' reads, at the version's `.rodata` -/

variable [XHost] {L2 : ConLecheX86.Model.Lim2}

theorem pinsAccP_entry_c16_ht {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hb : BootOK a)
    (hok : ElOK a) (hg : GrantAcc code ro k0 k1 a) {σ : St L2} (hbuf : σ.pst.buf.size = a.pb.size)
    {sbase : BitVec 64} {cap : Nat} (hswr : WrOK sbase cap)
    (hcls4 : RdOK ConLecheX86.Prove.F1.PsStr.clsAddr 512) (sbuf : List (BitVec 8))
    (ht : ∀ (x : BitVec 64) (n : Nat), (x, n) ∈ pinTabRuns → RdOK x n) :
    ConLecheX86.F2.Compose.OuterPins.C16.PinsAccP σ
      (ConLecheX86.Compose.FrPost.C16.pinsEntry (Wof a) a.pins sbase sbuf cap) := by
  have hw : WrOK a.work a.wlen := hg.2.2.2.1
  have hL : W_SMALL_MIN ≤ Lof a := hok
  refine ⟨?_, ?_, ?_, hcls4, ?_⟩
  · show RdOK a.pins σ.pst.buf.size
    rw [hbuf]
    exact hg.2.1
  · show WrOK (Wof a + BitVec.ofNat 64 W_PN) 8388608
    exact work_wr hb hw (by simp only [W_PN, W_SMALL_MIN] at hL ⊢; omega)
  · show WrOK sbase cap
    exact hswr
  · refine ⟨ht _ _ ?_, ht _ _ ?_, ht _ _ ?_, ht _ _ ?_, ht _ _ ?_, ht _ _ ?_, ht _ _ ?_⟩ <;>
      simp [pinTabRuns]

/-- **At the front's hand-over, from `ht`**: the
state's pin state is `Pins.pnInit a.pb`, so its buffer is the call's. -/
theorem pinsAccP_entry_init_c16_ht {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hb : BootOK a)
    (hok : ElOK a) (hg : GrantAcc code ro k0 k1 a) {σ : St L2}
    (hpst : σ.pst = ConLecheX86.Model.Pins.pnInit a.pb) {sbase : BitVec 64} {cap : Nat}
    (hswr : WrOK sbase cap) (hcls4 : RdOK ConLecheX86.Prove.F1.PsStr.clsAddr 512)
    (sbuf : List (BitVec 8))
    (ht : ∀ (x : BitVec 64) (n : Nat), (x, n) ∈ pinTabRuns → RdOK x n) :
    ConLecheX86.F2.Compose.OuterPins.C16.PinsAccP σ
      (ConLecheX86.Compose.FrPost.C16.pinsEntry (Wof a) a.pins sbase sbuf cap) :=
  pinsAccP_entry_c16_ht hb hok hg (by rw [hpst]; rfl) hswr hcls4 sbuf ht

end ConLecheX86.F2.Compose.FrPost.PaccHt
