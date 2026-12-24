import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F9.ClPartsELJ
import ConLecheX86.F2.Prove.F9.ClCheckCapE
import ConLecheX86.Hand.Own.Claim
import ConLecheX86.Hand.Own.PinCells
import ConLecheX86.F2.Prove.F9.ClPartsELMText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs SliceOk PureAccepts)
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK RO3 GrantAcc zbytes)
open ConLecheX86.Prove.F9.Top (TopModel FrontOut FrontOutE)
open ConLecheX86.Prove.F9.ClCheckCap (FrontOutT)
open ConLecheX86.Prove.F9.Flush (FlushI)
open ConLecheX86.F2.Prove.F0.LayoutJoinM (entryLayoutJoinC EntryLayoutJoinMeets)

namespace ConLecheX86.F2.Prove.F9.ClCheck.ELJ

variable [XHost]

variable [ConLecheX86.F2.Flush.Tiers.SecondRun]

def mkPartsE {code ro : Program} {k0 k1 : Nat} {k k2 k3 : Nat} (hEL : EntryLayoutJoinMeets)
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.entry_layout k) (hk2 : XInfixAt ConLecheX86.F2.Prove.F0.EntryLayoutX.code k2) (hk3 : XInfixAt ConLecheX86.F2.Prove.F0.WkEntry.code k3)
    (M : CallArgs → TopModel) (L : ∀ a, FlushI (M a).I) (E : ∀ a, (M a).I.G → Prop)
    (fold : ∀ a, (ConLecheX86.Prove.F9.Decl.Tbl30C16.foldXFC (M a).I (L a)).Meets 0
      (Kraken.Labels.label! "drv_fold"))
    (FA : Type) (frC : Contract FA) (fr : frC.Meets 0 (Kraken.Labels.label! "fr_main"))
    (frx : CallArgs → FA) (FrF : CallArgs → SepProp)
    (fr_pre : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → BootOK a → SliceOk a.work a.wlen →
      ConLecheX86.Hand.Own.PinCells.PinsAt a →
      ((Wof a + 1216#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a) ∗
        ((Wof a + 2144#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗ ElOut a ∗
        zbytes (Wof a + 4096#64) 2093016 ∗ ConLecheX86.F2.Prove.F9.ClCheck.ELM.Hole a ∗ RO3 code ro k0 k1 a ⊢
        frC.pre (frx a) e ∗ FrF a)
    (fr_args : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → BootOK a → SliceOk a.inp a.b.size →
      a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 →
      ConLecheX86.Hand.Own.PinCells.PinsAt a → frC.args (frx a) e)
    (fr_acc : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → BootOK a → SliceOk a.work a.wlen →
      GrantAcc code ro k0 k1 a → ConLecheX86.Hand.Own.PinCells.PinsAt a → frC.acc (frx a) e)
    (fr_ends : ∀ a (e : MachineData) a' s, frC.ends (frx a) e a' s → GiveUpAt e a' s)
    (TierIn : CallArgs → SepProp)
    (fr_post : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → BootOK a → SliceOk a.inp a.b.size →
      a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
      GrantAcc code ro k0 k1 a → frC.res (frx a) e e' → ConLecheX86.Hand.Own.PinCells.PinsAt a →
      frC.post (frx a) e e' ∗ FrF a ⊢
        (FrontOutE (M a).I (E a) a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
          (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e ∗ TierIn a) ∗ anyHeap)
    (tier : ∀ a, (M a).I.P.St → (M a).I.P.St)
    (TierOk : ∀ a, (M a).I.P.St → Prop)
    (acceptT : ∀ a σ rs g0 σn gn, (M a).I.P.front a.b a.pb = .ok (σ, rs) → TierOk a σ →
      (∀ r ∈ rs, (L a).LiveF (tier a σ) g0 r) →
      ConLecheX86.Prove.F9.Decl.Cap16Fold.FoldF (M a).I (L a).Fl (tier a σ) g0 rs σn gn → ConLecheX86.Hand.Own.Claim.AccPins a.b a.pb)
    (CA : Type) (ctC : Contract CA) (ct : ctC.Meets 0 (Kraken.Labels.label! ConLecheX86.F2.Flush.Tiers.tiersLab))
    (ctx : CallArgs → CA) (CtF : CallArgs → SepProp)
    (ct_pre : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → BootOK a → SliceOk a.work a.wlen →
      FrontOutE (M a).I (E a) a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
          (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e ∗ TierIn a ⊢ ctC.pre (ctx a) e ∗ CtF a)
    (ct_args : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → BootOK a → SliceOk a.work a.wlen → ctC.args (ctx a) e)
    (ct_acc : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → BootOK a → SliceOk a.work a.wlen →
      WrOK (Wof a) (ConLecheX86.Prove.F9.ClCheck.Lof a) → GrantAcc code ro k0 k1 a → ctC.acc (ctx a) e)
    (ct_ends : ∀ a (e : MachineData) a' s, ctC.ends (ctx a) e a' s → GiveUpAt e a' s)
    (ct_post : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → BootOK a → SliceOk a.work a.wlen →
      GrantAcc code ro k0 k1 a → ctC.res (ctx a) e e' →
      ctC.post (ctx a) e e' ∗ CtF a ⊢
        FrontOutT (M a).I (tier a) (TierOk a) (L a).LiveF (fun σ g => ConLecheX86.Prove.F9.Decl.Cap16Fold.FoldStart (M a).I (L a) (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) σ g)
          a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
          (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e ∗ anyHeap) :
    ConLecheX86.F2.Prove.F9.ClCheckCap.PartsCE code ro k0 k1 where
  M := M
  E := E
  L := L
  fold := fold
  EA := ConLecheX86.F2.Prove.F0.LayoutJoinM.Args2
  elC := entryLayoutJoinC
  el := ConLecheX86.F2.Prove.F9.ClCheck.ELM.el hEL hk hk2 hk3
  elx := ConLecheX86.F2.Prove.F9.ClCheck.ELM.elx
  ElF := ElF
  ArenaZ := ArenaZ
  ZRest := ZRest
  arena_split := arena_split
  el_pre := el_pre
  el_args := el_args
  el_acc := el_acc
  el_ends := el_ends
  ElOK := ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK
  top := ConLecheX86.F2.Prove.F9.ClCheck.ELM.top
  B := ConLecheX86.F2.Prove.F9.ClCheck.ELM.B
  ElOut := ElOut
  Hole := ConLecheX86.F2.Prove.F9.ClCheck.ELM.Hole
  hole := ConLecheX86.F2.Prove.F9.ClCheck.ELM.hole
  el_post := el_post
  FA := FA
  frC := frC
  fr := fr
  frx := frx
  FrF := FrF
  lo := ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo
  fr_pre := fr_pre
  fr_args := fr_args
  fr_acc := fr_acc
  fr_ends := fr_ends
  TierIn := TierIn
  fr_post := fr_post
  tier := tier
  TierOk := TierOk
  acceptT := acceptT
  CA := CA
  ctC := ctC
  ct := ct
  ctx := ctx
  CtF := CtF
  ct_pre := ct_pre
  ct_args := ct_args
  ct_acc := ct_acc
  ct_ends := ct_ends
  ct_post := ct_post
  stk := ConLecheX86.F2.Prove.F9.ClCheck.ELM.stk

end ConLecheX86.F2.Prove.F9.ClCheck.ELJ
