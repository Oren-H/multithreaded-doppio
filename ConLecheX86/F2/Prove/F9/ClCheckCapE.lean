import ConLecheX86.F2.Flush.Tiers2
import ConLecheX86.F2.Prove.F9.ClCheckCap
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F0.LeaveAt
import ConLecheX86.Prove.F9.ClCheckCapE
import ConLecheX86.F2.Prove.F9.ClCheck
import ConLecheX86.Hand.Own.Claim
import ConLecheX86.Isa.Statement2Bridge
import ConLecheX86.Hand.Own.PinCells

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.ClCheckCap

open ConLecheX86.Prove.F9.ClCheck (zbytes padOf zb_region pre_frame pre_frame2 keep_tail ret_tail drop_two wr_at addr_boot addr_zero ArgCells saved0 exitCells_def exit_cells_open carve boot_of_ult wr_from callPre_def BootOK Wof Lof RO3 GrantAcc Cut wbase_aligned)
open ConLecheX86.F2.Prove.F9.ClCheck (Gaps block0 ArgCellsOfW)
open ConLecheX86.Prove.F9.ClCheckCap (FrontOutT any2 frontOutE_eq)
open ConLecheX86.Hand.Own.PinCells (PinsAt)

open ConLecheX86.Check (CallArgs ClaimAcc PureAccepts callPre bytesOf SliceOk)
open ConLecheX86.Prove.F9.Top

variable [XHost]

open ConLecheX86.Prove.Exit (GiveUpAt Saved ExitCells)
open ConLecheX86.Prove.F9.Decl (room StackCells)
open ConLecheX86.Prove.F9.Flush (FlushI)

variable [ConLecheX86.F2.Flush.Tiers.SecondRun]

structure PartsCE (code ro : Program) (k0 k1 : Nat) where
  /-- The model at the call: one interface per map, the instance takes
  `M a := M' (Lof a)`; the map is fixed for a whole run. -/
  M : CallArgs → TopModel
  E : ∀ a, (M a).I.G → Prop
  /-- The flush's interface at the call's model. -/
  L : ∀ a, FlushI (M a).I
  fold : ∀ a, (ConLecheX86.Prove.F9.Decl.Tbl30C16.foldXFC (M a).I (L a)).Meets 0
    (Kraken.Labels.label! "drv_fold")
  EA : Type
  elC : Contract EA
  el : elC.Meets 16 (Kraken.Labels.label! "entry_layout_x")
  elx : CallArgs → EA
  ElF : CallArgs → SepProp
  ArenaZ : CallArgs → SepProp
  ZRest : CallArgs → SepProp
  arena_split : ∀ a, BootOK a →
    zbytes (Wof a + 2097152#64) (Lof a - 2097152) = ArenaZ a ∗ ZRest a
  el_pre : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → BootOK a →
    ArgCellsOfW a ∗ Gaps (Wof a) ∗ ArenaZ a ⊢ elC.pre (elx a) e ∗ ElF a
  el_args : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → BootOK a → SliceOk a.work a.wlen →
    a.b.size < 2 ^ 64 → a.wlen < 2 ^ 64 → elC.args (elx a) e
  el_acc : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → BootOK a → WrOK (Wof a) (Lof a) →
    elC.acc (elx a) e
  el_ends : ∀ a (e : MachineData) a' s, elC.ends (elx a) e a' s → ConLecheX86.Prove.Exit.LeaveAt e a' s
  ElOK : CallArgs → Prop
  top : CallArgs → BitVec 64
  /-- The arena's base, as the layout chose it (S_ARENA_B): `W' + W_ARENA` in the full map,
  `W' + W_ARENA_SM` in the small map. -/
  B : CallArgs → BitVec 64
  ElOut : CallArgs → SepProp
  Hole : CallArgs → SepProp
  hole : ∀ a, BootOK a → ElOK a →
    zbytes (Wof a + 2097152#64) (Lof a - 2097152) ⊢ memRegion (top a - 8#64) 8 ∗ Hole a
  el_post : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a → elC.res (elx a) e e' → ElOK a ∧
    (elC.post (elx a) e e' ∗ ElF a ⊢
      ((Wof a + 1216#64) ↦₆₄ top a) ∗ ((Wof a + 2144#64) ↦₆₄ B a) ∗ ArenaZ a ∗ ElOut a)
  FA : Type
  frC : Contract FA
  fr : frC.Meets 0 (Kraken.Labels.label! "fr_main")
  frx : CallArgs → FA
  FrF : CallArgs → SepProp
  lo : CallArgs → BitVec 64
  fr_pre : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = B a →
    e.regs.rsp.toBitVec = top a - 8#64 → ElOK a → BootOK a → SliceOk a.work a.wlen → PinsAt a →
    ((Wof a + 1216#64) ↦₆₄ top a) ∗ ((Wof a + 2144#64) ↦₆₄ B a) ∗ ElOut a ∗ zbytes (Wof a + 4096#64) 2093032 ∗
      Hole a ∗ RO3 code ro k0 k1 a ⊢ frC.pre (frx a) e ∗ FrF a
  fr_args : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = B a →
    e.regs.rsp.toBitVec = top a - 8#64 → ElOK a → BootOK a → SliceOk a.inp a.b.size →
    a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → PinsAt a → frC.args (frx a) e
  fr_acc : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = B a →
    e.regs.rsp.toBitVec = top a - 8#64 → ElOK a → BootOK a → SliceOk a.work a.wlen →
    GrantAcc code ro k0 k1 a → PinsAt a → frC.acc (frx a) e
  fr_ends : ∀ a (e : MachineData) a' s, frC.ends (frx a) e a' s → GiveUpAt e a' s
  /-- The words `cap_tiers` takes beyond the front's view (`emp` allowed). -/
  TierIn : CallArgs → SepProp
  fr_post : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = B a →
    e.regs.rsp.toBitVec = top a - 8#64 → ElOK a → BootOK a → SliceOk a.inp a.b.size →
    a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
    GrantAcc code ro k0 k1 a → frC.res (frx a) e e' → PinsAt a →
    frC.post (frx a) e e' ∗ FrF a ⊢ (FrontOutE (M a).I (E a) a.b a.pb (Wof a) (B a) (lo a) e ∗ TierIn a) ∗ anyHeap
  tier : ∀ a, (M a).I.P.St → (M a).I.P.St
  TierOk : ∀ a, (M a).I.P.St → Prop
  acceptT : ∀ a σ rs g0 σn gn, (M a).I.P.front a.b a.pb = .ok (σ, rs) → TierOk a σ →
    (∀ r ∈ rs, (L a).LiveF (tier a σ) g0 r) →
    ConLecheX86.Prove.F9.Decl.Cap16Fold.FoldF (M a).I (L a).Fl (tier a σ) g0 rs σn gn → ConLecheX86.Hand.Own.Claim.AccPins a.b a.pb
  CA : Type
  ctC : Contract CA
  ct : ctC.Meets 0 (Kraken.Labels.label! ConLecheX86.F2.Flush.Tiers.tiersLab)
  ctx : CallArgs → CA
  CtF : CallArgs → SepProp
  ct_pre : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = B a →
    e.regs.rsp.toBitVec = top a - 8#64 → ElOK a → BootOK a → SliceOk a.work a.wlen →
    FrontOutE (M a).I (E a) a.b a.pb (Wof a) (B a) (lo a) e ∗ TierIn a ⊢ ctC.pre (ctx a) e ∗ CtF a
  ct_args : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = B a →
    e.regs.rsp.toBitVec = top a - 8#64 → ElOK a → BootOK a → SliceOk a.work a.wlen → ctC.args (ctx a) e
  ct_acc : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = B a →
    e.regs.rsp.toBitVec = top a - 8#64 → ElOK a → BootOK a → SliceOk a.work a.wlen →
    WrOK (Wof a) (ConLecheX86.Prove.F9.ClCheck.Lof a) → GrantAcc code ro k0 k1 a → ctC.acc (ctx a) e
  ct_ends : ∀ a (e : MachineData) a' s, ctC.ends (ctx a) e a' s → GiveUpAt e a' s
  ct_post : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = B a →
    e.regs.rsp.toBitVec = top a - 8#64 → ElOK a → BootOK a → SliceOk a.work a.wlen →
    GrantAcc code ro k0 k1 a → ctC.res (ctx a) e e' →
    ctC.post (ctx a) e e' ∗ CtF a ⊢ FrontOutT (M a).I (tier a) (TierOk a) (L a).LiveF
      (fun σ g => ConLecheX86.Prove.F9.Decl.Cap16Fold.FoldStart (M a).I (L a) (Wof a) (B a) σ g)
      a.b a.pb (Wof a) (B a) (lo a) e ∗ anyHeap
  stk : ∀ a, BootOK a → ElOK a → SliceOk a.work a.wlen → WrOK a.work a.wlen →
    StackArea (lo a) (top a - 8#64) ∧ (lo a).toNat + (room + 80) ≤ (top a - 8#64).toNat ∧
      (top a).toNat % 16 = 0 ∧ WrOK (top a - 8#64) 8

end ConLecheX86.F2.Prove.F9.ClCheckCap
