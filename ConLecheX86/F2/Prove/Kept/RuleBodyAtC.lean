import ConLecheX86.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.Prove.Kept.RuleGet
import ConLecheX86.F2.Prove.Kept.RulePutC
import ConLecheX86.M3a.IotaRead
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc FuelCell)
open ConLecheX86.Prove.F5c (StackCells StackFit WalkCells)

namespace ConLecheX86.F2.Prove.Kept.RBA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept ConLecheX86.Prove.Kept.RBA

open ConLecheX86.Prove.Kept (DImg DOK DCells ruleRead ruleHash keyW)

def ruleNewT (t : DImg) (aus : List (BitVec 32)) (c cj us b : Nat) : DImg :=
  if (aus.getD (c + 4) 0#32).toNat = 0 then t
  else t.put (t.slotOf (ruleHash c cj us)) (keyW c us) (BitVec.ofNat 64 (cj + b * 2 ^ 32))

/-- The ghost values of a call of `rule_body_at`. -/
structure RbaArgs (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  /-- the environment view and its image -/
  env : EnvV
  e : EnvImg
  /-- `S_FUEL` -/
  f : Nat
  /-- the T14 area, its base, the generation (inst_lparams' memo) -/
  ws : List (BitVec 64)
  wbase : BitVec 64
  gen : BitVec 32
  /-- `S_STACK_LIMIT` and the stack area's lowest byte -/
  lim : BitVec 64
  lo : BitVec 64
  /-- the rule-body table T10 -/
  rt : DImg
  /-- the key: the recursor's name, the constructor's name, the level list -/
  c : Nat
  cj : Nat
  us : Nat

/-- The memory of a call at `B` (`r15`), `S` (`r14`), stack pointer `r`. -/
def RbaMem {V : Tables2} (x : RbaArgs V) (B S r : BitVec 64) (img : StoreImg2) (vi : V.Img) (f : Nat)
    (gen : BitVec 32) (ws : List (BitVec 64)) (rt : DImg) : SepProp :=
  StoreCells2 B S img ∗ V.cells S vi ∗ EnvCells S x.e ∗ FuelCell S f ∗ LimitCell S x.lim ∗
    WalkCells S gen x.wbase ws ∗ DCells S 904#64 608#64 616#64 rt ∗ StackCells x.lo r

def RbaPre {V : Tables2} (x : RbaArgs V) : Prop :=
  StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ ConLecheX86.F2.Prove.Env.EnvRep x.st x.env x.img x.e ∧
    (∃ v, x.st.node? x.c = some (.n v)) ∧ (∃ v, x.st.node? x.cj = some (.n v)) ∧
    (x.st.viewLs? x.us).isSome ∧ x.f < 2 ^ 64 ∧
    (∀ c, x.env.findV x.st x.c = some c → ∀ rl, (∃ cv mI rP isK rules, c = .recInfo cv mI rP isK rules ∧
      rl ∈ rules) → (x.st.decodeE rl.rhs).isSome) ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.ws ∧ DOK x.rt

variable [XHost] in
/-- The access facts of a call. -/
def RbaAcc {V : Tables2} (x : RbaArgs V) (t : MachineData) : Prop :=
  StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ EnvAcc x.e ∧
    WrOK x.wbase (8 * aWords) ∧ WrOK x.rt.base (16 * x.rt.cap) ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- **What a call leaves**: a hit returns the memo's value and changes nothing; a miss finds the recursor's
record and the rule, instantiates the rule's body at the levels, puts the result (the
machine's guard on the name word of `c`) and returns it. -/
def RbaPost {V : Tables2} (x : RbaArgs V) (S : BitVec 64) (rax : Nat) (st' : Store) (img' : StoreImg2)
    (vi' : V.Img) (ws' : List (BitVec 64)) (gen' : BitVec 32) (f' : Nat) (rt' : DImg) : Prop :=
  f' ≤ x.f ∧ ws'.length = aWords ∧ StampsLe gen' ws' ∧
  (if ruleRead x.rt x.c x.cj x.us ≠ 0 then
    rax = ruleRead x.rt x.c x.cj x.us ∧ st' = x.st ∧ img' = x.img ∧ vi' = x.vi ∧ rt' = x.rt
  else
    ∃ (cv : CValH) (mI rP : Nat) (isK : Bool) (rules : List RecRuleH) (rl : RecRuleH) (b0 : Handle)
      (usL : List Handle),
      x.env.findV x.st x.c = some (.recInfo cv mI rP isK rules) ∧
      rules.find? (fun r' => r'.ctor == x.cj) = some rl ∧
      ConLecheX86.Model.Red.lamBodyS x.st (rP + rl.nfields) rl.rhs = some b0 ∧ x.st.viewLs? x.us = some usL ∧
      instLPWTF2 memoAlways x.st cv.lps usL b0 = some (rax, st') ∧ 0 < rax ∧ rax < 2 ^ 32 ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc S vi' ∧ StoreStep2 x.st st' x.img img' ∧
      rt' = ruleNewT x.rt img'.us x.c x.cj x.us rax)

variable [XHost]

/-- **The contract of `rule_body_at`.** -/
def rbaC (V : Tables2) : Contract (RbaArgs V) where
  pre x t := RbaMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi x.f x.gen x.ws x.rt
  args x t := RbaPre x ∧ t.regs.rdi.toBitVec.toNat = x.c ∧ t.regs.rsi.toBitVec.toNat = x.cj ∧
    t.regs.rdx.toBitVec.toNat = x.us ∧ StackFit x.lo x.lim t.regs.rsp.toBitVec 64
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ws' : List (BitVec 64),
    ∃∗ gen' : BitVec 32, ∃∗ f' : Nat, ∃∗ rt' : DImg,
    ⌜RbaPost x t.regs.r14.toBitVec s.regs.rax.toBitVec.toNat st' img' vi' ws' gen' f' rt'⌝ ∗
    RbaMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' f' gen' ws' rt'
  ends _ t a s := GiveUpAt t a s
  acc x t := RbaAcc x t

end ConLecheX86.F2.Prove.Kept.RBA
