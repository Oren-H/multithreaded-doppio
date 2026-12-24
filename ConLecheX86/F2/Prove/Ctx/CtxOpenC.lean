import ConLecheX86.F2.Prove.Ctx.CtxRel
import ConLecheX86.F2.Prove.Ctx.PlaceTab
import ConLecheX86.M3a.OpenH
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Store.Store2
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Ctx

/-- The opening on the store. -/
def openS (st : Store) (opened : List Handle) (d : Nat) (T : Handle) : Option (Handle × Store) :=
  if d < 65536 then
    match st.internE2 (.fvar nameBase T) with
    | none => none
    | some (v₀, st₁) =>
      if nameCount st₁ opened d T = 0 then some (v₀, st₁) else st₁.internE2 (.fvar (nameBase + nameCount st₁ opened d T) T)
  else if d < 2 ^ 29 then st.internE2 (.fvar d T) else none

/-- The names given, behind the opening of `v`. -/
def openedAt (opened : List Handle) (d : Nat) (v : Handle) : List Handle := if d < 65536 then padTo opened d ++ [v] else opened

/-- The nests' least handles, behind the opening of `v`. -/
def lowsAt (lows : List Nat) (d : Nat) (v : Handle) (first : Bool) : List Nat :=
  if d < 65536 then padTo lows d ++ [if first then v else min v (lows[d - 1]?.getD 0)] else lows

def mqAt (st : Store) (opened : List Handle) (mq : BitVec 32) (d : Nat) (v : Handle) : BitVec 32 := if d < 65536 then st.mqPlaceAt opened mq d v else mq

/-- The image with the place `d` written into the last unit of the variable `v`; from the depth 65,536 on nothing is written. -/
def placed (img : StoreImg2) (d : Nat) (v : Handle) : StoreImg2 :=
  if d < 65536 then { img with us := img.us.set (v + 5) (BitVec.ofNat 32 d) } else img

/-- A write into the last unit of a variable is nothing to the other tables. -/
def VPlace (V : Tables2) : Prop :=
  ∀ {st : Store} {img : StoreImg2} {vi : V.Img} {h i T : Nat} (w : BitVec 32), StoreImgOK2 st img → st.viewE? h = some (.fvar i T) → V.ok st img vi →
    V.ok st { img with us := img.us.set (h + 5) w } vi

/-- The ghost values of a call of `ctx_open`. -/
structure OpenArgs (V : Tables2) extends MkArgs2 V where
  opened : List Handle
  lows : List Nat
  top : BitVec 64
  low : BitVec 32
  ws : List (BitVec 32)
  first : BitVec 32
  left : BitVec 32
  ser : BitVec 64
  sers : List (BitVec 64)
  tab : List (BitVec 64)
  mq : BitVec 32

variable [XHost]

/-- **The contract of `ctx_open`** (`rdi` = d, `rsi` = T, `rdx` = j, all 64-bit). -/
def ctxOpenC (V : Tables2) : Contract (OpenArgs V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    CtxCells t.regs.r14.toBitVec x.top x.low x.ws ∗ PlaceCells t.regs.r14.toBitVec x.first x.left x.ser x.sers x.tab ∗
    ((t.regs.r14.toBitVec + 3744#64) ↦₃₂ x.mq)
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ (x.st.decodeE t.regs.rsi.toBitVec.toNat).isSome ∧
    CtxTab x.st x.opened x.lows x.top x.ws ∧ CtxPlaces x.opened x.img.us ∧ PlaceTab x.st x.opened x.ser x.sers x.tab ∧
    (t.regs.rdx.toBitVec ≠ 0#64 → t.regs.rdi.toBitVec.toNat < 65536 →
      0 < t.regs.rdi.toBitVec.toNat ∧ ∃ w, x.opened[t.regs.rdi.toBitVec.toNat - 1]? = some w ∧ w ≠ 0)
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ top' : BitVec 64, ∃∗ ws' : List (BitVec 32), ∃∗ sers' : List (BitVec 64),
    ⌜openS x.st x.opened t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' (placed img' t.regs.rdi.toBitVec.toNat s.regs.rax.toBitVec.toNat) ∧
      V.ok st' (placed img' t.regs.rdi.toBitVec.toNat s.regs.rax.toBitVec.toNat) vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      StoreImgOK2 st' img' ∧ (∀ (h : Handle) (ent : Entry), st'.nodes[h]? = some ent → x.st.nodes[h]? = none → u64At img'.us (h + 4) = 0#64) ∧
      (Store.PadsOK2 x.st x.img.us → Store.PadsOK2 st' img'.us) ∧
      CtxTab st' (openedAt x.opened t.regs.rdi.toBitVec.toNat s.regs.rax.toBitVec.toNat)
        (lowsAt x.lows t.regs.rdi.toBitVec.toNat s.regs.rax.toBitVec.toNat (decide (t.regs.rdx.toBitVec = 0#64))) top' ws' ∧
      CtxPlaces (openedAt x.opened t.regs.rdi.toBitVec.toNat s.regs.rax.toBitVec.toNat)
        (placed img' t.regs.rdi.toBitVec.toNat s.regs.rax.toBitVec.toNat).us ∧
      PlaceTab st' (openedAt x.opened t.regs.rdi.toBitVec.toNat s.regs.rax.toBitVec.toNat) x.ser sers' x.tab⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec (placed img' t.regs.rdi.toBitVec.toNat s.regs.rax.toBitVec.toNat) ∗
      V.cells t.regs.r14.toBitVec vi' ∗ CtxCells t.regs.r14.toBitVec top' x.low ws' ∗ PlaceCells t.regs.r14.toBitVec x.first x.left x.ser sers' x.tab ∗
      ((t.regs.r14.toBitVec + 3744#64) ↦₃₂ mqAt st' x.opened x.mq t.regs.rdi.toBitVec.toNat s.regs.rax.toBitVec.toNat))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK (t.regs.r14.toBitVec + 277872640#64) (4 * 262144) ∧ WrOK (t.regs.r14.toBitVec + 54525952#64) (8 * 65536)

end ConLecheX86.F2.Prove.Ctx
