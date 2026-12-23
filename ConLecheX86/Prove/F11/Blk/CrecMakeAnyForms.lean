import ConLecheX86.Prove.F11.Blk.CrecMakeForms

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G2
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecOK ListAt listWords crecSize c5Of kindOf tableAt
  tableWords AgreeBelow)

namespace ConLecheX86.Prove.F11.Blk

/-! ## The area the maker writes -/

/-- The area's base: `S_ENV_BASE` (area 1) or `S_OVLREC_BASE` (area 0). -/
def aBase (e : EnvImg) : Bool → BitVec 64
  | true => e.eb
  | false => e.rb

/-- The area's words: ENV's (area 1) or the overlay record area's (area 0). -/
def aWords (e : EnvImg) : Bool → List (BitVec 64)
  | true => e.ews
  | false => e.rws

/-- The area's top, in words from its base: `et` (area 1) or `rt` (area 0). -/
def aTop (e : EnvImg) : Bool → Nat
  | true => e.et
  | false => e.rt

/-- The image with the area's words `ws` and top `o`. -/
def aSet (e : EnvImg) : Bool → List (BitVec 64) → Nat → EnvImg
  | true, ws, o => { e with ews := ws, et := o }
  | false, ws, o => { e with rws := ws, rt := o }

/-- `edi`'s low half: nonzero at area 1, zero at area 0 (the text's `testl %edi, %edi`). -/
def AreaArg (ar : Bool) (t : MachineData) : Prop :=
  match ar with
  | true => (t.regs.rdi.toBitVec.setWidth 32).toNat ≠ 0
  | false => (t.regs.rdi.toBitVec.setWidth 32).toNat = 0

/-- The descriptor at the area: `DescAtE` at area 1; at area 0 `DescAtG` and no table (word 6 is not read); at
either area the fire `fv` it names (`FireE`). -/
def DescAtA (ar : Bool) (b : Blk) (R : RO) (W : WR) (dw : List (BitVec 64)) (tb : Option ProjTableH)
    (fv : RecRuleFireH) (c : CInfoH) : Prop :=
  match ar with
  | true => DescAtE b R W dw tb c ∧ FireE b R W dw fv c
  | false => (DescAtG b R W dw c ∧ tb = none) ∧ FireE b R W dw fv c

def AreaRoomOK (e : EnvImg) : Bool → Prop
  | true => EnvRoomOK e
  | false => e.rt ≤ e.rws.length ∧ e.rws.length = cOvlRecW ∧ e.rb.toNat + 8 * e.rws.length < 2 ^ 64

def CrecMadeW (ws ws' : List (BitVec 64)) (o sz : Nat) (c : CInfoH) (tb : Option ProjTableH) : Prop :=
  ws'.length = ws.length ∧ o + sz ≤ ws.length ∧ AgreeBelow ws ws' o ∧
    (∀ j, o + sz ≤ j → ws'.getD j 0#64 = ws.getD j 0#64) ∧ crecSize ws' o = sz ∧
    CRecOK ws' (o + sz) o c ∧
    (match tb with
     | none => c5Of ws' o = 0
     | some t => kindOf ws' o = 4 ∧ o < c5Of ws' o ∧
        c5Of ws' o + tableWords t.numFields ≤ o + sz ∧
        fld (ws'.getD (c5Of ws' o) 0#64) 32 32 = t.numFields ∧ tableAt ws' (c5Of ws' o) c = t)

def CrecMadeWL (ws ws' : List (BitVec 64)) (o sz : Nat) (c : CInfoH) (tb : Option ProjTableH) (fv : RecRuleFireH) :
    Prop :=
  ws'.length = ws.length ∧ o + sz ≤ ws.length ∧ AgreeBelow ws ws' o ∧
    (∀ j, o + sz ≤ j → ws'.getD j 0#64 = ws.getD j 0#64) ∧ crecSize ws' o = sz ∧
    CRecOK ws' (o + sz) o c ∧
    (match tb with
     | none => c5Of ws' o = 0
     | some t => kindOf ws' o = 4 ∧ o < c5Of ws' o ∧
        c5Of ws' o + tableWords t.numFields ≤ o + sz ∧
        fld (ws'.getD (c5Of ws' o) 0#64) 32 32 = t.numFields ∧ tableAt ws' (c5Of ws' o) c = t) ∧
    CrecLaidW ws' o sz c fv

/-- `CrecMadeWL` from its two parts. -/
theorem CrecMadeWL.of {ws ws' : List (BitVec 64)} {o sz : Nat} {c : CInfoH} {tb : Option ProjTableH}
    {fv : RecRuleFireH} (h : CrecMadeW ws ws' o sz c tb) (hL : CrecLaidW ws' o sz c fv) :
    CrecMadeWL ws ws' o sz c tb fv :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2, hL⟩

section Any

variable [XHost]

/-- **`ib_crec_make(edi, rsi D) → rax` at the area `ar`**, System V leaf, stack 0 (see the module doc). -/
def crecMakeAC (ar : Bool) : Contract CmE where
  pre x _ := EnvCells x.S x.e ∗ x.src
  args x t := t.regs.r14.toBitVec = x.S ∧ AreaArg ar t ∧ t.regs.rsi.toBitVec = x.D ∧
    DescAtA ar x.b x.R x.W x.dw x.tb x.fv x.c ∧ AreaRoomOK x.e ar ∧ x.b.top ≤ x.b.bw.length
  post x _ _ := ∃∗ ws' : List (BitVec 64), ∃∗ sz : Nat,
    ⌜CrecMadeWL (aWords x.e ar) ws' (aTop x.e ar) sz x.c x.tb x.fv⌝ ∗
    (EnvCells x.S (aSet x.e ar ws' (aTop x.e ar + sz)) ∗ x.src)
  res x t s := s.regs.rax.toBitVec = aBase x.e ar + BitVec.ofNat 64 (8 * aTop x.e ar) ∧ s.regs.rsi = t.regs.rsi
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x _ := WrOK x.S 4096 ∧ EnvAcc x.e ∧ RdOK x.D (8 * x.dw.length) ∧ x.b.acc ∧ ROAcc x.R ∧ WRAcc x.W

theorem crecMakeAC_true : crecMakeAC true = crecMakeEnvC := rfl

end Any

end ConLecheX86.Prove.F11.Blk
