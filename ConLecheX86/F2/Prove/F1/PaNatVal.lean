import ConLecheX86Text.Version14
import ConLecheX86.Prove.F1.PaNatVal
import ConLecheX86.F2.Prove.F1.ApplyBI
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Prove.F1.Apply
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Apply (IdCells IdAcc)

namespace ConLecheX86.F2.Prove.F1.PaNatVal
open_if_ns ConLecheX86.Prove.F1.PaNatVal

theorem code_eq_text : ConLecheX86.Prove.F1.PaNatVal.code = ConLecheX86.Text.Version14.fn.pa_natval := by rfl

/-- **M5's step on a `natVal` line whose decoded digit text is `ds`**, over models' `exprEntryF2`. -/
noncomputable def natEntry (p : PState) (i : Nat) (ds : List UInt8) : Except Exit PState :=
  if ConLecheX86.Prove.F1.PaNatVal.DigitsOK ds then exprEntryF2 p i (.natVal (ConLecheX86.Prove.F1.PaNatVal.dv ds))
  else .error .exhausted

variable [XHost]

noncomputable abbrev paNatValC (V : Tables2) (lr : BitVec 64) : Contract (Args V (List UInt8)) :=
  applyBIC V natEntry ConLecheX86.Prove.F1.PaNatVal.regs (ConLecheX86.Prove.F1.PaNatVal.buf lr)
    (ConLecheX86.Prove.F1.PaNatVal.buf lr) ConLecheX86.Prove.F1.PaNatVal.bufAcc (fun p => LitResOK p.st lr)

/-- What the entry checked and the call's facts, kept through the loops. -/
def Fix (V : Tables2) (lr : BitVec 64) (dg : Nat) (x : Args V (List UInt8)) (ds : List UInt8) (t : MachineData) :
    Prop :=
  ImgOK x.p x.img x.ids ∧ V.ok x.p.st x.img x.vi ∧ LitResOK x.p.st lr ∧
  StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ IdAcc x.ids ∧
  RdOK t.regs.rsi.toBitVec ds.length ∧ t.regs.rdx.toBitVec.toNat = ds.length ∧ x.i = x.p.exprs.size ∧ x.i < x.ids.cap ∧ ds ≠ [] ∧
  ds.length < 2 ^ 64 ∧ StackAt (dg + 16) t.regs.rsp.toBitVec ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  dg + 16 < 2 ^ 64

def Mem (V : Tables2) (lr : BitVec 64) (dg : Nat) (x : Args V (List UInt8)) (ds : List UInt8) (R : SepProp)
    (ra : Int64) (t : MachineData) (r : BitVec 64) : SepProp :=
  (r ↦₆₄ ra.toBitVec) ∗ memRegion (r - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ (V.cells t.regs.r14.toBitVec x.vi ∗
      (IdCells t.regs.r14.toBitVec x.ids ∗ ((t.regs.rsi.toBitVec ↦ᵣ ConLecheX86.Prove.F1.PaNatVal.Bs ds) ∗
        LitCell t.regs.r14.toBitVec lr)))) ∗ R)

def cuts (V : Tables2) (lr : BitVec 64) (dg : Nat) (x : Args V (List UInt8)) (ds : List UInt8) (R : SepProp)
    (ra : Int64) (t : MachineData) : Cuts ConLecheX86.Prove.F1.PaNatVal.Cut where
  lab | .entry => "pa_natval" | .loop _ => "pa_natval__loop" | .chk _ => "pa_natval__chk"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (paNatValC V lr).args x s ∧ (paNatValC V lr).acc x s ∧
        StackAt (dg + 16) s.regs.rsp.toBitVec
    | .loop i => fun s => ConLecheX86.Prove.F1.PaNatVal.LoopRegs t ds i s ∧ ds.length ≤ 19 ∧
        s.regs.rax.toBitVec.toNat = ConLecheX86.Prove.F1.PaNatVal.dv (ds.take i) ∧ Fix V lr dg x ds t
    | .chk i => fun s => ConLecheX86.Prove.F1.PaNatVal.LoopRegs t ds i s ∧ 19 < ds.length ∧ Fix V lr dg x ds t
  mem
    | .entry => fun s => SepProp.Satisfies (Mem V lr dg x ds R ra t s.regs.rsp.toBitVec)
    | .loop _ => fun s => SepProp.Satisfies (Mem V lr dg x ds R ra t s.regs.rsp.toBitVec)
    | .chk _ => fun s => SepProp.Satisfies (Mem V lr dg x ds R ra t s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 ^ 64 + 2
    | .loop i => fun _ => ds.length - i + 1
    | .chk i => fun _ => ds.length - i + 1

open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.Apply (IdImg any_absorb drop3)

def fromDecVC (V : Tables2) (lr : BitVec 64) (ds : List UInt8) : Contract (MkArgs2 V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    (LitCell t.regs.r14.toBitVec lr ∗ (t.regs.rdi.toBitVec ↦ᵣ ConLecheX86.Prove.F1.PaNatVal.Bs ds))
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ LitResOK x.st lr ∧
    ConLecheX86.Prove.F1.PaNatVal.DigitsOK ds ∧ t.regs.rsi.toBitVec.toNat = ds.length
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
    ⌜x.st.mkNatLitC2 (ConLecheX86.Prove.F1.PaNatVal.dv ds) = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      Fresh02 x.img img' s.regs.rax.toBitVec.toNat 2 ∧
      (ConLecheX86.Model.Store.PadsOK2 x.st x.img.us → ConLecheX86.Model.Store.PadsOK2 st' img'.us)⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      (LitCell t.regs.r14.toBitVec lr ∗ (t.regs.rdi.toBitVec ↦ᵣ ConLecheX86.Prove.F1.PaNatVal.Bs ds)))
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    RdOK t.regs.rdi.toBitVec ds.length

omit [XHost] in
/-- `mkNatLitC2` keeps the store's two literal flags. -/
theorem litResOK_mkNatLitC2 {st st' : Store} {n h : Nat} {lr : BitVec 64} (hl : LitResOK st lr)
    (hi : st.mkNatLitC2 n = some (h, st')) : LitResOK st' lr := by
  have hf : st'.natRes = st.natRes ∧ st'.strRes = st.strRes := by
    rcases ConLecheX86.Model.Store.internC2_cases (v := .e (.natLit n)) hi with
      ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩ <;> exact ⟨rfl, rfl⟩
  unfold LitResOK; rw [hf.1, hf.2]; exact hl

omit [XHost] in
/-- M5's step on a `natVal` record whose maker succeeds. -/
theorem natEntry_ok {p : PState} {i : Nat} {ds : List UInt8} {h : Handle} {st1 : Store}
    (hD : ConLecheX86.Prove.F1.PaNatVal.DigitsOK ds) (hi : i = p.exprs.size) (hi32 : i < 2 ^ 32)
    (hmk : p.st.mkNatLitC2 (ConLecheX86.Prove.F1.PaNatVal.dv ds) = some (h, st1)) :
    ConLecheX86.F2.Prove.F1.PaNatVal.natEntry p i ds = .ok { p with st := st1, exprs := p.exprs.push h } := by
  subst hi
  have h32 : p.exprs.size < 2 ^ 32 := hi32
  simp only [ConLecheX86.F2.Prove.F1.PaNatVal.natEntry, hD, ite_true, exprEntryF2, nextId, exprNodeMkF2, liftO, h32,
    and_self, bind, Except.bind, hmk]
  rfl

end ConLecheX86.F2.Prove.F1.PaNatVal
