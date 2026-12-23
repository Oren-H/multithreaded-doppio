import ConLecheX86Text.Version14
import ConLecheX86.Prove.F1.PaConst
import ConLecheX86.F2.Prove.F1.ApplyB
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.F1.ApplyLN
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Gen.HideBV

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Apply (IdCells IdAcc)
open ConLecheX86.Prove.F1.ListBuf

namespace ConLecheX86.F2.Prove.F1.PaConst
open_if_ns ConLecheX86.Prove.F1.PaConst

theorem code_eq_text : ConLecheX86.Prove.F1.PaConst.code = ConLecheX86.Text.Version14.fn.pa_const := by rfl

variable [XHost]

abbrev paConstC (V : Tables2) : Contract (Args V ExprRec) :=
  applyBC V exprEntryF2 ConLecheX86.Prove.F1.PaConst.regs ConLecheX86.Prove.F1.PaConst.buf
    ConLecheX86.Prove.F1.PaConst.bufOut ConLecheX86.Prove.F1.PaConst.bufAcc

/-- What the entry checked and the call's facts, kept through the loop. -/
def Fix (V : Tables2) (dg : Nat) (x : Args V ExprRec) (n : Nat) (us : List Nat) (t : MachineData) : Prop :=
  ImgOK x.p x.img x.ids ∧ V.ok x.p.st x.img x.vi ∧
  StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ IdAcc x.ids ∧
  WrOK t.regs.rdx.toBitVec (8 * us.length) ∧ x.i = x.p.exprs.size ∧ x.i < x.ids.cap ∧ n < x.p.names.size ∧
  8 * us.length < 2 ^ 64 ∧ (∀ u ∈ us, u < 2 ^ 64) ∧ StackAt (dg + 32) t.regs.rsp.toBitVec ∧
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ dg + 32 < 2 ^ 64

def LoopRegs (V : Tables2) (x : Args V ExprRec) (n : Nat) (us : List Nat) (t : MachineData) (i : Nat)
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec = BitVec.setWidth 64 (x.ids.nm.cells.getD n 0#32) ∧
  s.regs.rbp.toBitVec = t.regs.rdx.toBitVec ∧ s.regs.r12.toBitVec = BitVec.ofNat 64 us.length ∧
  s.regs.r8.toBitVec = BitVec.ofNat 64 x.ids.nl ∧ s.regs.r9.toBitVec = x.ids.lv.base ∧
  s.regs.rcx.toBitVec = BitVec.ofNat 64 i ∧ i ≤ us.length ∧ ∀ u ∈ us.take i, u < x.p.levels.size

/-- The memory at the loop head and at `done`. -/
def LoopMem (V : Tables2) (dg : Nat) (x : Args V ExprRec) (us : List Nat) (R : SepProp) (ra : Int64)
    (t : MachineData) (r : BitVec 64) (i : Nat) : SepProp :=
  r ↦₆₄ t.regs.r12.toBitVec ∗ memRegion (r - BitVec.ofNat 64 (dg + 8)) (dg + 8) ∗
    (r + 8#64) ↦₆₄ t.regs.rbp.toBitVec ∗ (r + 16#64) ↦₆₄ t.regs.rbx.toBitVec ∗
      (r + 24#64) ↦₆₄ ra.toBitVec ∗
        ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ (V.cells t.regs.r14.toBitVec x.vi ∗
          (IdCells t.regs.r14.toBitVec x.ids ∗
            LB t.regs.rdx.toBitVec (ConLecheX86.Prove.F1.PaConst.ids64 us)
              (ConLecheX86.Prove.F1.PaConst.hsOf x.ids.lv us i)))) ∗ R)

def cuts (V : Tables2) (dg : Nat) (x : Args V ExprRec) (n : Nat) (us : List Nat) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts ConLecheX86.Prove.F1.PaConst.Cut where
  lab | .entry => "pa_const" | .loop _ => "pa_const__loop" | .done => "pa_const__done"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (paConstC V).args x s ∧ (paConstC V).acc x s ∧
        StackAt (dg + 32) s.regs.rsp.toBitVec
    | .loop i => fun s => LoopRegs V x n us t i s ∧ Fix V dg x n us t
    | .done => fun s => LoopRegs V x n us t us.length s ∧ Fix V dg x n us t
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 32)) (dg + 32) ∗
        ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ (V.cells t.regs.r14.toBitVec x.vi ∗
          (IdCells t.regs.r14.toBitVec x.ids ∗
            (s.regs.rdx.toBitVec ↦₆₄* ConLecheX86.Prove.F1.PaConst.ids64 us)))) ∗ R))
    | .loop i => fun s => SepProp.Satisfies (LoopMem V dg x us R ra t s.regs.rsp.toBitVec i)
    | .done => fun s => SepProp.Satisfies (LoopMem V dg x us R ra t s.regs.rsp.toBitVec us.length)
  meas
    | .entry => fun _ => 2 ^ 64 + 2
    | .loop i => fun _ => us.length - i + 1
    | .done => fun _ => 0

open ConLecheX86.Prove.F1.Apply (drop3 any_absorb any_frame Kept.trans')

theorem exprEntryF2_const {p : PState} {i n : Nat} {us : List Nat} {hl h : Handle} {st1 st2 : Store}
    (hi : i = p.exprs.size) (hi32 : i < 2 ^ 32) (hn : n < p.names.size) (hus : ∀ u ∈ us, u < p.levels.size)
    (hm1 : p.st.internLsC2 (us.map (fun u => p.levels[u]?.getD 0)) = some (hl, st1))
    (hm2 : st1.mkConst2 p.names[n] hl = some (h, st2)) :
    exprEntryF2 p i (.const n us) = .ok { p with st := st2, exprs := p.exprs.push h } := by
  subst hi
  have h32 : p.exprs.size < 2 ^ 32 := hi32
  simp only [exprEntryF2, nextId, exprNodeMkF2]
  rw [ConLecheX86.Prove.F1.PaConst.mapM_lk hus]
  simp only [lk, liftO, Array.getElem?_eq_getElem hn, h32, and_self, ite_true, bind, Except.bind, hm1, hm2]
  rfl

/-- A handle that decodes as a level list lies below `2^32`. -/
theorem lt32_of_decodeLs2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hd : (st.decodeLs h).isSome) : h < 2 ^ 32 :=
  let ⟨_, hv⟩ := ConLecheX86.Prove.F1.PaConst.live_of_decodeLs hd
  ConLecheX86.F2.Prove.F1.Apply.lt32_of_node hok hv

end ConLecheX86.F2.Prove.F1.PaConst
