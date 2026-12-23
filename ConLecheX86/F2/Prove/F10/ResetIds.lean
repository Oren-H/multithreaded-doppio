import ConLecheX86.Prove.F10.ResetIds
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.HotLemmas2
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F10.ResetIds (IdsRoom grantPad sat_open3 wpS_open3 mapOK_one mapOK_empty)
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.F2.Prove.F10.ResetIds

/-- `fr_reset_ids:` (12 instructions), the reader's reading of the pinned text (`code_eq_text`). -/
def code : Program := ⸨prog|
fr_reset_ids:
  movq $1, 1048(%r14)
  movq $1, 1056(%r14)
  movq $0, 1064(%r14)
  subq $8, %rsp
  call st_mk_nanon
  movq 1024(%r14), %rdx
  movl %eax, (%rdx)
  call st_mk_lzero
  movq 1032(%r14), %rdx
  movl %eax, (%rdx)
  addq $8, %rsp
  ret⸩

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.fr_reset_ids := by rfl

/-- The ghost values of a call: the store, its arena image, the image of the other tables, the id maps' image. -/
structure Args (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  ids : IdImg

variable [XHost]

/-- `st_mk_nanon()` over the other tables: M1's `mkNAnon` (no arguments). -/
abbrev mkNAnonVC (V : Tables2) : Contract (MkArgs2 V) := mkVC2 V (fun _ _ _ => True) (fun st _ => st.mkNAnon2)

/-- `st_mk_lzero()` over the other tables: M1's `mkLZero` (no arguments). -/
abbrev mkLZeroVC (V : Tables2) : Contract (MkArgs2 V) := mkVC2 V (fun _ _ _ => True) (fun st _ => st.mkLZero2)

/-- **The contract of `fr_reset_ids`**: M5's `startM` on the store `st`, in the applier family's view. -/
def frResetC (V : Tables2) : Contract (Args V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
    (V.cells t.regs.r14.toBitVec x.vi ∗ IdCells t.regs.r14.toBitVec x.ids)
  args x _ := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ IdsRoom x.ids
  post x t _ := ∃∗ p : PState, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ids' : IdImg,
    ⌜startMF2 x.st = .ok p ∧ ConLecheX86.F2.Prove.F1.Apply.ImgOK p img' ids' ∧ V.ok p.st img' vi' ∧ Grow2 x.img img' ∧ ids'.cap = x.ids.cap ∧
      StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids'⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        (V.cells t.regs.r14.toBitVec vi' ∗ IdCells t.regs.r14.toBitVec ids'))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    IdAcc x.ids

theorem frResetC_pre {V : Tables2} (x : Args V) (t : MachineData) :
    (frResetC V).pre x t = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      (V.cells t.regs.r14.toBitVec x.vi ∗ IdCells t.regs.r14.toBitVec x.ids)) := rfl

inductive Cut | entry

def cuts {V : Tables2} (dg : Nat) (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "fr_reset_ids"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (frResetC V).args x s ∧ (frResetC V).acc x s ∧
        StackAt (dg + 16) s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ ((frResetC V).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

/-- An interned node's handle is a u32. -/
theorem intern_lt {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hk : st.KidsOK v)
    (hw : 0 < v.words) (hi : st.intern2 v = some (h, st')) : h < 2 ^ 32 := by
  obtain ⟨hwf', -, hN, -⟩ := ConLecheX86.Link.intern2_spec hwf hk hi
  unfold Store.node? at hN
  obtain ⟨ent, he, rfl⟩ := Option.map_eq_some_iff.1 hN
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hw)
    (Nat.le_trans (Nat.le_trans (hwf'.span h ent he).2 hwf'.top_le) hwf'.cap_le)

end ConLecheX86.F2.Prove.F10.ResetIds
