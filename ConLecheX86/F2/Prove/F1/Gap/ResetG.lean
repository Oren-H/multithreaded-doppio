import ConLecheX86.F2.Prove.F1.Gap.View
import ConLecheX86.Prove.F10.ResetIds
import ConLecheX86.F2.Prove.F1.PsLines2Mem

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.Apply (IdImg MapImg IdCells IdAcc MaskScr)
open ConLecheX86.Prove.F10.ResetIds (IdsRoom)
open ConLecheX86.Prove.Twin (IdKeep)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply (ImgOK)

namespace ConLecheX86.F2.Prove.F1.Gap

/-- The law of the id maps under some renumbering. -/
def GapAt (p : PState) (img : StoreImg2) (ids : IdImg) (b : Bool) : Prop := ∃ m, GapOK p m img ids b

theorem GapAt.st {p : PState} {img : StoreImg2} {ids : IdImg} {b : Bool} (h : GapAt p img ids b) : StoreImgOK2 p.st img := h.elim fun _ h => h.st

/-- The state word at `S + 3696` in its two halves: `S_GAPS`, and 0; and the words of the line that is read (`MaskScr`), which hold anything between two streams. -/
def GapCells (S : BitVec 64) (b : Bool) : SepProp := ((S + 3696#64) ↦₃₂ gapWord b) ∗ ((S + 3700#64) ↦₃₂ (0#32 : BitVec 32)) ∗ MaskScr S

/-- **What `fr_reset_ids` asks of the maps** at the mark `b`. -/
structure ResetOK (ids : IdImg) (b : Bool) : Prop where
  room : IdsRoom ids
  nn : ids.nn ≤ ids.cap
  nl : ids.nl ≤ ids.cap
  ne : ids.ne ≤ ids.cap
  tab : ids.tab.OK
  zero : b = false → (∀ i, ids.nn ≤ i → ids.nm.cells.getD i 0#32 = 0#32) ∧ (∀ i, ids.nl ≤ i → ids.lv.cells.getD i 0#32 = 0#32) ∧
    ∀ i, ids.ne ≤ i → ids.ex.cells.getD i 0#32 = 0#32

/-- After a parse. -/
theorem ResetOK.of_gap {p : PState} {img : StoreImg2} {ids : IdImg} {b : Bool} (h : GapAt p img ids b) (hn : 1 ≤ p.names.size) : ResetOK ids b := by
  obtain ⟨m, h⟩ := h
  refine ⟨⟨h.room, h.masks.xlen, h.masks.lim, h.masks.llen, Nat.le_trans hn h.nm.size_le⟩, h.nm.le, h.lv.le, h.ex.le, h.masks.tab, fun hb => ?_⟩
  subst hb
  exact ⟨h.nm.mapOK.zero, h.lv.mapOK.zero, h.ex.mapOK.zero⟩

/-- Arrays of zeros, the counters 0. -/
theorem ResetOK.zero_ids {ids : IdImg} {n l : Nat} (hr : IdsRoom ids) (h1 : ids.nm.cells = List.replicate n 0#32) (h2 : ids.lv.cells = List.replicate l 0#32)
    (h3 : ids.ex.cells = List.replicate n 0#32) (c1 : ids.nn = 0) (c2 : ids.nl = 0) (c3 : ids.ne = 0) (hT : ids.tab.OK) : ResetOK ids false := by
  have hz : ∀ {n : Nat} i, (List.replicate n 0#32).getD i 0#32 = 0#32 := fun i => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  exact ⟨hr, by omega, by omega, by omega, hT, fun _ => ⟨fun i _ => h1 ▸ hz i, fun i _ => h2 ▸ hz i, fun i _ => h3 ▸ hz i⟩⟩

variable [XHost]

/-- The ghost values of `fr_reset_ids`' call. -/
structure ResetArgsG (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  ids : IdImg
  b : Bool

/-- **The contract of `fr_reset_ids`**: the maps cleared, name 0 and level 0 bound: the start of a stream's parse, under the start of the renumbering. -/
def frResetG (V : Tables2) : Contract (ResetArgsG V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ (V.cells t.regs.r14.toBitVec x.vi ∗ GCells t.regs.r14.toBitVec x.ids x.b)
  args x _ := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ ResetOK x.ids x.b
  post x t _ := ∃∗ p : PState, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ids' : IdImg,
    ⌜startMF2 x.st = .ok p ∧ GapOK p .start img' ids' false ∧ V.ok p.st img' vi' ∧ Grow2 x.img img' ∧
      StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids' ∧ IdKeep x.ids ids' ∧ x.b = false⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ (V.cells t.regs.r14.toBitVec vi' ∗ GCells t.regs.r14.toBitVec ids' false))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ IdAcc x.ids

end ConLecheX86.F2.Prove.F1.Gap
