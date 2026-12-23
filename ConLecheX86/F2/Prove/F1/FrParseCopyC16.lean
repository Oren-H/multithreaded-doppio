import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.FrParseCutsC16
import ConLecheX86.Prove.F1.FrLinesC16
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding streamM linesM lineStep headStep applyLineM_succ linesM_nil linesM_cons streamM_nil streamM_cons linesM_append streamM_append fold_cons loopM_rdSpec loopM_rdSpec_zero
open ConLecheX86.F2.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.FrViewC16

namespace ConLecheX86.F2.Prove.F1.FrParseC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.FrParseC16
variable {V : Tables2} {W : RestView} [XHost]

/-- A byte store into TAIL (`x.tb ↦ₛ T` inside `FrMem`) at offset `off`. -/
theorem wr_tl_fc {dc : Nat} {x : FrArgs V W} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V W}
    {r : BitVec 64} {T : List (BitVec 8)} {a : BitVec 64} {off : Nat} (v : BitVec 8)
    (ha : a = x.tb + BitVec.ofNat 64 off) (hoff : off + 1 ≤ T.length) :
    X86WP.MemWr (Satisfies (FrMem dc x R ra t (x.tb ↦ₛ T) q r)) a .W8 v
      (Satisfies (FrMem dc x R ra t (x.tb ↦ₛ replaceWindow T off 1 (bytesW .W8 v)) q r)) := by
  subst ha
  have hw := MemWr.of_bytes_at (P := FrMem dc x R ra t (x.tb ↦ₛ T) q r) (a := x.tb) (bs := T) (off := off)
    (w := .W8) (v := v)
    (F := ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion r 8 ∗ memRegion (r - 8#64) 8 ∗
      memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc ∗
      (((x.base ↦ᵣ x.B) ∗ ((t.regs.r14.toBitVec + 744#64) ↦₆₄ x.tb) ∗
        ((t.regs.r14.toBitVec + 2168#64) ↦₆₄ BitVec.ofNat 64 x.pb) ∗ (PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ W.ro ∗
        PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec q) ∗ R))
    (by simp only [FrMem]; xent) (by simpa using hoff)
  intro m hm
  obtain ⟨h1, h2⟩ := hw m hm
  exact ⟨h1, Satisfies.mono (by simp only [FrMem]; xent) h2⟩

omit [XHost] in
theorem wob8_fc (b : BitVec 8) : wordOfBytes .W8 [b] = b :=
  BitVec.eq_of_toNat_eq (wob8_toNat b)

omit [XHost] in
theorem bytesW8_fc (b : BitVec 8) : bytesW .W8 b = [b] := by
  rw [bytesW_W8]; congr 1; apply BitVec.eq_of_toNat_eq; simp

omit [XHost] in
/-- One more byte of the stream's tail in TAIL. -/
theorem take_rw_fc {T C : List (BitVec 8)} {i : Nat} (hi : i < C.length) (hT : i < T.length)
    (h : T.take i = C.take i) {b : BitVec 8} (hb : C[i] = b) :
    (replaceWindow T i 1 [b]).take (i + 1) = C.take (i + 1) := by
  have e1 : C.take (i + 1) = C.take i ++ [b] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, hb]; rfl
  have hl : (T.take i).length = i := by simp only [List.length_take]; omega
  rw [e1, ← h]
  simp only [replaceWindow, List.append_assoc]
  rw [List.take_append, hl, List.take_take, show min (i + 1) i = i by omega, show i + 1 - i = 1 by omega]
  simp

end ConLecheX86.F2.Prove.F1.FrParseC16
