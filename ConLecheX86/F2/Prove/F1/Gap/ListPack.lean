import ConLecheX86.F2.Prove.F1.Gap.IdPack
import ConLecheX86.F2.Prove.F1.Gap.IdListC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model.Renum
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1 (LineInv line)
open ConLecheX86.Prove.F1.NatList (put Cells AccX numJ)

namespace ConLecheX86.F2.Prove.F1.Gap.PgL

/-- The reader's state about the numbers, out of the maps' image. -/
def GIds.rd (i : GIds) : Rd := ⟨i.m, i.r, i.toIdImg, i.g, i.cs, i.F, i.fs⟩

theorem idCells_rd (S : BitVec 64) (i : GIds) : IdCells S i = i.rd.cells S := by
  unfold IdCells Rd.cells GIds.rd; ac_rfl

/-- The places `ps` stand for the numbers `xs`. -/
def StandsP (i : GIds) (κ : Nat) (xs ps : List Nat) : Prop := StandsL (renAt i.m κ) (renAt i.r κ) xs ps

theorem standsL_of_pairs {i : GIds} {κ : Nat} {xs ps : List Nat} (h : Pairs (i.rd.stands κ) xs ps) : StandsP i κ xs ps := by
  induction h with
  | nil => exact trivial
  | cons h1 _ ih => exact ⟨h1, ih⟩

/-- The ghost values of a call. -/
structure ListGA where
  x : ConLecheX86.Prove.F1.NatList.Args
  κ : Nat
  ids : GIds

/-- What a return gives, besides the cells: the array read, its numbers `xs`, their places `ps`; the fuel used. -/
def ListResG (y : ListGA) (rdx : BitVec 64) (xs ps : List Nat) (f : BitVec 64) : Prop :=
  ∃ n, rdx = y.x.p + BitVec.ofNat 64 n ∧ n ≤ y.x.L.length ∧ 0x0A#8 ∉ y.x.L.take n ∧
    ConLeche.Json.parseValue (line y.x.L) = some (.arr (xs.map numJ), (line y.x.L).drop n) ∧
    StandsP y.ids y.κ xs ps ∧ xs.length = ps.length ∧ (∀ v ∈ ps, v < 2 ^ 64) ∧ y.x.top + ps.length ≤ y.x.LW.length ∧ f.toNat + (ps.length - 1) = y.x.fuel.toNat

variable [XHost]

/-- **`pi_natlist` over the package.** -/
def idListG : Contract ListGA where
  pre y _ := (y.x.p ↦ᵣ y.x.L) ∗ IdCells y.x.S y.ids ∗ Cells y.x y.x.d0 y.x.d1 y.x.LW y.x.top y.x.fuel
  args y t := t.regs.rdi.toBitVec = y.x.p ∧ LineInv y.x.L ∧ t.regs.rsi.toBitVec = y.x.d ∧ t.regs.r14.toBitVec = y.x.S ∧ y.x.top ≤ y.x.LW.length ∧
    8 * y.x.LW.length < 2 ^ 64 ∧ 1 ≤ y.κ ∧ y.κ ≤ 3 ∧ t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 y.κ ∧
    FarOK y.ids.m y.ids.r y.ids.toIdImg y.ids.g y.ids.cs y.ids.F y.ids.fs ∧ LineIn y.ids.cs y.x.p y.x.L
  post y _ s := ∃∗ xs : List Nat, ∃∗ ps : List Nat, ∃∗ f : BitVec 64, ⌜ListResG y s.regs.rdx.toBitVec xs ps f⌝ ∗
    ((y.x.p ↦ᵣ y.x.L) ∗ IdCells y.x.S y.ids ∗ Cells y.x (y.x.lb + BitVec.ofNat 64 (8 * y.x.top)) (BitVec.ofNat 64 ps.length) (put y.x.LW y.x.top ps) (y.x.top + ps.length) f)
  ends _ t a s := GiveUpAt t a s
  acc y _ := AccX y.x ∧ (∀ c ∈ y.ids.cs, RdOK c.1 c.2.length) ∧ WrOK y.x.S 4096 ∧ y.ids.F.acc

theorem idListG_of {d : Nat} {e : Int64} (h : idListC.Meets d e) : idListG.Meets d e :=
  refineP h fun y t ha hacc => by
    refine ⟨⟨y.x, y.κ, y.ids.rd⟩, emp, ?_, ha, hacc, fun s hs => ?_, fun _ _ h => h⟩
    · rw [sepConj_emp]
      simp only [idListG, idListC, idCells_rd]
      exact entails_refl _
    · rw [sepConj_emp]
      simp only [idListG, idListC, idCells_rd]
      refine sepExists_elim fun ps => sepExists_elim fun f => pure_elim fun ⟨n, xs, a1, a2, a3, a4, a5, a6, a7, a8⟩ => ?_
      exact Entails.pure_right hs (Entails.sepExists_right xs (Entails.sepExists_right ps (Entails.sepExists_right f
        (Entails.pure_right ⟨n, a1, a2, a3, a4, standsL_of_pairs a5, a5.length, a6, a7, a8⟩ (entails_refl _)))))

omit [XHost] in
/-- The line from a later place on lies in the pieces too. -/
theorem LineIn.drop {cs : Chunks} {p : BitVec 64} {L : List (BitVec 8)} (h : LineIn cs p L) {c : Nat} (hc : c ≤ L.length) :
    LineIn cs (p + BitVec.ofNat 64 c) (L.drop c) := Spans.drop h hc

end ConLecheX86.F2.Prove.F1.Gap.PgL
