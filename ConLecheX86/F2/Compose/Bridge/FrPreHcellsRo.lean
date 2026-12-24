import ConLecheX86.Isa.RoImage
import ConLecheX86.Isa.DirImageBytes
import ConLecheX86.F2.Prove.F10.HoistSpec
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check ConLecheX86.Engine.RoImage
open X86WP (XHost)
open ConLecheX86.Engine (xhostOf)

namespace ConLecheX86.F2.Compose.Bridge.FrPreHcellsRo
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

/-- The bytes of a list of constant data words (`.word n (.int64 c)`) and labels, which depend on no address;
`none` on any other directive. -/
def constBytes : List Directive → Option (List (BitVec 8))
  | [] => some []
  | .word n (.int64 c) :: ds => (constBytes ds).map ((Int.toBytes n c.toInt).map (·.toBitVec) ++ ·)
  | .label _ :: ds => constBytes ds
  | _ :: _ => none

/-- Constant words and labels have the same bytes at every address map. -/
theorem runBytes_of_const [Kraken.Labels] (addr : Nat → Int64) :
    ∀ (ds : List Directive) (j : Nat) (bs : List (BitVec 8)), constBytes ds = some bs → runBytes addr ds j = bs
  | [], _, bs, h => by simp only [constBytes, Option.some.injEq] at h; subst h; rfl
  | d :: ds, j, bs, h => by
    cases d with
    | word n e =>
      cases e with
      | int64 c =>
        simp only [constBytes, Option.map_eq_some_iff] at h
        obtain ⟨r, hr, rfl⟩ := h
        rw [runBytes_cons, runBytes_of_const addr ds (j + 1) r hr, ConLecheX86.Check.dirImage_word_int64_at]
      | _ => simp [constBytes] at h
    | label l =>
      rw [runBytes_cons, runBytes_of_const addr ds (j + 1) bs h, dirImage_label, List.nil_append]
    | _ => simp [constBytes] at h

end ConLecheX86.F2.Compose.Bridge.FrPreHcellsRo
