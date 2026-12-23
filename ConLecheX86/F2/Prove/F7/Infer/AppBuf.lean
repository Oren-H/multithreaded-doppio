import ConLecheX86.F2.Prove.F7.Infer.AppMem
import ConLecheX86.F2.Prove.F7.Infer.AppModel
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F5.Spine
open_if_ns ConLecheX86.Prove.F7.Infer
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7.Infer

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer.Body

theorem arrRRh (p r : BitVec 64) (args : List Handle) (e : Handle) {w i : Nat} (hw : w ≤ i) (hi : i < args.length)
    (hr : r.toNat = i) :
    X86WP.Heap.pointsToWords32 p (args.map (BitVec.ofNat 32)) =
      X86WP.Heap.pointsToWords32 p ((args.map (BitVec.ofNat 32)).take w) ∗
        (RR.cells ⟨e, p + r * 4#64, accOf args w i⟩ ∗
          (((p + r * 4#64) ↦₃₂ BitVec.ofNat 32 (args.getD i 0)) ∗
            X86WP.Heap.pointsToWords32 (p + r * 4#64 + 4#64) ((args.map (BitVec.ofNat 32)).drop (i + 1)))) := by
  rw [arrRR p r args e hw (Nat.le_of_lt hi) hr]
  have hl : i < (args.map (BitVec.ofNat 32)).length := by simpa using hi
  rw [List.drop_eq_getElem_cons hl, X86WP.Heap.pointsToWords32_cons, List.getElem_map, getD_eq hi]

end ConLecheX86.F2.Prove.F7.Infer.Body.App
