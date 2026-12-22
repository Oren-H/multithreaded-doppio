import ConLecheX86.Prove.F11.NestN.NctxForms
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F7.KFacts
import X86WP.Heap.Store
import ConLecheX86.Prove.F9.Words32RO
import X86WP.Heap.Lend
import X86WP.Loop.Tactic
import ConLecheX86.M4b.Proof.Rerun
import ConLecheX86.Prove.F7.StructEtaExpand
import ConLecheX86.Prove.F11.NestN.NctxRoom
import ConLecheX86.Prove.F11.RoomTile
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Compose.Bridge.B14

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open ConLecheX86.Prove.Exit (GiveUp GiveUpAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.Prove.F11.NestN.Nctx.Pf

open ConLecheX86.Prove.F11.Nest (NctxFix NsRO NsCells NsAcc)
open ConLecheX86.Prove.F11.G2 (ShapeIn ShapeLive ShapeHdr MsIn AlA allocIC FlA flagsAtG shMembers
  shCtors)
open ConLecheX86.Prove.F11.Leaf (LiveL LiveNm LiveLs PLvA paramLevelsG)
open ConLecheX86.Prove.F11.NestN.NctxCode (code b0 b1 b2)

variable [XHost]

set_option maxRecDepth 20000

/-! ## Small shared pieces -/

omit [XHost] in
/-- At a give-up the handed memory is any heap beside the caller's frame, used after
`simp only [← SepProp.sepConj_assoc]` has made the frame the one right-hand factor. -/
theorem give_mem {m : DataMem} {P R : SepProp} (hm : m ⊨ P ∗ R) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
/-- One factor next to `anyHeap` absorbed into it. -/
theorem abs1 {A R : SepProp} {m : DataMem} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc] at hm; exact give_mem hm

/-- `xabs h`: `h` is the callee's give-up memory `anyHeap ∗ F`, the goal `anyHeap ∗ R` with `R` the last
factor of `F`; absorb as many factors as it takes. -/
syntax "xabs " ident : tactic
macro_rules
  | `(tactic| xabs $h) =>
    `(tactic| first
      | exact $h
      | exact abs1 $h
      | exact abs1 (abs1 $h)
      | exact abs1 (abs1 (abs1 $h))
      | exact abs1 (abs1 (abs1 (abs1 $h)))
      | exact abs1 (abs1 (abs1 (abs1 (abs1 $h))))
      | exact abs1 (abs1 (abs1 (abs1 (abs1 (abs1 $h)))))
      | exact abs1 (abs1 (abs1 (abs1 (abs1 (abs1 (abs1 $h))))))
      | exact abs1 (abs1 (abs1 (abs1 (abs1 (abs1 (abs1 (abs1 $h)))))))
      | exact abs1 (abs1 (abs1 (abs1 (abs1 (abs1 (abs1 (abs1 (abs1 $h))))))))
      | exact abs1 (abs1 (abs1 (abs1 (abs1 (abs1 (abs1 (abs1 (abs1 (abs1 $h))))))))))

@[irreducible] def Pad (X : BitVec 64) (n : Nat) : SepProp :=
  memRegion (X + BitVec.ofNat 64 (128 + 12 * n)) (round8 (128 + 12 * n) - (128 + 12 * n))

/-- **The four u32 arrays' bytes held a second time**, as one atom: the NAMES, PARAMS,
NIDXS and FORMER-TYPES arrays frozen into `NctxPre` give their bytes to room spans (`nctxPre_freezes_own_room`).
Irreducible, like `Pad`, so that the region's stepping and frame tactics see one opaque factor (a first build
with the plain factors in the frame ran the region's elaboration past 27 minutes and 28 GB). -/
@[irreducible] def ArrRoom (Anm Apar Anx Afm : BitVec 64) (lnm lpv lnx lfm : Nat) : SepProp :=
  RoomBytes Anm (4 * lnm) ∗ RoomBytes Apar (4 * lpv) ∗ RoomBytes Anx (4 * lnx) ∗ RoomBytes Afm (4 * lfm)

/-- `(l.set i v).getD i d = v` at an index the list has. -/
theorem getD_set_self {α : Type _} (l : List α) (i : Nat) (v d : α) (hi : i < l.length) :
    (l.set i v).getD i d = v := by
  have hi' : i < (l.set i v).length := by rw [List.length_set]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', List.getElem_set_self]
  rfl

/-- `set` leaves the other entries alone. -/
theorem getD_set_other {α : Type _} (l : List α) (i j : Nat) (v d : α) (h : j ≠ i) :
    (l.set i v).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

syntax "xdropG " term : tactic
macro_rules
  | `(tactic| xdropG $h) => `(tactic| first
      | exact ConLecheX86.Prove.F7.any_frame $h
      | (apply ConLecheX86.Prove.F7.any_absorb; xdropG $h))

/-! The tail's small pieces. -/

/-! ## The tail's own pieces: reading a `set`-updated record, and the two store orders -/

omit [XHost] in
/-- An entry inside the prefix a `take` keeps. -/
theorem getD_take {α : Type _} [Inhabited α] :
    ∀ (l : List α) (n j : Nat) (d : α), j < n → (l.take n).getD j d = l.getD j d
  | [], _, _, _, _ => by simp
  | _ :: _, 0, _, _, h => by omega
  | _ :: _, _ + 1, 0, _, _ => by simp
  | x :: xs, n + 1, j + 1, d, h => by
    simp only [List.take_succ_cons, List.getD_cons_succ]
    exact getD_take xs n j d (by omega)

syntax "xpeel " term : tactic
macro_rules
  | `(tactic| xpeel $h) => `(tactic| simp only [lo32, hi32, getD_take, getD_set_other, getD_set_self,
      List.length_set, $h:term, Nat.reduceLT, Nat.reduceEqDiff, ne_eq, not_false_eq_true])

section Cuts

variable (T : TierI)

end Cuts

end ConLecheX86.Prove.F11.NestN.Nctx.Pf
