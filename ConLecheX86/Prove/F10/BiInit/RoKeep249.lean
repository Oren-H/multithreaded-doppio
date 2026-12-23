import ConLecheX86.Prove.F10.BiInit.RoImage249
import ConLecheX86.Prove.F9.ClFixed
import ConLecheX86.Compose.RoSplit249

open Kraken.X64

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check ConLecheX86.Engine.RoImage
open ConLecheX86.Prove.F9.ClCheck (RO3)
open ConLecheX86.Prove.F9.ClCheck.Fix (ro_chunk_keep ro3_chunk_keep)

namespace ConLecheX86.Prove.F10.BiInit.PartRo

/-- The frame the one move leaves beside a group: the code's image, the `.rodata` before the group's label and
the `.rodata` after the group. -/
def groupFrame [Host] (code ro : Program) (k0 k1 i m : Nat) : SepProp :=
  imageFrom (fun j => Host.addrOf (k0 + j)) code 0 ∗
    imageFrom (fun j => Host.addrOf (k1 + j)) (ro.take i) 0 ∗
      imageFrom (fun j => Host.addrOf (k1 + j)) (ro.drop (i + 1 + m))
        (i + (((ro.drop (i + 1)).take m).length + 1))

/-- **A byte group's image equality at an index** (the string block, the class table). -/
theorem image_bytes_at [Host] {code ro : Program} {k0 k1 i : Nat} (m : Nat) (hro : Code ro k1)
    (hdata : ∀ d ∈ ro, isInstrDir d = false) {l : Kraken.Label} {bs : List (BitVec 8)}
    (hlab : ro[i]? = some (.label l))
    (hbytes : runBytes (fun j => Host.addrOf (k1 + j)) ((ro.drop (i + 1)).take m) (i + 1) = bs) :
    textImage code ro k0 k1 =
      ((Kraken.Labels.label! l).toBitVec ↦ᵣ bs) ∗ groupFrame code ro k0 k1 i m := by
  rw [ConLecheX86.Compose.RoSplit.image_at_label (code := code) (k0 := k0) m hro hdata hlab, hbytes,
    groupFrame]

/-- **The same at `RO3`**: `RO3` in, `RO3` back out -- the form `Parts.fr_pre` hands over. -/
theorem roCells_keep [XHost] {code ro : Program} {k0 k1 : Nat} (a : CallArgs) {ws : List (BitVec 64)}
    {bs : List UInt8} (Xs Xn Xl Xb : SepProp)
    (hsteps : textImage code ro k0 k1 = (stepsA ↦₆₄ᵣ* ws) ∗ Xs)
    (hnsteps : textImage code ro k0 k1 = (nstepsA ↦₆₄ᵣ BitVec.ofNat 64 ws.length) ∗ Xn)
    (hstrlen : textImage code ro k0 k1 = (strlenA ↦₆₄ᵣ BitVec.ofNat 64 bs.length) ∗ Xl)
    (hstrs : textImage code ro k0 k1 = (strsA ↦ᵣ bs.map UInt8.toBitVec) ∗ Xb) :
    RO3 code ro k0 k1 a ⊢ RoCells ws bs ∗ RO3 code ro k0 k1 a := by
  have h1 := ro3_chunk_keep a _ Xs (ROPlain.pointsToWords64RO _ _) hsteps
  have h2 := ro3_chunk_keep a _ Xn (ROPlain.pointsTo64RO _ _) hnsteps
  have h3 := ro3_chunk_keep a _ Xl (ROPlain.pointsTo64RO _ _) hstrlen
  have h4 := ro3_chunk_keep a _ Xb (ROPlain.pointsToBytesRO _ _) hstrs
  refine roCells_of_groups (entails_trans h1 (sepConj_mono_right (entails_trans h2
    (sepConj_mono_right (entails_trans h3 (sepConj_mono_right h4))))))

end ConLecheX86.Prove.F10.BiInit.PartRo
