import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Compose.Bridge.FrPreSplitM
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Model.Layout
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (at' nb cellsAt zeroAreas zeroAreas_append carve Fits any_any)
open ConLecheX86.Prove.F0.LayoutM (lgAppM lgLamM lgPiM lgGenM)
open ConLecheX86.F2.Prove.F0.LayoutM (lgT2M lgT1M)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full small xfix xfix_of_ne xfix_xrec)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (zbytes Wof Lof)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (mapOf)
open ConLecheX86.Prove.F9.FrPreWords (Words)
open ConLecheX86.Compose.Bridge.FrPreSplit (inT T3 T6 bootA fitB taken2Z zeroAreas_perm')
open ConLecheX86.Compose.Bridge.FrPreSplitM (loA loAS loAt tag map_snd_tag filter_tag Cells3 takenW takenA taken2A
  hPre declPre)

namespace ConLecheX86.F2.Compose.Bridge.FrPreSplitM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

/-! ## The address order at L -/

theorem fitLS (L : Nat) : Fits 2097152 (loAS (small L).toLMap) ((small L).stackHi - 8) := by
  simp only [Fits, loAS, small]
  decide

theorem fitL {M : LMap} {L : Nat} (hM : M.Is L) : Fits 2097152 (loAt L M.toLMap) (M.stackHi - 8) := by
  rcases hM with ⟨rfl, hL⟩ | ⟨rfl, -, hL'⟩
  · have hL0 : ConLecheX86.Model.Layout.W_END ≤ L := hL
    simp only [loAt, hL0, ↓reduceIte]
    simp only [Fits, loA, full]
    decide
  · have hn : ¬ ConLecheX86.Model.Layout.W_END ≤ L := Nat.not_le.mpr hL'
    simp only [loAt, hn, ↓reduceIte]; exact fitLS L

/-! ## The one shape, and the one step of a taker -/

variable [XHost]

/-! ## The split -/

def FixOwn (a : CallArgs) : SepProp :=
  zbytes (at' (Wof a) (mapOf a).tail) (mapOf a).cPbuf ∗ ((Wof a + 744#64) ↦₆₄ at' (Wof a) (mapOf a).tail) ∗
    ((Wof a + 1408#64) ↦₆₄ a.inp) ∗ ((Wof a + 520#64) ↦₆₄ BitVec.ofNat 64 a.b.size)

def taken2W (a : CallArgs) : List (Nat × BitVec 64) :=
  [(S_IN_LEN, nb a.b.size), (S_TAIL_BASE, at' (Wof a) (mapOf a).tail), (S_DECL_BASE, at' (Wof a) (mapOf a).decl),
   (S_DECL_CAP, nb (mapOf a).cDecl), (S_BLOCK_BASE, at' (Wof a) (mapOf a).block),
   (S_BLOCK_CAP, nb (mapOf a).cBlock),
   (1408, a.inp), (1416, 0#64), (1424, 0#64)]

set_option maxRecDepth 100000 in
omit [XHost] in
theorem taken2_eq (a : CallArgs) :
    Cells3 (Wof a) (taken2W a) taken2Z (taken2A (mapOf a).toLMap) =
      declPre (mapOf a).toLMap (Wof a) ∗ Words (Wof a) 0#64 0#64 0#64 0#64 0#64 ∗
        FixOwn a := by
  simp only [Cells3, taken2W, taken2Z, taken2A, cellsAt, zeroAreas, List.map_cons, List.map_nil, sepConj_emp,
    declPre, Words, FixOwn, zbytes, at', nb, S_IN_LEN, S_TAIL_BASE, S_DECL_BASE, S_DECL_CAP,
    S_BLOCK_BASE, S_BLOCK_CAP, ConLecheX86.Model.Layout.S_DECL_N, ConLecheX86.Model.Layout.S_DECL_IN0,
    ConLecheX86.Model.Layout.S_BLOCK_TOP, ConLecheX86.Model.Layout.S_PN_N, ConLecheX86.Model.Layout.S_PN_NEXT,
    BitVec.ofNat_eq_ofNat]
  ac_rfl

end ConLecheX86.F2.Compose.Bridge.FrPreSplitM
