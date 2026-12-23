import ConLecheX86Text.Checker5
import ConLecheX86.Isa.RoImage
import ConLecheX86.Isa.DirImageLit169
import ConLecheX86.Compose.RoSplit249
import ConLecheX86.Prove.F1.PfNat
import ConLecheX86.Prove.F1.PsView
import ConLecheX86.Prove.F1.PgTables
import ConLecheX86.Prove.F1.PsStr
import ConLecheX86.Prove.F1.Desc

open Kraken.X64

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check ConLecheX86.Engine.RoImage
open ConLecheX86.Text

namespace ConLecheX86.Prove.F9.RoChunks

/-! ## Runs of literal words -/

/-- A literal data directive: its width and its value. -/
def litOf : Directive → Option (Nat × Int64)
  | .word n (.int64 w) => some (n, w)
  | _ => none

/-- The directive of a literal. -/
def litDir (p : Nat × Int64) : Directive := .word p.1 (.int64 p.2)

/-- The little-endian bytes of a literal (`dirImage`'s bytes of it, at any address). -/
def litBytes (p : Nat × Int64) : List (BitVec 8) := (Int.toBytes p.1 p.2.toInt).map (·.toBitVec)

theorem dirImage_lit [Kraken.Labels] (p : Nat × Int64) (a : Int64) :
    dirImage (litDir p) a = litBytes p :=
  ConLecheX86.Check.dirImage_word_int64_at p.1 p.2 a

/-- **A run of literals has the same bytes at every address.** -/
theorem runBytes_lits [Kraken.Labels] (addr : Nat → Int64) :
    ∀ (ps : List (Nat × Int64)) (j : Nat), runBytes addr (ps.map litDir) j = ps.flatMap litBytes
  | [], _ => rfl
  | p :: ps, j => by
    rw [List.map_cons, runBytes_cons, dirImage_lit, runBytes_lits addr ps (j + 1), List.flatMap_cons]

/-! ## Peeling a group off the tail image -/

/-- **One group off the tail image**: the image of `ro.drop i`, where the label `l` stands at `i`, is the
`m` directives after it as one byte list AT `l`'s ADDRESS, and the image of what follows them. -/
theorem peel [Host] {ro : Program} {k1 : Nat} (hro : Code ro k1) (hdata : ∀ d ∈ ro, isInstrDir d = false)
    {l : Kraken.Label} {i i1 m j : Nat} (hlab : ro[i]? = some (.label l)) (hi1 : i + 1 = i1)
    (hm : i1 + m ≤ ro.length) (hj : i1 + m = j) :
    imageFrom (fun n => Host.addrOf (k1 + n)) (ro.drop i) i =
      ((Kraken.Labels.label! l).toBitVec ↦ᵣ
          runBytes (fun n => Host.addrOf (k1 + n)) ((ro.drop i1).take m) i1) ∗
        imageFrom (fun n => Host.addrOf (k1 + n)) (ro.drop j) j := by
  subst hi1 hj
  obtain ⟨hs, hlen⟩ := ConLecheX86.Compose.RoSplit.split_at_label m hlab
  have hd : ro.drop i = (.label l :: (ro.drop (i + 1)).take m) ++ ro.drop (i + 1 + m) := by
    conv => lhs; rw [hs]
    rw [List.append_assoc, List.drop_left' hlen]
  have hb := backToBack_ro hro hdata i hs hlen.symm
  have hlab' := ConLecheX86.Compose.RoSplit.label_addr m hro hlab
  have hmin : min m (ro.length - (i + 1)) = m := by omega
  rw [hd, imageFrom_append, imageFrom_run _ _ _ hb]
  congr 1
  · rw [hlab']
    rfl
  · congr 1
    simp only [List.length_cons, List.length_take, List.length_drop, hmin]
    omega

/-! ## The real `.rodata`: where its groups stand -/

/-! ## What the runs hold: one literal list per run, its bytes compared with the chunk's -/

/-! ## The whole image, with the twelve groups taken out -/

theorem shuffle_2 (a b r : SepProp) : a ∗ b ∗ r = b ∗ a ∗ r := by ac_rfl

theorem shuffle_3 (a b c r : SepProp) : a ∗ b ∗ c ∗ r = c ∗ a ∗ b ∗ r := by ac_rfl

theorem shuffle_4 (a b c d r : SepProp) : a ∗ b ∗ c ∗ d ∗ r = d ∗ a ∗ b ∗ c ∗ r := by ac_rfl

section
variable [XHost] {code : Program} {k0 k1 : Nat}

open ConLecheX86.Prove.F1

end

end ConLecheX86.Prove.F9.RoChunks
