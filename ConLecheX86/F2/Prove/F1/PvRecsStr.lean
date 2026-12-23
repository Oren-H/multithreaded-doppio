import ConLecheX86.F2.Prove.F1.PvRecs
import ConLecheX86.Prove.F1.PvRecsStr

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F1.PvRecs

/-- `StrOK` holds for every store whose arena units stand for its nodes (`ArenaOK2`). -/
theorem strOK_of_arena {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) :
    StrOK st us := by
  intro h x hy
  have hn := ConLecheX86.Link.node?_of_viewS hy
  obtain ⟨hd, he⟩ := ConLecheX86.Prove.F1.PvRecs.entry_of_node hn
  have hf : u64At us (h + 2) = BitVec.ofNat 64 x.utf8ByteSize ∧
      ∀ j, j < (x.utf8ByteSize + 7) / 8 →
        u64At us (h + 4 + 2 * j) = BitVec.ofNat 64
          (ConLecheX86.Prove.Store.bytesLE ((x.toUTF8.toList.drop (8 * j)).take 8)) :=
    (har.node h ⟨.s x, hd⟩ he).2
  refine ⟨hf.1, fun hpos hle => ?_⟩
  have h0 := hf.2 0 (by omega)
  have hlen : x.toUTF8.toList.length ≤ 8 := by
    rw [ConLecheX86.Prove.F1.PvRecs.toList_length]; exact hle
  simp only [Nat.mul_zero, List.drop_zero, Nat.add_zero, List.take_of_length_le hlen] at h0
  rw [ConLecheX86.Prove.F1.PvRecs.bytesLE_eq_views]; exact h0

end ConLecheX86.F2.Prove.F1.PvRecs
