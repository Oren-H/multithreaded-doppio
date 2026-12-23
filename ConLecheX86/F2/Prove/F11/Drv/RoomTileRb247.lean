import ConLecheX86.Prove.F11.RoomTile
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

theorem room_tile_lo6_rb {rt A b c d e q1 : BitVec 64} {hdr mw : List (BitVec 64)} {P1 P3 P4 P5 : SepProp}
    (h1 : P1 ⊢ memRegion rt (A.toNat - rt.toNat))
    (hhdr : b.toNat - A.toNat = 8 * hdr.length) (hw1 : 8 * hdr.length ≤ 2 ^ 64)
    (hmw : c.toNat - b.toNat = 8 * mw.length) (hw2 : 8 * mw.length ≤ 2 ^ 64)
    (h3 : P3 ⊢ memRegion c (d.toNat - c.toNat))
    (h4 : P4 ⊢ RoomBytes d (e.toNat - d.toNat))
    (h5 : P5 ⊢ memRegion e (q1.toNat - e.toNat))
    (o1 : rt.toNat ≤ A.toNat) (o2 : A.toNat ≤ b.toNat) (o3 : b.toNat ≤ c.toNat)
    (o4 : c.toNat ≤ d.toNat) (o5 : d.toNat ≤ e.toNat) (o6 : e.toNat ≤ q1.toNat) :
    P1 ∗ (A ↦₆₄ᵣ* hdr) ∗ (b ↦₆₄ᵣ* mw) ∗ P3 ∗ P4 ∗ P5 ⊢ RoomBytes rt (q1.toNat - rt.toNat) := by
  refine entails_trans (sepConj_mono (entails_trans h1 (memRegion_span rt A))
    (sepConj_mono (roomBytes_of_words64RO_span A b hdr hhdr hw1)
      (sepConj_mono (roomBytes_of_words64RO_span b c mw hmw hw2)
        (sepConj_mono (entails_trans h3 (memRegion_span c d))
          (sepConj_mono h4 (entails_trans h5 (memRegion_span e q1))))))) ?_
  exact roomBytes_seq6 o1 o2 o3 o4 o5 o6

theorem room_tile_lo6_hS1_rb {rt A b c d e q1 : BitVec 64} {hdr mw : List (BitVec 64)}
    {P1 P3 P4 P5 : SepProp}
    (h1 : P1 ⊢ memRegion rt (A.toNat - rt.toNat))
    (hhdr : b.toNat - A.toNat = 8 * hdr.length) (hw1 : 8 * hdr.length ≤ 2 ^ 64)
    (hmw : c.toNat - b.toNat = 8 * mw.length) (hw2 : 8 * mw.length ≤ 2 ^ 64)
    (h3 : P3 ⊢ memRegion c (d.toNat - c.toNat))
    (h4 : P4 ⊢ RoomBytes d (e.toNat - d.toNat))
    (h5 : P5 ⊢ memRegion e (q1.toNat - e.toNat))
    (o1 : rt.toNat ≤ A.toNat) (o2 : A.toNat ≤ b.toNat) (o3 : b.toNat ≤ c.toNat)
    (o4 : c.toNat ≤ d.toNat) (o5 : d.toNat ≤ e.toNat) (o6 : e.toNat ≤ q1.toNat) :
    ROCells [(A, hdr), (b, mw)] ∗ P4 ∗ (P1 ∗ P3 ∗ P5) ⊢ RoomBytes rt (q1.toNat - rt.toNat) := by
  rw [show ROCells [(A, hdr), (b, mw)] = (A ↦₆₄ᵣ* hdr) ∗ ((b ↦₆₄ᵣ* mw) ∗ emp) from rfl]
  refine entails_trans (Entails.of_eq ?_)
    (room_tile_lo6_rb h1 hhdr hw1 hmw hw2 h3 h4 h5 o1 o2 o3 o4 o5 o6)
  rw [sepConj_emp]
  ac_rfl

end ConLecheX86.F2.Prove.F11
