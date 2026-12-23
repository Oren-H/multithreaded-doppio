import ConLecheX86.Prove.F11.G4.P5Spec
import ConLecheX86.Prove.F11.G4.P1Lists
import ConLecheX86.Prove.F11.DreadRead
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.Prove.F11.G4.P5Lend
import ConLecheX86.Prove.F11.G4.P2Lemmas
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.M3a.RedBase
import ConLecheX86Text.Checker2
import ConLecheX86.Prove.F11.G4T.MajorNfs
import ConLecheX86.Prove.F11.G4.P7Spec
import ConLecheX86.Prove.F5.Wscoped

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.Part144.Rto.Fv

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P5
open ConLecheX86.Prove.F11.G4.Part144.Rto
open ConLecheX86.Prove.F11.G4T.MajorNfs (wpS_sat_ex wpS_sat_pure end_any' callEntry_r14' callEntry_rdi'
  callEntry_rdi)

/-! ## The model: `recTyRest` from the runs of its steps -/

/-! ## Word facts -/

/-- KCallees' u32 of a run `(bw.drop l).take k` is F1's u32 of `bw` at word `l`. -/
theorem u32At_take_drop {bw : List (BitVec 64)} {l k j : Nat} (hj : j / 2 < k) (hk : l + k ≤ bw.length) :
    (u32At ((bw.drop l).take k) j).toNat = ConLecheX86.Prove.F1.Decl.u32At bw l j := by
  have hg : ((bw.drop l).take k).getD (j / 2) 0#64 = bw.getD (l + j / 2) 0#64 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hj, if_true]
  unfold u32At ConLecheX86.Prove.F1.Decl.u32At
  split
  · rename_i hm
    simp only [lo32, hg, BitVec.toNat_setWidth, hm, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  · rename_i hm
    have h1 : j % 2 = 1 := by omega
    simp only [hi32, hg, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, h1, Nat.mul_one,
      Nat.shiftRight_eq_div_pow]

/-- **BLOCK's level-parameter list in the chunk form**: `Blk.LpsL` (what `check_constant_val` and the RS records
carry) gives `LpsIn` of the chunk `(bb, bw)` (what `all_lparams_defined` reads), BLOCK's top within its words. -/
theorem lpsIn_of_lpsL {b : Blk} {L : BitVec 64} {lps : List Handle} (htop : b.top ≤ b.bw.length)
    (h : b.LpsL L lps) : LpsIn [(b.bb, b.bw)] L lps := by
  obtain ⟨l, hL, hle, h0, hi⟩ := h
  have hle' : l + (lps.length + 2) / 2 ≤ b.bw.length := by
    have : l + ConLecheX86.Prove.F1.Decl.lpsWords lps.length ≤ b.top := hle
    simp only [ConLecheX86.Prove.F1.Decl.lpsWords] at this; omega
  have hlen : ((b.bw.drop l).take ((lps.length + 2) / 2)).length = (lps.length + 2) / 2 := by
    rw [List.length_take, List.length_drop]; omega
  refine ⟨(b.bw.drop l).take ((lps.length + 2) / 2),
    ⟨(b.bb, b.bw), List.mem_singleton_self _, l, hL, by rw [hlen]; exact hle', by rw [hlen]⟩, hlen, ?_, ?_⟩
  · rw [u32At_take_drop (by omega) hle']; exact h0
  · intro j hj
    rw [u32At_take_drop (by omega) hle']; exact hi j hj

variable (T : TierI) [XHost]

end ConLecheX86.Prove.F11.G4.Part144.Rto.Fv
