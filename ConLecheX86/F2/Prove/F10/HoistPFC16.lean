import ConLecheX86.Prove.F10.HoistPFC16
import ConLecheX86.F2.Prove.F10.HoistSpecC16

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F10.HoistC16

def flagWords (us : List (BitVec 32)) (n : Nat) : List (BitVec 64) :=
  List.replicate (n + 2) 0#64 ++ [BitVec.ofNat 64 (ConLecheX86.F2.Prove.F10.Prep.nflag us n * 2 ^ 32)]

theorem flagWords_nflag (us : List (BitVec 32)) (n : Nat) :
    ConLecheX86.Prove.F10.Prep.nflag (flagWords us n) n = ConLecheX86.F2.Prove.F10.Prep.nflag us n := by
  have hlt : ConLecheX86.F2.Prove.F10.Prep.nflag us n < 32 := Nat.mod_lt _ (by decide)
  have hget : (flagWords us n).getD (n + 2) 0#64 =
      BitVec.ofNat 64 (ConLecheX86.F2.Prove.F10.Prep.nflag us n * 2 ^ 32) := by
    unfold flagWords
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp
  unfold ConLecheX86.Prove.F10.Prep.nflag
  rw [hget, BitVec.toNat_ofNat]
  generalize ConLecheX86.F2.Prove.F10.Prep.nflag us n = f at hlt ⊢
  have h1 : f * 2 ^ 32 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h1, Nat.mul_div_cancel _ (by decide), Nat.mod_eq_of_lt hlt]

theorem opFlag_rec {us : List (BitVec 32)} {st : Store} {n : Handle}
    (h : ConLecheX86.F2.Prove.F10.HoistC16.OpFlag us st n) :
    ConLecheX86.Prove.F10.HoistC16.OpFlag (flagWords us n) st n := by
  refine ⟨by simp [flagWords], fun g hg => ?_⟩
  rw [flagWords_nflag]
  exact h.2 g hg

theorem isNatOpH_def_flag {st : Store} (hwf : st.WF) {us : List (BitVec 32)} {cv : CValH} {v : Handle}
    {hh : ReducibilityHint} (hf : ConLecheX86.F2.Prove.F10.HoistC16.OpFlag us st cv.name)
    (hdec : (st.decodeN cv.name).isSome) {g : Nat}
    (hg : g < 15) (hfl : ConLecheX86.F2.Prove.F10.Prep.nflag us cv.name = 8 + g) :
    isNatOpH st (.defnDecl cv v hh) = some (ConLecheX86.Prove.F10.HoistC16.opName g) :=
  ConLecheX86.Prove.F10.HoistC16.isNatOpH_def_flag hwf (opFlag_rec hf) hdec hg
    (by rw [flagWords_nflag]; exact hfl)

theorem isNatOpH_def_noflag {st : Store} (hwf : st.WF) {us : List (BitVec 32)} {cv : CValH} {v : Handle}
    {hh : ReducibilityHint} (hf : ConLecheX86.F2.Prove.F10.HoistC16.OpFlag us st cv.name)
    (hdec : (st.decodeN cv.name).isSome)
    (hfl : ∀ g, g < 15 → ConLecheX86.F2.Prove.F10.Prep.nflag us cv.name ≠ 8 + g) :
    isNatOpH st (.defnDecl cv v hh) = none :=
  ConLecheX86.Prove.F10.HoistC16.isNatOpH_def_noflag hwf (opFlag_rec hf) hdec
    (fun g hg => by rw [flagWords_nflag]; exact hfl g hg)

end ConLecheX86.F2.Prove.F10.HoistC16
