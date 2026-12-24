import ConLecheX86.F2.Prove.Walk.ClModel
import ConLecheX86.F2.Prove.Ctx.PlaceLaw
import ConLecheX86.F2.Prove.Walk.KeyMemo

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Hand.Kept.SlotTab ConLecheX86.Hand.Kept.WkTab

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

def ClSays (d : Nat) (vs opened : List Handle) (st : Store) (e c : Nat) (r : BitVec 32) : Prop :=
  if c < 65534 then StableC d vs st e c r.toNat else ∃ q, r.toNat = q + 1 ∧ q < 65536 ∧ ConLecheX86.F2.Prove.Ctx.Part st opened e q

theorem ClSays.place {d : Nat} {vs opened : List Handle} {st : Store} {e : Nat} {r : BitVec 32} :
    ClSays d vs opened st e 65534 r ↔ ∃ q, r.toNat = q + 1 ∧ q < 65536 ∧ ConLecheX86.F2.Prove.Ctx.Part st opened e q := by
  unfold ClSays; rw [ite_eq_right (by decide)]

theorem ClSays.walk {d : Nat} {vs opened : List Handle} {st : Store} {e c : Nat} {r : BitVec 32} (hc : c < 65534) :
    ClSays d vs opened st e c r ↔ StableC d vs st e c r.toNat := by
  unfold ClSays; rw [ite_eq_left hc]

/-- **The store grows.** -/
theorem ClSays.ext {d : Nat} {vs opened : List Handle} {st st' : Store} {e c : Nat} {r : BitVec 32} (h : ClSays d vs opened st e c r) (hwf : st.WF) (hwf' : st'.WF) (hx : Ext st st') :
    ClSays d vs opened st' e c r := by
  unfold ClSays at h ⊢
  split at h
  · rename_i hc; rw [ite_eq_left hc]; exact StableW.mono (cl_facts d vs) h hwf hx hwf'
  · rename_i hc; rw [ite_eq_right hc]
    obtain ⟨q, h1, h2, h3⟩ := h
    exact ⟨q, h1, h2, fun hq => (h3 hq).ext hwf hx⟩

namespace Wn

theorem key_reg {N c e : Nat} {r rdi : BitVec 64} (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) (hc : c ≤ 65534) (he : e < 2 ^ 32) (hr : r.toNat = c) (hdi : rdi.toNat = e) :
    (BitVec.setWidth 64 (numW N) - r) <<< 32 + rdi = keyP e c N := by
  have hn := numW_toNat hN
  apply BitVec.eq_of_toNat_eq
  rw [keyP_toNat he (by lia) hN1 hN, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_setWidth, hn, hr, hdi, Nat.shiftLeft_eq]
  lia

end Wn

def ClQ (d : Nat) (vs opened : List Handle) (st : Store) (N : Nat) : BitVec 64 → BitVec 32 → Prop := Wn.Key.Says (2 ^ 32) 65535 N (ClSays d vs opened st)

/-- The store grows. -/
theorem ClQ.ext {d N : Nat} {vs opened : List Handle} {st st' : Store} (hwf : st.WF) (hwf' : st'.WF) (hx : Ext st st') (k : BitVec 64) (r : BitVec 32) (h : ClQ d vs opened st N k r) :
    ClQ d vs opened st' N k r := h.mono (fun _ _ _ hp => hp.ext hwf hwf' hx) k r

theorem ClQ.place {d N : Nat} {vs opened : List Handle} {st : Store} {e : Nat} {r : BitVec 32} (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) (he : e < 2 ^ 32) :
    ClQ d vs opened st N (Wn.keyP e 65534 N) r ↔ ∃ q, r.toNat = q + 1 ∧ q < 65536 ∧ ConLecheX86.F2.Prove.Ctx.Part st opened e q :=
  ⟨fun h => ClSays.place.mp (Wn.Key.Says.get h he (by decide)), fun h => Wn.Key.Says.mkP he (by decide) hN1 hN (ClSays.place (d := d) (vs := vs) |>.mpr h)⟩

theorem ClQ.walk {d N : Nat} {vs opened : List Handle} {st : Store} {e c : Nat} {r : BitVec 32} (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) (he : e < 2 ^ 32) (hc : c < 65534) :
    ClQ d vs opened st N (Wn.keyP e c N) r ↔ StableC d vs st e c r.toNat :=
  ⟨fun h => (ClSays.walk hc).mp (Wn.Key.Says.get h he (by lia)), fun h => Wn.Key.Says.mkP he (by lia) hN1 hN ((ClSays.walk (opened := opened) hc).mpr h)⟩

end ConLecheX86.F2.Prove.Walk
