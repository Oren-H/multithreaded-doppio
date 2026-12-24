import ConLecheX86.Prove.F9.ClPartsELM
import ConLecheX86.Prove.Env.View
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.F0.LayoutFactsM

open Kraken.X64

open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Model.Layout (W_END W_OVL W_OVLREC C_OVLREC W_ENV C_ENV W_SMALL_MIN)
open ConLecheX86.Prove.Env (EnvImg COVL)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK padOf)
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.Prove.F9.ClCheck.ELM (mapOf mapOf_is)

namespace ConLecheX86.Prove.F9.ClEnvGeomM

/-- An area at `W + off` of `n` words inside `[W, W + E)` lies above 0 and does not wrap. -/
theorem area_geom {W : BitVec 64} {E off n : Nat} (hW : W.toNat + E ≤ 2 ^ 64) (h0 : 0 < off)
    (hn : off + 8 * n < E) :
    0 < (W + BitVec.ofNat 64 off).toNat ∧ (W + BitVec.ofNat 64 off).toNat + 8 * n < 2 ^ 64 := by
  have hoff : off < 2 ^ 64 := by omega
  have e : (W + BitVec.ofNat 64 off).toNat = W.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff, Nat.mod_eq_of_lt (by omega)]
  rw [e]; omega

/-- The same with the area ending at most at `W + E` (non-strict). -/
theorem area_geom_le {W : BitVec 64} {E off n : Nat} (hW : W.toNat + E ≤ 2 ^ 64) (h0 : 0 < off)
    (h1 : off < E) (hn : off + 8 * n ≤ E) :
    0 < (W + BitVec.ofNat 64 off).toNat ∧ (W + BitVec.ofNat 64 off).toNat + 8 * n ≤ 2 ^ 64 := by
  have hoff : off < 2 ^ 64 := by omega
  have e : (W + BitVec.ofNat 64 off).toNat = W.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff, Nat.mod_eq_of_lt (by omega)]
  rw [e]; omega

end ConLecheX86.Prove.F9.ClEnvGeomM

/-! Axiom prints: bare in this commit; guarded from its build. -/
