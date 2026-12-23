import ConLecheX86.F2.Compose.FrPost.FrameM
import ConLecheX86.Prove.Env.Fit

open Kraken.X64

open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.Env (EnvFit)
open ConLecheX86.F2.Prove.F0.LayoutMap (small smArenaWords)

namespace ConLecheX86.F2.Compose.FrPost.FrameM

/-- **The small map's entry image fits**: `W + 880 MiB + 128 MiB < W + 9.5625 GiB ≤ 2 ^ 64`. -/
theorem envFit_entry_small {L : Nat} {W : BitVec 64} (hW : W.toNat + (small L).endB ≤ 2 ^ 64) :
    EnvFit (envEntryM (small L) W) := by
  have he : (small L).endB = W_ARENA_SM + 2 ^ EL_UNIT_SHIFT * smArenaWords L := rfl
  have h1 : (small L).env = W_ENV_SM := rfl
  have h2 : (small L).cEnv = C_ENV_SM := rfl
  have hA : W_ARENA_SM = 10267656192 := rfl
  have hE : W_ENV_SM = 922746880 := rfl
  have hC : C_ENV_SM = 134217728 := rfl
  unfold EnvFit envEntryM
  simp only [List.length_replicate, h1, h2]
  show (W + BitVec.ofNat 64 W_ENV_SM).toNat + 8 * (C_ENV_SM / 8) < 2 ^ 64
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [he, hA] at hW
  rw [hE, hC]
  have hlt : W.toNat + 922746880 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt (show 922746880 < 2 ^ 64 by decide), Nat.mod_eq_of_lt hlt]
  omega

end ConLecheX86.F2.Compose.FrPost.FrameM
