import ConLecheX86.Prove.F7.LitK
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.M3a.WhnfCore
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F7.ProjLit

theorem view_run {σ : RState} {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) :
    Red.view h σ = .ok (v, σ) := by
  simp [Red.view, Red.readS, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.pure, Except.bind]

/-! ## Facts of the store -/

theorem ix_addr0 (a idx : BitVec 64) (n : Nat) (hi : idx.toNat = n) :
    a + BitVec.ofNat 64 (8 * n) = a + idx * 8#64 := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hi]
  omega

/-! ## The region -/

section Region

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

end Region

section Final

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

end Final

end ConLecheX86.Prove.F7.ProjLit
