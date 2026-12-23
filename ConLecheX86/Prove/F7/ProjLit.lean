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

theorem ix_addr1 (a idx : BitVec 64) (n : Nat) (hi : idx.toNat = n) :
    a + BitVec.ofNat 64 (8 * (n + 1)) = a + idx * 8#64 + 8#64 := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, hi]
  omega

theorem live_facts {st : Store} {img : StoreImg} (hok : StoreImgOK st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.ws.length ∧ img.ws.length ≤ 2 ^ 32 ∧ h < img.ws.length ∧ h < 2 ^ 32 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have hs := hok.wf.span h ent he
  have hs2 : (h : Nat) + ent.node.words ≤ st.top := hs.2
  have h3 : 3 ≤ ent.node.words := by
    rw [hnode]; cases e <;> simp only [Node.words] <;> (try split) <;> omega
  have := hok.wf.top_le
  have := hok.wf.cap_le
  rw [hok.arena.len]
  refine ⟨?_, by omega, by omega, by omega, by omega⟩
  rintro rfl
  exact absurd hs.1 (by decide)

/-! ## The region -/

section Region

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

end Region

section Final

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

end Final

end ConLecheX86.Prove.F7.ProjLit
