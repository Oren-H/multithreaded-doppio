import ConLecheX86.Prove.F11.G4T.Common
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F11G4T1
import ConLecheX86.Prove.F11.Nest.EForm
import X86WP.Heap.Store
import ConLecheX86.Prove.F7.KFacts
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4T.FSpec ConLecheX86.Prove.F11.G4T.FCallees
open ConLecheX86.Prove.F11.Leaf (EnvLink instLPXK ilpSig ILA KsLoc)

namespace ConLecheX86.Prove.F11.G4T.CtorAt


/-! ## The code: the last three blocks of the pinned file `ib_target_k53.s` -/

/-! ## The model's two arms -/

section Model

variable (T : TierI)

end Model

/-! ## The records, opened for the reads and closed again -/

section Records

variable [XHost]

end Records

/-! ## The `CS_LPS` list in the environment's words -/

section Env

variable [XHost]

open ConLecheX86.Prove.Env (EnvImg EnvCells EnvRep EnvAcc ListAt u32At listWords)

/-- `EnvCells` with ENV's words in front. -/
theorem ct_envCells_eb (S : BitVec 64) (e : EnvImg) : ∃ G, EnvCells S e = (e.eb ↦₆₄* e.ews) ∗ G :=
  ⟨((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws),
   SepProp.Entails.antisymm (by unfold EnvCells; xent) (by unfold EnvCells; xent)⟩

theorem ct_envCells_rb (S : BitVec 64) (e : EnvImg) : ∃ G, EnvCells S e = (e.rb ↦₆₄* e.rws) ∗ G :=
  ⟨((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws),
   SepProp.Entails.antisymm (by unfold EnvCells; xent) (by unfold EnvCells; xent)⟩

omit [XHost] in
/-- The list's word is inside the word list. -/
theorem ct_list_lt {ws : List (BitVec 64)} {lim p : Nat} {ks : List Handle} (h : ListAt ws lim p ks)
    (hl : lim ≤ ws.length) : p < ws.length := by
  have h1 := h.1
  unfold listWords at h1
  omega

omit [XHost] in
/-- The list's count, as `movl 0(A)` zero-extends it: the low half of its first word. -/
theorem ct_list_count {ws : List (BitVec 64)} {lim p : Nat} {ks : List Handle} (h : ListAt ws lim p ks) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD p 0#64 >>> 0))).toNat = ks.length := by
  have h2 := h.2.1
  rw [zx32_toNat, BitVec.ushiftRight_zero, BitVec.toNat_setWidth, ← h2]
  simp [ConLecheX86.Prove.Env.u32At, ConLecheX86.Prove.Store.fld]

omit [XHost] in
/-- The list's count is below `2^32`. -/
theorem ct_list_len {ws : List (BitVec 64)} {lim p : Nat} {ks : List Handle} (h : ListAt ws lim p ks) :
    ks.length < 2 ^ 32 := by
  rw [← ct_list_count h, zx32_toNat]; exact BitVec.isLt _

end Env

/-! ## Register values -/

/-! ## The cuts -/

variable [XHost] (T : TierI)

/-! ## The result -/

end ConLecheX86.Prove.F11.G4T.CtorAt
