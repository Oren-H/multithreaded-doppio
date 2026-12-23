import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.Prove.F11.RoomRegainRO
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Nest (NctxFix)
open ConLecheX86.Prove.F9 (pointsToWords32RO_nil pointsToWords32RO_cons)

set_option autoImplicit false

namespace ConLecheX86.F2.Prove.F11.NestN.NctxRet
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestN

variable [XHost]

/-- A read-only u32 cell is a room of four bytes. -/
theorem roomBytes_of_word32RO (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ᵣ v) ⊢ RoomBytes a 4 := by
  have h := roomBytes_of_bytesRO a (unpack32 v) (by rw [unpack32_length]; decide)
  rw [← pointsTo32RO_eq_pointsToBytesRO] at h
  exact h

/-- **A read-only u32 list is a room of its span.** -/
theorem roomBytes_of_words32RO :
    ∀ (vs : List (BitVec 32)) (a : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
      (a ↦₃₂ᵣ* vs) ⊢ RoomBytes a (4 * vs.length)
  | [], a, _ => by
    rw [pointsToWords32RO_nil, List.length_nil, Nat.mul_zero, roomBytes_zero]
    exact Entails.refl _
  | v :: vs, a, hw => by
    simp only [List.length_cons] at hw
    have hlen : 4 * (v :: vs).length = 4 + 4 * vs.length := by
      simp only [List.length_cons]; omega
    rw [pointsToWords32RO_cons, hlen, roomBytes_split a 4 (4 * vs.length) (by omega)]
    exact sepConj_mono (roomBytes_of_word32RO a v) (roomBytes_of_words32RO vs (a + 4#64) (by omega))

/-- A read-only u32 list is plain read-only. -/
theorem roPlain_words32RO : ∀ (a : BitVec 64) (vs : List (BitVec 32)), ROPlain (a ↦₃₂ᵣ* vs)
  | a, [] => by rw [pointsToWords32RO_nil]; exact ROPlain.emp
  | a, v :: vs => by
    rw [pointsToWords32RO_cons]; exact (ROPlain.pointsTo32RO a v).sepConj (roPlain_words32RO _ vs)

/-- A read-only handle list is plain read-only. -/
theorem roPlain_hsRO (L : BitVec 64) (hs : List Handle) : ROPlain (HsRO L hs) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (roPlain_words32RO _ _)

/-- **A read-only handle list is a room of its span.** -/
theorem roomBytes_of_hsRO (L : BitVec 64) (hs : List Handle) (h : 4 * hs.length ≤ 2 ^ 64) :
    HsRO L hs ⊢ RoomBytes L (4 * hs.length) := by
  unfold HsRO
  refine sepExists_elim (fun vs => ?_)
  refine Entails.pure_left (fun hp => ?_)
  have hl : vs.length = hs.length := by rw [← hp.1, List.length_map]
  rw [← hl]
  exact roomBytes_of_words32RO vs L (by rw [hl]; exact h)

/-- **A read-only handle list held, and its bytes as room bytes beside it.** -/
theorem hsRO_room (L : BitVec 64) (hs : List Handle) (h : 4 * hs.length ≤ 2 ^ 64) :
    HsRO L hs ⊢ HsRO L hs ∗ RoomBytes L (4 * hs.length) :=
  entails_trans (Lend.dup (roPlain_hsRO L hs)) (sepConj_mono_right (roomBytes_of_hsRO L hs h))

omit [XHost] in
/-- **Two adjacent rooms are one** (no wrap). -/
theorem roomBytes_join (a b : BitVec 64) (i j : Nat) (hb : b = a + BitVec.ofNat 64 i) (hij : i + j ≤ 2 ^ 64) :
    RoomBytes a i ∗ RoomBytes b j ⊢ RoomBytes a (i + j) := by
  subst hb
  rw [roomBytes_split a i j hij]
  exact Entails.refl _

end ConLecheX86.F2.Prove.F11.NestN.NctxRet
