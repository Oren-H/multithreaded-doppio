import ConLecheX86.F2.Prove.F11.CcvBridge
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.CcvTier
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.CcvEight158

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost MemRd)
open ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.F2.Prove.F9.Arms (CcvI HOK calleeNeed)

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

/-! ## Small lemmas: the arena's word count, the view behind a decode, `liftC` -/

section Eight

variable [XHost] (T : TierI)

omit [XHost] in
/-- **The arena word count of a state that has an image of `cap` words is `cap`** (`ArenaOK.len`: an image's
arena words are the store's `cap`), so `RepAt T cap` pins the store and not the choice of image. -/
theorem cap_of_repAt {cap : Nat} {s : RState} (h : RepAt T cap s) : s.store.cap = cap := by
  obtain ⟨fe, x, hr, hl⟩ := h
  rw [← hr.1.arena.len]
  exact hl

omit [XHost] in
theorem repAt_step {cap : Nat} {fe : EnvV} {x x' : KImg T.V} {s s' : RState}
    (hk : KRep T.V fe x s) (hk' : KRep T.V fe x' s') (hg : Geom x.img x'.img)
    (hr : RepAt T cap s) : RepAt T cap s' := by
  refine ⟨fe, x', hk', ?_⟩
  have h1 : x.img.us.length = s.store.cap := hk.1.arena.len
  have h2 : s.store.cap = cap := cap_of_repAt T hr
  have h3 : x'.img.us.length = x.img.us.length := hg.1
  omega

/-! ## `infer` -/

/-! ## `env_find` -/

end Eight

end ConLecheX86.F2.Prove.F11
