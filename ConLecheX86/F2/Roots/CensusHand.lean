import ConLecheX86.Prove.F11.BelowKeep.Base
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.Prove.F11.EnvKeepRead
import ConLecheX86.F2.Model2.Memo2
import ConLecheX86.Prove.Store.BvarView
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.Prove.F11.ExtKeep.Base

open Kraken.X64

section census_hand_0

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.EnvKeepRead

namespace ConLecheX86.F2Hand

local macro "hom" : tactic => `(tactic| ((try simp only [Handle] at *); omega))

/-- Image of `EnvKeepRead.intern_flags` at sigma(Store.intern) = internC2: every arm (found, chunk hit = `hitSt`,
added) keeps `decl`, `natRes`, `strRes`. -/
theorem intern_flagsC2 {st st' : Store} {v : Node} {h : Handle} (hi : st.internC2 v = some (h, st')) :
    DeclFlags st st' := by
  rcases ConLecheX86.Model.Store.internC2_cases hi with ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl

end ConLecheX86.F2Hand

end census_hand_0

section census_hand_1

set_option autoImplicit false

open ConLeche ConLecheX86.Model

namespace ConLecheX86.F2Hand

theorem store_putURaw2h (L : ConLecheX86.Model.Lim2) (s : ConLecheX86.Model.RState) (e : Bool)
    (sl : ConLecheX86.Model.Slot) (k v : ConLecheX86.Model.Handle) :
    (ConLecheX86.Model.RState.putURaw2 L s e sl k v).store = s.store := by
  unfold ConLecheX86.Model.RState.putURaw2
  split
  · rfl
  · rfl
  · exact ConLecheX86.Prove.F11.EnvKeepRead.Knot.store_putURaw s _ _ k v

end ConLecheX86.F2Hand

end census_hand_1

section census_hand_2

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Prove.F11.BelowKeep

namespace ConLecheX86.F2Hand

end ConLecheX86.F2Hand

end census_hand_2

section census_hand_3

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.F2Hand

end ConLecheX86.F2Hand

end census_hand_3

section census_hand_4

set_option autoImplicit false

namespace ConLecheX86.F2Hand

end ConLecheX86.F2Hand

end census_hand_4

section census_hand_5

set_option autoImplicit false

namespace ConLecheX86.F2Hand

end ConLecheX86.F2Hand

end census_hand_5

section census_hand_6

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.F2Hand

end ConLecheX86.F2Hand

end census_hand_6

section census_hand_7

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.F2Hand

end ConLecheX86.F2Hand

end census_hand_7

section census_hand_8

set_option autoImplicit false

namespace ConLecheX86.F2Hand

end ConLecheX86.F2Hand

end census_hand_8

section census_hand_9

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.F2Hand

end ConLecheX86.F2Hand

end census_hand_9

section census_hand_10

set_option autoImplicit false

namespace ConLecheX86.F2Hand

end ConLecheX86.F2Hand
end census_hand_10

section census_hand_11

set_option autoImplicit false

namespace ConLecheX86.F2Hand

section ExtKeepHand
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

local macro "homEK" : tactic => `(tactic| ((try simp only [Handle] at *); omega))

end ExtKeepHand

end ConLecheX86.F2Hand
end census_hand_11
