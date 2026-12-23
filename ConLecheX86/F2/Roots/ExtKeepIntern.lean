import ConLecheX86.F2.Roots.R02Intern

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Prove.F11.ExtKeep (ExtTop StOK)

namespace ConLecheX86.F2.Prove.F11.ExtKeep

/-- The chunk makers' pad step extends the store: the nodes stay below the (higher) top, the index is unchanged. -/
theorem padTop2_extTop (st : Store) (v : Node) : ExtTop st (st.padTop2 v) := by
  intro ht
  have h2 := top_le_place st.top v
  refine ⟨⟨fun g ent he => ?_, fun w g hg => ht.2.1 w g hg, ⟨fun w g hg => ht.2.2.index w g hg, fun g ent he => Nat.le_trans (ht.2.2.span g ent he) h2⟩⟩,
    ⟨padTop2_ext st v, fun _ _ => rfl⟩⟩
  have h1 := ht.1 g ent he
  show g < placeU st.top v
  simp only [Handle] at *
  omega

/-- A chunk hit's state extends the store: the store itself (a level list) or its pad step. -/
theorem hitSt_extTop (st : Store) (v : Node) : ExtTop st (st.hitSt v) := by
  rw [hitSt_eq]; split
  · exact ConLecheX86.Prove.F11.ExtKeep.ExtTop.refl _
  · exact padTop2_extTop st v

/-- **Image of `ExtKeep.intern_extTop` over `intern2`** (way B): a found node leaves the store, a new one is
`addNode2`. -/
theorem intern_extTop {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st')) :
    ExtTop st st' := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨_, rfl⟩ | ⟨hn, _, _, _, rfl⟩
  · exact ConLecheX86.Prove.F11.ExtKeep.ExtTop.refl _
  · exact ConLecheX86.F2.Prove.F11.ExtKeep.addNode_extTop st _ hn

/-- **Image of `ExtKeep.intern_extTop` over `internC2`** (the present model base): found (the store, or its `hitSt`
for a chunk), or added. -/
theorem intern_extTopC2 {st st' : Store} {v : Node} {h : Handle} (hi : st.internC2 v = some (h, st')) :
    ExtTop st st' := by
  rcases internC2_cases hi with ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩ | ⟨hn, _, _, _, rfl⟩
  · exact ConLecheX86.Prove.F11.ExtKeep.ExtTop.refl _
  · exact hitSt_extTop st v
  · exact ConLecheX86.F2.Prove.F11.ExtKeep.addNode_extTop st v hn

end ConLecheX86.F2.Prove.F11.ExtKeep
