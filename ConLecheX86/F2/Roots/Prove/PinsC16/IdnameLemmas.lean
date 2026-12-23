import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.Prove.PinsC16.ReadSpec
import ConLecheX86.Prove.F10.Mk0
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Prove.Pins.IdnameLemmas

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.PinsC16.Idname

/-- `PinsC16.Idname.declLive_of_intern` at `intern2`. -/
theorem declLive_of_intern {{st st' : Store}} {{v : Node}} {{h : Handle}} (hi : st.intern2 v = some (h, st'))
    (hd : ConLecheX86.Prove.PinsC16.DeclLive st) : ConLecheX86.Prove.PinsC16.DeclLive st' := by
  rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact hd
  · intro g hg
    have e : (addNode2 st v).declOf g = st.declOf g := rfl
    have h1 : g < st.top := hd g (e ▸ hg)
    have h2 := top_le_place st.top v
    show g < placeU st.top v + v.units
    (try simp only [ConLecheX86.Model.Handle] at *); omega

/-- `PinsC16.Idname.declLive_of_intern` at `internC2`. -/
theorem declLive_of_internC2 {{st st' : Store}} {{v : Node}} {{h : Handle}} (hi : st.internC2 v = some (h, st'))
    (hd : ConLecheX86.Prove.PinsC16.DeclLive st) : ConLecheX86.Prove.PinsC16.DeclLive st' := by
  rcases internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · exact hd
  · intro g hg
    have e : (st.hitSt v).declOf g = st.declOf g := rfl
    have h1 : g < st.top := hd g (e ▸ hg)
    have h2 := top_le_place st.top v
    show g < (st.hitSt v).top
    rw [hitSt_top]; split <;> ((try simp only [ConLecheX86.Model.Handle] at *); omega)
  · intro g hg
    have e : (addNode2 st v).declOf g = st.declOf g := rfl
    have h1 : g < st.top := hd g (e ▸ hg)
    have h2 := top_le_place st.top v
    show g < placeU st.top v + v.units
    (try simp only [ConLecheX86.Model.Handle] at *); omega

/-- `PinsC16.Idname.litResOK_of_intern` at `intern2`. -/
theorem litResOK_of_intern {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st'))
    {lr : BitVec 64} (hl : ConLecheX86.Prove.Store.LitResOK st lr) : ConLecheX86.Prove.Store.LitResOK st' lr := by
  rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact hl
  · exact hl

/-- `PinsC16.Idname.litResOK_of_intern` at `internC2`. -/
theorem litResOK_of_internC2 {st st' : Store} {v : Node} {h : Handle} (hi : st.internC2 v = some (h, st'))
    {lr : BitVec 64} (hl : ConLecheX86.Prove.Store.LitResOK st lr) : ConLecheX86.Prove.Store.LitResOK st' lr := by
  rcases internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · exact hl
  · exact hl
  · exact hl

end ConLecheX86.F2.Prove.PinsC16.Idname
