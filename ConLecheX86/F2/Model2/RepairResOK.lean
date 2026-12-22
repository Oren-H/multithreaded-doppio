module

public import ConLecheX86.M2.ResOK
public import ConLecheX86.F2.Store.Link2

@[expose] public section

namespace ConLecheX86.Link.Kept

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

/-- `intern_fields` at `intern2`. -/
theorem intern_fieldsF2 {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st')) :
    st'.decl = st.decl ∧ st'.natRes = st.natRes ∧ st'.strRes = st.strRes := by
  unfold Store.intern2 at hi
  split at hi
  · cases hi; exact ⟨rfl, rfl, rfl⟩
  · split at hi
    · cases hi; exact ⟨rfl, rfl, rfl⟩
    · exact nomatch hi

/-- `ResOK.intern` at `intern2`: the new node's R bit is set at its place `placeU st.top v`. -/
theorem ResOK.internF2 {st st' : Store} {env : Env} {v : Node} {h : Handle} (hwf : st.WF)
    (hR : ResOK env st) (hD : DeclRes st env) (hL : LitRes st env) (hk : st.KidsOK v)
    (hi : st.intern2 v = some (h, st')) : ResOK env st' := by
  obtain ⟨hwf', hx, hv, -⟩ := intern2_spec hwf hk hi
  rcases intern2_res hwf hi with rfl | ⟨rfl, hbits⟩
  · exact hR
  · intro g hg
    rw [hbits g] at hg
    by_cases hgt : g = placeU st.top v
    · subst hgt
      simp only [↓reduceIte] at hg
      exact resOf_sound hwf' hx hR hD hL hk hv hg
    · simp only [hgt, ↓reduceIte] at hg
      obtain ⟨e, hd, hr⟩ := hR g hg
      exact ⟨e, decodeE_ext hx hd, hr⟩

/-- `intern_grows` at `intern2`. -/
theorem intern_growsF2 {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hk : st.KidsOK v)
    (hi : st.intern2 v = some (h, st')) : Grows st st' :=
  have hf := intern_fieldsF2 hi
  ⟨(intern2_spec hwf hk hi).2.1, hf.1, hf.2.1, hf.2.2,
    fun _ hR hD hL => ResOK.internF2 hwf hR hD hL hk hi⟩

end ConLecheX86.Link.Kept
