module

public import ConLecheX86.M2.ResOK
public import ConLecheX86.F2.Store.Link2
public import ConLecheX86.F2.Store.InternC2Core
public import ConLecheX86.M3a.IotaPartsLink
public import ConLecheX86.M5.Grows

@[expose] public section

namespace ConLecheX86.Link.Kept

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

/-- `intern_fields` at `internC2`. -/
theorem intern_fieldsC2 {st st' : Store} {v : Node} {h : Handle} (hi : st.internC2 v = some (h, st')) :
    st'.decl = st.decl ∧ st'.natRes = st.natRes ∧ st'.strRes = st.strRes := by
  rcases internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- `ResOK.intern` at `internC2`: a found node keeps every bit and decode (`hitSt` moves at most the top); the new
node's R bit is set at its place `placeU st.top v`. -/
theorem ResOK.internC2 {st st' : Store} {env : Env} {v : Node} {h : Handle} (hwf : st.WF)
    (hR : ResOK env st) (hD : DeclRes st env) (hL : LitRes st env) (hk : st.KidsOK v)
    (hi : st.internC2 v = some (h, st')) : ResOK env st' := by
  cases hm : st.index[v]? with
  | some g =>
    rcases internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨hm', -⟩
    · exact hR
    · exact ResOK.of_bits hR (hitSt_ext _ _) (fun _ hg => hg)
    · rw [hm] at hm'; cases hm'
  | none =>
    rw [internC2_miss hm] at hi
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

/-- `intern_grows` at `internC2`. -/
theorem intern_growsC2 {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hk : st.KidsOK v)
    (hi : st.internC2 v = some (h, st')) : Grows st st' := by
  have hf := intern_fieldsC2 hi
  have hx : Ext st st' := by
    rcases internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
    · exact Store.Ext.refl _
    · exact hitSt_ext _ _
    · exact addNode2_ext hwf v
  exact ⟨hx, hf.1, hf.2.1, hf.2.2, fun _ hR hD hL => ResOK.internC2 hwf hR hD hL hk hi⟩

end ConLecheX86.Link.Kept

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model Std.WP
open scoped Lean.Order

namespace IP

variable {P env : Env} {fe : EnvV}

theorem intern_runsC2 {s₀ : RState} {v : Node} (hs : KOKL P env fe s₀) (hk : s₀.store.KidsOK v) :
    RunsA P env fe s₀ (Red.runW (fun st => st.internC2 v))
      (fun st h => s₀.store.internC2 v = some (h, st)) := by
  intro r s' hr
  obtain ⟨st', hi, rfl⟩ := runW_ok.mp hr
  obtain ⟨hwf', hx, -, -⟩ := internC2_spec hs.wf hk hi
  exact ⟨hs.grow hwf' (Kept.intern_growsC2 hs.wf hk hi), hx, hi⟩

end IP

end ConLecheX86.Link

namespace ConLecheX86.Link.Parse.Grow

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

theorem intern_stepC2 {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hk : st.KidsOK v)
    (hi : st.internC2 v = some (h, st')) : st'.WF ∧ Kept.Grows st st' ∧ st'.Decodes h v := by
  obtain ⟨hwf', -, hv, -⟩ := internC2_spec hwf hk hi
  exact ⟨hwf', Kept.intern_growsC2 hwf hk hi, hwf'.decodes_node hv⟩

end ConLecheX86.Link.Parse.Grow
