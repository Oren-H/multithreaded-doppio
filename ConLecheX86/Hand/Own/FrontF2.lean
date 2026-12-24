module

public import ConLecheX86.F2.Model2.Repair3
public import ConLecheX86.F2.Model2.CopyRenum

@[expose] public section

namespace ConLecheX86.Hand.Own.FrontF2

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Model.Builtin ConLecheX86.Model.Pins
open ConLecheX86.Link

section
variable {C : CoreI} {KOK : Env → Env → EnvV → C.CS → Prop}

/-- At capacity 1 the second form's NANON maker finds no room (the empty store's top is 2). -/
theorem mkNAnon2_empty2_one : (Store.empty2 1).mkNAnon2 = none := by
  show (Store.empty2 1).intern2 (.n .anonymous) = none
  unfold Store.intern2
  have h0 : (Store.empty2 1).index[(Node.n .anonymous)]? = none := Std.HashMap.getElem?_empty
  rw [h0]
  have hroom : ¬ (placeU (Store.empty2 1).top (.n .anonymous) + (Node.n .anonymous).units ≤
      (Store.empty2 1).cap) := by
    have h1 := top_le_place (Store.empty2 1).top (.n .anonymous)
    have h2 := Node.units_pos (.n .anonymous)
    have h3 : (Store.empty2 1).top = 2 := rfl
    have h4 : (Store.empty2 1).cap = 1 := rfl
    omega
  simp only [hroom, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- At capacity 1 the second form's table run gives up at its first step. -/
theorem biInitTF2_empty2_one : biInitTF2 (Store.empty2 1) = none := by
  have hs : stepHMkF2 biStrs ⟨Store.empty2 1, emptyH, []⟩ (decStep 524290) = none := by
    have hd : decStep 524290 = ⟨2, 2048, 0, 0⟩ := by decide
    rw [hd]
    unfold stepHMkF2
    simp [cBIH, mkNAnon2_empty2_one]
  obtain ⟨rest, hrest⟩ : ∃ rest, biSteps = 524290 :: rest := ⟨_, rfl⟩
  have hr : ∀ r, runStepsF2 biStrs (524290 :: rest) r =
      (stepHMkF2 biStrs r (decStep 524290)) >>= runStepsF2 biStrs rest := fun _ => rfl
  unfold biInitTF2
  rw [hrest, hr, hs]
  rfl

/-- **The second form's front keeps the prelude's parse and the pins**: when `frontHF2` returns `(σ₀, rs)`,
con-leche parses `[preB]` into `r1` and `[b]` into `r`, the records decode at `σ₀` to
`Frontend.preparePrelude ⟨r1.decls⟩ r.decls`, and `σ₀`'s pins are `pinsOfBuf pb`. -/
theorem frontHF2_own {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    {prep : Store → Array DeclH → Array DeclH → Except Exit (Array DeclH)} {init : Nat → Store → C.CS}
    (hcap1 : 1 ≤ cap) (hcap2 : cap ≤ 2 ^ 32) (hrd : Renum.ReaderLinks rd)
    (hPrep : PrepOK prep) (hInitS : ∀ n st, C.store (init n st) = st)
    {b pb : ByteArray} {σ₀ : DS C} {rs : List DeclH}
    (h : frontHF2 C rd room cap preB prep init b pb = .ok (σ₀, rs)) :
    ∃ (r1 r : Frontend.ParseResultD),
      Frontend.parseChunks [preB] = .ok r1 ∧ Frontend.parseChunks [b] = .ok r ∧
        rs.map (fun x => ((C.store σ₀.core).decD x).getD dummyDecl) =
          (Frontend.preparePrelude ⟨r1.decls⟩ r.decls).toList ∧
        σ₀.pins = pinsOfBuf pb := by
  unfold frontHF2 at h
  split at h
  · exact nomatch h
  next o st1 hb =>
  have hcap2' : 2 ≤ cap := by
    rcases Nat.lt_or_ge cap 2 with hc | hc
    · have h1 : cap = 1 := by omega
      subst h1
      rw [biInitTF2_empty2_one] at hb
      exact nomatch hb
    · exact hc
  split at h
  · exact nomatch h
  next st2 pre hp1 =>
  split at h
  · exact nomatch h
  next st3 ds hp2 =>
  split at h
  · exact nomatch h
  next ds' hpr =>
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  have hwf0 := empty2_WF hcap2' hcap2
  obtain ⟨hwf1, -, -, -⟩ := biInitT_specF2 rfl hwf0 hb
  obtain ⟨hwf2, -, r1, hr1, hpre2⟩ := Renum.parseStream_link_recsF2 hrd hwf1 hp1
  obtain ⟨hwf3, hx3, r, hr, hds3⟩ := Renum.parseStream_link_recsF2 hrd hwf2 hp2
  have hpre3 : pre.toList.mapM st3.decD = some r1.decls.toList :=
    EnvGrow.mapM_some_mono (fun _ _ hx => Kept.decD_ext hx3 hx) hpre2
  have hprep := hPrep hwf3 hpr hpre3 hds3
  simp only [Array.toArray_toList] at hprep
  refine ⟨r1, r, hr1, hr, ?_, rfl⟩
  show ds'.toList.map (fun x => ((C.store (init b.size st3)).decD x).getD dummyDecl) = _
  rw [hInitS]
  exact map_getD_of_mapM dummyDecl hprep

end

end ConLecheX86.Hand.Own.FrontF2
