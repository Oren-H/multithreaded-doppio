module

public import ConLecheX86.M6.PinsLink
public import ConLecheX86.M3a.LevelGrowLink
public import ConLecheX86.M3a.WalkGrowLink

public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Pins

namespace PinsG

/-! ## The name and string makers grow the store (those `LevelGrowLink`/`WalkGrowLink` do not cover) -/

theorem grows_internS {st st' : Store} {x : String} {h : Handle} (hwf : st.WF)
    (hi : st.internS x = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeS h = some x :=
  have h3 := internS_spec hwf hi
  ⟨h3.1, Kept.intern_grows (v := .s x) hwf trivial hi, h3.2.2⟩

theorem grows_mkNAnon {st st' : Store} {h : Handle} (hwf : st.WF)
    (hi : st.mkNAnon = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeN h = some .anonymous :=
  have h3 := mkNAnon_spec hwf hi
  ⟨h3.1, Kept.intern_grows (v := .n .anonymous) hwf trivial hi, h3.2.2⟩

theorem grows_mkNStr {st st' : Store} {p x h : Handle} {np : Name} {sx : String} (hwf : st.WF)
    (hp : st.decodeN p = some np) (hx : st.decodeS x = some sx)
    (hi : st.mkNStr p x = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeN h = some (.str np sx) :=
  have h3 := mkNStr_spec hwf hp hx hi
  ⟨h3.1, Kept.intern_grows (v := .n (.str p x)) hwf
    (by simp only [KidsOK, hp, hx, Option.isSome_some, and_self]) hi, h3.2.2⟩

theorem grows_mkNNum {st st' : Store} {p h : Handle} {k : Nat} {np : Name} (hwf : st.WF)
    (hp : st.decodeN p = some np) (hi : st.mkNNum p k = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeN h = some (.num np k) :=
  have h3 := mkNNum_spec hwf hp hi
  ⟨h3.1, Kept.intern_grows (v := .n (.num p k)) hwf
    (by simp only [KidsOK, hp, Option.isSome_some]) hi, h3.2.2⟩

/-- M1's `encodeN` grows the store (induction on the name, as `encodeN_spec`). -/
theorem grows_encodeN {st st' : Store} {n : Name} {h : Handle} (hwf : st.WF)
    (he : st.encodeN n = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeN h = some n := by
  induction n generalizing st st' h with
  | anonymous => exact grows_mkNAnon hwf he
  | str p x ih =>
    rw [encodeN] at he; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨hp, st1⟩, h1, ⟨hx, st2⟩, h2, h3⟩ := he
    obtain ⟨w1, g1, d1⟩ := ih hwf h1
    obtain ⟨w2, g2, d2⟩ := grows_internS w1 h2
    obtain ⟨w3, g3, d3⟩ := grows_mkNStr w2 (decodeN_ext g2.ext d1) d2 h3
    exact ⟨w3, (g1.trans g2).trans g3, d3⟩
  | num p k ih =>
    rw [encodeN] at he; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨hp, st1⟩, h1, h2⟩ := he
    obtain ⟨w1, g1, d1⟩ := ih hwf h1
    obtain ⟨w2, g2, d2⟩ := grows_mkNNum w1 d1 h2
    exact ⟨w2, g1.trans g2, d2⟩

/-! ## `mapM` in `SB` -/

/-- `mapM` in `SB` grows the store when every step does (`I`: an invariant kept by each step). -/
theorem sb_mapM_grows {α β : Type} {I : Store → Prop} {f : α → SB β}
    (hf : ∀ {a : α} {st st' : Store} {b : β}, I st → f a st = some (b, st') →
      I st' ∧ Kept.Grows st st') :
    ∀ {l : List α} {st st' : Store} {bs : List β}, I st → l.mapM f st = some (bs, st') →
      I st' ∧ Kept.Grows st st'
  | [], st, st', bs, hI, h => by
    rw [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := sb_pure_eq_some.1 h
    exact ⟨hI, Kept.Grows.refl _⟩
  | a :: l, st, st', bs, hI, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, st1, h1, h2⟩ := sb_bind_eq_some.1 h
    obtain ⟨bs', st2, h3, h4⟩ := sb_bind_eq_some.1 h2
    obtain ⟨rfl, rfl⟩ := sb_pure_eq_some.1 h4
    obtain ⟨hI1, g1⟩ := hf hI h1
    obtain ⟨hI2, g2⟩ := sb_mapM_grows (I := I) (f := f) hf hI1 h3
    exact ⟨hI2, g1.trans g2⟩

/-! ## One entry, a blob's table, a blob (as `entH_spec`, `tabH_spec`, `blobH_spec`) -/

/-- **One entry interned grows the store.** -/
theorem entH_grows {anonH lzH : Handle} {st st' : Store} {tH : Array HVal} {tE : Array PVal}
    {en : PEnt} {v : HVal}
    (hwf : st.WF) (hin : InlineOK st anonH lzH) (hT : TRel st tH tE)
    (h : entH anonH lzH tH en st = some (v, st')) : Kept.Grows st st' := by
  cases en with
  | ns p s =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hp, _, ⟨hgp, rfl⟩, hs, st2, h2, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dp⟩ := getNH_rel hT hin hgp
    obtain ⟨w2, g2, ds⟩ := grows_internS hwf h2
    exact g2.trans (grows_mkNStr w2 (decodeN_ext g2.ext dp) ds h3).2.1
  | nn p i =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hp, _, ⟨hgp, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dp⟩ := getNH_rel hT hin hgp
    exact (grows_mkNNum hwf dp h3).2.1
  | ls u =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hu, _, ⟨hgu, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, du⟩ := getLH_rel hT hin hgu
    exact (grows_mkLSucc hwf du h3).2.1
  | lM u v =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hu, _, ⟨hgu, rfl⟩, hv, _, ⟨hgv, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, du⟩ := getLH_rel hT hin hgu
    obtain ⟨y, hy, dv⟩ := getLH_rel hT hin hgv
    exact (grows_mkLMax hwf du dv h3).2.1
  | lI u v =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hu, _, ⟨hgu, rfl⟩, hv, _, ⟨hgv, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, du⟩ := getLH_rel hT hin hgu
    obtain ⟨y, hy, dv⟩ := getLH_rel hT hin hgv
    exact (grows_mkLIMax hwf du dv h3).2.1
  | lp n =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hn', _, ⟨hgn, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dn⟩ := getNH_rel hT hin hgn
    exact (grows_mkLParam hwf dn h3).2.1
  | b i =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, lift_apply] at h
    obtain ⟨hn, st3, h3, rfl, rfl⟩ := h
    exact (grows_mkBVar hwf h3).2.1
  | f i ty =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨ht, _, ⟨hgt, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dt⟩ := getEH_rel hT hgt
    exact Kept.intern_grows (v := .e (.fvar i ht)) hwf (by simp only [KidsOK, dt, Option.isSome_some]) (mkFVar_ok h3).2
  | s u =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hu, _, ⟨hgu, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, du⟩ := getLH_rel hT hin hgu
    exact (grows_mkSort hwf du h3).2.1
  | c n us =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hn', _, ⟨hgn, rfl⟩, hus, _, ⟨hgus, rfl⟩, hl, st2, h2, hc, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dn⟩ := getNH_rel hT hin hgn
    obtain ⟨ls, hls, dls⟩ := mapM_getLH_rel hT hin hgus
    obtain ⟨w2, g2, d2⟩ := grows_internLs hwf dls h2
    exact g2.trans (grows_mkConst w2 (decodeN_ext g2.ext dn) d2 h3).2.1
  | a f a' =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hf, _, ⟨hgf, rfl⟩, ha, _, ⟨hga, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, df⟩ := getEH_rel hT hgf
    obtain ⟨y, hy, da⟩ := getEH_rel hT hga
    exact (grows_mkApp hwf df da h3).2.1
  | lam ty b =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨ht, _, ⟨hgt, rfl⟩, hb, _, ⟨hgb, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dt⟩ := getEH_rel hT hgt
    obtain ⟨y, hy, db⟩ := getEH_rel hT hgb
    exact (grows_mkLam hwf dt db h3).2.1
  | fa ty b =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨ht, _, ⟨hgt, rfl⟩, hb, _, ⟨hgb, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dt⟩ := getEH_rel hT hgt
    obtain ⟨y, hy, db⟩ := getEH_rel hT hgb
    exact (grows_mkForallE hwf dt db h3).2.1
  | le ty v b =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨ht, _, ⟨hgt, rfl⟩, hv, _, ⟨hgv, rfl⟩, hb, _, ⟨hgb, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dt⟩ := getEH_rel hT hgt
    obtain ⟨y, hy, dv⟩ := getEH_rel hT hgv
    obtain ⟨z, hz, db⟩ := getEH_rel hT hgb
    exact (grows_mkLetE hwf dt dv db h3).2.1
  | ln v =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, lift_apply] at h
    obtain ⟨hn, st3, h3, rfl, rfl⟩ := h
    exact (grows_mkNatLit hwf h3).2.1
  | lstr s =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, lift_apply] at h
    obtain ⟨hs, st2, h2, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨w2, g2, ds⟩ := grows_internS hwf h2
    exact g2.trans (grows_mkStrLit w2 ds h3).2.1
  | p sn i e =>
    simp only [entH, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hs, _, ⟨hgs, rfl⟩, he, _, ⟨hge, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, ds⟩ := getNH_rel hT hin hgs
    obtain ⟨y, hy, de⟩ := getEH_rel hT hge
    exact (grows_mkProj hwf ds de h3).2.1

/-- **The table of a blob's handles grows the store** (the table relation from `entH_spec`). -/
theorem tabH_grows {anonH lzH : Handle} :
    ∀ {es : List PEnt} {tH : Array HVal} {tE : Array PVal} {st st' : Store} {tH' : Array HVal},
      st.WF → InlineOK st anonH lzH → TRel st tH tE → tabH anonH lzH tH es st = some (tH', st') →
      Kept.Grows st st'
  | [], tH, tE, st, st', tH', hwf, _, hT, h => by
    rw [tabH] at h
    obtain ⟨rfl, rfl⟩ := sb_pure_eq_some.1 h
    exact Kept.Grows.refl _
  | en :: es, tH, tE, st, st', tH', hwf, hin, hT, h => by
    rw [tabH] at h
    obtain ⟨v, st1, h1, h2⟩ := sb_bind_eq_some.1 h
    obtain ⟨w1, x1, w, hw, hv⟩ := entH_spec hwf hin hT h1
    exact (entH_grows hwf hin hT h1).trans
      (tabH_grows w1 (hin.ext x1) (trel_push (trel_ext x1 hT) hv) h2)

/-- **A blob interned grows the store.** -/
theorem blobH_grows {anonH lzH : Handle} {st st' : Store} {bl : PBlob} {h : Handle}
    (hwf : st.WF) (hin : InlineOK st anonH lzH) (hb : blobH anonH lzH bl st = some (h, st')) :
    Kept.Grows st st' := by
  unfold blobH at hb
  obtain ⟨tH, st1, h1, h2⟩ := sb_bind_eq_some.1 hb
  obtain ⟨-, rfl⟩ := need_eq_some.1 h2
  exact tabH_grows hwf hin (trel_empty st) h1

/-- `blobH_grows` in the form of `sb_mapM_grows`'s invariant (`WF` and the two inline handles). -/
theorem blobH_growsI {anonH lzH : Handle} {st st' : Store} {bl : PBlob} {h : Handle}
    (hI : st.WF ∧ InlineOK st anonH lzH) (hb : blobH anonH lzH bl st = some (h, st')) :
    (st'.WF ∧ InlineOK st' anonH lzH) ∧ Kept.Grows st st' :=
  ⟨(blobH_specI hI hb).1, blobH_grows hI.1 hI.2 hb⟩

/-! ## One operation (as `opH_specI`) -/

/-- **One operation interned grows the store** (in the form `sb_mapM_grows` takes). -/
theorem opH_growsI {anonH lzH : Handle} {o : POp} {st st' : Store} {r : OpH}
    (hI : st.WF ∧ InlineOK st anonH lzH) (hr : opH anonH lzH o st = some (r, st')) :
    (st'.WF ∧ InlineOK st' anonH lzH) ∧ Kept.Grows st st' := by
  unfold opH at hr
  obtain ⟨u, st0, h0, hr1⟩ := sb_bind_eq_some.1 hr
  obtain ⟨-, rfl⟩ := need_eq_some.1 h0
  obtain ⟨pin, st1, h1, hr2⟩ := sb_bind_eq_some.1 hr1
  obtain ⟨proofs, st2, h2, hr3⟩ := sb_bind_eq_some.1 hr2
  obtain ⟨tps, st3, h3, hr4⟩ := sb_bind_eq_some.1 hr3
  obtain ⟨rfl, rfl⟩ := sb_pure_eq_some.1 hr4
  obtain ⟨hI1, g1⟩ := blobH_growsI hI h1
  obtain ⟨hI2, g2⟩ := sb_mapM_grows (I := fun s => s.WF ∧ InlineOK s anonH lzH)
    (f := blobH anonH lzH) (fun hI' hb' => blobH_growsI hI' hb') hI1 h2
  obtain ⟨hI3, g3⟩ := sb_mapM_grows (I := fun s => s.WF ∧ InlineOK s anonH lzH)
    (by
      intro sb s1 s2 r1 hI1 hr1
      obtain ⟨str, bl⟩ := sb
      simp only [sb_bind_eq_some, sb_pure_eq_some, need_eq_some, nameH, lift_apply] at hr1
      obtain ⟨n, _, ⟨hn, rfl⟩, hnh, s3, h5, hb, s4, h6, rfl, rfl⟩ := hr1
      obtain ⟨w5, g5, -⟩ := grows_encodeN hI1.1 h5
      obtain ⟨hI6, g6⟩ := blobH_growsI ⟨w5, hI1.2.ext g5.ext⟩ h6
      exact ⟨hI6, g5.trans g6⟩)
    hI2 h3
  exact ⟨hI3, g1.trans (g2.trans g3)⟩

end PinsG

open PinsG in
/-- One variant interned only grows the store. -/
theorem setH_grows {anonH lzH : Handle} {st st' : Store} {d : PDump} {p : PinSetH}
    (hwf : st.WF) (hin : InlineOK st anonH lzH) (hs : setH anonH lzH d st = some (p, st')) :
    Kept.Grows st st' := by
  unfold setH at hs
  obtain ⟨tc, st1, h1, hs1⟩ := sb_bind_eq_some.1 hs
  obtain ⟨hops, st2, h2, hs2⟩ := sb_bind_eq_some.1 hs1
  obtain ⟨sel, st3, h3, hs3⟩ := sb_bind_eq_some.1 hs2
  obtain ⟨-, rfl⟩ := need_eq_some.1 h3
  obtain ⟨rfl, rfl⟩ := sb_pure_eq_some.1 hs3
  rw [lift_apply] at h1
  obtain ⟨w1, g1, -⟩ := grows_internS hwf h1
  obtain ⟨-, g2⟩ := sb_mapM_grows (I := fun s => s.WF ∧ InlineOK s anonH lzH)
    (f := opH anonH lzH) (fun hI hb => opH_growsI hI hb) ⟨w1, hin.ext g1.ext⟩ h2
  exact g1.trans g2

/-- **Every successful `pnVariant` only grows the store.** -/
theorem pnVariant_grows {anonH lzH k : Nat} {st st' : Store} {ps ps' : PinSt} {r : Option PinSetH}
    (hwf : st.WF) (hin : InlineOK st anonH lzH)
    (h : pnVariant anonH lzH k st ps = .ok (r, st', ps')) : Kept.Grows st st' := by
  unfold pnVariant at h
  split at h
  ·
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    exact Kept.Grows.refl _
  · split at h
    · split at h
      ·
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact Kept.Grows.refl _
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            ·
              next p0 st0 hset =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl, -⟩ := h
              exact setH_grows hwf hin hset
    ·
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact Kept.Grows.refl _

end ConLecheX86.Link
