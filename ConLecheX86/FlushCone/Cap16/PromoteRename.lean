import ConLecheX86.FlushCone.Cap16.CapPromote
import ConLecheX86.M1.CapPromoteStmt

namespace ConLecheX86.Model.Cap16

open ConLeche ConLecheX86.Model

def Agree (st st' : Store) (rho : Handle → Handle) (hs : List Handle) : Prop :=
  ∀ h ∈ hs, ConLecheX86.Cap16.denoteAgree st st' h (rho h)

namespace Agree

variable {st st' : Store} {rho : Handle → Handle} {hs ks : List Handle}

theorem mono (A : Agree st st' rho hs) (h : ∀ x ∈ ks, x ∈ hs) : Agree st st' rho ks :=
  fun x hx => A x (h x hx)

theorem left (A : Agree st st' rho (hs ++ ks)) : Agree st st' rho hs :=
  fun x hx => A x (List.mem_append_left ks hx)

theorem right (A : Agree st st' rho (hs ++ ks)) : Agree st st' rho ks :=
  fun x hx => A x (List.mem_append_right hs hx)

theorem decodeE {a : Handle} (A : ConLecheX86.Cap16.denoteAgree st st' a (rho a)) :
    st'.decodeE (rho a) = st.decodeE a := A.1

theorem decodeL {a : Handle} (A : ConLecheX86.Cap16.denoteAgree st st' a (rho a)) :
    st'.decodeL (rho a) = st.decodeL a := A.2.1

theorem decodeN {a : Handle} (A : ConLecheX86.Cap16.denoteAgree st st' a (rho a)) :
    st'.decodeN (rho a) = st.decodeN a := A.2.2.2.1

end Agree

/-! ## The lists -/

theorem mapM_map_congr {α β : Type} {f g : α → Option β} {rho : α → α} :
    ∀ (hs : List α), (∀ h ∈ hs, g (rho h) = f h) → (hs.map rho).mapM g = hs.mapM f
  | [], _ => rfl
  | a :: as, h => by
    have ha : g (rho a) = f a := h a (List.mem_cons_self ..)
    have has : (as.map rho).mapM g = as.mapM f :=
      mapM_map_congr as (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp [List.mapM_cons, ha, has]

theorem decNs_map (st st' : Store) (rho : Handle → Handle) (hs : List Handle)
    (A : Agree st st' rho hs) : st'.decNs (hs.map rho) = st.decNs hs :=
  mapM_map_congr hs (fun x hx => Agree.decodeN (A x hx))

theorem decLs_map (st st' : Store) (rho : Handle → Handle) (hs : List Handle)
    (A : Agree st st' rho hs) : st'.decLs (hs.map rho) = st.decLs hs :=
  mapM_map_congr hs (fun x hx => Agree.decodeL (A x hx))

theorem decEs_map (st st' : Store) (rho : Handle → Handle) (hs : List Handle)
    (A : Agree st st' rho hs) : st'.decEs (hs.map rho) = st.decEs hs :=
  mapM_map_congr hs (fun x hx => Agree.decodeE (A x hx))

/-! ## The records -/

theorem decCV_map (st st' : Store) (rho : Handle → Handle) (v : CValH)
    (A : Agree st st' rho (CValH.hs v)) : st'.decCV (CValH.mapH rho v) = st.decCV v := by
  have hname := Agree.decodeN (A v.name (by simp [CValH.hs]))
  have htype := Agree.decodeE (A v.type (by simp [CValH.hs]))
  have hlps : st'.decNs (v.lps.map rho) = st.decNs v.lps :=
    decNs_map st st' rho v.lps (A.mono (fun x hx => by simp [CValH.hs, hx]))
  simp [Store.decCV, CValH.mapH, hname, htype, hlps]

theorem decFire_map (st st' : Store) (rho : Handle → Handle) (fi : RecRuleFireH)
    (A : Agree st st' rho (RecRuleFireH.hs fi)) : st'.decFire (RecRuleFireH.mapH rho fi) = st.decFire fi := by
  cases fi with
  | plain => rfl
  | nested lvls pins =>
    have hl := decLs_map st st' rho lvls (A.mono (fun x hx => by simp [RecRuleFireH.hs, hx]))
    have hp := decEs_map st st' rho pins (A.mono (fun x hx => by simp [RecRuleFireH.hs, hx]))
    simp [Store.decFire, RecRuleFireH.mapH, hl, hp]
  | levels lvls =>
    have hl := decLs_map st st' rho lvls (A.mono (fun x hx => by simp [RecRuleFireH.hs, hx]))
    simp [Store.decFire, RecRuleFireH.mapH, hl]

theorem decRule_map (st st' : Store) (rho : Handle → Handle) (r : RecRuleH)
    (A : Agree st st' rho (RecRuleH.hs r)) : st'.decRule (RecRuleH.mapH rho r) = st.decRule r := by
  have hctor := Agree.decodeN (A r.ctor (by simp [RecRuleH.hs]))
  have hrhs := Agree.decodeE (A r.rhs (by simp [RecRuleH.hs]))
  have hfire := decFire_map st st' rho r.fire (A.mono (fun x hx => by simp [RecRuleH.hs, hx]))
  simp [Store.decRule, RecRuleH.mapH, hctor, hrhs, hfire]

theorem decCaps_map (st st' : Store) (rho : Handle → Handle) (c : IndCapsH)
    (A : Agree st st' rho (IndCapsH.hs c)) : st'.decCaps (IndCapsH.mapH rho c) = st.decCaps c := by
  have hall := decNs_map st st' rho c.all (A.left)
  have hctors := decNs_map st st' rho c.ctors (A.right)
  simp [Store.decCaps, IndCapsH.mapH, hall, hctors]

theorem decPT_map (st st' : Store) (rho : Handle → Handle) (t : ProjTableH)
    (A : Agree st st' rho (ProjTableH.hs t)) : st'.decPT (ProjTableH.mapH rho t) = st.decPT t := by
  have hsn := Agree.decodeN (A t.structName (by simp [ProjTableH.hs]))
  have hctor := Agree.decodeN (A t.ctor (by simp [ProjTableH.hs]))
  have hlp : st'.decNs (t.levelParams.map rho) = st.decNs t.levelParams :=
    decNs_map st st' rho t.levelParams (A.mono (fun x hx => by simp [ProjTableH.hs, hx]))
  have hbod : (t.bodies.toList.map rho).mapM st'.decodeE = t.bodies.toList.mapM st.decodeE :=
    mapM_map_congr t.bodies.toList
      (fun x hx => Agree.decodeE (A x (by simp [ProjTableH.hs, hx])))
  simp [Store.decPT, ProjTableH.mapH, Array.toList_map, hsn, hctor, hlp, hbod]

theorem decCI_map (st st' : Store) (rho : Handle → Handle) (c : CInfoH)
    (A : Agree st st' rho (CInfoH.hs c)) : st'.decCI (CInfoH.mapH rho c) = st.decCI c := by
  cases c with
  | axiomInfo v =>
    simp [Store.decCI, CInfoH.mapH, decCV_map st st' rho v (by simpa [CInfoH.hs] using A)]
  | thmInfo v =>
    simp [Store.decCI, CInfoH.mapH, decCV_map st st' rho v (by simpa [CInfoH.hs] using A)]
  | defnInfo v value hint =>
    have hv := decCV_map st st' rho v (A.mono (fun x hx => by simp [CInfoH.hs, hx]))
    have hx := Agree.decodeE (A value (by simp [CInfoH.hs]))
    simp [Store.decCI, CInfoH.mapH, hv, hx]
  | indInfo v caps =>
    have hv := decCV_map st st' rho v (A.left)
    have hc := decCaps_map st st' rho caps (A.right)
    simp [Store.decCI, CInfoH.mapH, hv, hc]
  | ctorInfo v nP nF induct =>
    have hv := decCV_map st st' rho v (A.mono (fun x hx => by simp [CInfoH.hs, hx]))
    have hi := Agree.decodeN (A induct (by simp [CInfoH.hs]))
    simp [Store.decCI, CInfoH.mapH, hv, hi]
  | recInfo v mI rP isK rules =>
    have hv := decCV_map st st' rho v (A.left)
    have hr : (rules.map (RecRuleH.mapH rho)).mapM st'.decRule = rules.mapM st.decRule :=
      mapM_map_congr rules (fun r hr => decRule_map st st' rho r
        (fun x hx => A x (by
          simp only [CInfoH.hs, List.mem_append]
          exact Or.inr (List.mem_flatMap.mpr ⟨r, hr, hx⟩))))
    simp [Store.decCI, CInfoH.mapH, hv, hr]

/-! ## The fields the renaming touches are the fields the contract speaks of -/

theorem cvalHandles_map (rho : Handle → Handle) (v : CValH) :
    CValH.hs (CValH.mapH rho v) = (CValH.hs v).map rho := by
  simp [CValH.hs, CValH.mapH]

theorem fireHandles_map (rho : Handle → Handle) (fi : RecRuleFireH) :
    RecRuleFireH.hs (RecRuleFireH.mapH rho fi) = (RecRuleFireH.hs fi).map rho := by
  cases fi <;> simp [RecRuleFireH.hs, RecRuleFireH.mapH]

theorem ruleHandles_map (rho : Handle → Handle) (r : RecRuleH) :
    RecRuleH.hs (RecRuleH.mapH rho r) = (RecRuleH.hs r).map rho := by
  simp [RecRuleH.hs, RecRuleH.mapH, fireHandles_map]

theorem capsHandles_map (rho : Handle → Handle) (c : IndCapsH) :
    IndCapsH.hs (IndCapsH.mapH rho c) = (IndCapsH.hs c).map rho := by
  simp [IndCapsH.hs, IndCapsH.mapH]

theorem projHandles_map (rho : Handle → Handle) (t : ProjTableH) :
    ProjTableH.hs (ProjTableH.mapH rho t) = (ProjTableH.hs t).map rho := by
  simp [ProjTableH.hs, ProjTableH.mapH, Array.toList_map]

theorem ruleListHandles_map (rho : Handle → Handle) :
    ∀ rs : List RecRuleH,
      (rs.map (RecRuleH.mapH rho)).flatMap RecRuleH.hs = (rs.flatMap RecRuleH.hs).map rho
  | [] => rfl
  | r :: rs => by
    simp [List.flatMap_cons, ruleHandles_map, List.map_append, ruleListHandles_map rho rs]

theorem cinfoHandles_map (rho : Handle → Handle) (c : CInfoH) :
    CInfoH.hs (CInfoH.mapH rho c) = (CInfoH.hs c).map rho := by
  cases c with
  | axiomInfo v => simp [CInfoH.hs, CInfoH.mapH, cvalHandles_map]
  | thmInfo v => simp [CInfoH.hs, CInfoH.mapH, cvalHandles_map]
  | defnInfo v value hint => simp [CInfoH.hs, CInfoH.mapH, cvalHandles_map]
  | indInfo v caps => simp [CInfoH.hs, CInfoH.mapH, cvalHandles_map, capsHandles_map]
  | ctorInfo v nP nF induct => simp [CInfoH.hs, CInfoH.mapH, cvalHandles_map]
  | recInfo v mI rP isK rules =>
    simp [CInfoH.hs, CInfoH.mapH, cvalHandles_map, ruleListHandles_map]

/-! ## The identity renaming changes no record -/

/-! ## The contract from the per-root facts -/

theorem spec_of_denote (b promoTop promoLimit : Handle) (st st' : Store) (cs : List CInfoH)
    (ts : List ProjTableH) (rho : Handle → Handle)
    (hnodes : NodesAgree st st' promoTop) (hgrows : promoTop ≤ st'.top)
    (hwf : st'.WF) (htop : st'.top ≤ promoLimit)
    (hag : ∀ c ∈ cs, Agree st st' rho (CInfoH.hs c))
    (hagt : ∀ t ∈ ts, Agree st st' rho (ProjTableH.hs t))
    (hlow : ∀ c ∈ cs, ∀ h ∈ CInfoH.hs c, rho h < st'.top)
    (hlowt : ∀ t ∈ ts, ∀ h ∈ ProjTableH.hs t, rho h < st'.top) :
    Spec b promoTop promoLimit st cs ts st' (cs.map (CInfoH.mapH rho)) (ts.map (ProjTableH.mapH rho)) where
  low := hnodes
  wf := hwf
  grows := hgrows
  top_le := htop
  decodes_c := by
    simp only [List.map_map]
    refine List.map_congr_left (fun c hc => ?_)
    exact decCI_map st st' rho c (hag c hc)
  decodes_t := by
    simp only [List.map_map]
    refine List.map_congr_left (fun t ht => ?_)
    exact decPT_map st st' rho t (hagt t ht)
  persistent_c := by
    intro c' hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    intro h hh
    rw [cinfoHandles_map] at hh
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hh
    exact hlow c hc x hx
  persistent_t := by
    intro t' ht'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
    intro h hh
    rw [projHandles_map] at hh
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hh
    exact hlowt t ht x hx

theorem denoteAgree_low {st st' : Store} {P : Handle} (hwf : st.WF) (hag : NodesAgree st st' P)
    {x : Handle} (h : x < P) : ConLecheX86.Cap16.denoteAgree st st' x x :=
  ⟨decodeE_below hwf hag h, decodeL_below hwf hag h, decodeLs_below hwf hag h,
    decodeN_below hwf hag h, decodeS_below hag h, decodeB_below hag h⟩

/-! ## The root predicate, named in the theorem -/

def promoteRoots (cs : List CInfoH) (ts : List ProjTableH) (h : Handle) : Prop :=
  (∃ c ∈ cs, h ∈ CInfoH.hs c) ∨ (∃ t ∈ ts, h ∈ ProjTableH.hs t)

end ConLecheX86.Model.Cap16
