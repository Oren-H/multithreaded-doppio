import ConLecheX86.Prove.Kept.ModelRel

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store
open ConLecheX86.Model.FormSets (look put look_put)

namespace ConLecheX86.Prove.Kept

/-! ## Helpers (local; no definition of another module is unfolded by name) -/

/-- The pairs `(e, f)` that `xslot` keeps, with their record slot. -/
private theorem mx_xslot_cases {e : Bool} {f k : Nat} (hk : XImg.xslot e f = some k) :
    (e = false ∧ f = 0 ∧ k = 0) ∨ (e = false ∧ f = 1 ∧ k = 1) ∨ (e = true ∧ f = 0 ∧ k = 3) ∨
      (e = true ∧ f = 2 ∧ k = 2) ∨ (e = true ∧ f = 3 ∧ k = 4) ∨ (e = true ∧ f = 1 ∧ k = 5) := by
  delta XImg.xslot at hk
  cases e <;> simp only [Bool.false_eq_true, ↓reduceIte] at hk
  · split at hk
    next h1 => cases hk; exact Or.inl ⟨rfl, h1, rfl⟩
    next =>
      split at hk
      next h2 => cases hk; exact Or.inr (Or.inl ⟨rfl, h2, rfl⟩)
      next => cases hk
  · split at hk
    next h1 => cases hk; exact Or.inr (Or.inr (Or.inl ⟨rfl, h1, rfl⟩))
    next =>
      split at hk
      next h2 => cases hk; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h2, rfl⟩)))
      next =>
        split at hk
        next h3 => cases hk; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h3, rfl⟩))))
        next =>
          split at hk
          next h4 => cases hk; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h4, rfl⟩))))
          next => cases hk

theorem xslot_sid {e : Bool} {f k : Nat} (hk : XImg.xslot e f = some k) : (slotOfF f).sid e = k := by
  rcases mx_xslot_cases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl

private def mx_mk (a : Nat → Nat) : XRec :=
  ⟨dec32 (a 0), dec32 (a 1), dec32 (a 2), dec32 (a 3), dec32 (a 4), dec32 (a 5), dec32 (a 6), a 7⟩

private theorem mx_recOf (t : XImg) (x : Nat) : t.recOf x = mx_mk (t.recAt x) := rfl

private theorem mx_empty : ({} : XRec) = mx_mk (fun _ => 0) := rfl

private theorem mx_mk_congr {a b : Nat → Nat} (h : ∀ k, k < 8 → a k = b k) : mx_mk a = mx_mk b := by
  unfold mx_mk
  rw [h 0 (by lia), h 1 (by lia), h 2 (by lia), h 3 (by lia), h 4 (by lia), h 5 (by lia),
    h 6 (by lia), h 7 (by lia)]

private theorem mx_cX : cXrec = 2 ^ 29 := rfl

private theorem mx_decv {v : Nat} (hv0 : v ≠ 0) : dec32 v = some v := by
  rw [dec32_def, ite_eq_right hv0]

private theorem mx_one {s : RState} {t : XImg} (hr : XRel s t) {h k : Nat} (hh : h < 2 ^ 32) (sel : XRec → Option Nat) (hsel : ∀ a, sel (mx_mk a) = dec32 (a k)) :
    dec32 (t.one k h) = s.xrec[h]?.bind sel := by
  rw [hr.map h hh]
  unfold XImg.one
  cases t.find h with
  | none => rfl
  | some i =>
    show _ = sel (t.recOf (hi32 (t.slot i)))
    rw [mx_recOf, hsel]

private theorem mx_form {v : Nat} (hv0 : v ≠ 0) : ({ whnfP := some v } : XRec) = mx_mk (fun k => if k = 0 then v else 0) := by
  show _ = (⟨dec32 v, _, _, _, _, _, _, _⟩ : XRec)
  rw [mx_decv hv0]; rfl

private theorem mx_two {s : RState} {t : XImg} (hr : XRel s t) {h k : Nat} (sel : XRec → Option Nat) (hsel : ∀ a, sel (mx_mk a) = dec32 (a k)) :
    dec32 (t.two false k h) = (look s.xrec2 h).bind fun v => sel { whnfP := some v } := by
  rw [← hr.two]
  show dec32 (if k = 0 then (look t.m2 h).getD 0 else 0) = _
  cases hl : look t.m2 h with
  | none => show dec32 (if k = 0 then 0 else 0) = none; rw [ite_self]; rfl
  | some v => show dec32 (if k = 0 then v else 0) = sel _; rw [mx_form (hr.twoNe h v hl), hsel]

private theorem mx_or (a b : Nat) : dec32 (if a ≠ 0 then a else b) = (dec32 a).or (dec32 b) := by
  by_cases h : a = 0
  · rw [ite_eq_right (fun h' => h' h), h]; rfl
  · rw [ite_eq_left h, mx_decv h]; rfl

private theorem mx_get {s : RState} {t : XImg} (hr : XRel s t) {f h k : Nat} (hh : h < 2 ^ 32)
    (hk : XImg.xslot true f = some k) (sel : XRec → Option Nat) (hsel : ∀ a, sel (mx_mk a) = dec32 (a k))
    (hgu : s.getU true (slotOfF f) h = s.xrec[h]?.bind sel) : dec32 (t.get true f h) = s.getU true (slotOfF f) h := by
  rw [hgu, ← mx_one hr hh sel hsel]
  unfold XImg.get; rw [hk]
  show dec32 (if t.one k h ≠ 0 then t.one k h else 0) = _
  rw [mx_or]; exact Option.or_none

private theorem mx_getP {s : RState} {t : XImg} (hr : XRel s t) {f h k : Nat} (hh : h < 2 ^ 32)
    (hk : XImg.xslot false f = some k) (sel : XRec → Option Nat) (hsel : ∀ a, sel (mx_mk a) = dec32 (a k))
    (hgu : s.getU false (slotOfF f) h = s.xGet h sel) : dec32 (t.get false f h) = s.getU false (slotOfF f) h := by
  rw [hgu]
  unfold XImg.get RState.xGet; rw [hk, ← mx_one hr hh sel hsel, ← mx_two hr sel hsel]
  exact mx_or _ _

private theorem mx_put2 {s : RState} {t : XImg} (hr : XRel s t) {h v : Nat} (hv0 : v ≠ 0) (hv : v < 2 ^ 32) {g : XRec → XRec}
    (hg : ∀ a, g (mx_mk a) = mx_mk (fun k' => if k' = 0 then v else a k')) :
    XRel (s.xPut2 h g) { t with m2 := ConLecheX86.F2.Prove.Kept.SecondX.takeIs t.off2 t.m2 h (BitVec.ofNat 32 v) } := by
  have hw : (g {}).whnfP = some v := by rw [mx_empty, hg]; exact mx_decv hv0
  have e : s.xPut2 h g = if s.x2Off = true then s else { s with xrec2 := put s.xrec2 h v } := by unfold RState.xPut2; rw [hw]
  rw [e]
  by_cases hoff : t.off2 = true
  · rw [ite_eq_left (hr.off.symm.trans hoff), ConLecheX86.F2.Prove.Kept.SecondX.takeIs_off hoff]; exact hr
  rw [ite_eq_right (by rw [← hr.off]; exact hoff), ConLecheX86.F2.Prove.Kept.SecondX.takeIs_on (Bool.eq_false_iff.mpr hoff), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  refine ⟨⟨hr.ok.1, hr.ok.2, hr.ok.3, hr.ok.4, hr.ok.5, hr.ok.6, hr.ok.7, hr.ok.8, hr.ok.9, hr.ok.10, hr.ok.11, hr.ok.12, hr.ok.13, hr.ok.14, hr.ok.15⟩, ⟨hr.inv.nodup, hr.inv.path, hr.inv.rdist⟩,
    hr.lg, hr.limit, hr.top, hr.rlim, hr.size, fun h' hh => (hr.map h' hh).trans ?_, fun h' hh => hr.big h' hh, ?_, fun h' w hl => ?_, hr.off⟩
  · have hf : XImg.find { t with m2 := put t.m2 h v } h' = t.find h' := XImg.find_congr (show XImg.slots { t with m2 := put t.m2 h v } = t.slots from rfl) rfl rfl h'
    rw [hf]; rfl
  · show put t.m2 h v = put s.xrec2 h v; rw [hr.two]
  · rcases look_put hl with ⟨-, rfl⟩ | h1
    · exact hv0
    · exact hr.twoNe h' w h1

/-- **`kr_x_put` is the model's `xPut`** for an update `g` that sets record slot `k` to `v`. -/
private theorem mx_putK {s : RState} {t : XImg} (hr : XRel s t) {k h v : Nat} (hh : h < 2 ^ 32) (h0 : h ≠ 0) (hk : k < 8)
    (hv : v < 2 ^ 32) {g : XRec → XRec} (hg : ∀ a, g (mx_mk a) = mx_mk (fun k' => if k' = k then v else a k')) :
    XRel (s.xPut h g) (t.putK k h v) := by
  have hok := hr.ok
  have hinv := hr.inv
  have hrl := hok.rlen
  have htl := hok.top_le
  have hrc := hok.rlim_le
  rw [mx_cX] at hrc
  have hvm : v % 2 ^ 32 = v := Nat.mod_eq_of_lt hv
  have hokT := XOK.putK hok k h v hh h0
  have hinvT := XInv.putK hok hinv k h v hh
  by_cases hz : t.slot (t.stop h) = 0#64
  · have hfh : t.find h = none := XImg.find_none_of_stop hz
    have hsh : s.xrec[h]? = none := by rw [hr.map h hh, hfh]; rfl
    rw [M.xPut_none hsh]
    have htop0 := hr.top
    by_cases hc : t.count < t.limit ∧ t.top < t.rlim
    · have hc' : s.xrec.size < 2 ^ s.xLog / 2 ∧ s.xrec.size + 1 < s.xRecLim := by
        rw [hr.size, ← hr.limit, ← hr.rlim]; lia
      rw [ite_eq_left hc']
      have htop : t.top < 2 ^ 30 := by have := hc.2; lia
      have hjl : t.stop h < t.slots.length := by rw [hok.len]; exact XImg.stop_lt t h
      have hP := XImg.putK_eq_new (k := k) (v := v) t hz hc
      have hlT : (t.putK k h v).lg = t.lg := by rw [hP]
      have hcT : (t.putK k h v).count = t.count + 1 := by rw [hP]
      have htT : (t.putK k h v).top = t.top + 1 := by rw [hP]
      have hmT : (t.putK k h v).limit = t.limit := by rw [hP]
      have hqT : (t.putK k h v).rlim = t.rlim := by rw [hP]
      have hslT : ∀ i, (t.putK k h v).slot i =
          if i = t.stop h then BitVec.ofNat 64 (h + 2 ^ 32 * t.top) else t.slot i := by
        intro i; rw [hP]; exact XImg.slot_set t _ _ i hjl
      have h2T : (t.putK k h v).m2 = t.m2 := by rw [hP]
      have hoT : (t.putK k h v).off2 = t.off2 := by rw [hP]
      have hrT : (t.putK k h v).recs =
          XImg.setRec ((((t.recs.set (4 * t.top) 0#64).set (4 * t.top + 1) 0#64).set (4 * t.top + 2) 0#64).set
            (4 * t.top + 3) 0#64) t.top k v := by rw [hP]
      have hwl := XImg.lo32_new h t.top hh (by lia)
      have hwh := XImg.hi32_new h t.top hh (by lia)
      have hw0 := XImg.new_ne h t.top hh hok.top_pos htop
      generalize t.putK k h v = T at hokT hinvT hlT hcT htT hmT hqT hslT h2T hoT hrT ⊢
      have hnT : T.n = t.n := XImg.n_congr hlT
      have hrecT := XImg.recAt_new hrT (by lia) (by lia)
      have hsize : (s.xrec.insert h (g {})).size = s.xrec.size + 1 := by
        rw [Std.HashMap.size_insert, ite_eq_right]
        rw [Std.HashMap.mem_iff_isSome_getElem?, hsh]; simp
      refine ⟨hokT, hinvT, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [h2T]; exact hr.two, by rw [h2T]; exact hr.twoNe, hoT.trans hr.off⟩
      · rw [hlT]; exact hr.lg
      · rw [hmT]; exact hr.limit
      · rw [htT, hcT, hr.top]
      · rw [hqT]; exact hr.rlim
      · show (s.xrec.insert h (g {})).size = T.count
        rw [hsize, hcT, hr.size]
      · intro h' hh'
        show (s.xrec.insert h (g {}))[h']? = _
        rw [Std.HashMap.getElem?_insert]
        by_cases hhh : h' = h
        · rw [ite_eq_left (by rw [hhh]; exact beq_self_eq_true h), hhh]
          have hfT : T.find h = some (t.stop h) := by
            rw [hinvT.find_iff, hslT, ite_eq_left rfl, hnT]
            exact ⟨XImg.stop_lt t h, hw0, hwl⟩
          rw [hfT]
          show some (g {}) = some (T.recOf (hi32 (T.slot (t.stop h))))
          rw [hslT, ite_eq_left rfl, hwh, mx_empty, hg, mx_recOf]
          congr 1
          apply mx_mk_congr
          intro k' hk'
          rw [hrecT t.top k' (by lia) (Nat.le_refl _)]
          by_cases h2 : k' = k <;> simp [h2, hvm]
        · rw [ite_eq_right (by rw [beq_iff_eq]; exact fun he => hhh he.symm), hr.map h' hh']
          cases hf' : t.find h' with
          | none =>
            have hfT : T.find h' = none := by
              apply hinvT.find_none
              intro i hi hs
              rw [hnT] at hi
              rw [hslT] at hs ⊢
              by_cases hi0 : i = t.stop h
              · rw [ite_eq_left hi0, hwl]; exact fun he => hhh he.symm
              · rw [ite_eq_right hi0] at hs ⊢
                intro hl
                have := (hinv.find_iff).mpr ⟨hi, hs, hl⟩
                rw [hf'] at this; cases this
            rw [hfT]; rfl
          | some i =>
            obtain ⟨hi, hs, hl⟩ := XImg.find_spec hf'
            have hi0 : i ≠ t.stop h := by intro he; rw [he] at hs; exact hs hz
            have hsT : T.slot i = t.slot i := by rw [hslT, ite_eq_right hi0]
            have hfT : T.find h' = some i := by
              rw [hinvT.find_iff, hsT, hnT]; exact ⟨hi, hs, hl⟩
            have hx' := hok.idx i hi hs
            have hne : hi32 (t.slot i) ≠ t.top := by lia
            rw [hfT]
            show some (t.recOf (hi32 (t.slot i))) = some (T.recOf (hi32 (T.slot i)))
            rw [hsT, mx_recOf, mx_recOf]
            congr 1
            apply mx_mk_congr
            intro k' hk'
            rw [hrecT (hi32 (t.slot i)) k' (by lia) (by lia), ite_eq_right (fun hc => hne hc.1), ite_eq_right hne]
      · intro h' hh'
        show (s.xrec.insert h (g {}))[h']? = none
        rw [Std.HashMap.getElem?_insert, ite_eq_right (by rw [beq_iff_eq]; lia)]
        exact hr.big h' hh'
    · have hc' : ¬ (s.xrec.size < 2 ^ s.xLog / 2 ∧ s.xrec.size + 1 < s.xRecLim) := by
        rw [hr.size, ← hr.limit, ← hr.rlim]; lia
      rw [ite_eq_right hc', XImg.putK_eq_full t hz hc]
      exact hr
  · have hf0 : t.find h = some (t.stop h) := hinv.find_of_stop hok hz
    have hsp0 := XImg.find_spec hf0
    have hx0 : hi32 (t.slot (t.stop h)) < t.top := hok.idx _ (XImg.stop_lt t h) hz
    have hsh : s.xrec[h]? = some (t.recOf (hi32 (t.slot (t.stop h)))) := by rw [hr.map h hh, hf0]; rfl
    rw [M.xPut_some hsh]
    have hP := XImg.putK_eq_hit (k := k) (v := v) t hz
    have hsT : (t.putK k h v).slots = t.slots := by rw [hP]
    have hlT : (t.putK k h v).lg = t.lg := by rw [hP]
    have hcT : (t.putK k h v).count = t.count := by rw [hP]
    have htT : (t.putK k h v).top = t.top := by rw [hP]
    have hmT : (t.putK k h v).limit = t.limit := by rw [hP]
    have hqT : (t.putK k h v).rlim = t.rlim := by rw [hP]
    have h2T : (t.putK k h v).m2 = t.m2 := by rw [hP]
    have hoT : (t.putK k h v).off2 = t.off2 := by rw [hP]
    have hrT : (t.putK k h v).recs = XImg.setRec t.recs (hi32 (t.slot (t.stop h))) k v := by rw [hP]
    have hhT : XImg.ord (t.putK k h v) = t.ord := by rw [hP]
    generalize t.putK k h v = T at hokT hinvT hsT hlT hcT htT hmT hqT h2T hoT hrT hhT ⊢
    have hfT : ∀ x, T.find x = t.find x := XImg.find_congr hsT hlT hhT
    have hrecT := XImg.recAt_setRec hrT (by lia) (by lia)
    have hsize : (s.xrec.insert h (g (t.recOf (hi32 (t.slot (t.stop h)))))).size = s.xrec.size := by
      rw [Std.HashMap.size_insert, ite_eq_left]
      rw [Std.HashMap.mem_iff_isSome_getElem?, hsh]; rfl
    refine ⟨hokT, hinvT, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [h2T]; exact hr.two, by rw [h2T]; exact hr.twoNe, hoT.trans hr.off⟩
    · rw [hlT]; exact hr.lg
    · rw [hmT]; exact hr.limit
    · rw [htT, hcT, hr.top]
    · rw [hqT]; exact hr.rlim
    · show (s.xrec.insert h (g (t.recOf (hi32 (t.slot (t.stop h)))))).size = T.count
      rw [hsize, hcT, hr.size]
    · intro h' hh'
      show (s.xrec.insert h (g (t.recOf (hi32 (t.slot (t.stop h))))))[h']? = _
      rw [Std.HashMap.getElem?_insert, hfT]
      by_cases hhh : h' = h
      · rw [ite_eq_left (by rw [hhh]; exact beq_self_eq_true h), hhh, hf0]
        show some _ = some (T.recOf (hi32 (T.slot (t.stop h))))
        rw [XImg.slot_congr hsT, mx_recOf, mx_recOf, hg]
        congr 1
        apply mx_mk_congr
        intro k' hk'
        rw [hrecT _ k' (by lia)]
        by_cases h2 : k' = k <;> simp [h2, hvm]
      · rw [ite_eq_right (by rw [beq_iff_eq]; exact fun he => hhh he.symm), hr.map h' hh']
        cases hf' : t.find h' with
        | none => rfl
        | some i =>
          have hsp := XImg.find_spec hf'
          have hi0 : i ≠ t.stop h := by intro he; rw [he] at hsp; exact hhh (hsp.2.2.symm.trans hsp0.2.2)
          have hr0 : hi32 (t.slot i) ≠ hi32 (t.slot (t.stop h)) :=
            fun hr' => hi0 (hinv.rdist _ _ hsp.1 hsp0.1 hsp.2.1 hsp0.2.1 hr')
          show some (t.recOf (hi32 (t.slot i))) = some (T.recOf (hi32 (T.slot i)))
          rw [XImg.slot_congr hsT, mx_recOf, mx_recOf]
          congr 1
          apply mx_mk_congr
          intro k' hk'
          rw [hrecT _ k' (by lia), ite_eq_right (fun hc => hr0 hc.1)]
    · intro h' hh'
      show (s.xrec.insert h (g (t.recOf (hi32 (t.slot (t.stop h))))))[h']? = none
      rw [Std.HashMap.getElem?_insert, ite_eq_right (by rw [beq_iff_eq]; lia)]
      exact hr.big h' hh'

private theorem mx_putKW {s : RState} {t : XImg} (hr : XRel s t) (q : Bool) {h v : Nat} (hh : h < 2 ^ 32) (h0 : h ≠ 0) (hv0 : v ≠ 0) (hv : v < 2 ^ 32) {g : XRec → XRec}
    (hg : ∀ a, g (mx_mk a) = mx_mk (fun k' => if k' = 0 then v else a k')) : XRel (s.xPutW q h g) (t.putKW q h v) := by
  have h1 := mx_putK hr hh h0 (by lia) hv hg
  have hroom : s.xRoom ↔ t.count < t.limit ∧ t.top < t.rlim := by unfold RState.xRoom; rw [hr.size, ← hr.limit, ← hr.rlim, hr.top]
  unfold XImg.putKW
  by_cases hz : t.slot (t.stop h) = 0#64
  · have hsh : s.xrec[h]? = none := by rw [hr.map h hh, XImg.find_none_of_stop hz]; rfl
    by_cases hc : t.count < t.limit ∧ t.top < t.rlim
    · rw [ite_eq_right (fun h2 => h2.2 hc)]
      have e : s.xPutW q h g = s.xPut h g := by
        unfold RState.xPutW RState.xPut; rw [hsh]
        exact (ite_eq_left (hroom.mpr hc)).trans (ite_eq_left (show s.xrec.size < 2 ^ s.xLog / 2 ∧ s.xrec.size + 1 < s.xRecLim from hroom.mpr hc)).symm
      rw [e]; exact h1
    · rw [ite_eq_left (And.intro hz hc)]
      have e : s.xPutW q h g = if q then s.xPut2 h g else s := by
        unfold RState.xPutW; rw [hsh]; exact ite_eq_right (fun h2 => hc (hroom.mp h2))
      rw [e]
      cases q
      · exact hr
      · exact mx_put2 hr hv0 hv hg
  · rw [ite_eq_right (fun h2 => hz h2.1)]
    have hf0 : t.find h = some (t.stop h) := hr.inv.find_of_stop hr.ok hz
    have hsh : s.xrec[h]? = some (t.recOf (hi32 (t.slot (t.stop h)))) := by rw [hr.map h hh, hf0]; rfl
    have e : s.xPutW q h g = s.xPut h g := by unfold RState.xPutW RState.xPut; rw [hsh]
    rw [e]; exact h1

private theorem mx_same {s s' : RState} {t : XImg} (hr : XRel s t) (hx : s'.xrec = s.xrec)
    (hl : s'.xLog = s.xLog) (hq : s'.xRecLim = s.xRecLim) (h2 : s'.xrec2 = s.xrec2) (ho : s'.x2Off = s.x2Off) : XRel s' t := by
  refine ⟨hr.ok, hr.inv, ?_, ?_, hr.top, ?_, ?_, ?_, ?_, by rw [h2]; exact hr.two, hr.twoNe, hr.off.trans ho.symm⟩
  · rw [hl]; exact hr.lg
  · rw [hl]; exact hr.limit
  · rw [hq]; exact hr.rlim
  · rw [hx]; exact hr.size
  · intro h hh; rw [hx]; exact hr.map h hh
  · intro h hh; rw [hx]; exact hr.big h hh

/-- **`kr_x_get` answers the model's probe.** -/
theorem XRel.get {s : RState} {t : XImg} (hr : XRel s t) {e : Bool} {f h k : Nat} (hh : h < 2 ^ 32)
    (hk : XImg.xslot e f = some k) : dec32 (t.get e f h) = s.getU e (slotOfF f) h := by
  rcases mx_xslot_cases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact mx_getP hr hh hk (·.whnfP) (fun _ => rfl) (by rw [slotOfF_0, M.getU_ff_whnf])
  · exact mx_getP hr hh hk (·.inferIOP) (fun _ => rfl) (by rw [slotOfF_1, M.getU_ff_inferIO])
  · exact mx_get hr hh hk (·.whnfE) (fun _ => rfl) (by rw [slotOfF_0, M.getU_tt_whnf])
  · exact mx_get hr hh hk (·.whnfCoreE) (fun _ => rfl) (by rw [slotOfF_2, M.getU_tt_whnfCore])
  · exact mx_get hr hh hk (·.inferE) (fun _ => rfl) (by rw [slotOfF_3, M.getU_tt_infer])
  · exact mx_get hr hh hk (·.inferIOE) (fun _ => rfl) (by rw [slotOfF_1, M.getU_tt_inferIO])

theorem phase_tie {a c : Nat} {b : Bool} {L : Option Nat} (hc0 : b = true → c = 0)
    (hc1 : b = false → c = L.getD 0) (h6 : L ≠ some 0) :
    dec32 (if a ≠ 0 then a else c) = (dec32 a).or (if !b then L else none) := by
  by_cases h0 : a = 0
  · subst h0
    rw [ite_eq_right (show ¬ ((0 : Nat) ≠ 0) from fun h' => h' rfl)]
    by_cases hb : b = true
    · rw [hc0 hb, hb]
      rfl
    · have hb' : b = false := by simpa using hb
      rw [hc1 hb', hb']
      show dec32 (L.getD 0) = L
      cases L with
      | none => rfl
      | some v =>
        have hv : v ≠ 0 := fun hv0 => h6 (by rw [hv0])
        exact mx_decv hv
  · rw [ite_eq_left (show a ≠ 0 from h0), mx_decv h0]
    rfl

theorem XRel.ans {s : RState} {t : XImg} (hr : XRel s t) {fe : EnvV} {e : Bool} {f h k n : Nat} {l : LImg}
    (hh : h < 2 ^ 32) (hk : XImg.xslot e f = some k) (hn : n = 0 ↔ fe.ovl.isEmpty = true)
    (hl : l.get k h = (s.getL k h).getD 0) (h6 : s.getL k h ≠ some 0) :
    dec32 (XGet.ans ⟨t, e, f, h, n, l⟩) =
      (s.getU e (slotOfF f) h).or (if !fe.ovl.isEmpty then s.getL ((slotOfF f).sid e) h else none) := by
  have hans : XGet.ans ⟨t, e, f, h, n, l⟩ =
      if t.get e f h ≠ 0 then t.get e f h else if n ≠ 0 then l.get k h else 0 := by
    unfold XGet.ans
    simp only [hk]
  rw [hans, ← hr.get hh hk, xslot_sid hk]
  exact phase_tie (a := t.get e f h) (c := if n ≠ 0 then l.get k h else 0) (b := fe.ovl.isEmpty)
    (L := s.getL k h) (fun hb => ite_eq_right (show ¬ (n ≠ 0) from fun h' => h' (hn.mpr hb)))
    (fun hb => by
      rw [ite_eq_left (show n ≠ 0 from fun h0 => by rw [hn.mp h0] at hb; cases hb)]
      exact hl) h6

/-- **`kr_x_put`'s write is the model's X-record put.** -/
theorem XRel.putK {s : RState} {t : XImg} (hr : XRel s t) {e : Bool} {f h k v : Nat} (hh : h < 2 ^ 32)
    (h0 : h ≠ 0) (hk : XImg.xslot e f = some k) (hv0 : v ≠ 0) (hv : v < 2 ^ 32) :
    XRel (s.putURaw e (slotOfF f) h v) (t.putK k h v) := by
  have hd := mx_decv hv0
  rcases mx_xslot_cases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [slotOfF_0, M.putURaw_ff_whnf]
    exact mx_putK hr hh h0 (by lia) hv (fun a => by
      show (⟨some v, dec32 (a 1), dec32 (a 2), dec32 (a 3), dec32 (a 4), dec32 (a 5), dec32 (a 6), a 7⟩ : XRec) =
        ⟨dec32 v, dec32 (a 1), dec32 (a 2), dec32 (a 3), dec32 (a 4), dec32 (a 5), dec32 (a 6), a 7⟩
      rw [hd])
  · rw [slotOfF_1, M.putURaw_ff_inferIO]
    exact mx_putK hr hh h0 (by lia) hv (fun a => by
      show (⟨dec32 (a 0), some v, dec32 (a 2), dec32 (a 3), dec32 (a 4), dec32 (a 5), dec32 (a 6), a 7⟩ : XRec) =
        ⟨dec32 (a 0), dec32 v, dec32 (a 2), dec32 (a 3), dec32 (a 4), dec32 (a 5), dec32 (a 6), a 7⟩
      rw [hd])
  · rw [slotOfF_0, M.putURaw_tt_whnf]
    exact mx_putK hr hh h0 (by lia) hv (fun a => by
      show (⟨dec32 (a 0), dec32 (a 1), dec32 (a 2), some v, dec32 (a 4), dec32 (a 5), dec32 (a 6), a 7⟩ : XRec) =
        ⟨dec32 (a 0), dec32 (a 1), dec32 (a 2), dec32 v, dec32 (a 4), dec32 (a 5), dec32 (a 6), a 7⟩
      rw [hd])
  · rw [slotOfF_2, M.putURaw_tt_whnfCore]
    exact mx_putK hr hh h0 (by lia) hv (fun a => by
      show (⟨dec32 (a 0), dec32 (a 1), some v, dec32 (a 3), dec32 (a 4), dec32 (a 5), dec32 (a 6), a 7⟩ : XRec) =
        ⟨dec32 (a 0), dec32 (a 1), dec32 v, dec32 (a 3), dec32 (a 4), dec32 (a 5), dec32 (a 6), a 7⟩
      rw [hd])
  · rw [slotOfF_3, M.putURaw_tt_infer]
    exact mx_putK hr hh h0 (by lia) hv (fun a => by
      show (⟨dec32 (a 0), dec32 (a 1), dec32 (a 2), dec32 (a 3), some v, dec32 (a 5), dec32 (a 6), a 7⟩ : XRec) =
        ⟨dec32 (a 0), dec32 (a 1), dec32 (a 2), dec32 (a 3), dec32 v, dec32 (a 5), dec32 (a 6), a 7⟩
      rw [hd])
  · rw [slotOfF_1, M.putURaw_tt_inferIO]
    exact mx_putK hr hh h0 (by lia) hv (fun a => by
      show (⟨dec32 (a 0), dec32 (a 1), dec32 (a 2), dec32 (a 3), dec32 (a 4), some v, dec32 (a 6), a 7⟩ : XRec) =
        ⟨dec32 (a 0), dec32 (a 1), dec32 (a 2), dec32 (a 3), dec32 (a 4), dec32 v, dec32 (a 6), a 7⟩
      rw [hd])

/-- **The write of an accepted type is the model's**: record slot 6 (XR_SLOT_WANT) of the key set to the `u32` `v`. -/
theorem XRel.putWRaw {s : RState} {t : XImg} (hr : XRel s t) {h v : Nat} (hh : h < 2 ^ 32) (h0 : h ≠ 0) (hv0 : v ≠ 0) (hv : v < 2 ^ 32) :
    XRel (s.putWRaw h v) (t.putK 6 h v) := by
  have hd := mx_decv hv0
  exact mx_putK hr hh h0 (by lia) hv (fun a => by
    show (⟨dec32 (a 0), dec32 (a 1), dec32 (a 2), dec32 (a 3), dec32 (a 4), dec32 (a 5), some v, a 7⟩ : XRec) =
      ⟨dec32 (a 0), dec32 (a 1), dec32 (a 2), dec32 (a 3), dec32 (a 4), dec32 (a 5), dec32 v, a 7⟩
    rw [hd])

theorem XRel.getW {s : RState} {t : XImg} (hr : XRel s t) {h : Nat} (hh : h < 2 ^ 32) : s.getW h = dec32 (t.both false 6 h) := by
  unfold RState.getW RState.xGet XImg.both
  rw [mx_or, mx_one hr hh (·.want) (fun _ => rfl), mx_two hr (·.want) (fun _ => rfl)]

/-- **A mark's write is the model's mark put**: record slot 7 (XR_SLOT_SEEN) of the key set to the `u32` `v`. -/
theorem XRel.putMark {s : RState} {t : XImg} (hr : XRel s t) {h v : Nat} (hh : h < 2 ^ 32) (h0 : h ≠ 0) (hv : v < 2 ^ 32) :
    XRel (s.xPut h fun x => { x with seen := v }) (t.putK 7 h v) :=
  mx_putK hr hh h0 (by lia) hv (fun _ => rfl)

/-- **`kr_x_seen`'s write is the model's mark put**: record slot 7 (XR_SLOT_SEEN) of the key set to `1`. -/
theorem XRel.putSeen {s : RState} {t : XImg} (hr : XRel s t) {h : Nat} (hh : h < 2 ^ 32) (h0 : h ≠ 0) :
    XRel (s.xPut h fun x => { x with seen := 1 }) (t.putK 7 h 1) :=
  mx_putK hr hh h0 (by lia) (by lia) (fun _ => rfl)

theorem XRel.putKW {s : RState} {t : XImg} (hr : XRel s t) (q : Bool) {h v : Nat} (hh : h < 2 ^ 32) (h0 : h ≠ 0) (hv0 : v ≠ 0) (hv : v < 2 ^ 32) :
    XRel (s.xPutW q h fun x => { x with whnfP := some v }) (t.putKW q h v) :=
  mx_putKW hr q hh h0 hv0 hv fun a => by
    show (⟨some v, dec32 (a 1), dec32 (a 2), dec32 (a 3), dec32 (a 4), dec32 (a 5), dec32 (a 6), a 7⟩ : XRec) =
      ⟨dec32 v, dec32 (a 1), dec32 (a 2), dec32 (a 3), dec32 (a 4), dec32 (a 5), dec32 (a 6), a 7⟩
    rw [mx_decv hv0]

/-- A PAIR write leaves the X-records. -/
theorem XRel.putBRaw {s : RState} {t : XImg} (hr : XRel s t) (e : Bool) (k : Handle × Handle) (r : Bool) :
    XRel (s.putBRaw e k r) t := by
  rw [M.putBRaw_eq]; exact mx_same hr rfl rfl rfl rfl rfl

/-- A phase put of the PAIR leaves the X-map. -/
theorem XRel.putPRaw {s : RState} {t : XImg} (hr : XRel s t) (e : Bool) (k : Handle × Handle) (r : Bool) :
    XRel (s.putPRaw e k r) t := by
  rw [M.putPRaw_eq]; exact mx_same hr rfl rfl rfl rfl rfl

theorem XRel.store {s : RState} {t : XImg} (hr : XRel s t) (st : Store) : XRel { s with store := st } t :=
  mx_same hr rfl rfl rfl rfl rfl

/-- A T15 write (`putLRaw`, the phase memo) leaves the X-records. -/
theorem XRel.putLRaw {s : RState} {t : XImg} (hr : XRel s t) (sid : Nat) (k v : Handle) :
    XRel (s.putLRaw sid k v) t :=
  mx_same hr rfl rfl rfl rfl rfl

end ConLecheX86.Prove.Kept
