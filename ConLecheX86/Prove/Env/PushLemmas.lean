import ConLecheX86.Prove.Env.Base
import ConLecheX86.Prove.Store.StoreLemmas

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Env

/-! ## Fields of packed words -/

theorem fld_pack_lo {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : fld (pack x y) 0 32 = x := by
  unfold fld; rw [pack_toNat hx hy]; omega

theorem fld_pack_hi {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : fld (pack x y) 32 32 = y := by
  unfold fld; rw [pack_toNat hx hy]
  rw [Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 32)]
  omega

/-! ## The new image -/

/-- **The image after `ovl_push`**: entry `N` = (the slot's old value, `s | o << 32`), slot `s` := `nm | o << 32`,
`N + 1` entries; nothing else changed. The generation word at `S + 528` is not in the image: it is `ovlPushC`'s
own cell. -/
def pushImg (e : EnvImg) (s o nm : Nat) : EnvImg :=
  { e with
    ows := (e.ows.set (2 * e.n) (e.mws.getD s 0#64)).set (2 * e.n + 1) (pack s o)
    mws := e.mws.set s (pack nm o)
    n := e.n + 1 }

theorem getD_set_ne' {l : List (BitVec 64)} {i j : Nat} (v : BitVec 64) (h : i ≠ j) :
    (l.set i v).getD j 0 = l.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem getD_set_self' {l : List (BitVec 64)} {i : Nat} (v : BitVec 64) (h : i < l.length) :
    (l.set i v).getD i 0 = v := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

section Push
variable {e : EnvImg} {s o nm : Nat}

theorem ows_push_lt {j : Nat} (hj : j < e.n) (w : Nat) (hw : w < 2) :
    (pushImg e s o nm).ows.getD (2 * j + w) 0 = e.ows.getD (2 * j + w) 0 := by
  simp only [pushImg]
  rw [getD_set_ne' _ (by omega), getD_set_ne' _ (by omega)]

theorem entPrev_push_lt {j : Nat} (hj : j < e.n) : entPrev (pushImg e s o nm) j = entPrev e j := by
  have := ows_push_lt (s := s) (o := o) (nm := nm) hj 0 (by decide)
  simpa [entPrev] using this

theorem entSlot_push_lt {j : Nat} (hj : j < e.n) : entSlot (pushImg e s o nm) j = entSlot e j := by
  unfold entSlot; rw [ows_push_lt hj 1 (by decide)]

theorem entOff_push_lt {j : Nat} (hj : j < e.n) : entOff (pushImg e s o nm) j = entOff e j := by
  unfold entOff; rw [ows_push_lt hj 1 (by decide)]

theorem entName_push_lt {j : Nat} (hj : j < e.n) : entName (pushImg e s o nm) j = entName e j := by
  unfold entName; rw [entOff_push_lt hj]; rfl

theorem entPrev_push_N (hlen : 2 * e.n + 1 < e.ows.length) :
    entPrev (pushImg e s o nm) e.n = e.mws.getD s 0#64 := by
  unfold entPrev; simp only [pushImg]
  rw [getD_set_ne' _ (by omega), getD_set_self' _ (by omega)]

theorem ows_push_N1 (hlen : 2 * e.n + 1 < e.ows.length) :
    (pushImg e s o nm).ows.getD (2 * e.n + 1) 0 = pack s o := by
  simp only [pushImg]
  rw [getD_set_self' _ (by rw [List.length_set]; omega)]

theorem entSlot_push_N (hlen : 2 * e.n + 1 < e.ows.length) (hs : s < 2 ^ 32) (ho : o < 2 ^ 32) :
    entSlot (pushImg e s o nm) e.n = s := by
  unfold entSlot; rw [ows_push_N1 hlen, fld_pack_lo hs ho]

theorem entOff_push_N (hlen : 2 * e.n + 1 < e.ows.length) (hs : s < 2 ^ 32) (ho : o < 2 ^ 32) :
    entOff (pushImg e s o nm) e.n = o := by
  unfold entOff; rw [ows_push_N1 hlen, fld_pack_hi hs ho]

theorem entName_push_N (hlen : 2 * e.n + 1 < e.ows.length) (hs : s < 2 ^ 32) (ho : o < 2 ^ 32) :
    entName (pushImg e s o nm) e.n = fld (e.rws.getD (o + 1) 0) 0 32 := by
  unfold entName; rw [entOff_push_N hlen hs ho]; rfl

theorem mapAt_push_le : ∀ j, j ≤ e.n → mapAt (pushImg e s o nm) j = mapAt e j
  | 0, _ => rfl
  | j + 1, hj => by
    simp only [mapAt]
    rw [mapAt_push_le j (by omega), entSlot_push_lt (by omega), entName_push_lt (by omega),
      entOff_push_lt (by omega)]

theorem mapAt_push_succ (hlen : 2 * e.n + 1 < e.ows.length) (hs : s < 2 ^ 32) (ho : o < 2 ^ 32)
    (hnm : fld (e.rws.getD (o + 1) 0) 0 32 = nm) :
    mapAt (pushImg e s o nm) (e.n + 1) = (mapAt e e.n).set s (pack nm o) := by
  simp only [mapAt]
  rw [mapAt_push_le e.n (Nat.le_refl _), entSlot_push_N hlen hs ho, entName_push_N hlen hs ho,
    entOff_push_N hlen hs ho, hnm]

end Push

/-! ## The probe's exit -/

theorem chain_mod_push (nm d : Nat) : chain nm (d % SLOTS) = chain nm d := by
  simp only [chain, SLOTS]; omega

/-- **The probe loop's exit is the probe's end**: every slot the loop passed on the chain of `nm` was full with
another name, and the slot of step `d` is empty or holds `nm`. -/
theorem probeEnd_of_exit {m : List (BitVec 64)} {nm d : Nat}
    (hprev : ∀ i, i < d → m.getD (chain nm i) 0 ≠ 0#64 ∧ fld (m.getD (chain nm i) 0) 0 32 ≠ nm)
    (hex : m.getD (chain nm d) 0 = 0#64 ∨ fld (m.getD (chain nm d) 0) 0 32 = nm) :
    ProbeEnd m nm (chain nm d) := by
  refine ⟨d % SLOTS, Nat.mod_lt _ (by decide), (chain_mod_push nm d).symm, ?_, ?_⟩
  · intro i hi
    exact hprev i (Nat.lt_of_lt_of_le hi (Nat.mod_le _ _))
  · exact hex

/-! ## The view after the push -/

theorem EnvRep.push {st : Store} {V : EnvV} {img : StoreImg} {e : EnvImg} {c : CInfoH} {o s : Nat}
    (hR : EnvRep st V img e) (hc : CRecOK e.rws e.rt o c) (ho : o < 2 ^ 32) (hs : s < SLOTS)
    (hp : ProbeEnd e.mws c.cv.name s) (hn0 : c.cv.name ≠ 0) (hnw : nw img.ws c.cv.name = 0)
    (hnode : ∃ v, st.node? c.cv.name = some (.n v)) (hN : e.n < COVL) :
    EnvRep st (V.pushOvl c) img (pushImg e s o c.cv.name) := by
  have hlen : 2 * e.n + 1 < e.ows.length := by rw [hR.ows_len]; omega
  have hs32 : s < 2 ^ 32 := by unfold SLOTS at hs; omega
  have hnm : fld (e.rws.getD (o + 1) 0) 0 32 = c.cv.name := hc.2.1
  have hmap := mapAt_push_succ (s := s) (nm := c.cv.name) hlen hs32 ho hnm
  refine
    { et_pos := hR.et_pos, et_le := hR.et_le, ews_cap := hR.ews_cap, rt_le := hR.rt_le,
      eb_geom := hR.eb_geom, rb_geom := hR.rb_geom,
      ob_geom := by simp only [pushImg, List.length_set]; exact hR.ob_geom
      ows_len := by simp only [pushImg, List.length_set]; exact hR.ows_len
      mws_len := by simp only [pushImg, List.length_set]; exact hR.mws_len
      rws_len := by first | exact hR.rws_len | (simp only [pushImg, List.length_set]; exact hR.rws_len)
      off_len := hR.off_len, off_pos := hR.off_pos, off_mono := hR.off_mono, crec := hR.crec,
      word := hR.word, decl_name := hR.decl_name, own_decl := hR.own_decl, name := hR.name,
      tile := hR.tile, own := hR.own, tables := hR.tables, tables_in := hR.tables_in,
      n_le := by show e.n + 1 ≤ COVL; omega
      ovl_len := by show (c :: V.ovl).length = e.n + 1; simp [hR.ovl_len]
      ovl := ?_, map := ?_, probe := ?_, fresh := ?_,
      laid := hR.laid, w0 := hR.w0, thm0 := hR.thm0 }
  ·
    intro j c' hj
    have hj' : ((V.ovl.reverse ++ [c])[j]?) = some c' := by
      simpa [EnvV.pushOvl, List.reverse_cons] using hj
    have hrl : V.ovl.reverse.length = e.n := by rw [List.length_reverse, hR.ovl_len]
    rcases Nat.lt_or_ge j e.n with hlt | hge
    · rw [List.getElem?_append_left (by omega)] at hj'
      show CRecOK e.rws e.rt (entOff (pushImg e s o c.cv.name) j) c'
      rw [entOff_push_lt hlt]
      exact hR.ovl j c' hj'
    · rw [List.getElem?_append_right (by omega), hrl] at hj'
      have hj0 : j - e.n = 0 := by
        rcases Nat.eq_zero_or_pos (j - e.n) with h | h
        · exact h
        · rw [List.getElem?_eq_none (by simp; omega)] at hj'; exact absurd hj' (by simp)
      rw [hj0] at hj'
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj'
      subst hj'
      have hje : j = e.n := by omega
      subst hje
      show CRecOK e.rws e.rt (entOff (pushImg e s o c.cv.name) e.n) c
      rw [entOff_push_N hlen hs32 ho]
      exact hc
  ·
    show e.mws.set s (pack c.cv.name o) = mapAt (pushImg e s o c.cv.name) (e.n + 1)
    rw [hmap, ← hR.map]
  ·
    intro j hj
    have hj' : j < e.n + 1 := hj
    rcases Nat.lt_or_ge j e.n with hlt | hge
    · rw [entSlot_push_lt hlt, entName_push_lt hlt, entPrev_push_lt hlt, mapAt_push_le j (by omega)]
      exact hR.probe j hlt
    · have hje : j = e.n := by omega
      subst hje
      rw [entSlot_push_N hlen hs32 ho, entName_push_N hlen hs32 ho, hnm, entPrev_push_N hlen,
        mapAt_push_le _ (Nat.le_refl _), ← hR.map]
      exact ⟨hs, hp, rfl⟩
  ·
    intro j hj
    have hj' : j < e.n + 1 := hj
    rcases Nat.lt_or_ge j e.n with hlt | hge
    · rw [entName_push_lt hlt]
      exact hR.fresh j hlt
    · have hje : j = e.n := by omega
      subst hje
      rw [entName_push_N hlen hs32 ho, hnm]
      exact ⟨hn0, hnw, hnode⟩

/-- The geometry and the unchanged parts of the new image. -/
theorem pushImg_geom (e : EnvImg) (s o nm : Nat) : EnvGeom e (pushImg e s o nm) := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, ?_, rfl, rfl⟩ <;> simp [pushImg]

end ConLecheX86.Prove.Env
