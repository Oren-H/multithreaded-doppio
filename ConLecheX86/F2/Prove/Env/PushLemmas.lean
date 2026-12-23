import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.PushLemmas

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env

/-! ## Fields of packed words -/

/-! ## The new image -/

section Push
variable {e : EnvImg} {s o nm : Nat}

end Push

/-! ## The probe's exit -/

/-! ## The view after the push -/

theorem EnvRep.push {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {o s : Nat}
    (hR : EnvRep st V img e) (hc : CRecOK e.rws e.rt o c) (ho : o < 2 ^ 32) (hs : s < SLOTS)
    (hp : ProbeEnd e.mws c.cv.name s) (hn0 : c.cv.name ≠ 0) (hnw : nw img.us c.cv.name = 0)
    (hnode : ∃ v, st.node? c.cv.name = some (.n v)) (hN : e.n < COVL) :
    EnvRep st (V.pushOvl c) img (ConLecheX86.Prove.Env.pushImg e s o c.cv.name) := by
  have hlen : 2 * e.n + 1 < e.ows.length := by rw [hR.ows_len]; omega
  have hs32 : s < 2 ^ 32 := by unfold SLOTS at hs; omega
  have hnm : fld (e.rws.getD (o + 1) 0) 0 32 = c.cv.name := hc.2.1
  have hmap := ConLecheX86.Prove.Env.mapAt_push_succ (s := s) (nm := c.cv.name) hlen hs32 ho hnm
  refine
    { et_pos := hR.et_pos, et_le := hR.et_le, ews_cap := hR.ews_cap, rt_le := hR.rt_le,
      eb_geom := hR.eb_geom, rb_geom := hR.rb_geom,
      ob_geom := by simp only [ConLecheX86.Prove.Env.pushImg, List.length_set]; exact hR.ob_geom
      rb_eb := hR.rb_eb
      ows_len := by simp only [ConLecheX86.Prove.Env.pushImg, List.length_set]; exact hR.ows_len
      mws_len := by simp only [ConLecheX86.Prove.Env.pushImg, List.length_set]; exact hR.mws_len
      rws_len := by first | exact hR.rws_len | (simp only [ConLecheX86.Prove.Env.pushImg, List.length_set]; exact hR.rws_len)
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
      show CRecOK e.rws e.rt (entOff (ConLecheX86.Prove.Env.pushImg e s o c.cv.name) j) c'
      rw [ConLecheX86.Prove.Env.entOff_push_lt hlt]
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
      show CRecOK e.rws e.rt (entOff (ConLecheX86.Prove.Env.pushImg e s o c.cv.name) e.n) c
      rw [ConLecheX86.Prove.Env.entOff_push_N hlen hs32 ho]
      exact hc
  ·
    show e.mws.set s (pack c.cv.name o) = mapAt (ConLecheX86.Prove.Env.pushImg e s o c.cv.name) (e.n + 1)
    rw [hmap, ← hR.map]
  ·
    intro j hj
    have hj' : j < e.n + 1 := hj
    rcases Nat.lt_or_ge j e.n with hlt | hge
    · rw [ConLecheX86.Prove.Env.entSlot_push_lt hlt, ConLecheX86.Prove.Env.entName_push_lt hlt, ConLecheX86.Prove.Env.entPrev_push_lt hlt, ConLecheX86.Prove.Env.mapAt_push_le j (by omega)]
      exact hR.probe j hlt
    · have hje : j = e.n := by omega
      subst hje
      rw [ConLecheX86.Prove.Env.entSlot_push_N hlen hs32 ho, ConLecheX86.Prove.Env.entName_push_N hlen hs32 ho, hnm, ConLecheX86.Prove.Env.entPrev_push_N hlen,
        ConLecheX86.Prove.Env.mapAt_push_le _ (Nat.le_refl _), ← hR.map]
      exact ⟨hs, hp, rfl⟩
  ·
    intro j hj
    have hj' : j < e.n + 1 := hj
    rcases Nat.lt_or_ge j e.n with hlt | hge
    · rw [ConLecheX86.Prove.Env.entName_push_lt hlt]
      exact hR.fresh j hlt
    · have hje : j = e.n := by omega
      subst hje
      rw [ConLecheX86.Prove.Env.entName_push_N hlen hs32 ho, hnm]
      exact ⟨hn0, hnw, hnode⟩

end ConLecheX86.F2.Prove.Env
