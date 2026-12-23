import ConLecheX86.Prove.F7.G7aSpec
import ConLecheX86.Prove.F7.KZero
import ConLecheX86.Prove.F7.FormerSortLoop
import X86WP.Heap.Store
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F7.FnzBase

open ConLecheX86.Prove.F7.FormerSortLoop (zext32 wpS_ent end_any)

/-! ## A found CREC as four cells -/

/-- The words of a word list around the four words `o .. o+3` of a CREC. -/
def CRest (base : BitVec 64) (ws : List (BitVec 64)) (o : Nat) : SepProp :=
  (base ↦₆₄* ws.take o) ∗ ((base + BitVec.ofNat 64 (8 * (o + 4))) ↦₆₄* ws.drop (o + 4))

theorem crec_cells (base : BitVec 64) (ws : List (BitVec 64)) (o : Nat) (h : o + 4 ≤ ws.length) :
    (base ↦₆₄* ws) =
      ((base + BitVec.ofNat 64 (8 * o)) ↦₆₄ ws.getD o 0#64) ∗
      ((base + BitVec.ofNat 64 (8 * o) + 8#64) ↦₆₄ ws.getD (o + 1) 0#64) ∗
      ((base + BitVec.ofNat 64 (8 * o) + 16#64) ↦₆₄ ws.getD (o + 2) 0#64) ∗
      ((base + BitVec.ofNat 64 (8 * o) + 24#64) ↦₆₄ ws.getD (o + 3) 0#64) ∗ CRest base ws o := by
  have e4 : (ws.drop o).take 4 = [ws.getD o 0#64, ws.getD (o + 1) 0#64, ws.getD (o + 2) 0#64,
      ws.getD (o + 3) 0#64] := by
    rw [List.drop_eq_getElem_cons (by omega : o < ws.length),
      List.drop_eq_getElem_cons (by omega : o + 1 < ws.length),
      List.drop_eq_getElem_cons (by omega : o + 1 + 1 < ws.length),
      List.drop_eq_getElem_cons (by omega : o + 1 + 1 + 1 < ws.length)]
    simp only [List.take_succ_cons, List.take_zero, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : o < ws.length), List.getElem?_eq_getElem (by omega : o + 1 < ws.length),
      List.getElem?_eq_getElem (by omega : o + 2 < ws.length),
      List.getElem?_eq_getElem (by omega : o + 3 < ws.length), Option.getD_some]
  have hsplit : ws = ws.take o ++ ((ws.drop o).take 4 ++ ws.drop (o + 4)) := by
    rw [show List.drop (o + 4) ws = List.drop 4 (List.drop o ws) by rw [List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  conv => lhs; rw [hsplit]
  rw [WordList.words_append, WordList.words_append, e4, List.length_take, Nat.min_eq_left (by omega),
    pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_nil,
    SepProp.sepConj_emp]
  have a8 : base + BitVec.ofNat 64 (8 * o) + 8#64 + 8#64 = base + BitVec.ofNat 64 (8 * o) + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  have a16 : base + BitVec.ofNat 64 (8 * o) + 16#64 + 8#64 = base + BitVec.ofNat 64 (8 * o) + 24#64 := by
    rw [BitVec.add_assoc]; rfl
  have e5 : base + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 (8 * [ws.getD o 0#64, ws.getD (o + 1) 0#64,
      ws.getD (o + 2) 0#64, ws.getD (o + 3) 0#64].length) = base + BitVec.ofNat 64 (8 * (o + 4)) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
  rw [a8, a16, e5]
  simp only [CRest]
  ac_rfl

/-- The environment's eight state words. -/
def EnvState (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb)

/-- **Where the found CREC lies, uniformly**: in ENV (`eb`, `ews`, `et`) or in the overlay record area (`rb`,
`rws`, `rt`); the environment's cells are that word list and the rest. -/
theorem crec_where {st : Store} {V : EnvV} {img : StoreImg} {e : EnvImg} {c : CInfoH} {rax rdx : BitVec 64}
    [XHost] (hr : EnvRep st V img e) (hacc : EnvAcc e) (h : CRecAt e c rax rdx) (S : BitVec 64) :
    ∃ (base : BitVec 64) (ws : List (BitVec 64)) (lim o : Nat) (Rest : SepProp),
      rax = base + BitVec.ofNat 64 (8 * o) ∧ rdx = base ∧ CRecOK ws lim o c ∧ lim ≤ ws.length ∧
      EnvCells S e = (base ↦₆₄* ws) ∗ Rest ∧ WrOK base (8 * ws.length) ∧
      base.toNat + 8 * ws.length ≤ 2 ^ 64 := by
  obtain ⟨o, ⟨hax, hdx, hc⟩ | ⟨hax, hdx, hc⟩⟩ := h
  · refine ⟨e.eb, e.ews, e.et, o, EnvState S e ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws), hax,
      hdx, hc, hr.et_le, ?_, hacc.1, (by have := hr.eb_geom.2; omega)⟩
    unfold EnvCells EnvState; ac_rfl
  · refine ⟨e.rb, e.rws, e.rt, o, EnvState S e ∗ (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws), hax,
      hdx, hc, hr.rt_le, ?_, hacc.2.2.2, (by have := hr.rb_geom.2; omega)⟩
    unfold EnvCells EnvState; ac_rfl

/-! ## An L_LIST node of the store -/

theorem decodeLList_mem {st : Store} :
    ∀ (us : List Handle) {L : List ConLeche.Level}, st.decodeLList us = some L → ∀ u ∈ us, (st.decodeL u).isSome
  | [], _, _, u, hu => absurd hu List.not_mem_nil
  | v :: vs, L, h, u, hu => by
    rw [Store.decodeLList] at h
    obtain ⟨a, b, ha, hb, -⟩ := ConLecheX86.Link.opt2_eq_some.1 h
    rcases List.mem_cons.1 hu with rfl | hu'
    · rw [ha]; rfl
    · exact decodeLList_mem vs hb u hu'

/-- **An L_LIST node `h` holding `us`**: it lies below the top, `h < 2^32`, word `h + 1` is the count, the handles
are u32 cells from word `h + 2` (KWalk's `KLoc.arena (2h + 4)`), and every handle decodes as a level. -/
theorem lsnode {st : Store} {img : StoreImg} (hok : StoreImgOK st img) {h : Nat} {us : List Handle}
    (hv : st.viewLs? h = some us) :
    h + 2 + (us.length + 1) / 2 ≤ img.top ∧ img.top ≤ img.ws.length ∧ h < 2 ^ 32 ∧ us.length < 2 ^ 32 ∧
      img.ws.getD (h + 1) 0 = BitVec.ofNat 64 us.length ∧
      (∀ e : EnvImg, (KLoc.arena (2 * h + 4)).Holds img e us.length us) ∧ (∀ u ∈ us, (st.decodeL u).isSome) := by
  have hn := ConLecheX86.Link.node?_of_viewLs hv
  obtain ⟨ent, hent, hnode⟩ := node?_eq_some hn
  have hwf := hok.wf
  have hsp := hwf.span h ent hent
  rw [hnode] at hsp
  have hfit := hwf.fits h ent hent
  rw [hnode] at hfit
  have hfo := (hok.arena.node h ent hent).2
  rw [hnode] at hfo
  have hdec := hwf.decodes h ent hent
  rw [hnode] at hdec
  have htop : img.top = st.top := hok.top
  have hlen : img.ws.length = st.cap := hok.arena.len
  have h1 := hwf.top_le
  have h2 := hwf.cap_le
  simp only [Node.words] at hsp
  simp only [Node.fits, decide_eq_true_eq] at hfit
  obtain ⟨hcnt, hcells⟩ := hfo
  have hs2 : h + (2 + (us.length + 1) / 2) ≤ st.top := hsp.2
  refine ⟨by omega, by omega, by omega, hfit, hcnt, fun _ => ⟨by omega, ?_⟩, ?_⟩
  · intro i hi
    unfold u32W
    have e1 : (2 * h + 4 + i) / 2 = h + 2 + i / 2 := by omega
    have e2 : (2 * h + 4 + i) % 2 = i % 2 := by omega
    rw [e1, e2]
    refine (hcells i hi).trans ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  · simp only [Store.Decodes, Store.decodeLs, hv] at hdec
    split at hdec
    · obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hdec
      exact decodeLList_mem us hL
    · simp at hdec

end ConLecheX86.Prove.F7.FnzBase
