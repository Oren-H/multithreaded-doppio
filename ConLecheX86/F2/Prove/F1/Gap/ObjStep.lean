import ConLecheX86.F2.Prove.F1.Gap.DecStep
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR6C16TB
import ConLecheX86.Prove.F1.ObjKind
import ConLecheX86.Prove.F1.PgObj

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum
open ConLeche
open ConLeche.Frontend (LinePayload IdxKey LineRec NameRec LevelRec ExprRec DeclRec CVRec)
open ConLecheX86.Prove.F1 (decodeMembers decodeObject)
open ConLecheX86.Prove.F1.PgLine hiding W
open ConLecheX86.F2.Prove.F1.Gap

namespace ConLecheX86.F2.Prove.F1.Gap.PgL

variable {i i' : GIds} {k j : Nat} {okvs : List (String × Json)} {seen : Nat} {st st' : (okind k).σ} {v : Json} {rv rvN : RV}

theorem ObjG.start (i : GIds) (k : Nat) : ObjG i k [] 0 (okind k).init :=
  ⟨⟨_, rfl, fun j _ => ⟨fun h => absurd h (by rw [Nat.zero_testBit]; exact Bool.false_ne_true), fun _ => rfl⟩⟩, [], rfl⟩

theorem rvOf_nat {vk n : Nat} (h : rvOf vk v = some (.nat n)) : vk = 1 := by
  unfold rvOf at h
  repeat' split at h
  all_goals first | assumption | (rw [Option.map_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h; cases h)

theorem rvOf_nats {vk : Nat} {a : List Nat} (h : rvOf vk v = some (.nats a)) : vk = 3 := by
  unfold rvOf at h
  repeat' split at h
  all_goals first | assumption | (rw [Option.map_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h; cases h)

/-- What a row reads, by places, is what some value reads as. -/
theorem rv_place {vk κ : Nat} (hN : rvOf vk v = some rvN) (hs : SameRV i κ rvN rv) : ∃ w, rvOf vk w = some rv := by
  cases rvN with
  | nat n =>
    have h := rvOf_nat hN; subst h
    cases rv with
    | nat q => exact ⟨.num (q : Int), rfl⟩
    | _ => exact nomatch hs
  | nats a =>
    have h := rvOf_nats hN; subst h
    cases rv with
    | nats b => exact ⟨.arr (b.map ConLecheX86.Prove.F1.NatList.numJ), by show (Json.natList? _).map RV.nats = _; rw [ConLecheX86.Prove.F1.Obj.natList?_numJ]; rfl⟩
    | _ => exact nomatch hs
  | _ => exact ⟨v, by rw [hN]; exact congrArg some hs⟩

/-- **ONE ROW MORE**: the text's value `v` reads as `rvN`, by places `rv`; `st'` is the state with `rv` in the row. -/
theorem ObjG.step (h : ObjG i k okvs seen st) (hk : IsObjKind k) (hj : j < nrows k) (hsj : seen.testBit j = false) (hlt : seen < 2 ^ nrows k)
    (hrv : rvOf (drowVk k j) v = some rvN) (hs : SameRV i (drowId k j) rvN rv) {okvsP : List (String × Json)}
    (hP : decodeMembers (okind k).fields okvsP 0 (okind k).init = .ok (UInt32.ofNat (seen ||| 2 ^ j), st')) (hg : (okind k).get st' j = rv)
    (ho : ∀ j' < nrows k, j' ≠ j → (okind k).get st' j' = (okind k).get st j') : ObjG i k (okvs ++ [(descSpell k j, v)]) (seen ||| 2 ^ j) st' := by
  obtain ⟨⟨stN, h1, h2⟩, -⟩ := h
  obtain ⟨-, -, -, -, -, f, hf, hm, hfo⟩ := desc_row_pk hk hj
  obtain ⟨stN', hr, hgN, hfr⟩ := hfo v stN rvN hrv
  have h7 := ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin.nrows_le_r6 hk
  have hj32 : 2 ^ j < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hs32 : seen < 2 ^ 32 := Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨ha, hor⟩ := ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin.u32_step_r6 hm hs32 hj32 hsj
  refine ⟨⟨stN', by rw [dm_step_pj h1 hf ha hr, hor], fun j' hj' => ?_⟩, okvsP, hP⟩
  by_cases e : j' = j
  · subst e
    refine ⟨fun _ => by rw [hgN, hg]; exact hs, fun hn => ?_⟩
    rw [Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true] at hn; cases hn
  · have hb : (seen ||| 2 ^ j).testBit j' = seen.testBit j' := by
      rw [Nat.testBit_or, Nat.testBit_two_pow_of_ne (fun h => e h.symm), Bool.or_false]
    rw [hb, hfr j' hj' e, ho j' hj' e]
    exact h2 j' hj'

/-- One row more with the same value in both, as a string or a height is. -/
theorem ObjG.step_same (h : ObjG i k okvs seen st) (hk : IsObjKind k) (hj : j < nrows k) (hsj : seen.testBit j = false) (hlt : seen < 2 ^ nrows k)
    (hrv : rvOf (drowVk k j) v = some rv) (hs : SameRV i (drowId k j) rv rv) :
    ∃ st', ObjG i k (okvs ++ [(descSpell k j, v)]) (seen ||| 2 ^ j) st' ∧ (okind k).get st' j = rv ∧ ∀ j' < nrows k, j' ≠ j → (okind k).get st' j' = (okind k).get st j' := by
  obtain ⟨okvsP, hP⟩ := h.2
  obtain ⟨st', h1, h2, h3⟩ := ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin.dm_row_r6 (o := ⟨k, 0, 0, 0, okvsP, seen, st, false⟩) hk hj hsj hlt hP hrv
  exact ⟨st', h.step hk hj hsj hlt hrv hs h1 h2 h3, h2, h3⟩

/-! ## The object's end -/

theorem rv_n {n q : Nat} {κ : Nat} (hκ : κ ≠ 0) (h : SameRV i κ (.nat n) (.nat q)) : (renAt i.r κ).word q = (renAt i.m κ).word n := by
  have h' : if κ = 0 then n = q else Stands (renAt i.m κ) (renAt i.r κ) n q := h
  rw [ite_eq_right hκ] at h'; exact Stands.word h'

theorem rv_0 {n q : Nat} (h : SameRV i 0 (.nat n) (.nat q)) : n = q := h

theorem rv_l {a b : List Nat} {κ : Nat} (h : SameRV i κ (.nats a) (.nats b)) : b.map (renAt i.r κ).word = a.map (renAt i.m κ).word := StandsL.words h

theorem rv_b {a b : Bool} {κ : Nat} (h : SameRV i κ (.bool a) (.bool b)) : a = b := by have h' := show (_ : RV) = _ from h; injection h'
theorem rv_s {a b : String} {κ : Nat} (h : SameRV i κ (.str a) (.str b)) : a = b := by have h' := show (_ : RV) = _ from h; injection h'
theorem rv_i {a b : ConLeche.Frontend.BinderInfoRec} {κ : Nat} (h : SameRV i κ (.binfo a) (.binfo b)) : a = b := by have h' := show (_ : RV) = _ from h; injection h'
theorem rv_h {a b : ConLeche.Frontend.HintsRec} {κ : Nat} (h : SameRV i κ (.hints a) (.hints b)) : a = b := by have h' := show (_ : RV) = _ from h; injection h'

/-- Every row of the kind in both states: the payloads are one by places. -/
theorem samePl_pay (hk : IsObjKind k) {a b : (okind k).σ} (R : ∀ j < nrows k, (dreq k).testBit j = true → SameRV i (drowId k j) ((okind k).get a j) ((okind k).get b j))
    (R' : ∀ j < nrows k, (dreq k).testBit j = false → SameRV i (drowId k j) ((okind k).get a j) ((okind k).get b j)) : SamePl i ((okind k).pay a) ((okind k).pay b) := by
  have A : ∀ j < nrows k, SameRV i (drowId k j) ((okind k).get a j) ((okind k).get b j) := fun j hj => by
    cases h : (dreq k).testBit j with
    | true => exact R j hj h
    | false => exact R' j hj h
  rcases objKind_cases_pk hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    have r0 := rv_n (κ := 1) (by decide) (A 0 (by decide)); have r1 := rv_s (A 1 (by decide))
    show nameIds _ (.str _ _) = nameIds _ (.str _ _)
    simp only [nameIds]; exact congr (congrArg NameRec.str r0) r1.symm
  ·
    have r0 := rv_0 (A 0 (by decide)); have r1 := rv_n (κ := 1) (by decide) (A 1 (by decide))
    show nameIds _ (.num _ _) = nameIds _ (.num _ _)
    simp only [nameIds]; exact congr (congrArg NameRec.num r1) r0.symm
  ·
    have r0 := rv_n (κ := 1) (by decide) (A 0 (by decide))
    have r1 := rv_l (κ := 2) (A 1 (by decide))
    exact show ConLeche.Frontend.ExprRec.const _ _ = ConLeche.Frontend.ExprRec.const _ _ from congr (congrArg _ r0) r1
  ·
    have r0 := rv_n (κ := 3) (by decide) (A 0 (by decide))
    have r1 := rv_n (κ := 3) (by decide) (A 1 (by decide))
    exact show ConLeche.Frontend.ExprRec.app _ _ = ConLeche.Frontend.ExprRec.app _ _ from congr (congrArg _ r1) r0
  ·
    have r0 := rv_i (A 0 (by decide))
    have r1 := rv_n (κ := 3) (by decide) (A 1 (by decide))
    have r3 := rv_n (κ := 3) (by decide) (A 3 (by decide))
    exact show ConLeche.Frontend.ExprRec.lam 0 _ _ _ = ConLeche.Frontend.ExprRec.lam 0 _ _ _ from congr (congr (congrArg _ r0.symm) r3) r1
  ·
    have r0 := rv_i (A 0 (by decide))
    have r1 := rv_n (κ := 3) (by decide) (A 1 (by decide))
    have r3 := rv_n (κ := 3) (by decide) (A 3 (by decide))
    exact show ConLeche.Frontend.ExprRec.forallE 0 _ _ _ = ConLeche.Frontend.ExprRec.forallE 0 _ _ _ from congr (congr (congrArg _ r0.symm) r3) r1
  ·
    have r0 := rv_n (κ := 3) (by decide) (A 0 (by decide))
    have r2 := rv_b (A 2 (by decide))
    have r3 := rv_n (κ := 3) (by decide) (A 3 (by decide))
    have r4 := rv_n (κ := 3) (by decide) (A 4 (by decide))
    exact show ConLeche.Frontend.ExprRec.letE 0 _ _ _ _ = ConLeche.Frontend.ExprRec.letE 0 _ _ _ _ from congr (congr (congr (congrArg _ r3) r4) r0) r2.symm
  ·
    have r0 := rv_0 (A 0 (by decide))
    have r1 := rv_n (κ := 3) (by decide) (A 1 (by decide))
    have r2 := rv_n (κ := 1) (by decide) (A 2 (by decide))
    exact show ConLeche.Frontend.ExprRec.proj _ _ _ = ConLeche.Frontend.ExprRec.proj _ _ _ from congr (congr (congrArg _ r2) r0.symm) r1
  ·
    have r0 := rv_b (A 0 (by decide))
    have r1 := rv_l (κ := 1) (A 1 (by decide))
    have r2 := rv_n (κ := 1) (by decide) (A 2 (by decide))
    have r3 := rv_n (κ := 3) (by decide) (A 3 (by decide))
    have c : cvIds i.r.names.word i.r.exprs.word b.cv = cvIds i.m.names.word i.m.exprs.word a.cv := by
      unfold cvIds; exact congr (congr (congrArg ConLeche.Frontend.CVRec.mk r2) r1) r3
    exact show ConLeche.Frontend.DeclRec.ax _ _ = ConLeche.Frontend.DeclRec.ax _ _ from congr (congrArg _ c) r0.symm
  ·
    have r1 := rv_h (A 1 (by decide))
    have r2 := rv_l (κ := 1) (A 2 (by decide))
    have r3 := rv_n (κ := 1) (by decide) (A 3 (by decide))
    have r4 := rv_s (A 4 (by decide))
    have r5 := rv_n (κ := 3) (by decide) (A 5 (by decide))
    have r6 := rv_n (κ := 3) (by decide) (A 6 (by decide))
    have c : cvIds i.r.names.word i.r.exprs.word b.cv = cvIds i.m.names.word i.m.exprs.word a.cv := by
      unfold cvIds; exact congr (congr (congrArg ConLeche.Frontend.CVRec.mk r3) r2) r5
    exact show ConLeche.Frontend.DeclRec.defn _ _ _ _ = ConLeche.Frontend.DeclRec.defn _ _ _ _ from congr (congr (congr (congrArg _ c) r6) r1.symm) r4.symm
  ·
    have r1 := rv_l (κ := 1) (A 1 (by decide))
    have r2 := rv_n (κ := 1) (by decide) (A 2 (by decide))
    have r3 := rv_n (κ := 3) (by decide) (A 3 (by decide))
    have r4 := rv_n (κ := 3) (by decide) (A 4 (by decide))
    have c : cvIds i.r.names.word i.r.exprs.word b.cv = cvIds i.m.names.word i.m.exprs.word a.cv := by
      unfold cvIds; exact congr (congr (congrArg ConLeche.Frontend.CVRec.mk r2) r1) r3
    exact show ConLeche.Frontend.DeclRec.thm _ _ = ConLeche.Frontend.DeclRec.thm _ _ from congr (congrArg _ c) r4
  ·
    have r1 := rv_b (A 1 (by decide))
    have r2 := rv_l (κ := 1) (A 2 (by decide))
    have r3 := rv_n (κ := 1) (by decide) (A 3 (by decide))
    have r4 := rv_n (κ := 3) (by decide) (A 4 (by decide))
    have r5 := rv_n (κ := 3) (by decide) (A 5 (by decide))
    have c : cvIds i.r.names.word i.r.exprs.word b.cv = cvIds i.m.names.word i.m.exprs.word a.cv := by
      unfold cvIds; exact congr (congr (congrArg ConLeche.Frontend.CVRec.mk r3) r2) r4
    exact show ConLeche.Frontend.DeclRec.opaq _ _ _ = ConLeche.Frontend.DeclRec.opaq _ _ _ from congr (congr (congrArg _ c) r5) r1.symm
  ·
    have r0 := rv_s (A 0 (by decide))
    have r1 := rv_l (κ := 1) (A 1 (by decide))
    have r2 := rv_n (κ := 1) (by decide) (A 2 (by decide))
    have r3 := rv_n (κ := 3) (by decide) (A 3 (by decide))
    have c : cvIds i.r.names.word i.r.exprs.word b.cv = cvIds i.m.names.word i.m.exprs.word a.cv := by
      unfold cvIds; exact congr (congr (congrArg ConLeche.Frontend.CVRec.mk r2) r1) r3
    exact show ConLeche.Frontend.DeclRec.quot _ _ = ConLeche.Frontend.DeclRec.quot _ _ from congr (congrArg _ c) r0.symm

/-- **THE OBJECT'S END**: every row that the kind asks for is seen. -/
theorem ObjG.close (h : ObjG i k okvs seen st) (hk : IsObjKind k) (hlt : seen < 2 ^ nrows k) (hreq : seen &&& dreq k = dreq k) :
    ∃ plN, decodeObject (okind k).fields (okind k).req (okind k).init (okind k).pay (.obj okvs) = .ok plN ∧ SamePl i plN ((okind k).pay st) := by
  obtain ⟨⟨stN, h1, h2⟩, -⟩ := h
  have eqR : ∀ {κ : Nat} (a : RV), (∀ n, a ≠ .nat n) → (∀ l, a ≠ .nats l) → SameRV i κ a a := fun {κ} a hn hl => by
    cases a with
    | nat n => exact absurd rfl (hn n)
    | nats l => exact absurd rfl (hl l)
    | _ => rfl
  refine ⟨_, dec_close_po hk h1 hlt hreq, samePl_pay hk (fun j hj hb => (h2 j hj).1 (bit_po hreq hb)) fun j hj hb => ?_⟩
  cases hs : seen.testBit j with
  | true => exact (h2 j hj).1 hs
  | false =>
    rw [(h2 j hj).2 hs]
    refine eqR _ ?_ ?_ <;> (
      revert hb hj
      rcases objKind_cases_pk hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro hj hb <;>
        (have hj7 : j < 7 := Nat.lt_of_lt_of_le hj (by decide)
         have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
         rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd hb (by decide) | exact absurd hj (by decide) | (intro _ e; cases e)))

end ConLecheX86.F2.Prove.F1.Gap.PgL
