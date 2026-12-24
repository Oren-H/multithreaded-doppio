import ConLecheX86.Plain.F2.Prove.F1.PsLines3Short
import ConLecheX86.Plain.F2.Prove.F1.PsLines3Arg

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec)

open ConLecheX86.Prove.F1.PsLines (off_succ off_lt in_bytes win_cmp win_head win_join lineInv_in win_prefix win_ovl_ie win_lend win_app'
  bytesU_take_length nlf_bytesU nat_in_line rd_at_off)
open ConLecheX86.Prove.F1.Swar

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-! ## Nine digits: the first apart, the other eight by one xor -/

omit [XHost] in
theorem val_nine {L : List (BitVec 8)} (hL : 9 ≤ L.length) : val L 9 = (L[0].toNat - 48) * 10 ^ 8 + val (L.drop 1) 8 := by
  match L, hL with
  | b :: L', hL =>
    have h := ConLecheX86.Hand.Prove.F1.PsLinesPredict.foldl_digitsValue ((L'.take 8).map UInt8.ofBitVec) (10 * 0 + ((UInt8.ofBitVec b).toNat - 0x30))
    have hl : ((L'.take 8).map UInt8.ofBitVec).length = 8 := by
      rw [List.length_map, List.length_take]; simp only [List.length_cons] at hL; omega
    rw [hl] at h
    simp only [val, List.take_succ_cons, List.map_cons, ConLeche.Json.digitsValue, List.foldl_cons, List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero] at h ⊢
    rw [h]
    simp only [Nat.mul_zero, Nat.zero_add]
    rfl

omit [XHost] in
/-- The first byte less 49 is at most 8: a digit that is no `0`. -/
theorem nine_first {L : List (BitVec 8)} {o : Nat} (hL : o < L.length) {c : BitVec 32}
    (hc : c = BitVec.setWidth 32 (wordOfBytes .W8 ((L.drop o).take 1)) - 49#32) (h : (8#32).ult c = false) :
    49 ≤ L[o].toNat ∧ L[o].toNat ≤ 57 ∧ c.toNat = L[o].toNat - 49 := by
  have h1 := ConLecheX86.Prove.F1.byte32_toNat hL
  have h2 := L[o].isLt
  simp only [BitVec.ult, decide_eq_false_iff_not] at h
  have h3 : c.toNat = (2 ^ 32 - 49 + L[o].toNat) % 2 ^ 32 := by rw [hc, BitVec.toNat_sub, h1]; rfl
  rw [show (8#32 : BitVec 32).toNat = 8 from rfl] at h
  omega

omit [XHost] in
/-- **The number of nine digits**, as the code sums it. -/
theorem nine_num {L : List (BitVec 8)} {o : Nat} (hL : o + 9 ≤ L.length) {c : BitVec 32}
    (hc : c = BitVec.setWidth 32 (wordOfBytes .W8 ((L.drop o).take 1)) - 49#32) (h : (8#32).ult c = false)
    (hz : ConLecheX86.Prove.F1.Swar.mk (padB 8 (L.drop (o + 1))) = 0#64) :
    ∃ u, NumAt (L.drop o) 9 u ∧ (∀ X, X = ConLecheX86.Prove.F1.Swar.fold (xw (padB 8 (L.drop (o + 1)))) →
      X.toNat < 10 ^ 8 ∧ u = (c.toNat + 1) * 10 ^ 8 + X.toNat) := by
  obtain ⟨h1, h2, h3⟩ := nine_first (by omega) hc h
  have hD : 8 ≤ (L.drop (o + 1)).length := by rw [List.length_drop]; omega
  have hD9 : 9 ≤ (L.drop o).length := by rw [List.length_drop]; omega
  have l3 := padB_length (D := L.drop (o + 1)) (Nat.le_refl 8) hD
  have hall := (mk_eq_zero_iff (by omega)).1 hz
  have hd : ∀ i (hi : i < 8), IsD ((L.drop (o + 1))[i]'(by omega)) := by
    intro i hi
    have h := hall i hi
    rw [padB_get (Nat.le_refl 8) hD hi, dite_eq_right (by omega)] at h
    exact h
  have hf : ConLecheX86.Prove.F1.Swar.fold (xw (padB 8 (L.drop (o + 1)))) = BitVec.ofNat 64 (val (L.drop (o + 1)) 8) := by
    rw [fold_eight (by omega) hall, val_pad (Nat.le_refl 8) hD hd]
  have hlt := ConLecheX86.Prove.F1.PsNat.val_lt hD hd
  have h9 : ∀ i (hi : i < 9), IsD ((L.drop o)[i]'(by omega)) := by
    intro i hi
    rw [List.getElem_drop]
    by_cases h0 : i = 0
    · subst h0; exact ⟨show 48 ≤ L[o].toNat by omega, show L[o].toNat ≤ 57 by omega⟩
    · have h := hd (i - 1) (by omega)
      rw [List.getElem_drop] at h
      have e : o + 1 + (i - 1) = o + i := by omega
      simpa only [e] using h
  have hb0 : (L.drop o)[0]'(by omega) = L[o] := by rw [List.getElem_drop]; rfl
  have hv := val_nine hD9
  rw [List.drop_drop, hb0] at hv
  refine ⟨val (L.drop o) 9, NumAt.of_isD (by omega) hD9 h9 (Or.inl fun e => ?_), ?_⟩
  · rw [hb0] at e; rw [e] at h1; exact absurd h1 (by decide)
  · intro X hX
    have e : X.toNat = val (L.drop (o + 1)) 8 := by rw [hX, hf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [e]
    exact ⟨hlt, by rw [hv, h3]; omega⟩

omit [XHost] in
theorem nine_sum {C : BitVec 32} {F : BitVec 64} {u : Nat} (hC : (8#32).ult C = false) (hF : F.toNat < 10 ^ 8) (hu : u = (C.toNat + 1) * 10 ^ 8 + F.toNat) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (F + BitVec.setWidth 64 (C * 100000000#32) + 100000000#64)) = BitVec.ofNat 64 u := by
  simp only [BitVec.ult, decide_eq_false_iff_not] at hC
  rw [show (8#32 : BitVec 32).toNat = 8 from rfl] at hC
  have h1 : (C * 100000000#32).toNat = C.toNat * 100000000 := by
    rw [BitVec.toNat_mul, show (100000000#32 : BitVec 32).toNat = 100000000 from rfl]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth, h1,
    show (100000000#64 : BitVec 64).toNat = 100000000 from rfl, BitVec.toNat_ofNat]
  omega

/-! ## The loop's words behind any `w`, `v`; the word for eight digits stands in the list too -/

/-- The words and the kept text `,"fn":` as `z_` reads them, one closed fact. -/
@[irreducible] def LpWv (Q : DataMem → Prop) (S r fw : BitVec 64) : Prop :=
  X86WP.MemRd Q r .W64 fw ∧ X86WP.MemRd Q (S + 2425232#64) .W64 (tailW 8) ∧
    X86WP.MemRd Q (S + 2425128#64) .W64 8536140394893047414#64 ∧ X86WP.MemRd Q (S + 2425136#64) .W64 9259542123273814144#64 ∧
    X86WP.MemRd Q (S + 2425144#64) .W64 71777214294589695#64 ∧ X86WP.MemRd Q (S + 2425152#64) .W64 281470681808895#64 ∧
    X86WP.MemRd Q (S + 2425160#64) .W64 42949672960001#64

section
unseal LpWv
variable {Q : DataMem → Prop} {S r fw : BitVec 64}
omit [XHost] in theorem LpWv.fn (h : LpWv Q S r fw) : X86WP.MemRd Q r .W64 fw := h.1
omit [XHost] in theorem LpWv.tail (h : LpWv Q S r fw) : X86WP.MemRd Q (S + 2425232#64) .W64 (tailW 8) := h.2.1
omit [XHost] in theorem LpWv.w76 (h : LpWv Q S r fw) : X86WP.MemRd Q (S + 2425128#64) .W64 8536140394893047414#64 := h.2.2.1
omit [XHost] in theorem LpWv.w80 (h : LpWv Q S r fw) : X86WP.MemRd Q (S + 2425136#64) .W64 9259542123273814144#64 := h.2.2.2.1
omit [XHost] in theorem LpWv.m1 (h : LpWv Q S r fw) : X86WP.MemRd Q (S + 2425144#64) .W64 71777214294589695#64 := h.2.2.2.2.1
omit [XHost] in theorem LpWv.m2 (h : LpWv Q S r fw) : X86WP.MemRd Q (S + 2425152#64) .W64 281470681808895#64 := h.2.2.2.2.2.1
omit [XHost] in theorem LpWv.m3 (h : LpWv Q S r fw) : X86WP.MemRd Q (S + 2425160#64) .W64 42949672960001#64 := h.2.2.2.2.2.2

theorem lpv_reads {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd}
    {r : BitVec 64} {w : BitVec 32} {v : BitVec 64} {S : BitVec 64} (hS : S = t.regs.r14.toBitVec) :
    LpWv (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g r)) S r g.fn := by
  have h8 := lp_tails (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := q) (g := g) (r := r) (w := w) (v := v) hS (show 2 ≤ 8 by decide) (Nat.le_refl 8)
  rw [show S + BitVec.ofNat 64 8 * 8#64 + 2425168#64 = S + 2425232#64 by
    rw [BitVec.add_assoc]; rfl] at h8
  subst hS
  refine ⟨?_, h8, ?_, ?_, ?_, ?_, ?_⟩ <;> exact MemRd.of_pts64 (by simp only [LoopMem, LpWords]; xent)
end

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
