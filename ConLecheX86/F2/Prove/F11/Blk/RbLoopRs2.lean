import ConLecheX86.F2.Prove.F11.Blk.RbLoopTl2
import ConLecheX86.F2.Prove.F11.Blk.RbRO2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockModel2
import X86WP.Heap.LendContract
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE)
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 TierI IArgs ISig ibC)
open ConLecheX86.F2.Prove.F11.Blk.RbCut
open ConLecheX86.F2.Prove.F11.Blk.RbLoops
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

namespace ConLecheX86.F2.Prove.F11.Blk.RbRs
open_if_ns ConLecheX86.Prove.F11.Blk.RbRs ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

/-! ## The model: `recTargetOf`'s answer is at most `|names|` -/

section Model

variable {σ : Type} [IndCtx σ]

theorem fail_ne {β : Type} {s s' : σ} {b : β} :
    ¬ ((failDanglingE : AM σ β) s = .ok (b, s')) := by
  intro h
  have e : (failDanglingE : AM σ β) s = .error (CheckError.internal "arena: dangling expression handle").exit := rfl
  rw [e] at h
  cases h

theorem recTargetOf_le {names : List Handle} {mI : Nat} {ty : Handle} {s s' : σ} {r : Nat}
    (h : (recTargetOf names mI ty : AM σ Nat) s = .ok (r, s')) : r ≤ names.length := by
  rw [RbmAux.recTargetOf_eq'] at h
  obtain ⟨o, s1, -, h2⟩ := RbmAux.bind_ok h
  rcases o with _ | q
  · rw [(RbmAux.pure_ok h2).1]; exact Nat.le_refl _
  · obtain ⟨tg, s2, -, h3⟩ := RbmAux.bind_ok h2
    by_cases ht : (tg == ETag.forallE) = true
    · rw [if_pos ht] at h3
      obtain ⟨o2, s3, -, h4⟩ := RbmAux.bind_ok h3
      rcases o2 with _ | ⟨dom, bd⟩
      · exact absurd h4 fail_ne
      · obtain ⟨hd, s4, -, h5⟩ := RbmAux.bind_ok h4
        obtain ⟨tg2, s5, -, h6⟩ := RbmAux.bind_ok h5
        by_cases ht2 : (tg2 == ETag.const) = true
        · rw [if_pos ht2] at h6
          obtain ⟨o3, s6, -, h7⟩ := RbmAux.bind_ok h6
          rcases o3 with _ | ⟨n, us⟩
          · exact absurd h7 fail_ne
          · dsimp only at h7
            rcases hf : names.findIdx? (· == n) with _ | i
            · rw [hf] at h7; rw [(RbmAux.pure_ok h7).1]; exact Nat.le_refl _
            · rw [hf] at h7; rw [(RbmAux.pure_ok h7).1]
              obtain ⟨hi, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
              exact Nat.le_of_lt hi
        · rw [if_neg ht2] at h6; rw [(RbmAux.pure_ok h6).1]; exact Nat.le_refl _
    · rw [if_neg ht] at h3; rw [(RbmAux.pure_ok h3).1]; exact Nat.le_refl _

end Model

/-! ## REC record `j` in BLOCK -/

section Rec

theorem membersWords_R : ∀ (C : List (CValH × Nat × Nat × Bool × List RecRuleH)),
    F1.Decl.membersWords (C.map RbmAux.rI) = (C.map fun r => 4 + 2 * r.2.2.2.2.length).sum
  | [] => rfl
  | a :: A => by
    simp only [List.map_cons, F1.Decl.membersWords, membersWords_R A, F1.Decl.ciWords, RbmAux.rI, List.sum_cons]

theorem sum_take_le (l : List Nat) (n : Nat) : (l.take n).sum ≤ l.sum := by
  conv => rhs; rw [← List.take_append_drop n l]
  rw [List.sum_append]; lia

theorem recW_succ (rs : List (CValH × Nat × Nat × Bool × List RecRuleH)) (nT nC j : Nat)
    {r : CValH × Nat × Nat × Bool × List RecRuleH} (hj : rs[j]? = some r) :
    recW rs nT nC (j + 1) = recW rs nT nC j + (4 + 2 * r.2.2.2.2.length) := by
  simp only [recW, List.take_succ, hj, Option.toList_some, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  lia

/-- REC record `j` ends below `top`. -/
theorem rec_end {bw : List (BitVec 64)} {top o : Nat} {block : List CInfoH} (h : F1.Decl.BlockAt bw top o block)
    {j : Nat} (hj : j < (parts block).2.2.length) :
    o + recW (parts block).2.2 (hT bw o) (hC bw o) (j + 1) ≤ top := by
  have htop : o + 1 + F1.Decl.membersWords block ≤ top := by
    obtain ⟨_, _, _, _, _, _, _, _, _, htop, _⟩ := h
    exact htop
  obtain ⟨A, B, C, hb, hA, hB, -, -⟩ := RbmAux.decomp h
  subst hb
  rw [RbmAux.parts_eq] at hj ⊢
  rw [RbmAux.membersWords_append, RbmAux.membersWords_append, RbmAux.membersWords_T, RbmAux.membersWords_C,
    membersWords_R] at htop
  have hs := sum_take_le (C.map fun r => 4 + 2 * r.2.2.2.2.length) (j + 1)
  rw [← List.map_take] at hs
  simp only [recW]
  lia

end Rec

/-! ## `ib_rec_target` with the names lent read-only -/

section Lend

theorem lends_w32 (a : BitVec 64) (vs : List (BitVec 32)) :
    Lends (X86WP.Heap.pointsToWords32 a vs) (pointsToWords32RO a vs) := by
  induction vs generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil, pointsToWords32RO_nil]; exact Lends.emp
  | cons v vs ih =>
    rw [X86WP.Heap.pointsToWords32_cons, pointsToWords32RO_cons]
    exact Lends.sepConj (Lends.pointsTo32 a v) (ih _)

variable [XHost]

theorem noRO_words32U (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (X86WP.Heap.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil]; exact SepProp.NoRO.emp
  | cons v vs ih =>
    rw [X86WP.Heap.pointsToWords32_cons]; exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

/-- What the caller lends: the names, owned. -/
def rtOwn (x : G0.TArgs RState) (_ : MachineData) : SepProp := X86WP.Heap.pointsToWords32 x.p x.vs

/-- What `ib_rec_target` sees of them: read-only. -/
def rtLent (x : G0.TArgs RState) (_ : MachineData) : SepProp := pointsToWords32RO x.p x.vs

/-- The rest of `ib_rec_target`'s memory: the arena, the `S_IB_TOP` word, the stack area. -/
def rtQ (x : G0.TArgs RState) (t : MachineData) : SepProp :=
  G0.Arena t.regs.r15.toBitVec x.img ∗ ((t.regs.r14.toBitVec + 944#64) ↦₆₄ x.top) ∗ G0.StackMem x.lo t

/-- `ib_rec_target` with the names lent from owned cells. -/
def rtLC (T : TierI) : Contract (G0.TArgs RState) :=
  lendC (@G0.recTargetC _ RState T.I) rtOwn rtQ (fun x t _ => rtQ x t)

theorem rtLC_meets {T : TierI} {e : Int64} (h : (@G0.recTargetC _ RState T.I).Meets 0 e) : (rtLC T).Meets 0 e :=
  meets_lend h rtOwn rtLent rtQ (fun x t _ => rtQ x t) (fun _ _ => lends_w32 _ _)
    (fun x t => by
      simp only [rtLent, rtQ, G0.recTargetC, G0.TCells]
      xent)
    (fun x t s => by
      simp only [rtQ, G0.recTargetC, G0.TCells]
      refine SepProp.entails_trans ?_ (sepConj_mono_right (entails_anyHeap (pointsToWords32RO x.p x.vs)))
      xent)
    (fun x t s => (noRO_words32U _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
      (SepProp.NoRO.memRegion _ _)))

end Lend

section Six

theorem putW_lo0_hi (w : BitVec 64) (v : BitVec 32) :
    (putW w 0 .W32 v).toNat / 2 ^ 32 % 2 ^ 32 = w.toNat / 2 ^ 32 % 2 ^ 32 := by
  rw [toNat_putW _ _ _ _ (by decide)]
  have := v.isLt
  have := w.isLt
  simp only [Width.bytes]
  lia

end Six

/-! ## The RS entries -/

section Ent

variable {T : TierI} (a : IArgs T RbA)

/-- The names the names array holds are the members' names. -/
theorem nw_names {nw : List (BitVec 32)} (h : NmUpTo a nw a.a.nT) (hl : (cvTs a).length = a.a.nT) :
    nw.map BitVec.toNat = names a := by
  apply List.ext_getElem
  · simp [h.1, hl]
  · intro i h1 h2
    simp only [List.getElem_map]
    have hi : i < a.a.nT := by simp only [List.length_map, h.1] at h1; exact h1
    have hi' : i < (cvTs a).length := by rw [hl]; exact hi
    have := h.2 i ((cvTs a)[i]'hi') hi (List.getElem?_eq_getElem hi')
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [h.1]; exact hi), Option.getD_some] at this
    exact this

/-- The entries before `j` stay written when entry `j` and the rest are replaced. -/
theorem rsW_old {rw E : List (BitVec 64)} {j j' : Nat} {r : CValH × Nat × Nat × Bool × List RecRuleH}
    (hrw : 6 * j ≤ rw.length) (hj : j' < j) (h : RsW T a rw j' r) : RsW T a (rw.take (6 * j) ++ E) j' r := by
  have g : ∀ i, i < 6 * j → (rw.take (6 * j) ++ E).getD i 0#64 = rw.getD i 0#64 :=
    fun i hi => take_append_getD hi hrw
  have h1 := h.name
  have h2 := h.type
  have h3 := h.mI
  have h4 := h.rP
  have h5 := h.tgt
  have h6 := h.nrules
  simp only [lo32, hi32] at h1 h2 h3 h4 h5 h6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [lo32]; rw [g _ (by lia)]; exact h1
  · simp only [hi32]; rw [g _ (by lia)]; exact h2
  · simp only [lo32]; rw [g _ (by lia)]; exact h3
  · simp only [hi32]; rw [g _ (by lia)]; exact h4
  · simp only [lo32]; rw [g _ (by lia)]; exact h5
  · simp only [hi32]; rw [g _ (by lia)]; exact h6
  · rw [g _ (by lia)]; exact h.lps
  · rw [g _ (by lia)]; exact h.rules
  · rw [g _ (by lia)]; exact h.isK

end Ent

/-! ## The region -/

section RsEntry

theorem ce_r15 (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r15 = s.regs.r15 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]
theorem ce_r14 (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]
theorem ce_rcx (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rcx = s.regs.rcx := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]
theorem ce_rdx (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdx = s.regs.rdx := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]
theorem ce_rdi (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]
theorem ce_rsi (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rsi = s.regs.rsi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]
theorem ce_rsp (s : MachineData) (ra : Int64) :
    (callEntry s ra).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

def rsEntry (D B : List (BitVec 64)) (bb r12 : BitVec 64) (v : BitVec 32) : List (BitVec 64) :=
  let D1 := D.set 0 (putW (D.getD 0 0#64) 0 .W32 (BitVec.setWidth 32 (B.getD 1 0#64 >>> 0)))
  let D2 := D.set 0 (putW (D1.getD 0 0#64) 4 .W32 (BitVec.setWidth 32 (B.getD 2 0#64 >>> 0)))
  let D3 := D2.set 1 (putW (D2.getD 1 0#64) 0 .W32 (BitVec.setWidth 32 (B.getD 3 0#64 >>> 0)))
  let D4 := D2.set 1 (putW (D3.getD 1 0#64) 4 .W32 (BitVec.setWidth 32 (B.getD 3 0#64 >>> 32)))
  let D5 := D4.set 2 (putW (D4.getD 2 0#64) 4 .W32 (BitVec.setWidth 32 (B.getD 2 0#64 >>> 32)))
  let D6 := D5.set 3 (bb + BitVec.setWidth 64 (BitVec.setWidth 32 (B.getD 1 0#64 >>> 32)) * 8#64)
  let D7 := D6.set 4 (r12 + 32#64)
  let D8 := D7.set 5 ((0#64).replaceLow
    (BitVec.ofNat 8 (!(BitVec.setWidth 32 (B.getD 0 0#64 >>> 0) &&& 256#32 == 0#32)).toNat))
  D8.set 2 (putW (D8.getD 2 0#64) 0 .W32 v)

theorem rsEntry_len (D B : List (BitVec 64)) (bb r12 : BitVec 64) (v : BitVec 32) :
    (rsEntry D B bb r12 v).length = D.length := by
  simp [rsEntry]

theorem rsEntry_get {D B : List (BitVec 64)} {bb r12 : BitVec 64} {v : BitVec 32} (hD : 6 ≤ D.length) :
    (rsEntry D B bb r12 v).getD 0 0#64 = putW (putW (D.getD 0 0#64) 0 .W32 (BitVec.setWidth 32 (B.getD 1 0#64 >>> 0)))
      4 .W32 (BitVec.setWidth 32 (B.getD 2 0#64 >>> 0)) ∧
    (rsEntry D B bb r12 v).getD 1 0#64 = putW (putW (D.getD 1 0#64) 0 .W32 (BitVec.setWidth 32 (B.getD 3 0#64 >>> 0)))
      4 .W32 (BitVec.setWidth 32 (B.getD 3 0#64 >>> 32)) ∧
    (rsEntry D B bb r12 v).getD 2 0#64 =
      putW (putW (D.getD 2 0#64) 4 .W32 (BitVec.setWidth 32 (B.getD 2 0#64 >>> 32))) 0 .W32 v ∧
    (rsEntry D B bb r12 v).getD 3 0#64 = bb + BitVec.setWidth 64 (BitVec.setWidth 32 (B.getD 1 0#64 >>> 32)) * 8#64 ∧
    (rsEntry D B bb r12 v).getD 4 0#64 = r12 + 32#64 ∧
    (rsEntry D B bb r12 v).getD 5 0#64 = (0#64).replaceLow
      (BitVec.ofNat 8 (!(BitVec.setWidth 32 (B.getD 0 0#64 >>> 0) &&& 256#32 == 0#32)).toNat) := by
  simp only [rsEntry, List.getD_eq_getElem?_getD, List.getElem?_set]
  simp [show 0 < D.length by lia, show 1 < D.length by lia, show 2 < D.length by lia,
    show 3 < D.length by lia, show 4 < D.length by lia, show 5 < D.length by lia]

theorem isK_word (x : BitVec 64) (k : Bool) (h : x.toNat = 3 + 256 * k.toNat) :
    ((0#64).replaceLow (BitVec.ofNat 8 (!(BitVec.setWidth 32 (x >>> 0) &&& 256#32 == 0#32)).toNat)).toNat =
      k.toNat := by
  cases k
  · have hx : x = 3#64 := BitVec.eq_of_toNat_eq (by rw [h]; rfl)
    subst hx; decide
  · have hx : x = 259#64 := BitVec.eq_of_toNat_eq (by rw [h]; rfl)
    subst hx; decide

/-- **The new RS entry** `j` meets `RsW`. -/
theorem rsW_new {T : TierI} (a : IArgs T RbA) {rw : List (BitVec 64)} {j : Nat} {cv : CValH} {maj pre : Nat}
    {isK : Bool} {rules : List RecRuleH} {r12 : BitVec 64} {v : BitVec 32}
    (h12 : r12 = recA a j)
    (hmat : F1.Decl.MemberAt a.a.b.bw a.a.b.top (a.a.o + recW (recs a) a.a.nT a.a.nC j)
      (.recInfo cv maj pre isK rules))
    (htgt : @recTargetOf RState T.I (names a) maj cv.type a.σ = .ok (v.toNat, a.σ))
    (hrw : 6 * j + 6 ≤ rw.length) :
    RsW T a (rw.take (6 * j) ++ rsEntry (rw.drop (6 * j)) (a.a.b.bw.drop (a.a.o + recW (recs a) a.a.nT a.a.nC j))
      a.a.b.bb r12 v) j (cv, maj, pre, isK, rules) := by
  obtain ⟨hw0, ⟨hn, hlps, hty⟩, hnr, hw3, hmaj, -⟩ := hmat
  have hD : 6 ≤ (rw.drop (6 * j)).length := by simp; lia
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := rsEntry_get (B := a.a.b.bw.drop (a.a.o + recW (recs a) a.a.nT a.a.nC j))
    (bb := a.a.b.bb) (r12 := r12) (v := v) hD
  have hrw' : 6 * j ≤ rw.length := by lia
  have g0 := take_append_getD_r (E := rsEntry (rw.drop (6 * j)) (a.a.b.bw.drop (a.a.o + recW (recs a) a.a.nT a.a.nC j))
      a.a.b.bb r12 v) 0 hrw'
  have g1 := take_append_getD_r (E := rsEntry (rw.drop (6 * j)) (a.a.b.bw.drop (a.a.o + recW (recs a) a.a.nT a.a.nC j))
      a.a.b.bb r12 v) 1 hrw'
  have g2 := take_append_getD_r (E := rsEntry (rw.drop (6 * j)) (a.a.b.bw.drop (a.a.o + recW (recs a) a.a.nT a.a.nC j))
      a.a.b.bb r12 v) 2 hrw'
  have g3 := take_append_getD_r (E := rsEntry (rw.drop (6 * j)) (a.a.b.bw.drop (a.a.o + recW (recs a) a.a.nT a.a.nC j))
      a.a.b.bb r12 v) 3 hrw'
  have g4 := take_append_getD_r (E := rsEntry (rw.drop (6 * j)) (a.a.b.bw.drop (a.a.o + recW (recs a) a.a.nT a.a.nC j))
      a.a.b.bb r12 v) 4 hrw'
  have g5 := take_append_getD_r (E := rsEntry (rw.drop (6 * j)) (a.a.b.bw.drop (a.a.o + recW (recs a) a.a.nT a.a.nC j))
      a.a.b.bb r12 v) 5 hrw'
  simp only [Nat.add_zero] at g0
  simp only [drop_getD, Nat.add_zero] at e0 e1 e2 e3 e4 e5
  have hlt3 := (a.a.b.bw.getD (a.a.o + recW (recs a) a.a.nT a.a.nC j + 3) 0#64).isLt
  have hlt2 := (a.a.b.bw.getD (a.a.o + recW (recs a) a.a.nT a.a.nC j + 2) 0#64).isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [lo32]; rw [g0, e0]
    rw [BitVec.toNat_setWidth, putW_hi4_lo, putW_lo0, BitVec.toNat_setWidth, BitVec.ushiftRight_zero]
    exact hn
  · simp only [hi32]; rw [g0, e0]
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, putW_hi4_hi,
      BitVec.toNat_setWidth, BitVec.ushiftRight_zero]
    exact hty
  · simp only [lo32]; rw [g1, e1]
    rw [BitVec.toNat_setWidth, putW_hi4_lo, putW_lo0, BitVec.toNat_setWidth, BitVec.ushiftRight_zero, hw3]
    lia
  · simp only [hi32]; rw [g1, e1]
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, putW_hi4_hi,
      BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [hw3] at hlt3 ⊢
    lia
  · simp only [lo32]; rw [g2, e2]
    rw [BitVec.toNat_setWidth, putW_lo0]
    exact htgt
  · simp only [hi32]; rw [g2, e2]
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, putW_lo0_hi, putW_hi4_hi,
      BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    lia
  · rw [g3, e3]
    exact ⟨_, by rw [lps_addr], hlps⟩
  · rw [g4, e4, h12]
  · rw [g5, e5]
    exact isK_word _ _ hw0

theorem tgt_of {T : TierI} {L L' : List Handle} {X X' : Nat} {Y Y' : Handle} {σ : RState} {rv v : Nat}
    (h : @recTargetOf RState T.I L X Y σ = .ok (rv, σ)) (hL : L = L') (hX : X = X') (hY : Y = Y') (hv : rv = v) :
    @recTargetOf RState T.I L' X' Y' σ = .ok (v, σ) := by
  subst hL hX hY hv; exact h

end RsEntry

section RRs

variable [XHost] {T : TierI} {nd : Nat}

/-- A 32-bit load at the lower or the upper half of a word of a read-only list, stated with its access right before its step. -/
theorem wpS_ro32 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    {a ea : BitVec 64} {ws : List (BitVec 64)} {v : BitVec 32} (i o : Nat) (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F)
    (he : ea = a + BitVec.ofNat 64 (8 * i + o)) (hi : i < ws.length) (ho : o + 4 ≤ 8)
    (hv : BitVec.setWidth 32 (ws.getD i 0#64 >>> (8 * o)) = v) (hacc : RdOK ea 4)
    (k : MemRd (Satisfies P) ea .W32 v → RdOK ea 4 → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := by
  refine k ?_ hacc
  rw [ConLecheX86.WordArrays.wordsRO_split a ws i hi, ConLecheX86.WordArrays.ofNat_mul8, SepProp.sepConj_left_comm, sepConj_assoc] at h
  have h1 := MemRd.of_pts64RO_at (w := .W32) (off := o) h ho
  rw [wordOfBytes_bytesW64 _ _ _ ho] at h1
  rw [← hv, he, ← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc]
  exact h1

set_option maxHeartbeats 20000000 in
theorem r_rs {kk : Nat} (hk : XInfixAt RbCode.code kk) (a : IArgs T RbA) (R : SepProp) (ra : Int64)
    (t : MachineData) (j : Nat) (w : W T)
    (hrt : (@G0.recTargetC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_rec_target")) (hnd : 32 ≤ nd) :
    (cuts T nd a R ra t).Region ((readBlockIC T nd).Outcome 0 a R ra t) (.rs j w) := by
  xenter hk
  have hfx := hpre.toFx
  obtain ⟨hargs, hacc0⟩ := hfx.ent
  obtain ⟨hS0, hB0, ⟨⟨hS1, -, -, -, hblk, htopl, hnw, hlive⟩, -⟩, hrep, -, -, hneed, -⟩ := hargs
  obtain ⟨hkacc, hroomacc, ⟨hbacc, hS1112⟩, harea⟩ := hacc0
  have hnR0 := hfx.nR0
  have hle0 := hpre.le
  have hfit := hfx.fit
  have hroom := hfx.room.le2
  have hnT16 : a.a.nT < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have hnR16 : a.a.nR < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have hrwl : w.rw.length = 6 * a.a.nR := hpre.rs.1
  have hWr := hroomacc.2.2.2
  have hrbpN : s.regs.rbp.toBitVec.toNat = a.a.nR - j := by
    rw [hpre.rbp, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
  have hr13 : s.regs.r13.toBitVec = rsA a + BitVec.ofNat 64 (8 * (6 * j)) := by
    rw [hpre.r13]; congr 2; lia
  have hround : 4 * a.a.nT ≤ round8 (4 * a.a.nT) := by unfold round8; lia
  have hTn := t.regs.rsp.toBitVec.isLt
  have hspT : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72#64 := by rw [hfx.sp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have ⟨hr72, hw72⟩ := StackArea.guard (slack := 72) harea (by simp only [rbSig] at hneed; lia)
  rw [← hspT, show 72 + 8 = 80 from rfl] at hr72 hw72
  simp only [memR, MemL, Frm, Core, RecsR, rbSig, Blk.cells, IbList] at hmem ⊢
  rw [← words_join (rsA a) w.rw (6 * j) (by lia), ← hr13] at hmem ⊢
  by_cases hj : j < a.a.nR
  ·
    have hrl : (recs a).length = a.a.nR := (parts_len hblk).2.2
    obtain ⟨r, hr⟩ : ∃ r, (recs a)[j]? = some r := ⟨_, List.getElem?_eq_getElem (by lia)⟩
    have hmat := rec_at hblk hr
    have hend : a.a.o + recW (recs a) a.a.nT a.a.nC (j + 1) ≤ a.a.b.top :=
      rec_end hblk (j := j) (by show j < (recs a).length; lia)
    have hsucc := recW_succ (recs a) a.a.nT a.a.nC j hr
    have hp4 : a.a.o + recW (recs a) a.a.nT a.a.nC j + 4 ≤ a.a.b.bw.length := by lia
    have hp : a.a.o + recW (recs a) a.a.nT a.a.nC j ≤ a.a.b.bw.length := by lia
    have hr12 : s.regs.r12.toBitVec =
        a.a.b.bb + BitVec.ofNat 64 (8 * (a.a.o + recW (recs a) a.a.nT a.a.nC j)) := by
      rw [hpre.r12]; simp only [recA, RbA.a]; rw [add_ofNat]; congr 2; lia
    rw [← words_joinRO a.a.b.bb a.a.b.bw (a.a.o + recW (recs a) a.a.nT a.a.nC j) hp, ← hr12] at hmem ⊢
    have hR12 : RdOK s.regs.r12.toBitVec 32 := by rw [hr12]; exact hbacc.sub _ 32 (by lia)
    have hr13o : s.regs.r13.toBitVec = a.rt + BitVec.ofNat 64 (72 + 40 * a.a.nT + 24 * a.a.nC + 48 * j) := by
      rw [hr13]; simp only [rsA]; rw [add_ofNat]; congr 2; lia
    have h13x : WrOK s.regs.r13.toBitVec 48 := by rw [hr13o]; exact hWr.sub _ 48 (by lia)
    have hR13 : RdOK s.regs.r13.toBitVec 48 := RdOK.of_wr h13x
    have hS14 : s.regs.r14.toBitVec = a.a.S := by rw [hfx.r14]; exact hS1
    rw [← hS14] at hmem hS1112 ⊢
    have hrbx : s.regs.rbx.toBitVec = a.rt := hpre.rbx
    have hRh : RdOK s.regs.rbx.toBitVec 72 := by
      rw [hrbx]; have := (RdOK.of_wr hWr).sub 0 72 (by lia); simpa using this
    rw [show (hA a ↦₆₄* w.hdr) = (s.regs.rbx.toBitVec ↦₆₄* w.hdr) by rw [hrbx]] at hmem ⊢
    have hhdl : w.hdr.length = 9 := hpre.hdr.len
    have hdl : (a.a.b.bw.drop (a.a.o + recW (recs a) a.a.nT a.a.nC j)).length =
        a.a.b.bw.length - (a.a.o + recW (recs a) a.a.nT a.a.nC j) := List.length_drop
    have hdl2 : (w.rw.drop (6 * j)).length = 6 * a.a.nR - 6 * j := by rw [List.length_drop, hrwl]
    clear hr13 hr13o
    have hneed' : a.lo.toNat + (80 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
    have hspN : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
      have h1 := congrArg BitVec.toNat hfx.sp
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
      have := s.regs.rsp.toBitVec.isLt
      have := harea.2.1
      lia
    have hal := hfx.al
    have hstk0 : StackAt 0 (t.regs.rsp.toBitVec - BitVec.ofNat 64 80) :=
      (harea.below (n := 80) (by lia)).guard (slack := 0) (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    have e80 : t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8 := by rw [hfx.sp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hsub8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
    rw [memRegion_split_below (lo := a.lo) (r := s.regs.rsp.toBitVec) (n := 8) (by lia)] at hmem ⊢
    have h15 : s.regs.r15.toBitVec = a.B := by rw [hfx.r15]; exact hB0
    have h14 : s.regs.r14.toBitVec = a.S := by rw [hfx.r14]; exact hS0
    have hSS : a.a.S = a.S := hS1.symm.trans hS0
    have hrm : r ∈ recs a := List.mem_of_getElem? hr
    obtain ⟨d, hd, hdcv, -⟩ := mem_rec hblk hrm
    have hwf : a.σ.store.WF := hfx.rep.1.wf
    have hcvl := hlive.cv d hd
    rw [hdcv] at hcvl
    have hmat' : F1.Decl.MemberAt a.a.b.bw a.a.b.top (a.a.o + recW (recs a) a.a.nT a.a.nC j)
        (.recInfo r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2) := hmat
    have hcv := hmat'.2.1
    have hw3 := hmat'.2.2.2.1
    have hmaj := hmat'.2.2.2.2.1
    have hcl : (cvTs a).length = a.a.nT := (parts_len hblk).1
    have hnwN : w.nw.map BitVec.toNat = names a := nw_names a hpre.nm hcl
    have hnwl : w.nw.length = a.a.nT := hpre.nm.1
    have hk0 := hpre.hdr.k
    simp only [lo32, BitVec.toNat_setWidth] at hk0
    have E0 := fun (_ : Unit) => (⟨⟨hS0, hB0, hS1, hnw, hneed, hnR0, hfit, hroom, hnT16⟩, ⟨hnR16, hrwl, hround, hTn,
        hspT, hrl, hr, hend, hsucc⟩, ⟨hr12, hS14, hrbx, hal, e80, h15, h14, hSS, hdcv⟩, ⟨hw3, hmaj, hcl, hnwN, hnwl,
        hk0⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
    clear hS0 hB0 hS1 hnw hneed hnR0 hfit hroom hnT16 hnR16 hrwl hround hTn hspT hrl hr hend hsucc hr12 hS14 hrbx hal
      e80 h15 h14 hSS hdcv hw3 hmaj hcl hnwN hnwl hk0
    xstep 3
    rotate_left 1
    refine wpS_ro32 (a := s.regs.r12.toBitVec) (ws := List.drop (a.a.o + recW (recs a) a.a.nT a.a.nC j) a.a.b.bw) (ea := s.regs.r12.toBitVec + 8#64) (v := BitVec.setWidth 32 ((List.drop (a.a.o + recW (recs a) a.a.nT a.a.nC j) a.a.b.bw).getD 1 0#64 >>> 0)) 1 0
      (by xent) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia) (by decide) rfl (RdOK.within hR12 (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (fun hl1 ha1 => ?_)
    xstep 2
    clear hl1 ha1
    refine wpS_ro32 (a := s.regs.r12.toBitVec) (ws := List.drop (a.a.o + recW (recs a) a.a.nT a.a.nC j) a.a.b.bw) (ea := s.regs.r12.toBitVec + 16#64) (v := BitVec.setWidth 32 ((List.drop (a.a.o + recW (recs a) a.a.nT a.a.nC j) a.a.b.bw).getD 2 0#64 >>> 0)) 2 0
      (by xent) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia) (by decide) rfl (RdOK.within hR12 (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (fun hl2 ha2 => ?_)
    xstep 2
    clear hl2 ha2
    refine wpS_ro32 (a := s.regs.r12.toBitVec) (ws := List.drop (a.a.o + recW (recs a) a.a.nT a.a.nC j) a.a.b.bw) (ea := s.regs.r12.toBitVec + 24#64) (v := BitVec.setWidth 32 ((List.drop (a.a.o + recW (recs a) a.a.nT a.a.nC j) a.a.b.bw).getD 3 0#64 >>> 0)) 3 0
      (by xent) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia) (by decide) rfl (RdOK.within hR12 (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (fun hl3 ha3 => ?_)
    xstep 2
    clear hl3 ha3
    refine wpS_ro32 (a := s.regs.r12.toBitVec) (ws := List.drop (a.a.o + recW (recs a) a.a.nT a.a.nC j) a.a.b.bw) (ea := s.regs.r12.toBitVec + 28#64) (v := BitVec.setWidth 32 ((List.drop (a.a.o + recW (recs a) a.a.nT a.a.nC j) a.a.b.bw).getD 3 0#64 >>> 32)) 3 4
      (by xent) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia) (by decide) rfl (RdOK.within hR12 (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (fun hl4 ha4 => ?_)
    xstep 2
    clear hl4 ha4
    refine wpS_ro32 (a := s.regs.r12.toBitVec) (ws := List.drop (a.a.o + recW (recs a) a.a.nT a.a.nC j) a.a.b.bw) (ea := s.regs.r12.toBitVec + 20#64) (v := BitVec.setWidth 32 ((List.drop (a.a.o + recW (recs a) a.a.nT a.a.nC j) a.a.b.bw).getD 2 0#64 >>> 32)) 2 4
      (by xent) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia) (by decide) rfl (RdOK.within hR12 (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (fun hl5 ha5 => ?_)
    xstep 2
    clear hl5 ha5
    refine wpS_ro32 (a := s.regs.r12.toBitVec) (ws := List.drop (a.a.o + recW (recs a) a.a.nT a.a.nC j) a.a.b.bw) (ea := s.regs.r12.toBitVec + 12#64) (v := BitVec.setWidth 32 ((List.drop (a.a.o + recW (recs a) a.a.nT a.a.nC j) a.a.b.bw).getD 1 0#64 >>> 32)) 1 4
      (by xent) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia) (by decide) rfl (RdOK.within hR12 (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (fun hl6 ha6 => ?_)
    xstep 1
    clear hl6 ha6
    xstep 7
    refine wpS_ro32 (a := s.regs.r12.toBitVec) (ws := List.drop (a.a.o + recW (recs a) a.a.nT a.a.nC j) a.a.b.bw) (ea := s.regs.r12.toBitVec) (v := BitVec.setWidth 32 ((List.drop (a.a.o + recW (recs a) a.a.nT a.a.nC j) a.a.b.bw).getD 0 0#64 >>> 0)) 0 0
      (by xent) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia) (by decide) rfl (RdOK.within hR12 (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (fun hl7 ha7 => ?_)
    xstep 5
    clear hl7 ha7
    rotate_left 1
    all_goals obtain ⟨⟨hS0, hB0, hS1, hnw, hneed, hnR0, hfit, hroom, hnT16⟩, ⟨hnR16, hrwl, hround, hTn, hspT, hrl, hr,
                hend, hsucc⟩, ⟨hr12, hS14, hrbx, hal, e80, h15, h14, hSS, hdcv⟩, ⟨hw3, hmaj, hcl, hnwN, hnwl, hk0⟩⟩
                := E0 ()
    · exfalso; rename_i hz; have := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_setWidth, hrbpN, BitVec.toNat_ofNat] at this; lia
    xcallRe (rtLC_meets hrt) with (⟨a.σ, w.x.img, rt5 a, nmA a, w.nw, a.lo⟩ : G0.TArgs RState)
    case room => exact 8
    case hroom => lia
    case hD => lia
    case hmem =>
      simp only [Reg64s.get64, rtLC, lendC, rtOwn, rtQ, G0.StackMem, G0.Arena, MachineData.noMem, ce_r15, ce_r14,
        ce_rsp, hsub8, h15, h14, KCells, StoreCells2, IbRoom]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => exact hfx.df
    case hstk => show StackAt 0 (s.regs.rsp.toBitVec - 8); rw [← e80]; exact hstk0
    case hargs =>
      simp only [rtLC, lendC, G0.recTargetC, MachineData.noMem, ce_rcx, ce_rdi, ce_rsi, ce_rsp, T.store_eq]
      refine ⟨⟨hfx.rep.1.wf2, hfx.rep.1.arena⟩, ?_, by first | trivial | rfl, ?_, by lia, ?_⟩
      · have hl : LiveE a.σ.store r.1.type := hcvl.1.2
        unfold LiveE at hl
        rw [← hcv.2.2] at hl
        simpa [BitVec.toNat_setWidth, drop_getD] using hl
      · simp only [BitVec.toNat_setWidth]
        lia
      · rw [hsub8]; lia
    case hacc =>
      simp only [rtLC, lendC, G0.recTargetC, MachineData.noMem, ce_r15, ce_r14, ce_rsp, G0.ArenaAcc]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h15]; exact hfx.kacc.1.2.1
      · first
          | (rw [h14]; exact RdOK.of_wr hroomacc.2.1)
          | (rw [hS14]; exact RdOK.of_wr hroomacc.2.1)
      · rw [hnwl]; exact (RdOK.of_wr hWr).sub _ _ (by lia)
      · show StackArea a.lo (s.regs.rsp.toBitVec - 8)
        rw [← e80]; exact harea.below (by lia)
    case hend =>
      intro ra' a' s' hg _
      exact hg.elim
    case hret =>
      intro s' hres
      obtain ⟨rv, hrv, hrax⟩ := hres
      simp only [Reg64s.get64]
      have E1 := fun (_ : Unit) => (⟨⟨hS0, hB0, hS1, hnR0, hfit, hrbpN, hspT, hrl, hr⟩, ⟨hsucc, hr12, hS14, hrbx,
          hhdl, hspN, hal, e80, hsub8⟩, ⟨h15, h14, hSS, hdcv, hw3, hcl, hnwN, hnwl, hk0⟩, ⟨hrv, hrax⟩⟩ :
          (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _) ∧ (_ ∧ _))
      clear hS0 hB0 hS1 hnR0 hfit hrbpN hspT hrl hr hsucc hr12 hS14 hrbx hhdl hspN hal e80 hsub8 h15 h14 hSS hdcv hw3
        hcl hnwN hnwl hk0 hrv hrax
      xrun hk
      all_goals obtain ⟨⟨hS0, hB0, hS1, hnR0, hfit, hrbpN, hspT, hrl, hr⟩, ⟨hsucc, hr12, hS14, hrbx, hhdl, hspN, hal,
                  e80, hsub8⟩, ⟨h15, h14, hSS, hdcv, hw3, hcl, hnwN, hnwl, hk0⟩, ⟨hrv, hrax⟩⟩ := E1 ()
      have hr13 : s.regs.r13.toBitVec = rsA a + BitVec.ofNat 64 (8 * (6 * j)) := by
        rw [hpre.r13]; congr 2; lia
      xcut (.rs (j + 1) { w with rw := (w.rw.take (6 * j) ++ rsEntry (w.rw.drop (6 * j))
        (a.a.b.bw.drop (a.a.o + recW (recs a) a.a.nT a.a.nC j)) a.a.b.bb s.regs.r12.toBitVec
        (BitVec.setWidth 32 s'.regs.rax.toBitVec)) })
      · refine
          { toFx := { hfx with df := rfl }, le := by lia, rbp := ?_, r12 := ?_, r13 := ?_, rbx := hpre.rbx,
            hdr := hpre.hdr, ms := hpre.ms, nm := hpre.nm, rs := ?_ }
        · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec - 1#32) =
            BitVec.ofNat 64 (a.a.nR - (j + 1))
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, hrbpN]
          lia
        · show v * 16#64 + s.regs.r12.toBitVec + 32#64 =
            a.a.a + BitVec.ofNat 64 (8 * recW (recs a) a.a.nT a.a.nC (j + 1))
          have e2 := (rsEntry_get (D := w.rw.drop (6 * j)) (B := a.a.b.bw.drop (a.a.o + recW (recs a) a.a.nT a.a.nC j))
            (bb := a.a.b.bb) (r12 := s.regs.r12.toBitVec) (v := BitVec.setWidth 32 s'.regs.rax.toBitVec)
            (by lia)).2.2.1
          have hv' : BitVec.setWidth 64 (BitVec.setWidth 32 ((rsEntry (w.rw.drop (6 * j))
              (a.a.b.bw.drop (a.a.o + recW (recs a) a.a.nT a.a.nC j)) a.a.b.bb s.regs.r12.toBitVec
              (BitVec.setWidth 32 s'.regs.rax.toBitVec)).getD 2 0#64 >>> 32)) = v := hv
          rw [e2] at hv'
          have hlt2 := (a.a.b.bw.getD (a.a.o + recW (recs a) a.a.nT a.a.nC j + 2) 0#64).isLt
          have hnr := hmat'.2.2.1
          have hvN : v.toNat = r.2.2.2.2.length := by
            rw [← hv', BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
              Nat.shiftRight_eq_div_pow, putW_lo0_hi, putW_hi4_hi, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
              Nat.shiftRight_eq_div_pow, drop_getD]
            lia
          rw [hpre.r12, hsucc]
          apply BitVec.eq_of_toNat_eq
          simp only [recA, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hvN]
          lia
        · show s.regs.r13.toBitVec + 48#64 = rsA a + BitVec.ofNat 64 (48 * (j + 1))
          rw [hpre.r13, add_ofNat, show 48 * j + 48 = 48 * (j + 1) by lia]
        · refine ⟨by simp [rsEntry_len]; lia, ?_⟩
          intro j' r' hj' hr'
          by_cases hlt : j' < j
          · exact rsW_old a (by lia) hlt (hpre.rs.2 j' r' hlt hr')
          · have he : j' = j := by lia
            subst he
            rw [hr] at hr'
            cases hr'
            have hrax' : s'.regs.rax.toBitVec.toNat = rv := hrax
            have hle := @recTargetOf_le RState T.I _ _ _ _ _ _ hrv
            simp only [List.length_map, hnwl] at hle
            refine rsW_new (cv := r.1) (maj := r.2.1) (pre := r.2.2.1) (isK := r.2.2.2.1) (rules := r.2.2.2.2)
              a hpre.r12 hmat' (tgt_of hrv hnwN ?_ ?_ ?_) (by lia)
            · simp only [MachineData.noMem, ce_rdx, BitVec.toNat_setWidth, BitVec.ushiftRight_zero, drop_getD]
              rw [hw3]; lia
            · have h2 := hcv.2.2
              simp only [MachineData.noMem, ce_rcx, BitVec.toNat_setWidth, BitVec.ushiftRight_zero, drop_getD]
              first
                | lia
                | (rw [← h2]; lia)
                | simpa [BitVec.toNat_setWidth, drop_getD, Nat.mod_mod_of_dvd] using h2
            · rw [BitVec.toNat_setWidth, hrax']; lia
      · simp only [rtLC, lendC, MachineData.noMem, ce_r15, ce_r14, ce_rsp, hsub8, rtOwn, rtQ, G0.StackMem,
          G0.Arena, h15, h14] at hm
        simp only [memR, MemL, Frm, Core, RecsR, rbSig, Blk.cells, IbList, KCells, StoreCells2, IbRoom, hSS, rsEntry]
        rw [ConLecheX86.WordArrays.pointsToWords64_append, List.length_take, Nat.min_eq_left (by lia : 6 * j ≤ w.rw.length), ← hr13,
          ← words_joinRO a.a.b.bb a.a.b.bw (a.a.o + recW (recs a) a.a.nT a.a.nC j) hp, ← hr12,
          show (hA a ↦₆₄* w.hdr) = (s.regs.rbx.toBitVec ↦₆₄* w.hdr) by rw [hrbx],
          memRegion_split_below (lo := a.lo) (r := s.regs.rsp.toBitVec) (n := 8) (by lia)]
        xsep hm
      · show 12 * ph + (a.a.nR - (j + 1)) < 12 * ph + (a.a.nR - j)
        lia
  ·
    have hjR : j = a.a.nR := by lia
    have E2 := fun (_ : Unit) => (⟨⟨hS0, hB0, hS1, hnR0, hfit, hrwl, hrbpN, hr13, hspT⟩, ⟨hj, hjR⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _))
    clear hS0 hB0 hS1 hnR0 hfit hrwl hrbpN hr13 hspT hj hjR
    xstep 3
    all_goals try (show X86WP.ExitS _ _ _ _; xrun hk)
    all_goals obtain ⟨⟨hS0, hB0, hS1, hnR0, hfit, hrwl, hrbpN, hr13, hspT⟩, ⟨hj, hjR⟩⟩ := E2 ()
    · subst hjR
      xcut (.rsEnd w)
      · exact { hpre with }
      · rw [hr13, words_join (rsA a) w.rw (6 * a.a.nR) (by lia)] at hm
        simp only [memR, MemL, Frm, Core, RecsR, rbSig, Blk.cells, IbList]
        xsep hm
      · show 11 * ph < 12 * ph + (a.a.nR - a.a.nR)
        simp only [ph]; lia
    ·
      exfalso
      rename_i hnz
      have hz : BitVec.setWidth 32 s.regs.rbp.toBitVec = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, hrbpN, BitVec.toNat_ofNat]
        lia
      rw [hz] at hnz
      simp at hnz

end RRs

end ConLecheX86.F2.Prove.F11.Blk.RbRs
