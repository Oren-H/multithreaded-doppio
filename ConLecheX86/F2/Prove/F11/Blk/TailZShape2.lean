import ConLecheX86.F2.Prove.F11.Blk.TailZCg2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockTailDefs2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockModel2
import ConLecheX86.F2.Prove.F11.Blk.TailLpsBridge2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.Blk.TailZShape
open_if_ns ConLecheX86.Prove.F11.Blk.TailZShape ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

/-! ## Lists: a slice of a `flatMap` -/

/-- Dropping the images of the first `m` elements of a `flatMap` leaves the image of element `m`, then the rest. -/
theorem flatMap_drop_at {α β : Type _} (G : α → List β) : ∀ (l : List α) (m : Nat) (hm : m < l.length),
    (l.flatMap G).drop ((l.take m).flatMap G).length = G l[m] ++ (l.drop (m + 1)).flatMap G
  | a :: t, 0, _ => by simp
  | a :: t, m + 1, hm => by
    simp only [List.take_succ_cons, List.flatMap_cons, List.length_append, List.getElem_cons_succ,
      List.drop_succ_cons]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
    exact flatMap_drop_at G t m (by simp only [List.length_cons] at hm; omega)

/-- A `flatMap` whose images all have `n` elements: image `i` is the `n` elements from `n * i`. -/
theorem flatMap_uniform_slice {α β : Type _} (g : α → List β) (n : Nat) (hg : ∀ a, (g a).length = n) :
    ∀ (l : List α) (i : Nat) (hi : i < l.length), ((l.flatMap g).drop (n * i)).take n = g l[i]
  | a :: t, 0, _ => by
    simp only [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
    exact List.take_left' (hg a)
  | a :: t, i + 1, hi => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [show n * (i + 1) = (g a).length + n * i by rw [hg a, Nat.mul_succ, Nat.add_comm], List.drop_append,
      List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
    exact flatMap_uniform_slice g n hg t i (by simp only [List.length_cons] at hi; omega)

theorem slice_append {β : Type _} (A B : List β) (d n : Nat) (h : d + n ≤ A.length) :
    ((A ++ B).drop d).take n = (A.drop d).take n := by
  rw [List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp only [List.length_drop]; omega)]

theorem getD_of_slice {β : Type _} (L : List β) (d n r : Nat) (S : List β) (h : (L.drop d).take n = S)
    (hr : r < n) (dflt : β) : L.getD (d + r) dflt = S.getD r dflt := by
  rw [← h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hr,
    List.getElem?_drop]

theorem sum_map_mul3 (f : Nat → Nat) : ∀ (l : List Nat), (l.map (fun i => 3 * f i)).sum = 3 * (l.map f).sum
  | [] => by simp
  | a :: t => by rw [List.map_cons, List.sum_cons, sum_map_mul3 f t, List.map_cons, List.sum_cons, Nat.mul_add]

theorem sum_map_three : ∀ (l : List Nat), (l.map (fun _ => 3)).sum = 3 * l.length
  | [] => by simp
  | a :: t => by rw [List.map_cons, List.sum_cons, sum_map_three t, List.length_cons]; omega

/-- Filtering a list is filtering its indices and reading them back. -/
theorem filter_range_getD {α : Type _} (q : α → Bool) (d : α) : ∀ (l : List α),
    ((List.range l.length).filter (fun j => q (l.getD j d))).map (fun j => l.getD j d) = l.filter q
  | [] => by simp
  | a :: t => by
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    have ih := filter_range_getD q d t
    have hc : (fun j => q ((a :: t).getD j d)) ∘ Nat.succ = fun j => q (t.getD j d) := by
      funext j; simp
    have hm : (fun j => (a :: t).getD j d) ∘ Nat.succ = fun j => t.getD j d := by funext j; simp
    rw [hc]
    by_cases hq : q a = true
    · simp only [List.getD_cons_zero, hq, ite_true, List.map_cons, List.map_map, List.filter_cons_of_pos hq]
      rw [hm, ih]
    · simp only [List.getD_cons_zero, hq, ite_false, Bool.false_eq_true, List.map_map,
        List.filter_cons_of_neg hq]
      rw [hm, ih]

/-! ## The CS words of `ib_ctor_groups`, group by group -/

variable {σ : Type} [IndCtx σ]

/-- Group `m`'s words: its `cnt m` entries, three words each. -/
theorem cgGroup_length (x : CGArgs σ) (m : Nat) :
    ((x.idx m).flatMap (fun j => cgEntry x j m)).length = 3 * x.cnt m := by
  rw [List.length_flatMap]
  have hentry : ∀ j, (cgEntry x j m).length = 3 := by intro j; simp [cgEntry]
  simp only [hentry]
  exact sum_map_three (x.idx m)

/-- The groups before `m` take `3 * ctor0 m` words. -/
theorem cgPre_length (x : CGArgs σ) (m : Nat) (hm : m ≤ x.k) :
    (((List.range x.k).take m).flatMap (fun m' => (x.idx m').flatMap (fun j => cgEntry x j m'))).length =
      3 * x.ctor0 m := by
  rw [List.take_range, Nat.min_eq_left hm, List.length_flatMap]
  simp only [cgGroup_length]
  rw [sum_map_mul3]
  rfl

/-- **Entry `j` of group `m`** in the CS words: the three words from CS index `ctor0 m + j` are `cgEntry` of the
group's `j`-th constructor record. -/
theorem cgCsWords_slice (x : CGArgs σ) {m j : Nat} (hm : m < x.k) (hj : j < x.cnt m) :
    ((cgCsWords x).drop (3 * (x.ctor0 m + j))).take 3 = cgEntry x (x.idx m)[j] m := by
  have hpre := cgPre_length x m (Nat.le_of_lt hm)
  have hdrop := flatMap_drop_at (fun m' => (x.idx m').flatMap (fun j => cgEntry x j m')) (List.range x.k) m
    (by rw [List.length_range]; exact hm)
  rw [hpre, List.getElem_range] at hdrop
  rw [cgCsWords, Nat.mul_add, ← List.drop_drop, hdrop,
    slice_append _ _ _ _ (by rw [cgGroup_length]; omega)]
  exact flatMap_uniform_slice (fun j => cgEntry x j m) 3 (fun j => by simp [cgEntry]) (x.idx m) j hj

/-- Word `r < 3` of entry `j` of group `m`. -/
theorem cgCsWords_getD (x : CGArgs σ) {m j : Nat} (hm : m < x.k) (hj : j < x.cnt m) (r : Nat) (hr : r < 3) :
    (cgCsWords x).getD (3 * (x.ctor0 m + j) + r) 0#64 = (cgEntry x (x.idx m)[j] m).getD r 0#64 :=
  getD_of_slice _ _ 3 r _ (cgCsWords_slice x hm hj) hr 0#64

/-- **Group `m` of the answer** is the constructors at the group's record indices (`idx m`), when the BLOCK
header's constructor count is the number of constructor records. -/
theorem cgGroup_eq (x : CGArgs σ) (hnc : x.nC = x.ctors.length) (m : Nat) :
    x.ctors.filter (fun c => cgCode (IndCtx.store x.s) x.names x.lvls x.nP x.k c == m) =
      (x.idx m).map (fun j => x.ctors.getD j default) := by
  rw [CGArgs.idx, hnc]
  exact (filter_range_getD _ default x.ctors).symm

end ConLecheX86.F2.Prove.F11.Blk.TailZShape

/-! ## The two read-back structures at an exit of rb27-rb29 -/

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.F11 (lo32 hi32 RO InRO shRecs TierI IArgs)

namespace ConLecheX86.F2.Prove.F11.Blk.RbTail
open_if_ns ConLecheX86.Prove.F11.Blk.RbTail ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F11.Blk.RbCut (parts presUpTo cvTs ctors recs names lps0 csA msA MsUpTo MsNIdx RsUpTo
  CountsOK mRecs)
open ConLecheX86.F2.Prove.F11.Blk.TailZShape

variable [XHost] (T : TierI) {nd : Nat}

/-! ### Words -/

omit [XHost] in
theorem lo32_toNat' (w : BitVec 64) : (BitVec.setWidth 32 w).toNat = w.toNat % 2 ^ 32 := by
  simp [BitVec.toNat_setWidth]

omit [XHost] in
theorem hi32_toNat' (w : BitVec 64) : (BitVec.setWidth 32 (w >>> 32)).toNat = w.toNat / 2 ^ 32 % 2 ^ 32 := by
  simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

omit [XHost] in
theorem lo32_halves (lo hi : Nat) : BitVec.setWidth 32 (halves lo hi) = BitVec.ofNat 32 lo := by
  apply BitVec.eq_of_toNat_eq
  rw [lo32_toNat', halves, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem hdrFin_getD_ne {hdr : List (BitVec 64)} {bits j : Nat} (hj : j ≠ 3) :
    (hdrFin hdr bits).getD j 0#64 = hdr.getD j 0#64 := by
  unfold hdrFin
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega)]

omit [XHost] in
theorem hdrFin_getD3 {hdr : List (BitVec 64)} {bits : Nat} (h : 3 < hdr.length) :
    (hdrFin hdr bits).getD 3 0#64 = halves bits (hi32 hdr 3).toNat := by
  unfold hdrFin
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h]
  rfl

omit [XHost] in
theorem hdrFin_length (hdr : List (BitVec 64)) (bits : Nat) : (hdrFin hdr bits).length = hdr.length := by
  unfold hdrFin; rw [List.length_set]

omit [XHost] in
theorem bitsOf_bits (large ip pres : Bool) :
    (BitVec.ofNat 32 (bitsOf large ip pres)).getLsbD 0 = large ∧
      (BitVec.ofNat 32 (bitsOf large ip pres)).getLsbD 1 = ip ∧
      (BitVec.ofNat 32 (bitsOf large ip pres)).getLsbD 2 = pres := by
  cases large <;> cases ip <;> cases pres <;> decide

/-! ### The members -/

omit [XHost] in
theorem numCtorsOf_zip {A : List CValH} {B : List Nat} : ∀ {C : List (List (CValH × Nat))},
    A.length = C.length → B.length = C.length →
    numCtorsOf (((A.zip B).zip C).map fun q => (⟨q.1.1, q.1.1, q.1.2, q.2⟩ : MemberShape)) =
      (C.map List.length).sum
  | [], _, _ => by simp [numCtorsOf]
  | c :: C, hA, hB => by
    cases A with
    | nil => simp at hA
    | cons a A =>
      cases B with
      | nil => simp at hB
      | cons b B =>
        simp only [List.zip_cons_cons, List.map_cons, numCtorsOf, List.sum_cons]
        rw [numCtorsOf_zip (by simpa using hA) (by simpa using hB)]

omit [XHost] in
theorem ctor0_succ {σ : Type} [IndCtx σ] (x : CGArgs σ) (m : Nat) : x.ctor0 (m + 1) = x.ctor0 m + x.cnt m := by
  simp only [CGArgs.ctor0, List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]

omit [XHost] in
theorem ctor0_mono {σ : Type} [IndCtx σ] (x : CGArgs σ) (m : Nat) : ∀ d, x.ctor0 m ≤ x.ctor0 (m + d)
  | 0 => Nat.le_refl _
  | d + 1 => by rw [← Nat.add_assoc, ctor0_succ]; have := ctor0_mono x m d; omega

omit [XHost] in
theorem inRO_slice {R : RO} {c : BitVec 64 × List (BitVec 64)} (hc : c ∈ R) (o n : Nat) (h : o + n ≤ c.2.length) :
    InRO R (c.1 + BitVec.ofNat 64 (8 * o)) ((c.2.drop o).take n) := by
  have hl : ((c.2.drop o).take n).length = n := by rw [List.length_take, List.length_drop]; omega
  exact ⟨c, hc, o, rfl, by rw [hl]; exact h, by rw [hl]⟩

omit [XHost] in
theorem inRO_mono' {R R' : RO} (hR : ∀ c ∈ R, c ∈ R') {a : BitVec 64} {ws : List (BitVec 64)} (h : InRO R a ws) :
    InRO R' a ws := by
  obtain ⟨c, hc, o, h1, h2, h3⟩ := h
  exact ⟨c, hR c hc, o, h1, h2, h3⟩

/-- **`ib_member_counts`' model answers one count per member.** -/
theorem memberCounts_length (nPd k nC : Nat) (nms : List Handle)
    (rs : List (CValH × Nat × Nat × Bool × List RecRuleH)) :
    ∀ (cvs : List CValH) (m : Nat) (σ0 σ' : RState) (ns : List Nat),
      @blockMemberCounts RState T.I nPd k nC nms rs m cvs σ0 = .ok (.ok ns, σ') → ns.length = cvs.length
  | [], m, σ0, σ', ns, h => by
    simp only [blockMemberCounts] at h
    obtain ⟨h1, -⟩ := RbCut.RbmAux.pure_ok h
    cases h1; rfl
  | cv :: ts, m, σ0, σ', ns, h => by
    simp only [blockMemberCounts] at h
    obtain ⟨q, s1, -, h⟩ := RbCut.RbmAux.bind_ok h
    obtain ⟨rc, s2, -, h⟩ := RbCut.RbmAux.bind_ok h
    cases rc with
    | error e =>
      obtain ⟨h1, -⟩ := RbCut.RbmAux.pure_ok h
      cases h1
    | ok c =>
      obtain ⟨rr, s3, hrec, h⟩ := RbCut.RbmAux.bind_ok h
      cases rr with
      | error e =>
        obtain ⟨h1, -⟩ := RbCut.RbmAux.pure_ok h
        cases h1
      | ok ns' =>
        obtain ⟨h1, -⟩ := RbCut.RbmAux.pure_ok h
        cases h1
        rw [List.length_cons, List.length_cons, memberCounts_length nPd k nC nms rs ts (m + 1) s2 s3 ns' hrec]

/-- The shape the records stand for at an exit of rb27-rb29 (`Psmall.stands`, `Pflags.stands`). -/
def zShapeAt (a : IArgs T RbA) (groups : List (List (CValH × Nat))) (recsL : List RecShape)
    (e sv : Handle) (large ip : Bool) (ns : List Nat) : BlockShape :=
  ⟨membersOf T a ns groups, recsL, a.a.nPd, e, sv, large, ip, blockFlagsOf a.a.block⟩

/-- **The CS entry of constructor `j` of group `t`**, as `ib_ctor_groups` wrote it, read back against the
constructor (`cgGroups`): name, type, field count, its level parameters in BLOCK. -/
theorem zCsEntry {a : IArgs T RbA} (X : CGArgs RState) (hXbw : X.bw = a.a.b.bw) (hXbb : X.bb = a.a.b.bb)
    (hXo : X.o = a.a.o) (hXblock : X.block = a.a.block) (hXk : X.k = a.a.nT)
    (hblk : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block) {t j : Nat} (ht : t < X.k)
    (hj : j < @CGArgs.cnt RState T.I X t) :
    (lo32 (@cgCsWords RState T.I X) (3 * (@CGArgs.ctor0 RState T.I X t + j))).toNat =
        ((((@cgGroups RState T.I X).getD t []).getD j default).1).name ∧
      (hi32 (@cgCsWords RState T.I X) (3 * (@CGArgs.ctor0 RState T.I X t + j))).toNat =
        ((((@cgGroups RState T.I X).getD t []).getD j default).1).type ∧
      (lo32 (@cgCsWords RState T.I X) (3 * (@CGArgs.ctor0 RState T.I X t + j) + 1)).toNat =
        (((@cgGroups RState T.I X).getD t []).getD j default).2 ∧
      a.a.b.LpsL ((@cgCsWords RState T.I X).getD (3 * (@CGArgs.ctor0 RState T.I X t + j) + 2) 0#64)
        ((((@cgGroups RState T.I X).getD t []).getD j default).1).lps := by
  letI : IndCtx RState := T.I
  have hsplit := RbCut.split_some hblk
  have hplen := RbCut.parts_len hblk
  have hXctors : X.ctors = (ctors a).map fun c => (c.1, c.2.2) := by
    show cgCtors X.block = _
    rw [hXblock, cgCtors, hsplit]
  have hXnC : X.nC = X.ctors.length := by
    rw [hXctors, List.length_map]
    show (X.bw.getD X.o 0).toNat / 2 ^ 16 % 2 ^ 16 = _
    rw [hXbw, hXo]; exact hplen.2.1.symm
  have hiX : (X.idx t)[j]'hj < X.nC := by
    have hm := List.getElem_mem (l := X.idx t) hj
    simp only [CGArgs.idx, List.mem_filter, List.mem_range] at hm
    exact hm.1
  have hcl : (ctors a).length = X.nC := by rw [hXnC, hXctors, List.length_map]
  have hiC : (X.idx t)[j]'hj < (ctors a).length := by omega
  have hget : ∀ i (hi : i < (ctors a).length), X.ctors.getD i default = (((ctors a)[i]).1, ((ctors a)[i]).2.2) := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, hXctors, List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  have hgj : (((@cgGroups RState T.I X).getD t []).getD j default) = (((ctors a)[(X.idx t)[j]'hj]'hiC).1,
      ((ctors a)[(X.idx t)[j]'hj]'hiC).2.2) := by
    have h1 : (@cgGroups RState T.I X).getD t [] = (X.idx t).map (fun j => X.ctors.getD j default) := by
      rw [cgGroups, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht, Option.map_some,
        Option.getD_some, cgGroup_eq X hXnC t]
    rw [h1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
      Option.getD_some]
    exact hget _ hiC
  rw [hgj]
  obtain ⟨T', hM⟩ := RbCut.ctor_at hblk (List.getElem?_eq_getElem hiC)
  simp only [F1.Decl.MemberAt, F1.Decl.CVAt] at hM
  obtain ⟨-, ⟨hnm, hlps, hty⟩, -, hw3, hnp⟩ := hM
  have hrw : X.recW ((X.idx t)[j]'hj) = a.a.o + 1 + 4 * RbCut.hT a.a.b.bw a.a.o + 4 * (X.idx t)[j]'hj := by
    show X.o + 1 + 4 * X.k + 4 * _ = _
    rw [hXo, hXk]
  have hw0 := cgCsWords_getD X ht hj 0 (by omega)
  have hw1 := cgCsWords_getD X ht hj 1 (by omega)
  have hw2 := cgCsWords_getD X ht hj 2 (by omega)
  rw [Nat.add_zero] at hw0
  have he0 : (cgEntry X ((X.idx t)[j]'hj) t).getD 0 0#64 = BitVec.ofNat 64
      ((lo32 X.bw (X.recW ((X.idx t)[j]'hj) + 1)).toNat +
        2 ^ 32 * (lo32 X.bw (X.recW ((X.idx t)[j]'hj) + 2)).toNat) := rfl
  have he1 : (cgEntry X ((X.idx t)[j]'hj) t).getD 1 0#64 = BitVec.ofNat 64
      ((hi32 X.bw (X.recW ((X.idx t)[j]'hj) + 3)).toNat + 2 ^ 32 * t) := rfl
  have he2 : (cgEntry X ((X.idx t)[j]'hj) t).getD 2 0#64 =
      X.bb + BitVec.ofNat 64 (8 * (hi32 X.bw (X.recW ((X.idx t)[j]'hj) + 1)).toNat) := rfl
  rw [he0, hrw, hXbw] at hw0
  rw [he1, hrw, hXbw] at hw1
  rw [he2, hrw, hXbw, hXbb] at hw2
  have hb1 := (a.a.b.bw.getD (a.a.o + 1 + 4 * RbCut.hT a.a.b.bw a.a.o + 4 * (X.idx t)[j]'hj + 1) 0#64).isLt
  have hb2 := (lo32 a.a.b.bw (a.a.o + 1 + 4 * RbCut.hT a.a.b.bw a.a.o + 4 * (X.idx t)[j]'hj + 2)).isLt
  have hb3 := (a.a.b.bw.getD (a.a.o + 1 + 4 * RbCut.hT a.a.b.bw a.a.o + 4 * (X.idx t)[j]'hj + 3) 0#64).isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lo32, hw0, lo32_toNat', BitVec.toNat_ofNat, lo32, lo32_toNat', ← hnm]
    omega
  · rw [hi32, hw0, hi32_toNat', BitVec.toNat_ofNat]
    simp only [lo32, lo32_toNat']
    rw [← hty]
    omega
  · rw [lo32, hw1, lo32_toNat', BitVec.toNat_ofNat, hi32, hi32_toNat']
    rw [hw3] at hb3 ⊢
    omega
  · rw [hw2]
    refine ⟨_, rfl, ?_⟩
    rw [hi32, hi32_toNat', Nat.mod_eq_of_lt (by omega)]
    exact hlps

/-! ### The rules of the recursors, read in BLOCK -/

omit [XHost] in
/-- `mRecs` keeps each recursor's rules. -/
theorem mRecs_rules {σ : Type} [IndCtx σ] (nms : List Handle) :
    ∀ (rs : List (CValH × Nat × Nat × Bool × List RecRuleH)) (s s' : σ) (L : List RecShape),
      (@mRecs σ _ nms rs) s = .ok (L, s') → L.map (·.rules) = rs.map (·.2.2.2.2)
  | [], s, s', L, h => by
    simp only [mRecs, List.mapM_nil] at h
    obtain ⟨h1, -⟩ := RbCut.RbmAux.pure_ok h
    subst h1; rfl
  | r :: rs, s, s', L, h => by
    simp only [mRecs, List.mapM_cons] at h
    obtain ⟨b, s1, hb, h⟩ := RbCut.RbmAux.bind_ok h
    obtain ⟨bs, s2, hbs, h⟩ := RbCut.RbmAux.bind_ok h
    obtain ⟨h1, -⟩ := RbCut.RbmAux.pure_ok h
    subst h1
    obtain ⟨tg, s3, -, hb⟩ := RbCut.RbmAux.bind_ok hb
    obtain ⟨h2, -⟩ := RbCut.RbmAux.pure_ok hb
    subst h2
    rw [List.map_cons, List.map_cons, mRecs_rules nms rs s1 s2 bs hbs]

omit [XHost] in
/-- Rule `i` of a recursor's rules at word `p` of BLOCK. -/
theorem rulesAt_get {ws : List (BitVec 64)} : ∀ {p : Nat} {rs : List RecRuleH}, F1.Decl.RulesAt ws p rs →
    ∀ i (hi : i < rs.length), (ws.getD (p + 2 * i) 0#64).toNat = (rs[i]).ctor + 2 ^ 32 * (rs[i]).nfields ∧
      (rs[i]).ctor < 2 ^ 32 ∧ (ws.getD (p + 2 * i + 1) 0#64).toNat = (rs[i]).rhs
  | _, [], _, i, hi => absurd hi (Nat.not_lt_zero _)
  | p, ru :: rs, h, 0, _ => by
    obtain ⟨h1, h2, h3, -, -⟩ := h
    simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
    exact ⟨h1, h2, h3⟩
  | p, ru :: rs, h, i + 1, hi => by
    obtain ⟨-, -, -, -, h5⟩ := h
    have ih := rulesAt_get h5 i (by simp only [List.length_cons] at hi; omega)
    simp only [List.getElem_cons_succ]
    rw [show p + 2 * (i + 1) = p + 2 + 2 * i by omega]
    exact ih

omit [XHost] in
theorem sum_take_add_get {α : Type _} (f : α → Nat) : ∀ (l : List α) (j : Nat) (hj : j < l.length),
    ((l.take j).map f).sum + f l[j] ≤ (l.map f).sum
  | [], j, hj => absurd hj (Nat.not_lt_zero _)
  | x :: l, 0, _ => by simp
  | x :: l, j + 1, hj => by
    have := sum_take_add_get f l j (by simp only [List.length_cons] at hj; omega)
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
    omega

omit [XHost] in
theorem membersWords_R : ∀ (C : List (CValH × Nat × Nat × Bool × List RecRuleH)),
    F1.Decl.membersWords (C.map RbCut.RbmAux.rI) = (C.map fun r => 4 + 2 * r.2.2.2.2.length).sum
  | [] => rfl
  | c :: C => by
    simp only [List.map_cons, F1.Decl.membersWords, membersWords_R C, F1.Decl.ciWords, RbCut.RbmAux.rI,
      List.sum_cons]

omit [XHost] in
theorem rec_rules_in {bw : List (BitVec 64)} {top o : Nat} {block : List CInfoH}
    (h : F1.Decl.BlockAt bw top o block) (hbtop : top ≤ bw.length)
    (hrhs : ∀ c ∈ block, ∀ ru ∈ recRules c, ru.rhs < 2 ^ 32)
    {j : Nat} (hj : j < (parts block).2.2.length) :
    o + RbCut.recW (parts block).2.2 (RbCut.hT bw o) (RbCut.hC bw o) j + 4 +
        2 * ((parts block).2.2[j]).2.2.2.2.length ≤ bw.length ∧
      RulesAt ((parts block).2.2[j]).2.2.2.2
        ((bw.drop (o + RbCut.recW (parts block).2.2 (RbCut.hT bw o) (RbCut.hC bw o) j + 4)).take
          (2 * ((parts block).2.2[j]).2.2.2.2.length)) := by
  have hm := RbCut.rec_at h (List.getElem?_eq_getElem hj)
  obtain ⟨-, -, -, -, -, hru⟩ := hm
  have htop : o + 1 + F1.Decl.membersWords block ≤ top := by
    obtain ⟨_, _, _, _, _, _, _, _, _, ht, -⟩ := h; exact ht
  have hmw : F1.Decl.membersWords block = 4 * RbCut.hT bw o + 4 * RbCut.hC bw o +
      (((parts block).2.2).map fun r => 4 + 2 * r.2.2.2.2.length).sum := by
    obtain ⟨A, B, C, hb, hA, hB, -, -⟩ := RbCut.RbmAux.decomp h
    subst hb
    simp only [RbCut.RbmAux.parts_eq, RbCut.RbmAux.membersWords_append, RbCut.RbmAux.membersWords_T,
      RbCut.RbmAux.membersWords_C, membersWords_R]
    rw [hA, hB]
  have hrhs' : ∀ r ∈ (parts block).2.2, ∀ ru ∈ r.2.2.2.2, ru.rhs < 2 ^ 32 := by
    obtain ⟨A, B, C, hb, -⟩ := RbCut.RbmAux.decomp h
    subst hb
    rw [RbCut.RbmAux.parts_eq]
    intro r hr ru hru'
    exact hrhs (RbCut.RbmAux.rI r) (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩))) ru hru'
  have hs := sum_take_add_get (fun r : CValH × Nat × Nat × Bool × List RecRuleH => 4 + 2 * r.2.2.2.2.length)
    (parts block).2.2 j hj
  have hbd : o + RbCut.recW (parts block).2.2 (RbCut.hT bw o) (RbCut.hC bw o) j + 4 +
      2 * ((parts block).2.2[j]).2.2.2.2.length ≤ bw.length := by
    simp only [RbCut.recW]; omega
  refine ⟨hbd, ?_, ?_⟩
  · rw [List.length_take, List.length_drop]; omega
  · intro i hi
    have hg := rulesAt_get hru i hi
    have e0 := getD_of_slice bw (o + RbCut.recW (parts block).2.2 (RbCut.hT bw o) (RbCut.hC bw o) j + 4)
      (2 * ((parts block).2.2[j]).2.2.2.2.length) (2 * i) _ rfl (by omega) 0#64
    have e1 := getD_of_slice bw (o + RbCut.recW (parts block).2.2 (RbCut.hT bw o) (RbCut.hC bw o) j + 4)
      (2 * ((parts block).2.2[j]).2.2.2.2.length) (2 * i + 1) _ rfl (by omega) 0#64
    have hr := hrhs' _ (List.getElem_mem hj) _ (List.getElem_mem hi)
    rw [← Nat.add_assoc] at e1
    have hb0 := (bw.getD (o + RbCut.recW (parts block).2.2 (RbCut.hT bw o) (RbCut.hC bw o) j + 4 + 2 * i)
      0#64).isLt
    simp only [lo32, hi32, ← e0, ← e1, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    obtain ⟨hg1, hg2, hg3⟩ := hg
    refine ⟨?_, ?_, ?_⟩
    all_goals
      generalize ((parts block).2.2[j]).2.2.2.2[i] = ru at hg1 hg2 hg3 hr hb0 ⊢
      first
        | omega
        | (rw [hg1, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hg2)
        | (rw [hg3]; exact Nat.mod_eq_of_lt hr)
        | (rw [hg1, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 32), Nat.div_eq_of_lt hg2, Nat.zero_add]
           rw [hg1] at hb0
           apply Nat.mod_eq_of_lt; omega)

theorem zRules {a : IArgs T RbA} {t s : MachineData} {g : G T} (hfx : TFx T nd a t s g)
    {recsL : List RecShape} {σ' : RState}
    (hrecsL : (@mRecs RState T.I (names a) (recs a)) g.σ = .ok (recsL, σ')) :
    ∀ j (hj : j < recsL.length), ∃ rw', InRO [(a.a.b.bb, a.a.b.bw)] (g.rw.getD (6 * j + 4) 0#64) rw' ∧
      RulesAt (recsL[j]).rules rw' := by
  intro j hj
  have hargs := hfx.ent.1.2.2.1.1
  have hblk : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block := hargs.2.2.2.2.1
  have hbtop : a.a.b.top ≤ a.a.b.bw.length := hargs.2.2.2.2.2.1
  have hlive := hargs.2.2.2.2.2.2.2
  have hmr := @mRecs_rules RState T.I (names a) (recs a) g.σ σ' recsL hrecsL
  have hlen : recsL.length = (recs a).length := by
    have := congrArg List.length hmr; simpa using this
  have hj' : j < (recs a).length := by omega
  have hr : (recsL[j]).rules = ((recs a)[j]).2.2.2.2 := by
    have := congrArg (fun l => l[j]?) hmr
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj', Option.map_some,
      Option.some.injEq] at this
    exact this
  have w := hfx.rs.2 j (recs a)[j] (by rw [← hfx.rlen]; exact hj') (List.getElem?_eq_getElem hj')
  obtain ⟨hbd, hrat⟩ := rec_rules_in hblk hbtop hlive.rhs hj'
  have hin := inRO_slice (R := [(a.a.b.bb, a.a.b.bw)]) (List.mem_singleton_self _)
    (a.a.o + RbCut.recW (recs a) a.a.nT a.a.nC j + 4) (2 * ((recs a)[j]).2.2.2.2.length) hbd
  have haddr : g.rw.getD (6 * j + 4) 0#64 =
      a.a.b.bb + BitVec.ofNat 64 (8 * (a.a.o + RbCut.recW (recs a) a.a.nT a.a.nC j + 4)) := by
    rw [w.rules]
    apply BitVec.eq_of_toNat_eq
    simp only [RbCut.recA, RbA.a, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [haddr, hr]
  exact ⟨_, hin, hrat⟩

theorem zDrvShapeIn{a : IArgs T RbA} {t s : MachineData} {g : G T} (hfx : TFx T nd a t s g)
    {e sv lvls : Handle} {large ip : Bool} {hdr cw : List (BitVec 64)}
    {groups : List (List (CValH × Nat))} {recsL : List RecShape}
    (hhdr : HdrN a hdr g.nc)
    (hsort : (hi32 hdr 2).toNat = sv)
    (hgroups : (@blockGroups RState T.I (names a) lvls a.a.nPd a.a.nT
      ((ctors a).map fun c => (c.1, c.2.2))) g.σ = .ok (groups, g.σ))
    (hrecsL : (@mRecs RState T.I (names a) (recs a)) g.σ = .ok (recsL, g.σ))
    (X : CGArgs RState) (hXbw : X.bw = a.a.b.bw) (hXbb : X.bb = a.a.b.bb) (hXo : X.o = a.a.o)
    (hXblock : X.block = a.a.block) (hXk : X.k = a.a.nT)
    (hmw : g.mw = @cgMs RState T.I X) (hcw : cw = @cgCsWords RState T.I X) (hgr : groups = @cgGroups RState T.I X)
    (hnc : g.nc = @CGArgs.total RState T.I X)
    (hrsf : RsFields a.a.b (zShapeAt T a groups recsL e sv large ip g.ns) g.rw) :
    Drv.ShapeIn (rbR a.a.b a.rt (hdrFin hdr (bitsOf large ip (presUpTo a.a.block a.a.nT))) g.mw cw g.rw)
      a.rt (zShapeAt T a groups recsL e sv large ip g.ns)
      (hdrFin hdr (bitsOf large ip (presUpTo a.a.block a.a.nT))) g.mw cw := by
  letI : IndCtx RState := T.I
  have hblk : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block := hfx.ent.1.2.2.1.1.2.2.2.2.1
  have hbtop : a.a.b.top ≤ a.a.b.bw.length := hfx.ent.1.2.2.1.1.2.2.2.2.2.1
  have hlen9 : hdr.length = 9 := hhdr.len
  have hcvl : (cvTs a).length = a.a.nT := hfx.tlen
  have hnsl : g.ns.length = a.a.nT := by
    rw [memberCounts_length T _ _ _ _ _ _ _ _ _ _ hfx.cnt, hcvl]
  have hgl : groups.length = a.a.nT := by rw [hgr, cgGroups, List.length_map, List.length_range, hXk]
  have hmeml : (membersOf T a g.ns groups).length = a.a.nT := by
    simp only [membersOf, List.length_map, List.length_zip, hcvl, hnsl, hgl, Nat.min_self]
  have hpk : (zShapeAt T a groups recsL e sv large ip g.ns).k = a.a.nT := hmeml
  have hmwl : g.mw.length = 5 * a.a.nT := hfx.ms.1
  have hrl : recsL.length = a.a.nR := by
    have h1 := hrsf.1
    have h2 := hfx.rs.1
    simp only [zShapeAt] at h1
    omega
  have hsplit := RbCut.split_some hblk
  have hplen := RbCut.parts_len hblk
  have hXctors : X.ctors = (ctors a).map fun c => (c.1, c.2.2) := by
    show cgCtors X.block = _
    rw [hXblock, cgCtors, hsplit]
  have hXnC : X.nC = X.ctors.length := by
    rw [hXctors, List.length_map]
    show (X.bw.getD X.o 0).toNat / 2 ^ 16 % 2 ^ 16 = _
    rw [hXbw, hXo]; exact hplen.2.1.symm
  have hcnt : ∀ m, (groups.getD m []).length = X.cnt m ∨ X.k ≤ m := by
    intro m
    by_cases hm : m < X.k
    · left
      rw [hgr, cgGroups, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm]
      simp only [Option.map_some, Option.getD_some]
      rw [cgGroup_eq X hXnC m, List.length_map]
    · right; omega
  have hR : ∀ c, c = (a.rt, hdrFin hdr (bitsOf large ip (presUpTo a.a.block a.a.nT))) ∨
      c = (G2.shMembers (hdrFin hdr (bitsOf large ip (presUpTo a.a.block a.a.nT))), g.mw) ∨
      c = (G2.shCtors (hdrFin hdr (bitsOf large ip (presUpTo a.a.block a.a.nT))), cw) ∨
      c = (shRecs (hdrFin hdr (bitsOf large ip (presUpTo a.a.block a.a.nT))), g.rw) ∨
      c = (a.a.b.bb, a.a.b.bw) →
      c ∈ rbR a.a.b a.rt (hdrFin hdr (bitsOf large ip (presUpTo a.a.block a.a.nT))) g.mw cw g.rw := by
    intro c hc
    simp only [rbR, List.mem_cons, List.not_mem_nil, or_false]
    exact hc
  have hchunk : ∀ c ws, c ∈ rbR a.a.b a.rt (hdrFin hdr (bitsOf large ip (presUpTo a.a.block a.a.nT))) g.mw cw g.rw →
      c.1 = ws → InRO (rbR a.a.b a.rt (hdrFin hdr (bitsOf large ip (presUpTo a.a.block a.a.nT))) g.mw cw g.rw)
        ws c.2 := by
    intro c ws hc hws
    exact ⟨c, hc, 0, by rw [← hws]; simp, by simp, by simp⟩
  refine ⟨?hdrIn, ?hlen, ?mwIn, ?mlen, ?cwIn, ?k, ?nc, ?np, ?nr, ?resSort, ?large, ?isProp, ?flags, ?mem, ?fl,
    ?recs⟩
  case hdrIn => exact hchunk _ _ (hR _ (Or.inl rfl)) rfl
  case hlen => rw [hdrFin_length, hlen9]; rfl
  case mwIn => exact hchunk _ _ (hR _ (Or.inr (Or.inl rfl))) rfl
  case mlen => rw [hmwl, hpk]
  case cwIn => exact hchunk _ _ (hR _ (Or.inr (Or.inr (Or.inl rfl)))) rfl
  case k =>
    show (lo32 (hdrFin hdr _) 0).toNat = _
    rw [hpk, lo32, hdrFin_getD_ne (by omega)]; exact hhdr.k
  case nc =>
    show (hi32 (hdrFin hdr _) 0).toNat = numCtorsOf (membersOf T a g.ns groups)
    rw [hi32, hdrFin_getD_ne (by omega)]
    have h0 : (hi32 hdr 0).toNat = g.nc := hhdr.nc
    rw [hi32] at h0
    rw [h0, hnc, membersOf, numCtorsOf_zip (by rw [hcvl, hgl]) (by rw [hnsl, hgl])]
    rw [hgr, cgGroups, List.map_map]
    show X.total = ((List.range X.k).map fun m => (X.ctors.filter fun c =>
      cgCode (IndCtx.store X.s) X.names X.lvls X.nP X.k c == m).length).sum
    simp only [cgGroup_eq X hXnC, List.length_map]
    rfl
  case np => show (hi32 (hdrFin hdr _) 1).toNat = _; rw [hi32, hdrFin_getD_ne (by omega)]; exact hhdr.np
  case nr =>
    show (lo32 (hdrFin hdr _) 1).toNat = recsL.length
    rw [lo32, hdrFin_getD_ne (by omega), hrl]; exact hhdr.nr
  case resSort =>
    show (hi32 (hdrFin hdr _) 2).toNat = sv
    rw [hi32, hdrFin_getD_ne (by omega)]; exact hsort
  case large =>
    show (lo32 (hdrFin hdr _) 3).getLsbD 0 = large
    rw [lo32, hdrFin_getD3 (by omega), lo32_halves]; exact (bitsOf_bits _ _ _).1
  case isProp =>
    show (lo32 (hdrFin hdr _) 3).getLsbD 1 = ip
    rw [lo32, hdrFin_getD3 (by omega), lo32_halves]; exact (bitsOf_bits _ _ _).2.1
  case flags =>
    show (lo32 (hdrFin hdr _) 3).getLsbD 2 = (blockFlagsOf a.a.block).isSome
    rw [lo32, hdrFin_getD3 (by omega), lo32_halves, (bitsOf_bits _ _ _).2.2]
    exact RbCut.presUpTo_all hblk
  case mem =>
    intro t ht
    have htn : t < a.a.nT := by
      have : t < (membersOf T a g.ns groups).length := ht
      omega
    have htk : t < X.k := by omega
    have hw := hfx.ms.2 t (cvTs a)[t] htn (List.getElem?_eq_getElem (by omega))
    have hmt : (zShapeAt T a groups recsL e sv large ip g.ns).members[t] =
        ⟨(cvTs a)[t]'(by omega), (cvTs a)[t]'(by omega), g.ns[t]'(by omega), groups[t]'(by omega)⟩ := by
      show (membersOf T a g.ns groups)[t] = _
      simp only [membersOf, List.getElem_map, List.getElem_zip]
    rw [hmt]
    have hXms : 5 * t + 2 < X.ms.length := by
      have := @cgMs_length RState T.I X; rw [← hmw] at this; omega
    have hw2 : g.mw.getD (5 * t + 2) 0#64 = BitVec.ofNat 64 (X.ctor0 t + 2 ^ 32 * X.cnt t) := by
      rw [hmw]; exact cgMs_getD_two X t hXms
    have htot := total_le_nC X
    have hnc16 : X.nC < 2 ^ 16 := by
      show (X.bw.getD X.o 0).toNat / 2 ^ 16 % 2 ^ 16 < 2 ^ 16
      exact Nat.mod_lt _ (by decide)
    have hc1 : X.ctor0 t + X.cnt t ≤ X.total := by
      rw [← ctor0_succ]
      have := ctor0_mono X (t + 1) (X.k - (t + 1))
      rw [show t + 1 + (X.k - (t + 1)) = X.k by omega] at this
      exact this
    have hc0 : (msCtor0 g.mw t).toNat = X.ctor0 t := by
      rw [msCtor0, lo32, hw2, lo32_toNat', BitVec.toNat_ofNat]; omega
    have hgt : (groups[t]'(by omega)).length = X.cnt t := by
      rcases hcnt t with h | h
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h
        exact h
      · omega
    have hcwl : cw.length = 3 * X.total := by rw [hcw]; exact cgCsWords_length X
    refine ⟨hw.name, rfl, hw.type, hw.dtype, ?_, ?_, ?_, ?_, ?_, rfl⟩
    ·
      have := hfx.nidx t htn
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
      exact this
    ·
      show (hi32 g.mw (5 * t + 2)).toNat = _
      rw [hi32, hw2, hi32_toNat', BitVec.toNat_ofNat, hgt]; omega
    ·
      rw [hc0, hgt, hcwl]; omega
    ·
      intro j hj
      have hj' : j < X.cnt t := by rw [hgt] at hj; exact hj
      rw [hc0]
      have hiX : (X.idx t)[j]'hj' < X.nC := by
        have hm := List.getElem_mem (l := X.idx t) hj'
        simp only [CGArgs.idx, List.mem_filter, List.mem_range] at hm
        exact hm.1
      have hcl : (ctors a).length = X.nC := by rw [hXnC, hXctors, List.length_map]
      have hiC : (X.idx t)[j]'hj' < (ctors a).length := by omega
      have hget : ∀ i (hi : i < (ctors a).length), X.ctors.getD i default = (((ctors a)[i]).1, ((ctors a)[i]).2.2) := by
        intro i hi
        rw [List.getD_eq_getElem?_getD, hXctors, List.getElem?_map, List.getElem?_eq_getElem hi]
        rfl
      have hgj : (groups[t]'(by omega))[j]'hj = (((ctors a)[(X.idx t)[j]'hj']'hiC).1,
          ((ctors a)[(X.idx t)[j]'hj']'hiC).2.2) := by
        subst hgr
        simp only [cgGroups, List.getElem_map, List.getElem_range]
        simp only [cgGroup_eq X hXnC t, List.getElem_map]
        exact hget _ hiC
      rw [hgj]
      obtain ⟨T', hM⟩ := RbCut.ctor_at hblk (List.getElem?_eq_getElem hiC)
      simp only [F1.Decl.MemberAt, F1.Decl.CVAt] at hM
      obtain ⟨-, ⟨hnm, -, -⟩, -, hw3, hnp⟩ := hM
      have hrw : X.recW ((X.idx t)[j]'hj') = a.a.o + 1 + 4 * RbCut.hT a.a.b.bw a.a.o + 4 * (X.idx t)[j]'hj' := by
        show X.o + 1 + 4 * X.k + 4 * _ = _
        rw [hXo, hXk]
      have hw0 := cgCsWords_getD X htk hj' 0 (by omega)
      have hw1 := cgCsWords_getD X htk hj' 1 (by omega)
      rw [Nat.add_zero] at hw0
      rw [← hcw] at hw0 hw1
      have he0 : (cgEntry X ((X.idx t)[j]'hj') t).getD 0 0#64 = BitVec.ofNat 64
          ((lo32 X.bw (X.recW ((X.idx t)[j]'hj') + 1)).toNat +
            2 ^ 32 * (lo32 X.bw (X.recW ((X.idx t)[j]'hj') + 2)).toNat) := rfl
      have he1 : (cgEntry X ((X.idx t)[j]'hj') t).getD 1 0#64 = BitVec.ofNat 64
          ((hi32 X.bw (X.recW ((X.idx t)[j]'hj') + 3)).toNat + 2 ^ 32 * t) := rfl
      rw [he0, hrw, hXbw] at hw0
      rw [he1, hrw, hXbw] at hw1
      have hb2 := (lo32 a.a.b.bw (a.a.o + 1 + 4 * RbCut.hT a.a.b.bw a.a.o + 4 * (X.idx t)[j]'hj' + 2)).isLt
      have hb3 := (a.a.b.bw.getD (a.a.o + 1 + 4 * RbCut.hT a.a.b.bw a.a.o + 4 * (X.idx t)[j]'hj' + 3) 0#64).isLt
      constructor
      · show (lo32 cw (3 * (X.ctor0 t + j))).toNat = _
        rw [lo32, hw0, lo32_toNat', BitVec.toNat_ofNat, lo32, lo32_toNat']
        rw [← hnm]
        omega
      · show (lo32 cw (3 * (X.ctor0 t + j) + 1)).toNat = _
        rw [lo32, hw1, lo32_toNat', BitVec.toNat_ofNat, hi32, hi32_toNat']
        rw [hw3] at hb3 ⊢
        omega
    ·
      obtain ⟨lw, hin, hat⟩ := zLpsIn_of_LpsL a.a.b _ _ hbtop hw.lps
      exact ⟨lw, inRO_mono' (fun c hc => hR c (by simp only [List.mem_singleton] at hc; exact Or.inr (Or.inr
        (Or.inr (Or.inr hc))))) hin, hat⟩
  case fl =>
    intro fl hfl
    obtain ⟨hfl1, hfl2⟩ := RbCut.flagsOf_get hfl
    have hfr := RbCut.flagRecs_len hblk
    refine ⟨by rw [hpk, hfl1, hfr], fun t ht => ?_⟩
    have htn : t < a.a.nT := by rw [hfl1, hfr] at ht; exact ht
    have hw := hfx.ms.2 t (cvTs a)[t] htn (List.getElem?_eq_getElem (by omega))
    have h4 := hw.flags
    rw [hfl2 t ht] at h4
    exact RbCut.flagBits_bits h4
  case recs =>
    intro j hj
    have hj' : j < recsL.length := hj
    have hf := hrsf.2 j hj
    have h6 : 6 * j + 6 ≤ g.rw.length := by have := hrsf.1; simp only [zShapeAt] at this; omega
    obtain ⟨rw', hin, hrat⟩ := zRules T hfx hrecsL j hj'
    have hsl : (g.rw.drop (6 * j)).take 6 = (g.rw.drop (6 * j)).take 6 := rfl
    have hg : ∀ r, r < 6 → ((g.rw.drop (6 * j)).take 6).getD r 0#64 = g.rw.getD (6 * j + r) 0#64 :=
      fun r hr => (getD_of_slice g.rw (6 * j) 6 r _ hsl hr 0#64).symm
    refine ⟨(g.rw.drop (6 * j)).take 6, rw', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrat⟩
    · have hc := hR _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have := inRO_slice hc (6 * j) 6 h6
      rw [show 8 * (6 * j) = 48 * j by omega] at this
      exact this
    · show ((g.rw.drop (6 * j)).take 6).length = 6
      rw [List.length_take, List.length_drop]; omega
    · show (hi32 _ 0).toNat = _
      rw [hi32, hg 0 (by omega)]; exact hf.type
    · show (lo32 _ 1).toNat = _
      rw [lo32, hg 1 (by omega)]; exact hf.mI
    · show (hi32 _ 1).toNat = _
      rw [hi32, hg 1 (by omega)]; exact hf.rP
    · show (hi32 _ 2).toNat = _
      rw [hi32, hg 2 (by omega)]; exact hf.nrules
    · show (lo32 _ 5).toNat = _
      rw [lo32, hg 5 (by omega), lo32_toNat', hf.isK]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Bool.toNat_le _) (by decide))
    · show InRO _ (((g.rw.drop (6 * j)).take 6).getD 4 0#64) rw'
      rw [hg 4 (by omega)]
      exact inRO_mono' (fun c hc => hR c (by simp only [List.mem_singleton] at hc; exact Or.inr (Or.inr
        (Or.inr (Or.inr hc))))) hin

omit [XHost] in
theorem lps_zip {A : List CValH} {B : List Nat} {C : List (List (CValH × Nat))} (hB : B.length = A.length)
    (hC : C.length = A.length) (r : List RecShape) (n : Nat) (e s : Handle) (l i : Bool)
    (fl : Option (List ConLeche.IndFlags)) :
    BlockShape.lps ⟨((A.zip B).zip C).map fun q => (⟨q.1.1, q.1.1, q.1.2, q.2⟩ : MemberShape), r, n, e, s, l, i, fl⟩ =
      (A.head?.map (·.levelParams)).getD [] := by
  cases A with
  | nil => rfl
  | cons a A =>
    cases B with
    | nil => simp at hB
    | cons b B =>
      cases C with
      | nil => simp at hC
      | cons c C => rfl

/-- **`G2.ShapeIn` of the records at an exit of rb27-rb29** (the same hypotheses as `zDrvShapeIn`). -/
theorem zG2ShapeIn {a : IArgs T RbA} {t s : MachineData} {g : G T} (hfx : TFx T nd a t s g)
    {e sv lvls : Handle} {large ip : Bool} {hdr cw : List (BitVec 64)}
    {groups : List (List (CValH × Nat))} {recsL : List RecShape}
    (hhdr : HdrN a hdr g.nc)
    (hsort : (hi32 hdr 2).toNat = sv)
    (hgroups : (@blockGroups RState T.I (names a) lvls a.a.nPd a.a.nT
      ((ctors a).map fun c => (c.1, c.2.2))) g.σ = .ok (groups, g.σ))
    (hrecsL : (@mRecs RState T.I (names a) (recs a)) g.σ = .ok (recsL, g.σ))
    (X : CGArgs RState) (hXbw : X.bw = a.a.b.bw) (hXbb : X.bb = a.a.b.bb) (hXo : X.o = a.a.o)
    (hXblock : X.block = a.a.block) (hXk : X.k = a.a.nT)
    (hmw : g.mw = @cgMs RState T.I X) (hcw : cw = @cgCsWords RState T.I X) (hgr : groups = @cgGroups RState T.I X)
    (hnc : g.nc = @CGArgs.total RState T.I X)
    (hrsf : RsFields a.a.b (zShapeAt T a groups recsL e sv large ip g.ns) g.rw) :
    G2.ShapeIn (rbR a.a.b a.rt (hdrFin hdr (bitsOf large ip (presUpTo a.a.block a.a.nT))) g.mw cw g.rw)
      a.a.b a.rt (zShapeAt T a groups recsL e sv large ip g.ns) := by
  letI : IndCtx RState := T.I
  have hblk : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block := hfx.ent.1.2.2.1.1.2.2.2.2.1
  have hbtop : a.a.b.top ≤ a.a.b.bw.length := hfx.ent.1.2.2.1.1.2.2.2.2.2.1
  have hD := zDrvShapeIn T hfx hhdr hsort hgroups hrecsL X hXbw hXbb hXo hXblock hXk hmw hcw hgr hnc hrsf
  have hlen9 : hdr.length = 9 := hhdr.len
  have hcvl : (cvTs a).length = a.a.nT := hfx.tlen
  have hnsl : g.ns.length = a.a.nT := by
    rw [memberCounts_length T _ _ _ _ _ _ _ _ _ _ hfx.cnt, hcvl]
  have hgl : groups.length = a.a.nT := by rw [hgr, cgGroups, List.length_map, List.length_range, hXk]
  have hmeml : (membersOf T a g.ns groups).length = a.a.nT := by
    simp only [membersOf, List.length_map, List.length_zip, hcvl, hnsl, hgl, Nat.min_self]
  have hmwl : g.mw.length = 5 * a.a.nT := hfx.ms.1
  have hR : ∀ c, c = (G2.shMembers (hdrFin hdr (bitsOf large ip (presUpTo a.a.block a.a.nT))), g.mw) ∨
      c = (G2.shCtors (hdrFin hdr (bitsOf large ip (presUpTo a.a.block a.a.nT))), cw) ∨
      c = (a.a.b.bb, a.a.b.bw) →
      c ∈ rbR a.a.b a.rt (hdrFin hdr (bitsOf large ip (presUpTo a.a.block a.a.nT))) g.mw cw g.rw := by
    intro c hc
    simp only [rbR, List.mem_cons, List.not_mem_nil, or_false]
    rcases hc with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  refine ⟨_, hD.hdrIn, hD.hlen, hD.k, hD.np, hD.resSort, hD.large, ?_, ?_⟩
  ·
    have hl := hhdr.lps
    rw [← hdrFin_getD_ne (bits := bitsOf large ip (presUpTo a.a.block a.a.nT)) (by omega)] at hl
    obtain ⟨lw, hin, hat⟩ := zLpsIn_of_LpsL a.a.b _ _ hbtop hl
    refine ⟨lw, inRO_mono' (fun c hc => hR c (by simp only [List.mem_singleton] at hc; exact Or.inr (Or.inr hc)))
      hin, ?_⟩
    have : (zShapeAt T a groups recsL e sv large ip g.ns).lps = lps0 a :=
      lps_zip (by rw [hnsl, hcvl]) (by rw [hgl, hcvl]) _ _ _ _ _ _ _
    rw [this]; exact hat
  ·
    intro t ht
    have hE := hD.mem t ht
    have htn : t < a.a.nT := by
      have : t < (membersOf T a g.ns groups).length := ht
      omega
    have htk : t < X.k := by omega
    have hw := hfx.ms.2 t (cvTs a)[t] htn (List.getElem?_eq_getElem (by omega))
    have hmt : (zShapeAt T a groups recsL e sv large ip g.ns).members[t] =
        ⟨(cvTs a)[t]'(by omega), (cvTs a)[t]'(by omega), g.ns[t]'(by omega), groups[t]'(by omega)⟩ := by
      show (membersOf T a g.ns groups)[t] = _
      simp only [membersOf, List.getElem_map, List.getElem_zip]
    rw [hmt] at hE ⊢
    have h5 : 5 * t + 5 ≤ g.mw.length := by omega
    have hsl : (g.mw.drop (5 * t)).take 5 = (g.mw.drop (5 * t)).take 5 := rfl
    have hg : ∀ r, r < 5 → ((g.mw.drop (5 * t)).take 5).getD r 0#64 = g.mw.getD (5 * t + r) 0#64 :=
      fun r hr => (getD_of_slice g.mw (5 * t) 5 r _ hsl hr 0#64).symm
    refine ⟨(g.mw.drop (5 * t)).take 5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := inRO_slice (hR _ (Or.inl rfl)) (5 * t) 5 h5
      rw [show 8 * (5 * t) = 40 * t by omega] at this
      exact this
    · rw [List.length_take, List.length_drop]; omega
    · rw [lo32, hg 0 (by omega)]; exact hE.name
    · rw [hi32, hg 0 (by omega)]; exact hE.type
    · rw [lo32, hg 1 (by omega)]; exact hE.dtype
    · rw [hi32, hg 1 (by omega)]; exact hE.nidx
    · rw [hi32, hg 2 (by omega)]; exact hE.nctors
    · rw [hg 3 (by omega)]; exact hw.lps
    · intro j hj
      have hXms : 5 * t + 2 < X.ms.length := by
        have := @cgMs_length RState T.I X; rw [← hmw] at this; omega
      have hw2 : g.mw.getD (5 * t + 2) 0#64 = BitVec.ofNat 64 (X.ctor0 t + 2 ^ 32 * X.cnt t) := by
        rw [hmw]; exact cgMs_getD_two X t hXms
      have htot := total_le_nC X
      have hnc16 : X.nC < 2 ^ 16 := by
        show (X.bw.getD X.o 0).toNat / 2 ^ 16 % 2 ^ 16 < 2 ^ 16
        exact Nat.mod_lt _ (by decide)
      have hc1 : X.ctor0 t + X.cnt t ≤ X.total := by
        rw [← ctor0_succ]
        have := ctor0_mono X (t + 1) (X.k - (t + 1))
        rw [show t + 1 + (X.k - (t + 1)) = X.k by omega] at this
        exact this
      have hc0 : (lo32 ((g.mw.drop (5 * t)).take 5) 2).toNat = X.ctor0 t := by
        rw [lo32, hg 2 (by omega), hw2, lo32_toNat', BitVec.toNat_ofNat]; omega
      have hXnC : X.nC = X.ctors.length := by
        have hsplit := RbCut.split_some hblk
        have hplen := RbCut.parts_len hblk
        show (X.bw.getD X.o 0).toNat / 2 ^ 16 % 2 ^ 16 = (cgCtors X.block).length
        rw [hXblock, cgCtors, hsplit, List.length_map, hXbw, hXo]; exact hplen.2.1.symm
      have hgt : (groups[t]'(by omega)).length = X.cnt t := by
        have h1 : (groups.getD t []).length = X.cnt t := by
          rw [hgr, cgGroups, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range htk]
          simp only [Option.map_some, Option.getD_some]
          rw [cgGroup_eq X hXnC t, List.length_map]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
        exact h1
      have hj' : j < X.cnt t := by rw [hgt] at hj; exact hj
      have hcwl : cw.length = 3 * X.total := by rw [hcw]; exact cgCsWords_length X
      obtain ⟨hn, hty, hnf, hlp⟩ := zCsEntry T X hXbw hXbb hXo hXblock hXk hblk htk hj'
      have hgj : (groups[t]'(by omega))[j]'hj = ((@cgGroups RState T.I X).getD t []).getD j default := by
        subst hgr
        have hlt : t < (@cgGroups RState T.I X).length := by
          rw [cgGroups, List.length_map, List.length_range]; exact htk
        have e1 : (@cgGroups RState T.I X).getD t [] = (@cgGroups RState T.I X)[t]'hlt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        rw [e1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      rw [hgj, hc0]
      rw [← hcw] at hn hty hnf hlp
      have h3 : 3 * (X.ctor0 t + j) + 3 ≤ cw.length := by rw [hcwl]; omega
      have hsl3 : (cw.drop (3 * (X.ctor0 t + j))).take 3 = (cw.drop (3 * (X.ctor0 t + j))).take 3 := rfl
      have hg3 : ∀ r, r < 3 → ((cw.drop (3 * (X.ctor0 t + j))).take 3).getD r 0#64 =
          cw.getD (3 * (X.ctor0 t + j) + r) 0#64 :=
        fun r hr => (getD_of_slice cw (3 * (X.ctor0 t + j)) 3 r _ hsl3 hr 0#64).symm
      refine ⟨(cw.drop (3 * (X.ctor0 t + j))).take 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have := inRO_slice (hR _ (Or.inr (Or.inl rfl))) (3 * (X.ctor0 t + j)) 3 h3
        rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 24 * X.ctor0 t + 24 * j = 8 * (3 * (X.ctor0 t + j)) by
          omega]
        exact this
      · rw [List.length_take, List.length_drop]; omega
      · rw [lo32, hg3 0 (by omega), Nat.add_zero]; exact hn
      · rw [hi32, hg3 0 (by omega), Nat.add_zero]; exact hty
      · rw [lo32, hg3 1 (by omega)]; exact hnf
      · rw [hg3 2 (by omega)]; exact hlp

end ConLecheX86.F2.Prove.F11.Blk.RbTail
