import ConLecheX86.Prove.F11.G4T.ClassesCtorsCuts

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.Prove.F11.G4T.ClassesCtors.Filtd

theorem esAddrs_nil_left (es : List NestCtorNf) (C : Handle) : esAddrs [] es C = [] := by
  simp [esAddrs]

theorem esAddrs_nil_right (as : List (BitVec 64)) (C : Handle) : esAddrs as [] C = [] := by
  cases as <;> simp [esAddrs]

theorem esAddrs_cons_pos {a : BitVec 64} {as : List (BitVec 64)} {e : NestCtorNf} {es : List NestCtorNf}
    {C : Handle} (h : e.ctor = C) : esAddrs (a :: as) (e :: es) C = a :: esAddrs as es C := by
  simp [esAddrs, h]

theorem esAddrs_cons_neg {a : BitVec 64} {as : List (BitVec 64)} {e : NestCtorNf} {es : List NestCtorNf}
    {C : Handle} (h : e.ctor ≠ C) : esAddrs (a :: as) (e :: es) C = esAddrs as es C := by
  simp [esAddrs, h]

/-- **The first matching entry** (the strong form, no length hypothesis): when the text's filter kept at least
one address, there is an index `j` whose NFS cell address is the first kept address, whose entry `e0` has
`NFS_CTOR = C` and is the head of the model's filter, with no match before it; the rest of the model's filter is
the filter of the entries after `j`. -/
theorem esAddrs_head_strong {as : List (BitVec 64)} {es : List NestCtorNf} {C : Handle}
    (hne : esAddrs as es C ≠ []) :
    ∃ j aj e0 esr, as[j]? = some aj ∧ es[j]? = some e0 ∧ e0.ctor = C ∧
      es.filter (·.ctor == C) = e0 :: esr ∧
      (es.take j).filter (·.ctor == C) = [] ∧
      (es.drop (j + 1)).filter (·.ctor == C) = esr ∧
      (esAddrs as es C).getD 0 0#64 = aj ∧
      esAddrs (as.drop (j + 1)) (es.drop (j + 1)) C = (esAddrs as es C).drop 1 := by
  induction as generalizing es with
  | nil => exact absurd (esAddrs_nil_left es C) hne
  | cons a as ih =>
    match es, hne with
    | [], hne => exact absurd (esAddrs_nil_right (a :: as) C) hne
    | e :: es, hne =>
      by_cases hc : e.ctor = C
      · refine ⟨0, a, e, es.filter (·.ctor == C), rfl, rfl, hc, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.filter_cons_of_pos (by simpa using hc)]
        · simp
        · simp
        · rw [esAddrs_cons_pos hc]; simp
        · rw [esAddrs_cons_pos hc]; simp
      · rw [esAddrs_cons_neg hc] at hne ⊢
        obtain ⟨j, aj, e0, esr, ha, he, hC, hf, ht, hd, hg, hr⟩ := ih hne
        refine ⟨j + 1, aj, e0, esr, ha, he, hC, ?_, ?_, ?_, hg, ?_⟩
        · rw [List.filter_cons_of_neg (by simpa using hc), hf]
        · rw [List.take_succ_cons, List.filter_cons_of_neg (by simpa using hc), ht]
        · rw [List.drop_succ_cons, hd]
        · rw [List.drop_succ_cons, List.drop_succ_cons, hr]

/-- The index of `esAddrs_head_strong` is in range (the region's `Fl.as` and `J.M.nfs` have equal length). -/
theorem lt_length_of_getElem? {α : Type} {l : List α} {j : Nat} {x : α} (h : l[j]? = some x) :
    j < l.length := (List.getElem?_eq_some_iff.mp h).1

/-- **The first matching entry, keyed on the cut's own hypothesis** `Fl.ew = esAddrs Fl.as J.M.nfs C` (a
projection, so the region cannot `subst` it): everything `esAddrs_head_strong` gives, with the kept list named
`ew` and the two indices in range. -/
theorem esAddrs_head_of_eq {as : List (BitVec 64)} {es : List NestCtorNf} {C : Handle}
    {ew : List (BitVec 64)} (hew : ew = esAddrs as es C) (hne : ew ≠ []) :
    ∃ (j : Nat) (aj : BitVec 64) (e0 : NestCtorNf) (esr : List NestCtorNf),
      as[j]? = some aj ∧ es[j]? = some e0 ∧ e0.ctor = C ∧
      es.filter (·.ctor == C) = e0 :: esr ∧
      (es.take j).filter (·.ctor == C) = [] ∧
      (es.drop (j + 1)).filter (·.ctor == C) = esr ∧
      ew.getD 0 0#64 = aj ∧ j < as.length ∧ j < es.length := by
  rw [hew] at hne ⊢
  obtain ⟨j, aj, e0, esr, ha, he, hC, hf, ht, hd, hg, _⟩ := esAddrs_head_strong hne
  exact ⟨j, aj, e0, esr, ha, he, hC, hf, ht, hd, hg, lt_length_of_getElem? ha,
    lt_length_of_getElem? he⟩

theorem nfsCellsRO_split' [XHost] {as : List (BitVec 64)} {es : List NestCtorNf} {j : Nat} {aj : BitVec 64}
    {e : NestCtorNf} (ha : as[j]? = some aj) (he : es[j]? = some e) :
    nfsCellsRO as es = nfsCellsRO (as.take j) (es.take j) ∗ NfsRO aj e ∗
      nfsCellsRO (as.drop (j + 1)) (es.drop (j + 1)) := by
  induction j generalizing as es with
  | zero =>
    match as, es, ha, he with
    | [], _, ha, _ => exact absurd ha (by simp)
    | _ :: _, [], _, he => exact absurd he (by simp)
    | a :: as, e' :: es, ha, he =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha he
      subst ha; subst he
      simp only [nfsCellsRO, List.take_zero, List.drop_succ_cons, List.drop_zero, emp_sepConj]
  | succ j ih =>
    match as, es, ha, he with
    | [], _, ha, _ => exact absurd ha (by simp)
    | _ :: _, [], _, he => exact absurd he (by simp)
    | a :: as, e' :: es, ha, he =>
      simp only [List.getElem?_cons_succ] at ha he
      simp only [nfsCellsRO, List.take_succ_cons, List.drop_succ_cons]
      rw [ih ha he, sepConj_assoc]

/-- One NFS cell, opened: its five words with their access fact, and its ds list (`NFS_DS`). -/
theorem nfsRO_open [XHost] {a : BitVec 64} {e : NestCtorNf} :
    NfsRO a e = ∃∗ nw : List (BitVec 64), ⌜NfsOK e nw ∧ RdOK a 40⌝ ∗ (a ↦₆₄ᵣ* nw) ∗ HsRO (nw.getD 2 0#64) e.ds :=
  rfl

theorem pointsToWords64_head {E : BitVec 64} {ew : List (BitVec 64)} (hne : ew ≠ []) :
    (E ↦₆₄* ew) = (E ↦₆₄ ew.head!) ∗ ((E + 8#64) ↦₆₄* ew.tail) := by
  match ew, hne with
  | _ :: _, _ => rfl

/-- The first word of a non-empty word list, in the form the load's value takes (`getD 0`). -/
theorem getD_zero_eq_head! {ew : List (BitVec 64)} (hne : ew ≠ []) : ew.getD 0 0#64 = ew.head! := by
  match ew, hne with
  | _ :: _, _ => rfl

/-- **The CS array opened**: its words `cw` with `CsRep` and the read access fact, then the words themselves and
the entries' LPS lists. -/
theorem csRO_open [XHost] {C : BitVec 64} {cs : List (CValH × Nat)}
    {Loc : BitVec 64 → List Handle → Prop} :
    CsRO C cs Loc = ∃∗ cw : List (BitVec 64),
      ⌜CsRep cs cw ∧ CsLps Loc cs cw ∧ RdOK C (8 * cw.length)⌝ ∗ (C ↦₆₄ᵣ* cw) :=
  rfl

/-- `CS_NAME` of entry `j` (byte 0 of the entry = byte 0 of word `3 j`). -/
theorem csRep_name {cs : List (CValH × Nat)} {cw : List (BitVec 64)} {j : Nat} {ct : CValH × Nat}
    (h : CsRep cs cw) (hj : cs[j]? = some ct) : (lo32 cw (3 * j)).toNat = ct.1.name := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  exact (h.2 j hlt).1

/-- `CS_NF` of entry `j` (byte 8 of the entry = byte 0 of word `3 j + 1`). -/
theorem csRep_nf {cs : List (CValH × Nat)} {cw : List (BitVec 64)} {j : Nat} {ct : CValH × Nat}
    (h : CsRep cs cw) (hj : cs[j]? = some ct) : (lo32 cw (3 * j + 1)).toNat = ct.2 := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  exact (h.2 j hlt).2.2

/-- Entry `j`'s three words are in the array (the bound the loads' side goals ask for). -/
theorem csRep_bound {cs : List (CValH × Nat)} {cw : List (BitVec 64)} {j : Nat} {ct : CValH × Nat}
    (h : CsRep cs cw) (hj : cs[j]? = some ct) {i : Nat} (hi : i < 3) : 3 * j + i < cw.length := by
  have hlt := lt_length_of_getElem? hj
  rw [h.1]; omega

theorem csRep_nf_bound {cs : List (CValH × Nat)} {cw : List (BitVec 64)} {j : Nat} {ct : CValH × Nat}
    (h : CsRep cs cw) (hj : cs[j]? = some ct) : 3 * j + 1 < cw.length :=
  csRep_bound h hj (i := 1) (by omega)

/-- **The SHAPE opened**: the access facts, the header words at `pA`, the member array at `SH_MEMBERS`. -/
theorem shapeRO_open [XHost] {pA : BitVec 64} {hdr mw : List (BitVec 64)} :
    ShapeRO pA hdr mw = ⌜RdOK pA (8 * hdr.length) ∧ RdOK (shMembers hdr) (8 * mw.length)⌝ ∗
      (pA ↦₆₄ᵣ* hdr) ∗ (shMembers hdr ↦₆₄ᵣ* mw) :=
  rfl

/-- `SH_NP` (byte 12 = byte 4 of word 1): the block's shared parameter count. -/
theorem shNP_val {p : BlockShape} {hdr : List (BitVec 64)} (h : ShNP p hdr) : (hi32 hdr 1).toNat = p.nP := h

/-- `SH_K` (byte 0 of word 0): the block's member count. -/
theorem shK_val {p : BlockShape} {hdr : List (BitVec 64)} (h : ShK p hdr) : (lo32 hdr 0).toNat = p.k := h

/-- Every word of the SHAPE header is in the list (`shWords = 9`): the bound the loads' side goals ask for. -/
theorem shape_bound {hdr : List (BitVec 64)} (h : hdr.length = shWords) {i : Nat} (hi : i < 9) :
    i < hdr.length := by
  rw [h]; exact hi

theorem shape_bound0 {hdr : List (BitVec 64)} (h : hdr.length = shWords) : 0 < hdr.length :=
  shape_bound h (by omega)

theorem shape_bound1 {hdr : List (BitVec 64)} (h : hdr.length = shWords) : 1 < hdr.length :=
  shape_bound h (by omega)

/-- A difference of addresses in order, as a difference of numbers (no wrap). -/
theorem toNat_sub_of_le {x y : BitVec 64} (h : y.toNat ≤ x.toNat) : (x - y).toNat = x.toNat - y.toNat := by
  have := x.isLt; have := y.isLt
  rw [BitVec.toNat_sub]; omega

/-- **Any span inside the room is writable.** -/
theorem room_wr [XHost] {S rt rl x : BitVec 64} {n : Nat} (h : IbRoomAcc S rt rl)
    (h1 : rt.toNat ≤ x.toNat) (h2 : x.toNat + n ≤ rl.toNat) : WrOK x n := by
  refine h.2.2.2.within ?_
  rw [toNat_sub_of_le h1]
  omega

/-- **Any span inside the room is readable.** -/
theorem room_rd [XHost] {S rt rl x : BitVec 64} {n : Nat} (h : IbRoomAcc S rt rl)
    (h1 : rt.toNat ≤ x.toNat) (h2 : x.toNat + n ≤ rl.toNat) : RdOK x n :=
  RdOK.of_wr (room_wr h h1 h2)

/-- **One NFS cell closed again.** -/
theorem nfsRO_close [XHost] {A : BitVec 64} {e : NestCtorNf} {nw : List (BitVec 64)}
    (h1 : NfsOK e nw) (h2 : RdOK A 40) :
    ((A ↦₆₄ᵣ* nw) ∗ HsRO (nw.getD 2 0#64) e.ds) ⊢ NfsRO A e := by
  rw [nfsRO_open]
  exact Entails.sepExists_right nw (Entails.pure_right ⟨h1, h2⟩ (Entails.refl _))

/-- **The CS array closed again.** -/
theorem csRO_close [XHost] {C : BitVec 64} {cs : List (CValH × Nat)} {cw : List (BitVec 64)}
    {Loc : BitVec 64 → List Handle → Prop}
    (h1 : CsRep cs cw) (hl : CsLps Loc cs cw) (h2 : RdOK C (8 * cw.length)) :
    (C ↦₆₄ᵣ* cw) ⊢ CsRO C cs Loc := by
  rw [csRO_open]
  exact Entails.sepExists_right cw (Entails.pure_right ⟨h1, hl, h2⟩ (Entails.refl _))

/-- A register whose number is known is the `BitVec.ofNat` of that number. -/
theorem ofNat_of_toNat {r : BitVec 64} {n : Nat} (h : r.toNat = n) : r = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt r.isLt]

/-- A 32-bit value zero-extended to 64 bits keeps its number (the `movl` reads of the region). -/
theorem setWidth64_32_toNat {w : BitVec 32} : (BitVec.setWidth 64 w).toNat = w.toNat :=
  BitVec.toNat_setWidth_of_le (by omega)

/-- The two together: a slot written from a 32-bit load holds `BitVec.ofNat 64` of the field's number. -/
theorem ofNat_setWidth64_of_toNat {w : BitVec 32} {n : Nat} (h : w.toNat = n) :
    BitVec.setWidth 64 w = BitVec.ofNat 64 n :=
  ofNat_of_toNat (by rw [setWidth64_32_toNat, h])

end ConLecheX86.Prove.F11.G4T.ClassesCtors.Filtd
