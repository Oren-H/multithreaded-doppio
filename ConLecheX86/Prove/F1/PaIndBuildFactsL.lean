import ConLecheX86.Prove.F1.PaIndBuildFacts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (Bnd Look lpCv lpTy lpCt lpRc end_mem wn Rsv namesR exprsR rawR TysAt CtsAt RcsAt TyAt CtAt RcAt ListAt CountsOK
  OptBoolAt flagsMask)

namespace ConLecheX86.Prove.F1.PaIndBuild

open ConLecheX86.Prove.F1.Apply

variable [XHost]

omit [XHost] in
theorem ib_sat_pure {A B F C : SepProp} {φ : Prop} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F)) : φ ∧ m ⊨ A ∗ B ∗ (C ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

/-- A callee's post with a pure fact first, under a WP judgement: the stepping goes on with the fact. -/
theorem ib_wpS_pure {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F C : SepProp} {φ : Prop}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) :=
  fun m hm => let ⟨hφ, hm'⟩ := ib_sat_pure hm; h hφ m hm'

/-- `pa_lps`'s post under a WP judgement: the stepping goes on with its facts, the word of the own names' bits as four bytes again. -/
theorem ib_wpS_lps {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A B C D T F : SepProp} {a : BitVec 64} {φ : BitVec 32 → Prop}
    (h : ∀ own, φ own → wpS p Q E s (Satisfies (A ∗ B ∗ ((C ∗ D ∗ (T ∗ memRegion a 4)) ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ own : BitVec 32, ⌜φ own⌝ ∗ C ∗ D ∗ (T ∗ (a ↦₃₂ own))) ∗ F))) := by
  intro m hm
  rw [sepExists_sepConj, sepConj_sepExists, sepConj_sepExists] at hm
  obtain ⟨h0, ⟨own, ho⟩, hk⟩ := hm
  obtain ⟨hφ, hm'⟩ := ib_sat_pure (C := C ∗ D ∗ (T ∗ (a ↦₃₂ own))) ⟨h0, ho, hk⟩
  exact h own hφ m (Satisfies.mono (by xent) hm')

omit [XHost] in
theorem ib_kept_trans {t s : MachineData} (h1 h2 : Kept t s) (c : MachineData := t) : Kept t s :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

/-- The callee's stack at a call made 48 bytes below the entry (four pushes, `subq $8`, `callq`). -/
theorem ib_stk48 {r : BitVec 64} (h : StackAt 48 r) : StackAt 0 (r - 48#64) := by
  have e : r - 48#64 - BitVec.ofNat 64 0 = r - BitVec.ofNat 64 48 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine ⟨?_, ?_⟩ <;> rw [e]
  · exact h.1.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia)
  · exact h.2.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia)

omit [XHost] in
/-- The ids of a raw list field, as numbers, are the list. -/
theorem ids_map {LW : List (BitVec 64)} {off : Nat} {l : List Nat} (hoff : off + l.length ≤ LW.length)
    (h : ∀ j (hj : j < l.length), rawR l[j] = some (wn LW (off + j))) :
    ((LW.drop off).take l.length).map BitVec.toNat = l := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_take, List.length_drop]; lia
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
    have e := h n h2
    simp only [rawR, wn, Option.some.injEq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show off + n < LW.length by lia), Option.getD_some] at e
    exact e.symm

omit [XHost] in
theorem ids_length {LW : List (BitVec 64)} {off n : Nat} (hoff : off + n ≤ LW.length) :
    ((LW.drop off).take n).length = n := by
  simp only [List.length_take, List.length_drop]; lia

omit [XHost] in
theorem cv_ok {p : PState} {w : Nat → Nat} {c : CVRec} {nw tw : Nat} {hs : List Handle}
    (hn : namesR p c.name = some nw) (ht : exprsR p c.type = some tw)
    (hl : (c.levelParams.map w).mapM (lk p.names) = .ok hs) : cvH p (lpCv w c) = .ok ⟨nw, hs, tw⟩ := by
  simp only [namesR] at hn
  simp only [exprsR] at ht
  simp only [cvH, lpCv, lk, hn, ht, hl]
  rfl

omit [XHost] in
theorem and_mod32 (a : Nat) : (a % 2 ^ 32) &&& 63488 = a &&& 63488 := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases hj : j < 32
  · simp [hj]
  · have : (63488 : Nat).testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (63488 : Nat) < 2 ^ 32)
        (Nat.pow_le_pow_right (by decide) (by lia)))
    simp [hj, this]

omit [XHost] in
theorem mask32 (w : BitVec 64) :
    (BitVec.setWidth 32 w &&& 63488#32 = 63488#32) ↔ (w.toNat &&& 63488 = 63488) := by
  have e : ((63488 : Nat) % 2 ^ 32) = 63488 := by decide
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, e, and_mod32] at this
    exact this
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, e, and_mod32]
    exact h

omit [XHost] in
theorem flags_none {t : IndTypeRec} (h : flagsMask t ≠ 63488) : t.flags = none := by
  rcases t with ⟨cv, ctors, isRec, isUnsafe, nI, nN, nP, all, i1, i2, i3, i4, i5⟩
  cases i1 <;> cases i2 <;> cases i3 <;> cases i4 <;> cases i5 <;> simp_all [flagsMask, IndTypeRec.flags]

omit [XHost] in
theorem flags_some {t : IndTypeRec} (h : flagsMask t = 63488) :
    ∃ b1 b2 b3 b4 b5 : Bool, t.isImpredicative = some b1 ∧ t.isK = some b2 ∧ t.hasProjections = some b3 ∧
      t.hasEta = some b4 ∧ t.hasLargeElim = some b5 ∧ t.flags = some ⟨b1, b2, b3, b4, b5⟩ := by
  rcases t with ⟨cv, ctors, isRec, isUnsafe, nI, nN, nP, all, i1, i2, i3, i4, i5⟩
  cases i1 <;> cases i2 <;> cases i3 <;> cases i4 <;> cases i5 <;> simp_all [flagsMask, IndTypeRec.flags]

omit [XHost] in
theorem w0_flags (b1 b2 b3 b4 b5 : Bool) :
    (257#64 ||| BitVec.ofNat 64 b1.toNat * 512#64 ||| BitVec.ofNat 64 b2.toNat * 1024#64 |||
      BitVec.ofNat 64 b3.toNat * 2048#64 ||| BitVec.ofNat 64 b4.toNat * 4096#64 |||
      BitVec.ofNat 64 b5.toNat * 8192#64).toNat = 1 + flagBits (some ⟨b1, b2, b3, b4, b5⟩) := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

omit [XHost] in
theorem getD_set_ne' {ws : List (BitVec 64)} {i j : Nat} {v : BitVec 64} (h : i ≠ j) :
    (ws.set i v).getD j 0#64 = ws.getD j 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

omit [XHost] in
theorem getD_set_eq' {ws : List (BitVec 64)} {i : Nat} {v : BitVec 64} (h : i < ws.length) :
    (ws.set i v).getD i 0#64 = v := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

omit [XHost] in
/-- The four stores of a TYPE or CTOR member (words `q + 1`, `q + 2`, `q + 3`, then `q`). -/
theorem sets4 (ws : List (BitVec 64)) (q : Nat) (v0 v1 v2 v3 : BitVec 64) (h : q + 3 < ws.length) :
    ((((ws.set (q + 1) v1).set (q + 2) v2).set (q + 3) v3).set q v0).getD q 0#64 = v0 ∧
    ((((ws.set (q + 1) v1).set (q + 2) v2).set (q + 3) v3).set q v0).getD (q + 1) 0#64 = v1 ∧
    ((((ws.set (q + 1) v1).set (q + 2) v2).set (q + 3) v3).set q v0).getD (q + 2) 0#64 = v2 ∧
    ((((ws.set (q + 1) v1).set (q + 2) v2).set (q + 3) v3).set q v0).getD (q + 3) 0#64 = v3 ∧
    ((((ws.set (q + 1) v1).set (q + 2) v2).set (q + 3) v3).set q v0).length = ws.length ∧
    ∀ tp lo, q + 4 ≤ lo → Agree ws ((((ws.set (q + 1) v1).set (q + 2) v2).set (q + 3) v3).set q v0) tp q lo := by
  refine ⟨?_, ?_, ?_, ?_, by simp only [List.length_set], fun tp lo hlo j hj hc => ?_⟩
  all_goals simp (disch := ((try simp only [List.length_set]); lia)) only [getD_set_ne', getD_set_eq']

omit [XHost] in
/-- The two stores of a rule (words `q`, `q + 1`). -/
theorem sets2 (ws : List (BitVec 64)) (q : Nat) (v0 v1 : BitVec 64) (h : q + 1 < ws.length) :
    ((ws.set q v0).set (q + 1) v1).getD q 0#64 = v0 ∧ ((ws.set q v0).set (q + 1) v1).getD (q + 1) 0#64 = v1 ∧
    ((ws.set q v0).set (q + 1) v1).length = ws.length ∧
    ∀ j, (j < q ∨ q + 2 ≤ j) → ((ws.set q v0).set (q + 1) v1).getD j 0#64 = ws.getD j 0#64 := by
  refine ⟨?_, ?_, by simp only [List.length_set], fun j hc => ?_⟩
  all_goals simp (disch := ((try simp only [List.length_set]); lia)) only [getD_set_ne', getD_set_eq']

omit [XHost] in
/-- One more member of a block: BLOCK after its stores (and a level-parameter list above the old top). -/
theorem Blk.step {x : Args} {ws ws2 : List (BitVec 64)} {tp tp2 : Nat} {done : List CInfoH} {m : CInfoH}
    (hb : Blk x ws tp done) (hq : x.d.top + 1 + membersWords done ≤ tp)
    (hA : Agree ws ws2 tp (x.d.top + 1 + membersWords done) (x.d.top + nW x))
    (hlen : ws2.length = ws.length) (htp : tp ≤ tp2) (htp2 : tp2 ≤ x.d.bcap)
    (hm : MemberAt ws2 tp2 (x.d.top + 1 + membersWords done) m)
    (hlo : x.d.top + nW x ≤ (ws2.getD (x.d.top + 1 + membersWords done + 1) 0#64).toNat / 2 ^ 32) :
    Blk x ws2 tp2 (done ++ [m]) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hb
  have hn1 : 1 ≤ nW x := by simp only [nW]; lia
  obtain ⟨c, d⟩ := MembersAt.agree h6 h7 (Nat.le_refl _) hq hA htp
  exact ⟨hlen.trans h1, ⟨hlen.trans h2.1, fun j hj => (hA j (by lia) (Or.inl (by lia))).trans (h2.2 j hj)⟩,
    (hA x.d.top (by lia) (Or.inl (by lia))).trans h3, by lia, htp2, MembersAt.snoc c hm, LoAt.snoc d hlo⟩

end ConLecheX86.Prove.F1.PaIndBuild
