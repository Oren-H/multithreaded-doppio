import ConLecheX86.F2.Prove.F11.Blk.ReadBlockCuts2
import ConLecheX86.F2.Prove.F11.Blk.RbRO2
import ConLecheX86.Prove.F11.Records
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE)
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 TierI IArgs ISig ibC)
open ConLecheX86.Prove.F1.Decl

namespace ConLecheX86.F2.Prove.F11.Blk.RbCut
open_if_ns ConLecheX86.Prove.F11.Blk.RbCut ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

/-! ## The block's constructors against the BLOCK words -/

/-- A CTOR member's constructor triple as `blockSplitCtors` lists it. -/
def ctorOf : CInfoH → CValH × Nat × Nat
  | .ctorInfo cv nP nF _ => (cv, nP, nF)
  | _ => default

theorem rbc_splitRecs : ∀ l : List CInfoH, (∀ i (hi : i < l.length), ciKind l[i] = 3) →
    ∃ rs, blockSplitRecs l = some rs
  | [], _ => ⟨[], rfl⟩
  | m :: l, h => by
    have h0 := h 0 (by simp)
    obtain ⟨rs, hrs⟩ := rbc_splitRecs l (fun i hi => by
      have := h (i + 1) (by simp; omega); simpa using this)
    cases m <;> simp [ciKind] at h0
    simp only [blockSplitRecs, hrs]
    exact ⟨_, rfl⟩

theorem rbc_splitCtors : ∀ (l : List CInfoH) (c : Nat),
    (∀ i (hi : i < l.length), ciKind l[i] = if i < c then 2 else 3) →
    ∃ rs, blockSplitCtors l = some ((l.take c).map ctorOf, rs)
  | [], c, _ => ⟨[], by simp [blockSplitCtors, blockSplitRecs]⟩
  | m :: l, 0, h => by
    obtain ⟨rs, hrs⟩ := rbc_splitRecs (m :: l) (fun i hi => by simpa using h i hi)
    have h0 := h 0 (by simp)
    cases m <;> simp [ciKind] at h0
    exact ⟨rs, by simp only [blockSplitCtors, hrs, List.take_zero, List.map_nil]⟩
  | m :: l, c + 1, h => by
    have h0 := h 0 (by simp)
    obtain ⟨rs, hrs⟩ := rbc_splitCtors l c (fun i hi => by
      have := h (i + 1) (by simp; omega); simpa using this)
    cases m <;> simp [ciKind] at h0
    exact ⟨rs, by simp [blockSplitCtors, hrs, ctorOf]⟩

theorem rbc_split : ∀ (l : List CInfoH) (t c : Nat),
    (∀ i (hi : i < l.length), ciKind l[i] = if i < t then 1 else if i < t + c then 2 else 3) →
    ∃ ts rs, blockSplit l = some (ts, ((l.drop t).take c).map ctorOf, rs)
  | [], t, c, _ => ⟨[], [], by cases t <;> simp [blockSplit, blockSplitCtors, blockSplitRecs]⟩
  | m :: l, 0, c, h => by
    obtain ⟨rs, hrs⟩ := rbc_splitCtors (m :: l) c (fun i hi => by simpa using h i hi)
    have h0 := h 0 (by simp)
    cases m <;> simp [ciKind] at h0 <;>
      first
        | (exfalso; split at h0 <;> omega)
        | exact ⟨[], rs, by simp [blockSplit, hrs]⟩
  | m :: l, t + 1, c, h => by
    have h0 := h 0 (by simp)
    obtain ⟨ts, rs, hrs⟩ := rbc_split l t c (fun i hi => by
      have := h (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rw [this]
      by_cases h1 : i < t
      · simp [h1]
      · by_cases h2 : i < t + c
        · simp [h1, h2]; omega
        · simp [h1, h2]; omega)
    cases m <;> simp [ciKind] at h0
    simp only [blockSplit, hrs]
    exact ⟨_, rs, rfl⟩

theorem rbc_ciWords {c : CInfoH} (h : ciKind c ≠ 3) : ciWords c = 4 := by
  cases c <;> simp_all [ciKind, ciWords]

theorem rbc_memberAt {ws : List (BitVec 64)} {top : Nat} : ∀ (l : List CInfoH) (p i : Nat) (hi : i < l.length),
    MembersAt ws top p l → (∀ i' (h' : i' < i), ciWords (l[i']'(by omega)) = 4) →
    MemberAt ws top (p + 4 * i) l[i]
  | [], _, _, hi, _, _ => by simp at hi
  | m :: l, p, 0, _, hm, _ => by simpa using hm.1
  | m :: l, p, i + 1, hi, hm, hw => by
    have h0 : ciWords m = 4 := by simpa using hw 0 (by omega)
    have hm2 := hm.2
    rw [h0] at hm2
    have := rbc_memberAt l (p + 4) i (by simp at hi; omega) hm2 (fun i' h' => by
      simpa using hw (i' + 1) (by omega))
    rw [show p + 4 * (i + 1) = p + 4 + 4 * i by omega]
    simpa using this

theorem rbc_membersWords_ge : ∀ l : List CInfoH, 4 * l.length ≤ membersWords l
  | [] => by simp [membersWords]
  | m :: l => by
    have := rbc_membersWords_ge l
    have : 4 ≤ ciWords m := by cases m <;> simp [ciWords]
    simp only [membersWords, List.length_cons]; omega

/-- **CTOR record `j` of a block entry** (word `o + 1 + 4 nT + 4 j`, `nT nC` the header's counts): the constructor
`(parts block).2.1` lists at `j`, its four words below `top`. -/
theorem rbc_ctor {bw : List (BitVec 64)} {top o : Nat} {block : List CInfoH} (h : BlockAt bw top o block)
    {j : Nat} (hj : j < (bw.getD o 0#64).toNat / 2 ^ 16 % 2 ^ 16) :
    ∃ cv nP nF T', (parts block).2.1.getD j default = (cv, nP, nF) ∧
      MemberAt bw top (o + 1 + 4 * ((bw.getD o 0#64).toNat % 2 ^ 16) + 4 * j) (.ctorInfo cv nP nF T') ∧
      o + 1 + 4 * ((bw.getD o 0#64).toNat % 2 ^ 16) + 4 * j + 4 ≤ top := by
  obtain ⟨nT, nC, nR, hT, hC, hR, hlen, hhdr, hkind, htop, hmem⟩ := h
  have eT : (bw.getD o 0#64).toNat % 2 ^ 16 = nT := by rw [hhdr]; omega
  have eC : (bw.getD o 0#64).toNat / 2 ^ 16 % 2 ^ 16 = nC := by rw [hhdr]; omega
  rw [eC] at hj
  rw [eT]
  obtain ⟨ts, rs, hsp⟩ := rbc_split block nT nC hkind
  have hi : nT + j < block.length := by omega
  have hg : (parts block).2.1.getD j default = ctorOf block[nT + j] := by
    simp only [parts, hsp, Option.getD_some]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take_of_lt hj, List.getElem?_drop,
      List.getElem?_eq_getElem hi]
    rfl
  have hkd : ciKind block[nT + j] = 2 := by
    rw [hkind (nT + j) hi]; split <;> (try split) <;> omega
  have hw : ∀ i' (h' : i' < nT + j), ciWords (block[i']'(by omega)) = 4 := by
    intro i' h'
    apply rbc_ciWords
    rw [hkind i' (by omega)]
    split <;> (try split) <;> omega
  have hma := rbc_memberAt block (o + 1) (nT + j) hi hmem hw
  have hwl := rbc_membersWords_ge block
  revert hg hkd hma
  generalize block[nT + j] = c
  intro hg hkd hma
  cases c with
  | ctorInfo cv nP nF T' =>
    refine ⟨cv, nP, nF, T', hg, ?_, by omega⟩
    rw [show o + 1 + 4 * nT + 4 * j = o + 1 + 4 * (nT + j) by omega]
    exact hma
  | _ => simp [ciKind] at hkd

/-- `rbc_ctor` at the call's block (`x.nT`, `x.nC`). -/
theorem rbc_ctorX (x : RbA) (h : BlockAt x.b.bw x.b.top x.o x.block) {j : Nat} (hj : j < x.nC) :
    ∃ cv nP nF T', (parts x.block).2.1.getD j default = (cv, nP, nF) ∧
      MemberAt x.b.bw x.b.top (x.o + 1 + 4 * x.nT + 4 * j) (.ctorInfo cv nP nF T') ∧
      x.o + 1 + 4 * x.nT + 4 * j + 4 ≤ x.b.top :=
  rbc_ctor h hj

/-- The constructors' count: `nC`. -/
theorem rbc_ctors_len {bw : List (BitVec 64)} {top o : Nat} {block : List CInfoH} (h : BlockAt bw top o block) :
    (parts block).2.1.length = (bw.getD o 0#64).toNat / 2 ^ 16 % 2 ^ 16 := by
  obtain ⟨nT, nC, nR, hT, hC, hR, hlen, hhdr, hkind, htop, hmem⟩ := h
  have eC : (bw.getD o 0#64).toNat / 2 ^ 16 % 2 ^ 16 = nC := by rw [hhdr]; omega
  rw [eC]
  obtain ⟨ts, rs, hsp⟩ := rbc_split block nT nC hkind
  simp only [parts, hsp, Option.getD_some, List.length_map, List.length_take, List.length_drop]
  omega

/-- The header word sits below `top`. -/
theorem rbc_hdr_lt {bw : List (BitVec 64)} {top o : Nat} {block : List CInfoH} (h : BlockAt bw top o block) :
    o < top := by
  obtain ⟨nT, nC, nR, hT, hC, hR, hlen, hhdr, hkind, htop, hmem⟩ := h
  omega

/-- `take (j + 1)` of a list, by its element at `j`. -/
theorem take_succ_getD {α : Type} [Inhabited α] (l : List α) {j : Nat} (hj : j < l.length) :
    l.take (j + 1) = l.take j ++ [l.getD j default] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rfl

theorem ctorA_eq {T : TierI} (a : IArgs T RbA) (j : Nat) :
    ctorA a j = a.a.b.bb + BitVec.ofNat 64 (8 * (a.a.o + 1 + 4 * a.a.nT + 4 * j)) := by
  simp only [ctorA, RbA.a]
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2
  omega

/-! ## The counter `ebp` (the records left) -/

theorem cnt_zero_iff {r : BitVec 64} {n : Nat} (hr : r = BitVec.ofNat 64 n) (hn : n < 2 ^ 32) :
    BitVec.setWidth 32 r = 0#32 ↔ n = 0 := by
  subst hr
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  · intro h; subst h; rfl

theorem cnt_ne_of {r : BitVec 64} {n : Nat} (hr : r = BitVec.ofNat 64 n) (hn : n < 2 ^ 32)
    (h : (BitVec.setWidth 32 r == 0#32) = false) : n ≠ 0 := by
  intro h0
  rw [(cnt_zero_iff hr hn).mpr h0] at h
  exact absurd h (by decide)

/-- `subl $1, %ebp` on a nonzero count. -/
theorem cnt_dec {r : BitVec 64} {n : Nat} (hr : r = BitVec.ofNat 64 n) (hn : n < 2 ^ 32) (h0 : n ≠ 0) :
    BitVec.setWidth 64 (BitVec.setWidth 32 r - 1#32) = BitVec.ofNat 64 (n - 1) := by
  subst hr
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-! ## Words, addresses, memory -/

theorem getD_drop64 (l : List (BitVec 64)) (n i : Nat) : (l.drop n).getD i 0#64 = l.getD (n + i) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- A 32-bit load of a word whose low half is `n`. -/
theorem lo32_load {v : BitVec 64} {n f : Nat} (hv : v.toNat = n + 2 ^ 32 * f) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (v >>> 0))).toNat = n := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_zero]
  rw [hv]; omega

/-- The next CTOR record. -/
theorem ctorA_succ {T : TierI} (a : IArgs T RbA) (j : Nat) : ctorA a j + 32#64 = ctorA a (j + 1) := by
  simp only [ctorA]
  rw [BitVec.add_assoc]
  change a.a.a + (BitVec.ofNat 64 _ + BitVec.ofNat 64 32) = _
  rw [BitVec.ofNat_add_ofNat]
  congr 2
  all_goals omega

/-- A give-up's memory: the caller's frame `R` after the cut's three parts. -/
theorem end_mem3 {m : DataMem} {A B C R : SepProp} (hm : m ⊨ A ∗ B ∗ C ∗ R) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc, ← sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

section Region
variable [XHost] (T : TierI) (nd : Nat)

set_option maxHeartbeats 8000000 in
theorem r_cp {k : Nat} (hk : XInfixAt RbCode.code k) (a : IArgs T RbA) (R : SepProp) (ra : Int64)
    (t : MachineData) (j : Nat) (ns : List Nat) (w : W T) :
    (cuts T nd a R ra t).Region ((readBlockIC T nd).Outcome 0 a R ra t) (.cp j ns w) := by
  xenter hk
  have h12 := hpre.r12
  have hbp := hpre.rbp
  have hle := hpre.le
  have hargs := hpre.ent.1
  have hacc := hpre.ent.2
  simp only [readBlockIC, ibC, rbSig, RbA.regs] at hargs hacc
  obtain ⟨-, -, ⟨⟨-, -, -, hnPd, hblk, htop, hbbw, -⟩, -⟩, -, -, -, hneed, -⟩ := hargs
  obtain ⟨-, -, ⟨hBr, hSr⟩, hsa⟩ := hacc
  have hTn := t.regs.rsp.toBitVec.isLt
  have hspT : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72#64 := by rw [hpre.sp]; bv_omega
  have ⟨hr72, hw72⟩ := StackArea.guard (slack := 72) hsa (by omega)
  rw [← hspT, show 72 + 8 = 80 from rfl] at hr72 hw72
  have hnCl : a.a.nC < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have hcl : a.a.nC - j < 2 ^ 32 := by omega
  have hph : 0 < ph := by decide
  simp only [memR, MemL, Frm, Core, RecsR, rbSig, Blk.cells]
  by_cases hjn : j < a.a.nC
  · obtain ⟨cv, nP, nF, T', hg, hma, hp4⟩ := rbc_ctorX a.a hblk hjn
    have hlt : (a.a.b.bw.take (a.a.o + 1 + 4 * a.a.nT + 4 * j)).length = a.a.o + 1 + 4 * a.a.nT + 4 * j := by
      rw [List.length_take]; omega
    have hdl : 3 < (List.drop (a.a.o + 1 + 4 * a.a.nT + 4 * j) a.a.b.bw).length := by
      rw [List.length_drop]; omega
    have hr12 : RdOK s.regs.r12.toBitVec (8 * (List.drop (a.a.o + 1 + 4 * a.a.nT + 4 * j) a.a.b.bw).length) := by
      rw [h12, ctorA_eq, List.length_drop]; exact hBr.sub _ _ (by omega)
    simp only [MemberAt] at hma
    obtain ⟨-, -, -, h3, hnP⟩ := hma
    have hld := lo32_load (v := (List.drop (a.a.o + 1 + 4 * a.a.nT + 4 * j) a.a.b.bw).getD 3 0#64)
      (by rw [getD_drop64]; exact h3) hnP
    rw [wordsRO_split a.a.b.bb a.a.b.bw (a.a.o + 1 + 4 * a.a.nT + 4 * j), hlt, ← ctorA_eq, ← h12]
    xrun hk
    all_goals first
      | (exfalso; have := (cnt_zero_iff hbp hcl).mp ‹_›; omega)
      | skip
    ·
      xend
      exact ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.reject hpre.r14 hpre.r15 hpre.df hpre.kept (end_mem3 hm)
    ·
      rename_i heq0
      have heq : nP = a.a.nPd := by
        have := congrArg BitVec.toNat heq0
        rw [hld, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        exact this
      xcut (.cp (j + 1) ns w)
      · have hcp := hpre.cp
        unfold CpUpTo at hcp
        have hcl' : j < (ctors a).length := by rw [rbc_ctors_len hblk]; exact hjn
        refine { hpre with le := by omega, rbp := ?_, r12 := ?_, cp := ?_ }
        · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec - 1#32) = _
          rw [cnt_dec hbp hcl (by omega)]
          congr 1; all_goals omega
        · show s.regs.r12.toBitVec + 32#64 = _
          rw [h12, ctorA_succ]
        · unfold CpUpTo
          rw [take_succ_getD _ hcl', List.all_append, hcp, hg]
          simp [heq]
      · simp only [memR, MemL, Frm, Core, RecsR, rbSig, Blk.cells]
        rw [wordsRO_split a.a.b.bb a.a.b.bw (a.a.o + 1 + 4 * a.a.nT + 4 * j), hlt, ← ctorA_eq, ← h12]
        xsep hm
      · omega
  · have hjq : j = a.a.nC := by omega
    xrun hk
    all_goals first
      | (exfalso; exact (cnt_ne_of hbp hcl ‹_›) (by omega))
      | skip
    xcut (.cpEnd ns w)
    · subst hjq
      exact { hpre with }
    · exact hm
    · omega
end Region

end ConLecheX86.F2.Prove.F11.Blk.RbCut
