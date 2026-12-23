import ConLecheX86.F2.Prove.F11.Iota.RecOfCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.Iota.RecOfBase
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F11.Iota.RecOfC
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open_if_ns ConLecheX86.F2.Prove.F11.Iota

/-- `getD` at the cell a store replaced. -/
theorem getD_set_self' {l : List (BitVec 64)} {i : Nat} (v : BitVec 64) (h : i < l.length) :
    (l.set i v).getD i 0#64 = v := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

/-- `getD` away from the cell a store replaced. -/
theorem getD_set_ne' {l : List (BitVec 64)} {i j : Nat} (v : BitVec 64) (h : i ≠ j) :
    (l.set i v).getD j 0#64 = l.getD j 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

/-- `segU32` as a 32-bit truncation (the form the store lemmas leave). -/
theorem segU32_eq (ws : List (BitVec 64)) (k : Nat) :
    segU32 ws k = (((ws.getD (k / 2) 0#64) >>> (32 * (k % 2))).setWidth 32).toNat := by
  rw [segU32, BitVec.toNat_setWidth]

/-- The word that a store to the EVEN cell `k` leaves. -/
abbrev setLo (w : BitVec 64) (v : BitVec 32) : BitVec 64 := w.extractLsb' 32 32 ++ v

/-- The word that a store to the ODD cell `k` leaves. -/
abbrev setHi (w : BitVec 64) (v : BitVec 32) : BitVec 64 := v ++ w.extractLsb' 0 32

theorem lo_setLo (w : BitVec 64) (v : BitVec 32) : (setLo w v >>> 0).setWidth 32 = v := by
  rw [BitVec.ushiftRight_zero]
  exact lo32_hi_append _ _

theorem hi_setLo (w : BitVec 64) (v : BitVec 32) :
    (setLo w v >>> 32).setWidth 32 = (w >>> 32).setWidth 32 := by
  rw [hi32_hi_append]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]

theorem hi_setHi (w : BitVec 64) (v : BitVec 32) : (setHi w v >>> 32).setWidth 32 = v :=
  hi32_hi_append _ _

theorem lo_setHi (w : BitVec 64) (v : BitVec 32) :
    (setHi w v >>> 0).setWidth 32 = (w >>> 0).setWidth 32 := by
  rw [BitVec.ushiftRight_zero, lo32_hi_append, BitVec.ushiftRight_zero]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]

/-- **The cell just written** (even cell: the low half). -/
theorem segU32_set_lo_same {ws : List (BitVec 64)} {k : Nat} (hk : k % 2 = 0)
    (hlen : k / 2 < ws.length) (v : BitVec 32) :
    segU32 (ws.set (k / 2) (setLo (ws.getD (k / 2) 0#64) v)) k = v.toNat := by
  rw [segU32_eq, hk, Nat.mul_zero]
  rw [getD_set_self' _ hlen, lo_setLo]

/-- **The cell just written** (odd cell: the high half). -/
theorem segU32_set_hi_same {ws : List (BitVec 64)} {k : Nat} (hk : k % 2 = 1)
    (hlen : k / 2 < ws.length) (v : BitVec 32) :
    segU32 (ws.set (k / 2) (setHi (ws.getD (k / 2) 0#64) v)) k = v.toNat := by
  rw [segU32_eq, hk, Nat.mul_one]
  rw [getD_set_self' _ hlen, hi_setHi]

/-- **Every other cell is untouched** by a store to the even cell `k`. -/
theorem segU32_set_lo_other {ws : List (BitVec 64)} {k m : Nat} (hk : k % 2 = 0) (hm : m ≠ k)
    (hlen : k / 2 < ws.length) (v : BitVec 32) :
    segU32 (ws.set (k / 2) (setLo (ws.getD (k / 2) 0#64) v)) m = segU32 ws m := by
  rw [segU32_eq, segU32_eq]
  by_cases he : m / 2 = k / 2
  · have hm1 : m % 2 = 1 := by omega
    rw [he, getD_set_self' _ hlen, hm1, Nat.mul_one, hi_setLo, ← he]
  · rw [getD_set_ne' _ (fun h => he h.symm)]

/-- **Every other cell is untouched** by a store to the odd cell `k`. -/
theorem segU32_set_hi_other {ws : List (BitVec 64)} {k m : Nat} (hk : k % 2 = 1) (hm : m ≠ k)
    (hlen : k / 2 < ws.length) (v : BitVec 32) :
    segU32 (ws.set (k / 2) (setHi (ws.getD (k / 2) 0#64) v)) m = segU32 ws m := by
  rw [segU32_eq, segU32_eq]
  by_cases he : m / 2 = k / 2
  · have hm1 : m % 2 = 0 := by omega
    rw [he, getD_set_self' _ hlen, hm1, Nat.mul_zero, lo_setHi, ← he]
  · rw [getD_set_ne' _ (fun h => he h.symm)]

section Cell

variable [XHost]

/-- **A 32-bit read of the cell at a 4-aligned offset** of a word list (either half). -/
theorem rd_u32' {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {off : Nat}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 4 = 0)
    (hoff : off / 8 < ws.length) :
    X86WP.MemRd (SepProp.Satisfies P) ea .W32
      (((ws.getD (off / 8) 0#64) >>> (8 * (off % 8))).setWidth 32) := by
  rcases (by omega : off % 8 = 0 ∨ off % 8 = 4) with h0 | h4
  · rw [h0]
    simp only [Nat.mul_zero, BitVec.ushiftRight_zero]
    exact Store.MemRd.of_words64_in_low h hk h0 hoff
  · exact Store.MemRd.of_words64_in_at h hk (by omega) (by rw [h4]; decide) hoff

/-- **A 32-bit write to the cell at a 4-aligned offset**: the word list it leaves, with the four facts the
invariant's step needs. -/
theorem wr_u32' {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {off : Nat} {v : BitVec 32}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 4 = 0)
    (hoff : off / 8 < ws.length) :
    ∃ ws' : List (BitVec 64),
      X86WP.MemWr (SepProp.Satisfies P) ea .W32 v (SepProp.Satisfies ((a ↦₆₄* ws') ∗ F)) ∧
        ws'.length = ws.length ∧ segU32 ws' (off / 4) = v.toNat ∧
        (∀ m, m ≠ off / 4 → segU32 ws' m = segU32 ws m) ∧
        (∀ i, i ≠ off / 8 → ws'.getD i 0#64 = ws.getD i 0#64) := by
  have hc2 : (off / 4) / 2 = off / 8 := by omega
  rcases (by omega : off % 8 = 0 ∨ off % 8 = 4) with h0 | h4
  · have hp : (off / 4) % 2 = 0 := by omega
    refine ⟨ws.set (off / 8) (setLo (ws.getD (off / 8) 0#64) v),
      Store.MemWr.of_words64_in_lo32 h hk h0 hoff, List.length_set .., ?_, ?_, ?_⟩
    · rw [← hc2]; exact segU32_set_lo_same hp (by omega) v
    · intro m hm; rw [← hc2]; exact segU32_set_lo_other hp hm (by omega) v
    · intro i hi; exact getD_set_ne' _ (fun e => hi e.symm)
  · have hp : (off / 4) % 2 = 1 := by omega
    refine ⟨ws.set (off / 8) (setHi (ws.getD (off / 8) 0#64) v),
      Store.MemWr.of_words64_in_hi32 h hk h4 hoff, List.length_set .., ?_, ?_, ?_⟩
    · rw [← hc2]; exact segU32_set_hi_same hp (by omega) v
    · intro m hm; rw [← hc2]; exact segU32_set_hi_other hp hm (by omega) v
    · intro i hi; exact getD_set_ne' _ (fun e => hi e.symm)

/-- **The cell at a 4-aligned byte offset**: the `segU32` of the cell number is the word the stepper's
32-bit read answers at that offset (`rd_u32'`'s value). -/
theorem segU32_off (ws : List (BitVec 64)) {off : Nat} (hal : off % 4 = 0) :
    segU32 ws (off / 4) = (((ws.getD (off / 8) 0#64) >>> (8 * (off % 8))).setWidth 32).toNat := by
  have e1 : off / 4 / 2 = off / 8 := by omega
  have e2 : 32 * (off / 4 % 2) = 8 * (off % 8) := by omega
  rw [segU32_eq, e1, e2]

/-- The 32-bit read of a cell, staged for the stepper (as `wpS_rdl'`, with `rd_u32'`). -/
theorem wpS_rdu' {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {off : Nat}
    (hq : P ⊢ (a ↦₆₄* ws) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 4 = 0)
    (hoff : off / 8 < ws.length)
    (k : X86WP.MemRd (SepProp.Satisfies P) ea .W32
        (((ws.getD (off / 8) 0#64) >>> (8 * (off % 8))).setWidth 32) →
      X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) := k (rd_u32' hq hk hal hoff)

/-- The 32-bit write of a cell, staged for the stepper (as `wpS_rdu'`, with `wr_u32'`): the continuation gets
the new word list and the four facts `LoopRec_step` asks for, and the assertion stays pinned by the goal. -/
theorem wpS_wru' {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {off : Nat} {v : BitVec 32}
    (hq : P ⊢ (a ↦₆₄* ws) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 4 = 0)
    (hoff : off / 8 < ws.length)
    (k : ∀ ws' : List (BitVec 64),
      X86WP.MemWr (SepProp.Satisfies P) ea .W32 v (SepProp.Satisfies ((a ↦₆₄* ws') ∗ F)) →
      ws'.length = ws.length → segU32 ws' (off / 4) = v.toNat →
      (∀ m, m ≠ off / 4 → segU32 ws' m = segU32 ws m) →
      (∀ i, i ≠ off / 8 → ws'.getD i 0#64 = ws.getD i 0#64) →
      X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) := by
  obtain ⟨ws', h1, h2, h3, h4, h5⟩ := wr_u32' (v := v) hq hk hal hoff
  exact k ws' h1 h2 h3 h4 h5

end Cell

/-- **The byte offset of a parameter cell**, proved with its own bounds only: inside a region `omega` sees
the frame's other facts and does not find this chain. -/
theorem cell_off {rt : BitVec 64} {ws : List (BitVec 64)} {R n j : Nat}
    (hPr : rt.toNat ≤ segW rt ws (R + 40))
    (hPb : segW rt ws (R + 40) + 4 * n ≤ rt.toNat + 8 * ws.length)
    (hj : j < n) (hb : rt.toNat + 8 * ws.length ≤ 2 ^ 64) :
    (rt + BitVec.ofNat 64 (segW rt ws (R + 40) - rt.toNat + 4 * j) - rt).toNat
      = segW rt ws (R + 40) - rt.toNat + 4 * j := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

theorem Disj_step {rt : BitVec 64} {ws ws' : List (BitVec 64)} {R k : Nat} {pre : List Handle}
    {minors : List Nat} {us : Handle} {args ps : List Handle} {nIdx j : Nat}
    (h : LoopRec rt ws R pre minors us args ps nIdx j)
    (hk : k = (segW rt ws (R + 40) - rt.toNat) / 4 + j)
    (hwords : ∀ i, i ≠ k / 2 → ws'.getD i 0#64 = ws.getD i 0#64)
    (hd : Disj rt ws R pre minors) : Disj rt ws' R pre minors := by
  obtain ⟨⟨hR1, hR2, hR3⟩, -, -, -, -, -, -, hPr, hP4, hPb, -, -⟩ := h
  obtain ⟨h1, h2, h3⟩ := hd
  have hkge : (segW rt ws (R + 40) - rt.toNat) / 8 ≤ k / 2 := by omega
  have hwne : ∀ c : Nat, c ≤ 48 → (R + c - rt.toNat) / 8 ≠ k / 2 := by
    intro c hc
    have h8 : (R + c - rt.toNat) / 8 ≤ (R + 48 - rt.toNat) / 8 := by omega
    omega
  have hsegW : ∀ c : Nat, c ≤ 48 → segW rt ws' (R + c) = segW rt ws (R + c) := by
    intro c hc
    rw [segW, segW, hwords _ (hwne c hc)]
  have hR0 : segW rt ws' R = segW rt ws R := by
    have h0 := hwne 0 (by omega)
    rw [segW, segW, hwords _ (by simpa using h0)]
  exact ⟨by rw [hsegW 40 (by omega)]; exact h1,
    by rw [hsegW 40 (by omega), hR0]; exact h2,
    by rw [hsegW 40 (by omega), hsegW 16 (by omega)]; exact h3⟩

theorem getD_append_lt {ws ws2 : List (BitVec 64)} {i : Nat} (h : i < ws.length) :
    (ws ++ ws2).getD i 0#64 = ws.getD i 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem segW_append {rt : BitVec 64} {ws ws2 : List (BitVec 64)} {o : Nat}
    (h : (o - rt.toNat) / 8 < ws.length) : segW rt (ws ++ ws2) o = segW rt ws o := by
  rw [segW, segW, getD_append_lt h]

theorem segU32_append {ws ws2 : List (BitVec 64)} {m : Nat} (h : m / 2 < ws.length) :
    segU32 (ws ++ ws2) m = segU32 ws m := by
  rw [segU32_eq, segU32_eq, getD_append_lt h]

theorem Done.at_end [XHost] {T : TierI} {a : IArgs T IR} {g : G T} (hd : Done T a g)
    (hm : (((g.args.take (g.args.length - g.nIdx)).take g.j).mapM (@exprDropVarsF2 RState T.I g.nIdx) :
      AM RState (List Handle)) a.σ = .ok (g.ps, g.σ))
    (hj : g.args.length - g.nIdx ≤ g.j) :
    (@iotaRecOfF2 RState T.I a.a.ci.cv (IR.mI a.a.ci) (IR.rP a.a.ci) : AM RState (Option IotaRec)) a.σ =
      .ok (some ⟨g.pre, g.minors, g.us, g.ps⟩, g.σ) := by
  refine hd g.ps g.σ ?_
  rwa [List.take_of_length_le (by simp only [List.length_take]; omega)] at hm

section Staging

variable [XHost]

/-- A load at the start of a word of a word list, as a fact. -/
theorem rd_low' {Q F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} (hq : Q ⊢ (a ↦₆₄* ws) ∗ F) (j : Nat)
    (hj : j < ws.length) (w : Width) {addr : BitVec 64} (haddr : addr = a + BitVec.ofNat 64 (8 * j)) :
    X86WP.MemRd (SepProp.Satisfies Q) addr w ((ws.getD j 0#64).setWidth w.bits) := by
  subst haddr
  rw [ConLecheX86.Prove.Store.words_cell a ws j hj, SepProp.sepConj_assoc] at hq
  exact MemRd.of_pts64_low hq

/-- The same, staged for the stepper. -/
theorem wpS_rdl' {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} (hq : P ⊢ (a ↦₆₄* ws) ∗ F) (j : Nat)
    (hj : j < ws.length) (w : Width) {addr : BitVec 64} (haddr : addr = a + BitVec.ofNat 64 (8 * j))
    (k : X86WP.MemRd (SepProp.Satisfies P) addr w ((ws.getD j 0#64).setWidth w.bits) →
      X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) := k (rd_low' hq j hj w haddr)

/-- A pure factor of the memory assertion is a fact. -/
theorem sat_pure' {Q F : SepProp} {m : Mem 64} {q : Prop} (hq : Q ⊢ ⌜q⌝ ∗ F) (hm : m ⊨ Q) : q := by
  obtain ⟨hp, hh, -⟩ := hm
  obtain ⟨-, -, -, -, ⟨-, hpp⟩, -⟩ := hq hp hh
  exact hpp

/-- A pure factor of the precondition is a fact of the continuation. -/
theorem wpS_pure' {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {q : Prop} (hq : P ⊢ ⌜q⌝ ∗ F)
    (kk : q → X86WP.wpS p Q E s (SepProp.Satisfies P)) : X86WP.wpS p Q E s (SepProp.Satisfies P) := by
  by_cases hq' : q
  · exact kk hq'
  · intro m hm; exact absurd (sat_pure' hq hm) hq'

end Staging

theorem LoopRec_step {rt : BitVec 64} {ws ws' : List (BitVec 64)} {R k : Nat} {pre : List Handle}
    {minors : List Nat} {us : Handle} {args ps : List Handle} {nIdx j : Nat} {p : Handle}
    (h : LoopRec rt ws R pre minors us args ps nIdx j) (hps : ps.length = j)
    (hk : k = (segW rt ws (R + 40) - rt.toNat) / 4 + j)
    (hlength : ws'.length = ws.length) (hsame : segU32 ws' k = p)
    (hother : ∀ m, m ≠ k → segU32 ws' m = segU32 ws m)
    (hwords : ∀ i, i ≠ k / 2 → ws'.getD i 0#64 = ws.getD i 0#64)
    (hrecd : R + 56 ≤ segW rt ws (R + 40))
    (hpred : segW rt ws R + 4 * pre.length ≤ segW rt ws (R + 40))
    (hmind : segW rt ws (R + 16) + 4 * minors.length ≤ segW rt ws (R + 40)) :
    LoopRec rt ws' R pre minors us args (ps ++ [p]) nIdx (j + 1) := by
  obtain ⟨⟨hR1, hR2, hR3⟩, hn1, ⟨hpb, hp4⟩, hn2, ⟨hmb, hm4⟩, hus, hnp, hPr, hP4, hPb,
    hdone, hrest⟩ := h
  have hPAR : rt.toNat ≤ segW rt ws (R + 40) := hPr
  have hkge : (segW rt ws (R + 40) - rt.toNat) / 8 ≤ k / 2 := by omega
  have hwne : ∀ c : Nat, c ≤ 48 → (R + c - rt.toNat) / 8 ≠ k / 2 := by
    intro c hc
    have h8 : (R + c - rt.toNat) / 8 ≤ (R + 48 - rt.toNat) / 8 := by omega
    omega
  have hsegW : ∀ c : Nat, c ≤ 48 → segW rt ws' (R + c) = segW rt ws (R + c) := by
    intro c hc; rw [segW, segW, hwords _ (hwne c hc)]
  have hPAR' : segW rt ws' (R + 40) = segW rt ws (R + 40) := hsegW 40 (by omega)
  have hR0 : segW rt ws' R = segW rt ws R := by
    have : (R - rt.toNat) / 8 ≠ k / 2 := by
      have := hwne 0 (by omega); simpa using this
    rw [segW, segW, hwords _ this]
  have hR16 : segW rt ws' (R + 16) = segW rt ws (R + 16) := hsegW 16 (by omega)
  have hcellne : ∀ (b len i : Nat), rt.toNat ≤ b → b % 4 = 0 → b + 4 * len ≤ segW rt ws (R + 40) →
      i < len → (b - rt.toNat) / 4 + i ≠ k := by
    intro b len i hb hb4 hble hi
    have : (b - rt.toNat) / 4 + i < (segW rt ws (R + 40) - rt.toNat) / 4 := by omega
    omega
  refine ⟨⟨hR1, hR2, by omega⟩, by rw [hsegW 8 (by omega)]; exact hn1, ?_, by rw [hsegW 24 (by omega)]; exact hn2,
    ?_, by rw [hsegW 32 (by omega)]; exact hus, by rw [hsegW 48 (by omega)]; exact hnp,
    by rw [hPAR']; exact hPr, by rw [hPAR']; exact hP4, by rw [hPAR']; omega, ?_, ?_⟩
  · refine ⟨fun hne => ?_, ?_⟩
    · have hb := hpb hne
      exact ⟨by rw [hR0]; exact hb.1, by rw [hR0]; exact hb.2.1, by rw [hR0, hlength]; omega⟩
    · intro i hi
      have hne : pre ≠ [] := fun h => by rw [h] at hi; simp at hi
      have hb := hpb hne
      rw [hR0, hother _ (hcellne _ _ _ hb.1 hb.2.1 (by omega) hi)]
      exact hp4 i hi
  · refine ⟨fun hne => ?_, ?_⟩
    · have hb := hmb hne
      exact ⟨by rw [hR16]; exact hb.1, by rw [hR16]; exact hb.2.1, by rw [hR16, hlength]; omega⟩
    · intro i hi
      have hne : minors ≠ [] := fun h => by rw [h] at hi; simp at hi
      have hb := hmb hne
      rw [hR16, hother _ (hcellne _ _ _ hb.1 hb.2.1 (by omega) hi)]
      exact hm4 i hi
  ·
    intro i hi
    rw [List.length_append, List.length_singleton, hps] at hi
    rw [hPAR']
    rcases Nat.lt_or_ge i j with hij | hij
    · have hne : (segW rt ws (R + 40) - rt.toNat) / 4 + i ≠ k := by omega
      rw [hother _ hne, hdone i (by omega)]
      rw [List.getElem_append_left (by omega)]
    · have hij' : i = j := by omega
      subst hij'
      rw [← hk, hsame]
      rw [List.getElem_append_right (by omega)]
      simp [hps]
  ·
    intro i hi hji
    rw [hPAR', hother _ (by omega)]
    exact hrest i hi (by omega)

end ConLecheX86.F2.Prove.F11.Iota.RecOfC
