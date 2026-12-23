import ConLecheX86.F2.Prove.F11.NestState.AcceptCuts
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Heap.Field
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.NestSt.Accept
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestSt ConLecheX86.Prove.F11.NestSt.Accept

open ConLecheX86.Prove.F11.Nest (KeyRO KChain NsCells NsAcc nsOut NfsChain GrpRO)

theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- **24 owned bytes are three owned words** (any contents): the on-stack KEY before the text writes it. From
the heap layer's `memRegion_cells`; the addresses are those `pointsToWords64_cons` gives. -/
theorem region24_words (a : BitVec 64) :
    memRegion a 24 = ∃∗ w0 : BitVec 64, ∃∗ w1 : BitVec 64, ∃∗ w2 : BitVec 64, (a ↦₆₄* [w0, w1, w2]) := by
  rw [show (24 : Nat) = 8 * 3 from rfl, memRegion_cells a 3 (by omega)]
  simp only [cells_succ, cells_zero, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp,
    sepExists_sepConj_right]

private theorem addr_idx' {a ea : BitVec 64} {off : Nat} (hk : (ea - a).toNat = off) (hal : off % 8 = 0) :
    ea = a + BitVec.ofNat 64 (8 * (off / 8)) := by
  rw [X86WP.eq_add_of_toNat hk]; congr 2; omega

private theorem addr_at' {a ea : BitVec 64} {off : Nat} (hk : (ea - a).toNat = off) :
    ea = a + BitVec.ofNat 64 (8 * (off / 8)) + BitVec.ofNat 64 (off % 8) := by
  rw [X86WP.eq_add_of_toNat hk, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega

theorem wordsRO_cell (a : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hj : j < ws.length) :
    (a ↦₆₄ᵣ* ws) = ((a + BitVec.ofNat 64 (8 * j)) ↦₆₄ᵣ ws.getD j 0#64) ∗
      ((a ↦₆₄ᵣ* ws.take j) ∗ ((a + BitVec.ofNat 64 (8 * j) + 8#64) ↦₆₄ᵣ* ws.drop (j + 1))) := by
  rw [ConLecheX86.WordArrays.wordsRO_split a ws j hj, ConLecheX86.WordArrays.ofNat_mul8, sepConj_left_comm]

/-- A 64-bit load inside a read-only word list. -/
@[xside] theorem MemRd.of_wordsRO_in {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {off : Nat}
    (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 8 = 0)
    (hoff : off / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (ws.getD (off / 8) 0#64) := by
  rw [addr_idx' hk hal]
  rw [wordsRO_cell a ws _ hoff, sepConj_assoc] at h
  exact MemRd.of_pts64RO h

/-- A load of any width at the start of a word of a read-only word list. -/
@[xside] theorem MemRd.of_wordsRO_in_low {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {off : Nat}
    {w : Width} (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 8 = 0)
    (hoff : off / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea w ((ws.getD (off / 8) 0#64).setWidth w.bits) := by
  rw [addr_idx' hk hal]
  rw [wordsRO_cell a ws _ hoff, sepConj_assoc] at h
  exact MemRd.of_pts64RO_low h

/-- A narrow load at a byte offset (not 0) inside a word of a read-only word list (`KEY_LVLS` at byte 4). -/
@[xside] theorem MemRd.of_wordsRO_in_at {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {off : Nat}
    {w : Width} (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (hk : (ea - a).toNat = off) (_hnz : off % 8 ≠ 0)
    (hw : off % 8 + w.bytes ≤ 8) (hoff : off / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea w (((ws.getD (off / 8) 0#64) >>> (8 * (off % 8))).setWidth w.bits) := by
  rw [addr_at' hk]
  rw [wordsRO_cell a ws _ hoff, sepConj_assoc] at h
  rw [← wordOfBytes_bytesW64 _ _ _ hw]
  exact MemRd.of_pts64RO_at h hw

/-- The HIGH half of a word written at byte 4 is the value stored (`KEY_LVLS`, `KEY_NPC`). -/
theorem hi32_putW_hi (w : BitVec 64) (v : BitVec 32) :
    BitVec.setWidth 32 (putW w 4 Width.W32 v >>> 32) = v := by
  rw [putW_hi32, hi32_hi_append]

/-- The LOW half of a word written at byte 0 survives a later store at byte 4 (`KEY_NDS`, then `KEY_NPC`). -/
theorem lo32_putW_lo_hi (w : BitVec 64) (a b : BitVec 32) :
    BitVec.setWidth 32 (putW (putW w 0 Width.W32 a) 4 Width.W32 b) = a := by
  rw [putW_hi32, lo32_hi_append, putW_lo32, BitVec.extractLsb'_append_eq_right]

variable [XHost]

/-- **The KEY view put back from its words.** The seed's KEY is lent read-only, so its `ds` list is
duplicable: one copy goes into the `KeyRO` the cut asks for, the other stays beside it (the cut asks for
`KeyRO A k ∗ HsRO dsp k.ds`, the KEY's words themselves it does not ask for). `hpick` is closed by `xent`
(the frame `Rest` is the rest of the assertion). -/
theorem sat_keyRO_hs {m : DataMem} {A dsp : BitVec 64} {kw : List (BitVec 64)} {k : NestKey}
    {Big Rest : SepProp}
    (h1 : kw.length = 3) (h2 : (lo32 kw 0).toNat = k.cname) (h3 : (hi32 kw 0).toNat = k.lvls)
    (h4 : (lo32 kw 2).toNat = k.ds.length) (h5 : RdOK A 24) (h6 : kw.getD 1 0#64 = dsp)
    (hpick : Big ⊢ (A ↦₆₄ᵣ* kw) ∗ (HsRO dsp k.ds ∗ Rest)) (h : m ⊨ Big) :
    m ⊨ KeyRO A k ∗ (HsRO dsp k.ds ∗ Rest) := by
  refine Satisfies.mono (entails_trans hpick ?_) h
  refine entails_trans (sepConj_mono_right (sepConj_mono_left (HsRO_dup dsp k.ds))) ?_
  refine entails_trans
    (show (A ↦₆₄ᵣ* kw) ∗ ((HsRO dsp k.ds ∗ HsRO dsp k.ds) ∗ Rest) ⊢
      ((A ↦₆₄ᵣ* kw) ∗ HsRO dsp k.ds) ∗ (HsRO dsp k.ds ∗ Rest) from by xent) ?_
  exact sepConj_mono_left (keyRO_intro h1 h2 h3 h4 h5 h6)

omit [XHost] in
/-- At `i = 0` the loop's state is the entry's (`List.take 0` is `[]`, and `nestAcceptGroup _ _ [] keys` is
`keys`). -/
theorem nsAt_zero (a : AGArgs) : nsAt a 0 = a.ns := rfl

variable (T : TierI)

end ConLecheX86.F2.Prove.F11.NestSt.Accept
