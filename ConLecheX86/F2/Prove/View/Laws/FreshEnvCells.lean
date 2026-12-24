import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.Prove.Env.FindLemmas
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.View.Laws.FreshEnvCells

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.F2.Prove.Kept.Fresh (NameOK)

namespace ConLecheX86.F2.Prove.View
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.View

variable [XHost]

/-! ## The word at `S + 536` and the rest of the two cell groups -/

/-- **`S_OVL_N` at the whole-state view**: the number of overlay entries in use, the fourth conjunct of
`EnvCells`. The store's other tables (`wT.cells`) do not reach the word: their state words are `S + 384`
(the bvar table's base) and `S + 320 .. S + 352` (T_GEN's five). -/
def ovlW (_tv : StoreTImg) (en : EnvImg) : BitVec 64 := BitVec.ofNat 64 en.n

/-- **The rest of `wT.cells ∗ wEnvCells`**: the bvar table, T_GEN, and the environment's seven other state
words and four areas. -/
def restW (S _B : BitVec 64) (tv : StoreTImg) (en : EnvImg) : SepProp :=
  BvarCells S tv.bv ∗ GenCells S tv.gen ∗
    ((S + 1248#64) ↦₆₄ en.eb) ∗ ((S + 1256#64) ↦₆₄ (en.eb + BitVec.ofNat 64 (8 * en.et))) ∗
    ((S + 1264#64) ↦₆₄ (en.eb + BitVec.ofNat 64 (8 * en.ews.length))) ∗
    ((S + 544#64) ↦₆₄ (en.rb + BitVec.ofNat 64 (8 * en.rt))) ∗
    ((S + 1392#64) ↦₆₄ en.rb) ∗ ((S + 1400#64) ↦₆₄ en.ob) ∗ ((S + 1448#64) ↦₆₄ en.mb) ∗
    (en.eb ↦₆₄* en.ews) ∗ (en.ob ↦₆₄* en.ows) ∗ (en.mb ↦₆₄* en.mws) ∗ (en.rb ↦₆₄* en.rws)

/-- **The field `cells` of `FreshEnv` at the whole-state view**: `S_OVL_N` comes out of the store's other
tables' and the environment's cells. A pure reordering of a separating conjunction. -/
theorem whole_fresh_cells (S B : BitVec 64) (tv : StoreTImg) (en : EnvImg) :
    (wT.cells S tv ∗ wEnvCells S B en) = (((S + 536#64) ↦₆₄ ovlW tv en) ∗ restW S B tv en) := by
  show (BvarCells S tv.bv ∗ GenCells S tv.gen) ∗ EnvCells S en
      = ((S + 536#64) ↦₆₄ BitVec.ofNat 64 en.n) ∗ restW S B tv en
  unfold EnvCells restW
  ac_rfl

/-! ## The two facts -/

omit [XHost] in
/-- The name word of `nw` is the 32-bit word `NameOK` tests. -/
theorem nw_mod (us : List (BitVec 32)) (n : Nat) :
    nw us n = (u64At us (n + 4)).toNat % 2 ^ 32 := by
  have e : nw us n = (u64At us (n + 4)).toNat / 2 ^ 0 % 2 ^ 32 := rfl
  rw [e, Nat.pow_zero, Nat.div_one]

theorem whole_fresh_len {fe : EnvV} {st : Store} {img : StoreImg2} {tv : StoreTImg} {en : EnvImg}
    (_hok : StoreImgOK2 st img) (_hT : wT.ok st img tv) (he : wEnvOK fe st img en) : ovlW tv en = BitVec.ofNat 64 fe.ovl.length ∧ fe.ovl.length < 2 ^ 32 := by
  have hw : F2.Prove.F7.EnvOKW fe st img en := he
  have hr : EnvRep st fe img en := hw.rep
  have h1 := hr.n_le
  unfold COVL at h1
  rw [hr.ovl_len]
  exact ⟨rfl, by lia⟩

/-- **The field `ok` of `FreshEnv` at the whole-state view**: `S_OVL_N` is zero exactly when the view's
overlay is empty, and the name words describe the view's table (the overlay dropped). -/
theorem whole_fresh_ok {fe : EnvV} {st : Store} {img : StoreImg2} {tv : StoreTImg} {en : EnvImg}
    (_hok : StoreImgOK2 st img) (_hT : wT.ok st img tv) (he : wEnvOK fe st img en) :
    (ovlW tv en = 0#64 ↔ fe.ovl = []) ∧ NameOK st { fe with ovl := [] } img.us := by
  have hw : F2.Prove.F7.EnvOKW fe st img en := he
  have hr : EnvRep st fe img en := hw.rep
  refine ⟨⟨?_, ?_⟩, ?_⟩
  ·
    intro h0
    have hlt : en.n < 2 ^ 64 := by
      have := hr.n_le
      unfold COVL at this
      lia
    have hn0 : en.n = 0 := ofNat_eq_zero h0 hlt
    exact List.eq_nil_of_length_eq_zero (hr.ovl_len.trans hn0)
  ·
    intro h0
    have hn0 : en.n = 0 := by rw [← hr.ovl_len, h0]; rfl
    show BitVec.ofNat 64 en.n = 0#64
    rw [hn0]
  ·
    intro n hd
    obtain ⟨v, hn⟩ := ConLecheX86.Prove.View.node_n_of_decodeN hd
    obtain ⟨hiff, hk⟩ := hr.word n v hn
    have hfv : EnvV.findV st { fe with ovl := [] } n = EnvT.findH st fe.base n := rfl
    rw [hfv, ← nw_mod]
    constructor
    ·
      intro hne
      have hd0 : st.declOf n ≠ 0 := fun h => hne (hiff.mp h)
      obtain ⟨k, hk1⟩ : ∃ k, st.declOf n = k + 1 := ⟨st.declOf n - 1, by lia⟩
      have hoff := hk k hk1
      have hklt : k < fe.base.consts.size := by
        have := (List.getElem?_eq_some_iff.mp hoff).1
        rw [hr.off_len] at this
        exact this
      obtain ⟨c, hc⟩ : ∃ c, fe.base.consts[k]? = some c := ⟨_, Array.getElem?_eq_getElem hklt⟩
      have hfind : EnvT.findH st fe.base n = some c := by
        unfold EnvT.findH
        rw [hk1]
        exact hc
      simp [hfind]
    ·
      intro hs h0
      have hd0 : st.declOf n = 0 := ((hr.word n v hn).1).mpr h0
      have hnone : EnvT.findH st fe.base n = none := by unfold EnvT.findH; rw [hd0]
      rw [hnone] at hs
      exact Bool.noConfusion hs

end ConLecheX86.F2.Prove.View
