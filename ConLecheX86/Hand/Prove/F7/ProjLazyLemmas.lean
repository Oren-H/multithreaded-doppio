import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.Prove.F7.UnfoldDefBase
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.Prove.F7.WcR5Aux
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.Prove.F5.Spine
import X86WP.Loop.Tactic

open Kraken.X64

set_option autoImplicit false

open ConLeche
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.Hand.Prove.F7.ProjLazy.UW

theorem viewE_const2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h n us : Handle}
    (hv : st.viewE? h = some (.const n us)) :
    (∃ v, st.node? n = some (.n v)) ∧ (∃ l, st.viewLs? us = some l) ∧ n < 2 ^ 32 ∧ us < 2 ^ 32 ∧
      u64At img.us (h + 2) = pack n us := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv
  rw [ConLecheX86.Link.decodeE_of_view hok.wf hv] at hd
  simp only at hd
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨nm, ls, hn, hls, -⟩ := ConLecheX86.Link.opt2_eq_some.1 hE
  have hnn : ∃ v, st.viewN? n = some v := by
    rw [Store.decodeN] at hn
    cases hvn : st.viewN? n with
    | none => rw [hvn] at hn; cases hn
    | some v => exact ⟨v, rfl⟩
  have hll : ∃ l, st.viewLs? us = some l := by
    rw [Store.decodeLs] at hls
    cases hvl : st.viewLs? us with
    | none => rw [hvl] at hls; cases hls
    | some l => exact ⟨l, rfl⟩
  obtain ⟨vn, hvn⟩ := hnn
  obtain ⟨l, hvl⟩ := hll
  have hnd : st.node? n = some (.n vn) := ConLecheX86.Link.node?_of_viewN hvn
  have hld : st.node? us = some (.ls l) := ConLecheX86.Link.node?_of_viewLs hvl
  have hn32 : n < 2 ^ 32 := (ConLecheX86.Prove.Store.handle_bounds hok.wf hnd).2
  have hus32 : us < 2 ^ 32 := (ConLecheX86.Prove.Store.handle_bounds hok.wf hld).2
  refine ⟨⟨vn, hnd⟩, ⟨l, hvl⟩, hn32, hus32, ?_⟩
  obtain ⟨ent, he, hnd⟩ := ConLecheX86.Prove.F7.viewE_entry hv
  have hf := (hok.arena.node h ent he).2
  rw [hnd] at hf
  exact hf

theorem crec_split2 [XHost] {st : Store} {fe : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg} {c : CInfoH}
    {rax rdx : BitVec 64} (S : BitVec 64) (hr : ConLecheX86.F2.Prove.Env.EnvRep st fe img e)
    (ha : ConLecheX86.Prove.Env.EnvAcc e) (h : ConLecheX86.Prove.Env.CRecAt e c rax rdx) :
    ∃ (base : BitVec 64) (ws : List (BitVec 64)) (lim o : Nat) (ob : BitVec 64) (Rest : SepProp),
      rax = base + ob * 8#64 ∧ ob.toNat = o ∧ rdx = base ∧ ConLecheX86.Prove.Env.CRecOK ws lim o c ∧
      lim ≤ ws.length ∧ base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ RdOK base (8 * ws.length) ∧
      ConLecheX86.Prove.Env.EnvCells S e = (base ↦₆₄* ws) ∗ Rest := by
  have hob : ∀ o : Nat, o < 2 ^ 61 → (BitVec.ofNat 64 o).toNat = o ∧
      BitVec.ofNat 64 (8 * o) = BitVec.ofNat 64 o * 8#64 := by
    intro o ho
    refine ⟨by simp only [BitVec.toNat_ofNat]; omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_mul]
    omega
  obtain ⟨o, ⟨h1, h2, hc⟩ | ⟨h1, h2, hc⟩⟩ := h
  · have hl := hc.1
    have := hr.et_le
    have := hr.ews_cap
    have := hr.eb_geom
    obtain ⟨ho1, ho2⟩ := hob o (by omega)
    refine ⟨e.eb, e.ews, e.et, o, BitVec.ofNat 64 o,
      ConLecheX86.Prove.F7.UnfoldDef.EnvW S e ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws),
      by rw [h1, ho2], ho1, h2, hc, hr.et_le, hr.eb_geom.2, RdOK.of_wr ha.1, ?_⟩
    simp only [ConLecheX86.Prove.Env.EnvCells, ConLecheX86.Prove.F7.UnfoldDef.EnvW, sepConj_assoc]
    ac_rfl
  · have hl := hc.1
    have := hr.rt_le
    have := hr.rb_geom
    obtain ⟨ho1, ho2⟩ := hob o (by
      have h64 := hr.rb_geom.2
      omega)
    refine ⟨e.rb, e.rws, e.rt, o, BitVec.ofNat 64 o,
      ConLecheX86.Prove.F7.UnfoldDef.EnvW S e ∗ (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws),
      by rw [h1, ho2], ho1, h2, hc, hr.rt_le, (Nat.le_of_lt hr.rb_geom.2), RdOK.of_wr ha.2.2.2, ?_⟩
    simp only [ConLecheX86.Prove.Env.EnvCells, ConLecheX86.Prove.F7.UnfoldDef.EnvW, sepConj_assoc]
    ac_rfl

theorem viewLs_len2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Handle}
    {l : List Handle} (hv : st.viewLs? us = some l) :
    u64At img.us (us + 2) = BitVec.ofNat 64 l.length ∧ us + (Node.ls l).units ≤ img.us.length ∧
      4 ≤ (Node.ls l).units := by
  have hnd : st.node? us = some (.ls l) := ConLecheX86.Link.node?_of_viewLs hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hnd
  obtain ⟨-, hF⟩ := hok.arena.node us ent hent
  have h1 := hok.wf2.span us ent hent
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  have h5 := hok.arena.len
  rw [hev] at hF h1
  have hu : 4 ≤ (Node.ls l).units := by
    simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, if_false]
    omega
  refine ⟨hF.1, ?_, hu⟩
  simp only [Handle] at h1 ⊢
  omega

/-- The high unit of a packed pair: `u64At us j = pack n m` gives unit `j + 1` = `m`. -/
theorem unit_hi_pack {us : List (BitVec 32)} {j n m : Nat} (h : u64At us j = pack n m) (hn : n < 2 ^ 32)
    (hm : m < 2 ^ 32) : (us.getD (j + 1) 0#32).toNat = m := by
  have h1 := ConLecheX86.Prove.Store.WordsU.u64At_hi us j
  rw [h] at h1
  rw [← h1, BitVec.extractLsb'_toNat]
  simp only [pack, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- A zero-extended unit. -/
theorem zext_unit {u : BitVec 32} {m : Nat} (h : u.toNat = m) : (BitVec.setWidth 64 u).toNat = m := by
  have := u.isLt
  rw [BitVec.toNat_setWidth, h]
  omega

/-- The bound of the 64-bit read of units `lsu + 2`, `lsu + 3` (plain `Nat`). -/
theorem lsb_of {a b L : Nat} (h1 : a + b ≤ L) (h2 : 4 ≤ b) : a + 8 / 4 + 1 < L := by omega

/-- A level list's length is below `2^33` (the store's cap is at most `2^32` units). -/
theorem viewLs_len_lt2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Handle}
    {l : List Handle} (hv : st.viewLs? us = some l) : l.length < 2 ^ 33 := by
  have hnd : st.node? us = some (.ls l) := ConLecheX86.Link.node?_of_viewLs hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hnd
  have h1 := hok.wf2.span us ent hent
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  rw [hev] at h1
  simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, if_false] at h1
  simp only [Handle] at h1 ⊢
  omega

/-- A spine has at most as many arguments as its
handle. -/
theorem numArgsS_le2 {st : Store} : ∀ (N : Nat) {h : Handle} {n k : Nat}, h < N →
    Red.numArgsS st h n = some k → k ≤ n + h
  | 0, _, _, _, hh, _ => absurd hh (Nat.not_lt_zero _)
  | N + 1, h, n, k, hh, hk => by
    cases hv : st.viewE? h with
    | none => rw [Red.numArgsS, hv] at hk; cases hk
    | some v =>
      by_cases hna : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hna
        by_cases hf : f < h
        · rw [ConLecheX86.Prove.F5.Spine.numArgsS_app hv hf] at hk
          have := numArgsS_le2 N (h := f) (by simp only [Handle] at *; omega) hk
          simp only [Handle] at *; omega
        · rw [Red.numArgsS, hv] at hk; simp [hf] at hk
      · have hna' : ∀ f a, v ≠ .app f a := fun f a he => hna ⟨f, a, he⟩
        rw [ConLecheX86.Prove.F5.Spine.numArgsS_other hv hna'] at hk; cases hk; simp only [Handle] at *; omega

end ConLecheX86.Hand.Prove.F7.ProjLazy.UW
