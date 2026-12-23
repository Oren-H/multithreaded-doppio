import ConLecheX86.Prove.F7.G7aSpec
import ConLecheX86.Prove.F7.G7aCode
import AsmRead
import ConLecheX86.Prove.F7.RecEtaTeleM
import ConLecheX86.Prove.F5.Spine
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F7.FormerSortLoop

/-! ## The model's run equations -/

section Model

variable {k : KnotH}

end Model

/-! ## Small facts of the machine side -/

theorem zext32 {v : BitVec 64} {n : Nat} (hv : v.toNat = n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 v)).toNat = n := by
  simp only [BitVec.toNat_setWidth]; omega

theorem sub24_toNat {r : BitVec 64} (h : 24 ≤ r.toNat) : (r - 24#64).toNat = r.toNat - 24 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- Any assertion beside the frame weakens to `anyHeap`. -/
theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-! ## The cut table -/

omit [XHost] in
theorem t_of_s {s t : BitVec 64} (h : s = t - 24#64) : t = s + 24#64 := by
  rw [h]; bv_omega

omit [XHost] in
/-- The zero-extended low byte of a live expression node's header word is its tag. -/
theorem tag_val {st : Store} {ws : List (BitVec 64)} (har : ArenaOK st ws) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD h 0#64)) = BitVec.ofNat 32 (tagOf (.e e)) := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have ht := (har.node h ent hn).1.tag
  rw [he] at ht
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  have ht' : (ws.getD h 0#64).toNat % 256 = tagOf (.e e) := by
    have := ht; unfold ConLecheX86.Prove.Store.fld at this; simpa using this
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The machine's tag test, taken: the node's tag is `c`. -/
theorem tag_of {st : Store} {ws : List (BitVec 64)} (har : ArenaOK st ws) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) {c : Nat} (hc : c < 256)
    (ht : BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD h 0#64)) = BitVec.ofNat 32 c) : tagOf (.e e) = c := by
  rw [tag_val har hv] at ht
  have := congrArg BitVec.toNat ht
  simp only [BitVec.toNat_ofNat] at this
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  omega

omit [XHost] in
/-- The machine's tag test, not taken: the node's tag is not `c`. -/
theorem tag_ne {st : Store} {ws : List (BitVec 64)} (har : ArenaOK st ws) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) {c : Nat}
    (ht : (BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD h 0#64)) == BitVec.ofNat 32 c) = false) :
    tagOf (.e e) ≠ c := by
  intro hte
  rw [tag_val har hv, hte] at ht
  simp at ht

omit [XHost] in
theorem live_of_decode {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) : LiveE st h := by
  rw [Store.decodeE.eq_def] at hd
  unfold LiveE
  cases hvb : st.viewE? h with
  | none => rw [hvb] at hd; simp at hd
  | some _ => rfl

omit [XHost] in
/-- The children of a live `forallE` node are below it and live. -/
theorem forall_kids2 {st : Store} (hwf : st.WF) {h ty b : Nat} (hv : st.viewE? h = some (.forallE ty b)) :
    ty < h ∧ b < h ∧ LiveE st ty ∧ LiveE st b := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE'
  obtain ⟨et, eb, ht, hb, rfl⟩ := ConLecheX86.Link.opt2_eq_some.1 hE'
  obtain ⟨ty', b', hv', hty, hbb, -, -⟩ := ConLecheX86.Link.decodeE_forallE_inv hE
  rw [hv] at hv'
  cases hv'
  exact ⟨hty, hbb, live_of_decode (by rw [ht]; rfl), live_of_decode (by rw [hb]; rfl)⟩

omit [XHost] in
/-- `movl 8(%r15,%rax,8)` of a `forallE` node: its domain. -/
theorem ld_lo {ws : List (BitVec 64)} {r : BitVec 64} {w dom body : Nat} (hr : r.toNat = w) (hw : w < 2 ^ 32)
    (hpk : ws.getD (w + 1) 0#64 = pack dom body) (hd : dom < 2 ^ 32) (hb : body < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD ((r * 8#64 + 8#64).toNat / 8) 0#64))).toNat = dom := by
  rw [ConLecheX86.Prove.F5.Spine.idx1 hr hw, hpk]; exact ConLecheX86.Prove.F5.Spine.lo32_pack hd hb

omit [XHost] in
/-- `movl 12(%r15,%rax,8)` of a `forallE` node: its body. -/
theorem ld_hi {ws : List (BitVec 64)} {r : BitVec 64} {w dom body : Nat} (hr : r.toNat = w)
    (hpk : ws.getD (w + 1) 0#64 = pack dom body) (hd : dom < 2 ^ 32) (hb : body < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (r.toNat + 1) 0#64 >>> 32))).toNat = body := by
  rw [hr, hpk, ConLecheX86.Prove.F5.Spine.hi32_pack hd hb]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

end ConLecheX86.Prove.F7.FormerSortLoop
