import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.M3c.Defeq
import Kraken.X64.Parser
import X86WP.Loop.Tactic
import ConLecheX86.Prove.F7.RecEtaTeleM
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.Prove.F7.KArm
import ConLecheX86Text.G7c1

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F7.RecEtaTele

variable (V : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

/-- Any assertion beside the frame weakens to `anyHeap`. -/
theorem to_any {A F : SepProp} {m : Mem 64} (h : m ⊨ A ∗ F) : m ⊨ anyHeap ∗ F :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) h

theorem to_any2 {A B F : SepProp} {m : Mem 64} (h : m ⊨ A ∗ (B ∗ F)) : m ⊨ anyHeap ∗ F := by
  rw [← sepConj_assoc] at h; exact to_any h

/-- The 56 bytes of the frame below `r`, as seven 8-byte regions, and the rest of the stack area. -/
theorem frame_split {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 32#64) 8 ∗
        memRegion (r - 40#64) 8 ∗ memRegion (r - 48#64) 8 ∗ memRegion (r - 56#64) 8 ∗
          memRegion lo ((r - 56#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e56 : (r - 56#64).toNat = r.toNat - 56 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e56]
  rw [memRegion_split_below (n := 56) h]
  have e : ∀ i : Nat, i ≤ 48 → r - BitVec.ofNat 64 56 + BitVec.ofNat 64 i = r - BitVec.ofNat 64 (56 - i) := by
    intro i hi
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have s1 := memRegion_split (r - BitVec.ofNat 64 56) 8 48 (by omega)
  have s2 := memRegion_split (r - BitVec.ofNat 64 48) 8 40 (by omega)
  have s3 := memRegion_split (r - BitVec.ofNat 64 40) 8 32 (by omega)
  have s4 := memRegion_split (r - BitVec.ofNat 64 32) 8 24 (by omega)
  have s5 := memRegion_split (r - BitVec.ofNat 64 24) 8 16 (by omega)
  have s6 := memRegion_split (r - BitVec.ofNat 64 16) 8 8 (by omega)
  have f1 : r - BitVec.ofNat 64 56 + BitVec.ofNat 64 8 = r - BitVec.ofNat 64 48 := e 8 (by omega)
  have f2 : r - BitVec.ofNat 64 48 + BitVec.ofNat 64 8 = r - BitVec.ofNat 64 40 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have f3 : r - BitVec.ofNat 64 40 + BitVec.ofNat 64 8 = r - BitVec.ofNat 64 32 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have f4 : r - BitVec.ofNat 64 32 + BitVec.ofNat 64 8 = r - BitVec.ofNat 64 24 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have f5 : r - BitVec.ofNat 64 24 + BitVec.ofNat 64 8 = r - BitVec.ofNat 64 16 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have f6 : r - BitVec.ofNat 64 16 + BitVec.ofNat 64 8 = r - BitVec.ofNat 64 8 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [f1] at s1; rw [f2] at s2; rw [f3] at s3; rw [f4] at s4; rw [f5] at s5; rw [f6] at s6
  rw [show (56 : Nat) = 8 + 48 by rfl, s1, show (48 : Nat) = 8 + 40 by rfl, s2,
    show (40 : Nat) = 8 + 32 by rfl, s3, show (32 : Nat) = 8 + 24 by rfl, s4, show (24 : Nat) = 8 + 16 by rfl, s5,
    show (16 : Nat) = 8 + 8 by rfl, s6]
  simp only [sepConj_assoc]
  ac_rfl

omit [XHost] in
theorem sub56_8 (r : BitVec 64) (h : 64 ≤ r.toNat) : r - 56#64 - 8#64 = r - BitVec.ofNat 64 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := r.isLt; omega

omit [XHost] in
theorem sub56_al (r : BitVec 64) (h : 56 ≤ r.toNat) (hal : r.toNat % 16 = 8) : (r - 56#64).toNat % 16 = 0 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := r.isLt; omega

omit [XHost] in
theorem sub56_nat (r : BitVec 64) (h : 56 ≤ r.toNat) : (r - 56#64).toNat = r.toNat - 56 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := r.isLt; omega

omit [XHost] in
theorem zext32 {v : BitVec 64} {n : Nat} (hv : v.toNat = n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 v)).toNat = n := by
  simp only [BitVec.toNat_setWidth]; omega

/-- The caller's frame at a call of the body: the four saved registers, the return cell, the three slots, `R`. -/
def Fr (r0 ra v13 v12 vbp vbx : BitVec 64) (A40 A48 A56 R : SepProp) : SepProp :=
  ((r0 - 32#64) ↦₆₄ v13 ∗ (r0 - 24#64) ↦₆₄ v12 ∗ (r0 - 16#64) ↦₆₄ vbp ∗ (r0 - 8#64) ↦₆₄ vbx ∗ r0 ↦₆₄ ra ∗
    A40 ∗ A48 ∗ A56) ∗ R

omit [XHost] in
theorem live_of_decode {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) : LiveE st h := by
  rw [Store.decodeE.eq_def] at hd
  unfold LiveE
  cases hvb : st.viewE? h with
  | none => rw [hvb] at hd; simp at hd
  | some _ => rfl

omit [XHost] in
/-- The children of a live `forallE` node are below it and live (`WF.decodes`). -/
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
theorem tag_byte_eq {ws : List (BitVec 64)} {w : Nat} {v : NodeE}
    (htag : Store.fld (ws.getD w 0) 0 8 = tagOf (.e v)) :
    (BitVec.setWidth 8 (ws.getD w 0#64)).toNat = tagOf (.e v) := by
  rw [ConLecheX86.Prove.F5.Spine.tag_byte]; exact htag

omit [XHost] in
theorem ld_lo {ws : List (BitVec 64)} {r : BitVec 64} {w dom body : Nat} (hr : r.toNat = w) (hw : w < 2 ^ 32)
    (hpk : ws.getD (w + 1) 0#64 = pack dom body) (hd : dom < 2 ^ 32) (hb : body < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD ((r * 8#64 + 8#64).toNat / 8) 0#64))).toNat = dom := by
  rw [ConLecheX86.Prove.F5.Spine.idx1 hr hw, hpk]; exact ConLecheX86.Prove.F5.Spine.lo32_pack hd hb

omit [XHost] in
theorem ld_hi {ws : List (BitVec 64)} {r : BitVec 64} {w dom body : Nat} (hr : r.toNat = w)
    (hpk : ws.getD (w + 1) 0#64 = pack dom body) (hd : dom < 2 ^ 32) (hb : body < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (r.toNat + 1) 0#64 >>> 32))).toNat = body := by
  rw [hr, hpk, ConLecheX86.Prove.F5.Spine.hi32_pack hd hb]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

omit [XHost] in
/-- A callee's give-up: the caller's frame is dropped into `anyHeap`, `R` stays. -/
theorem any_drop {F R X : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ F) (h : F ⊢ R ∗ X) : m ⊨ anyHeap ∗ R := by
  have h1 := Satisfies.mono (sepConj_mono_right h) hm
  rw [sepConj_comm R X, ← sepConj_assoc] at h1
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) h1

syntax "xcallT " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallT $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F7.wpS_callK _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

end ConLecheX86.Prove.F7.RecEtaTele
