import ConLecheX86.Prove.F7.WhnfCoreLemmas

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche

namespace ConLecheX86.Prove.F7.WhnfCore

open ConLecheX86.Prove.F7

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

omit [XHost] in
theorem area_push {lo r : BitVec 64} (h : lo.toNat + 16 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 16#64) 4 ∗ memRegion (r - 12#64) 12 ∗ memRegion lo ((r - 16#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 16) h, show (16 : Nat) = 4 + 12 from rfl, memRegion_split _ 4 12 (by decide)]
  have e2 : r.toNat - (4 + 12) - lo.toNat = (r - 16#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e3 : r - BitVec.ofNat 64 (4 + 12) + BitVec.ofNat 64 4 = r - 12#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e2, e3]
  simp only [sepConj_assoc]

omit [XHost] in
theorem fb_toNat {t : MachineData} (h : 120 ≤ t.regs.rsp.toBitVec.toNat) :
    (fb t).toNat = t.regs.rsp.toBitVec.toNat - 120 := by
  unfold fb; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

omit [XHost] in
theorem pk_toNat_r2 {t : MachineData} {P : List Handle} (h : 16 * P.length + 120 ≤ t.regs.rsp.toBitVec.toNat) :
    (pk t P).toNat = t.regs.rsp.toBitVec.toNat - 120 - 16 * P.length := by
  unfold pk
  have := fb_toNat (t := t) (by lia)
  have hP : 16 * P.length < 2 ^ 64 := by have := t.regs.rsp.toBitVec.isLt; lia
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, this]
  lia

/-- A span of the stack area is writable. -/
theorem wr_in {lo r a : BitVec 64} {n : Nat} (h : StackArea lo r) (h1 : lo.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ r.toNat + 8) : WrOK a n := by
  refine h.2.2.within ?_
  rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using h1)]
  lia

omit [XHost] in
theorem cheap_false {c : Bool} (h : BitVec.setWidth 32 (BitVec.ofNat 64 c.toNat) = 0#32) : c = false := by
  cases c <;> simp_all

omit [XHost] in
theorem cheap_true {c : Bool} (h : (BitVec.setWidth 32 (BitVec.ofNat 64 c.toNat) == 0#32) = false) : c = true := by
  cases c <;> simp_all

omit [XHost] in
theorem eq32_of {a b : BitVec 64} {u v : Nat} (ha : a.toNat = u) (hb : b.toNat = v) (hu : u < 2 ^ 32)
    (hv : v < 2 ^ 32) (h : BitVec.setWidth 32 a = BitVec.setWidth 32 b) : u = v := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at this
  lia

omit [XHost] in
theorem ne32_of {a b : BitVec 64} {u v : Nat} (ha : a.toNat = u) (hb : b.toNat = v)
    (h : (BitVec.setWidth 32 a == BitVec.setWidth 32 b) = false) : u ≠ v := by
  rintro rfl
  have : a.toNat = b.toNat := by lia
  have : a = b := BitVec.eq_of_toNat_eq this
  subst this
  simp at h

omit [XHost] in
theorem w32_of {v : BitVec 64} {n : Nat} (h : v.toNat = n) : BitVec.setWidth 32 v = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, h]

omit [XHost] in
theorem viewE_of_node' {st : Store} {h : Handle} {v : NodeE} (hv : st.node? h = some (.e v)) :
    st.viewE? h = some v := by
  unfold Store.viewE?; rw [hv]

omit [XHost] in
/-- The children of a live `letE` node: below it, the value and the body live. -/
theorem let_kids {st : Store} (hwf : st.WF) {h ty v b : Nat} (hv : st.viewE? h = some (.letE ty v b)) :
    ty < h ∧ v < h ∧ b < h ∧ LiveE st v ∧ LiveE st b := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  have hd := hwf.decodes h ent hent
  rw [hev] at hd
  change (st.decodeE h).isSome at hd
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  rw [Store.decodeE.eq_def, hv] at hE
  simp only at hE
  split at hE
  · rename_i hty
    split at hE
    · rename_i hvh
      split at hE
      · rename_i hbh
        obtain ⟨T, Vv, Bb, -, hV, hB, -⟩ := ConLecheX86.Link.opt3_eq_some.mp hE
        have hv' : (st.decodeE v).isSome := by rw [hV]; rfl
        have hb' : (st.decodeE b).isSome := by rw [hB]; rfl
        obtain ⟨wv, hwv⟩ := live_of_decodeE hv'
        obtain ⟨wb, hwb⟩ := live_of_decodeE hb'
        refine ⟨hty, hvh, hbh, ?_, ?_⟩
        · show (st.viewE? v).isSome = true
          rw [viewE_of_node' hwv]; rfl
        · show (st.viewE? b).isSome = true
          rw [viewE_of_node' hwb]; rfl
      · cases hE
    · cases hE
  · cases hE

omit [XHost] in
/-- The child of a live `proj` node: below it, live; the structure's name below it. -/
theorem proj_kids {st : Store} (hwf : st.WF) {h sn i pe : Nat} (hv : st.viewE? h = some (.proj sn i pe)) :
    sn < h ∧ pe < h ∧ LiveE st pe := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  have hd := hwf.decodes h ent hent
  rw [hev] at hd
  change (st.decodeE h).isSome at hd
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  rw [Store.decodeE.eq_def, hv] at hE
  simp only at hE
  split at hE
  · rename_i hpe
    obtain ⟨Nn, X, hN, hX, -⟩ := ConLecheX86.Link.opt2_eq_some.mp hE
    have hsn := (ConLecheX86.Link.below_eq_some.mp hN).1
    have hx' : (st.decodeE pe).isSome := by rw [hX]; rfl
    obtain ⟨wx, hwx⟩ := live_of_decodeE hx'
    refine ⟨hsn, hpe, ?_⟩
    show (st.viewE? pe).isSome = true
    rw [viewE_of_node' hwx]; rfl
  · cases hE

/-- The stack area at a lower top. -/
theorem area_at {lo r r' : BitVec 64} (h : StackArea lo r) (h1 : lo.toNat ≤ r'.toNat) (h2 : r'.toNat ≤ r.toNat) :
    StackArea lo r' := by
  obtain ⟨_, hr, hw⟩ := h
  refine ⟨h1, by lia, hw.within ?_⟩
  rw [BitVec.sub_self, BitVec.toNat_zero]; lia

section ModelLet
variable {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {c : Bool} {mf : Nat} {P : List Handle} {cur : Handle}
  {σ : RState}

end ModelLet

end ConLecheX86.Prove.F7.WhnfCore
