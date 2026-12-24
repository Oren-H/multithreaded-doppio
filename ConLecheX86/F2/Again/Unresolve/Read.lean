import ConLecheX86.F2.Again.Unresolve.Cuts
import ConLecheX86.F2.Store.Facts2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.F2.Flush.Rehash

namespace ConLecheX86.F2.Again.Unresolve

/-- A handle as an index, loaded as a unit. -/
theorem ix_of {w : BitVec 32} {c : Nat} (hw : w = BitVec.ofNat 32 c) (hc : c < 2 ^ 32) : (BitVec.setWidth 64 w).toNat = c := by
  rw [BitVec.toNat_setWidth, hw, BitVec.toNat_ofNat]; omega

section
variable {x : UrArgs} (hx : Args x) {a : Nat} {us bv : List (BitVec 32)} (hi : Inv x a us bv) (hlt : a < x.P)
include hx hi hlt

theorem a_lt : a < 2 ^ 32 := by have := hx.top; have := hx.fits; have := hx.small; omega

/-- A word of the node that is no kept half. -/
theorem own_e {n : NodeE} (hv : x.st.node? a = some (.e n)) {j : Nat} (h1 : a < j) (h2 : j < a + (Node.e n).units) (hm : ¬ FoldMay (.e n) a j) : us.getD j 0#32 = x.us0.getD j 0 :=
  hi.own hx hlt hv (by omega) h2 (fun h => by omega) hm

/-- A child's header, before and behind the first store. -/
theorem kid_e {n : NodeE} (hv : x.st.node? a = some (.e n)) {c : Nat} (hc : c ∈ (Node.e n).kids) :
    c < a ∧ c < 2 ^ 32 ∧ us.getD c 0#32 = x.us0.getD c 0 ∧ (z45 us a).getD c 0#32 = x.us0.getD c 0 := by
  obtain ⟨h1, h2⟩ := hi.kid hx hv hc
  have := a_lt hx hi hlt
  exact ⟨h1, by omega, h2, (z45_ne us (by omega) (by omega)).trans h2⟩

/-- A node of three units: its two children. -/
theorem read_bin {v : Node} {f b : Nat} (hv : x.st.node? a = some v) (hk : v = .e (.app f b) ∨ v = .e (.lam f b) ∨ v = .e (.forallE f b)) :
    us.getD (a + 1) 0#32 = BitVec.ofNat 32 f ∧ us.getD (a + 2) 0#32 = BitVec.ofNat 32 b ∧ (f < a ∧ f < 2 ^ 32 ∧ us.getD f 0#32 = x.us0.getD f 0) ∧ (b < a ∧ b < 2 ^ 32 ∧ us.getD b 0#32 = x.us0.getD b 0) := by
  have hF := hi.fields hx hv
  have hu : v.units = 3 ∧ ∀ j, ¬ FoldMay v a j := by
    rcases hk with rfl | rfl | rfl <;> refine ⟨rfl, fun j h => ?_⟩ <;> rcases h with ⟨h, -⟩ | ⟨⟨c, us, h⟩, -⟩ <;> cases h
  have kf : f ∈ v.kids := by rcases hk with rfl | rfl | rfl <;> simp [Node.kids]
  have kb : b ∈ v.kids := by rcases hk with rfl | rfl | rfl <;> simp [Node.kids]
  obtain ⟨n, rfl⟩ : ∃ n, v = .e n := by rcases hk with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have k1 := kid_e hx hi hlt hv kf
  have k2 := kid_e hx hi hlt hv kb
  have hF' : x.us0.getD (a + 1) 0 = BitVec.ofNat 32 f ∧ x.us0.getD (a + 2) 0 = BitVec.ofNat 32 b := by
    rcases hk with h | h | h <;> rw [h] at hF <;> exact hF
  refine ⟨(own_e hx hi hlt hv (by omega) (by omega) (hu.2 _)).trans hF'.1, (own_e hx hi hlt hv (by omega) (by omega) (hu.2 _)).trans hF'.2, ⟨k1.1, k1.2.1, k1.2.2.1⟩, ⟨k2.1, k2.2.1, k2.2.2.1⟩⟩

/-- A word of a bigger node, behind the first store. -/
theorem own_z {n : NodeE} (hv : x.st.node? a = some (.e n)) {j : Nat} (h1 : a < j) (h2 : j < a + (Node.e n).units) (h4 : j ≠ a + 4) (h5 : j ≠ a + 5)
    (hm : ¬ FoldMay (.e n) a j) : (z45 us a).getD j 0#32 = x.us0.getD j 0 := (z45_ne us h4 h5).trans (own_e hx hi hlt hv h1 h2 hm)

omit hx hi hlt in
/-- An expression that is no constant has no other kept half. -/
theorem may_e {n : NodeE} (hc : ∀ c ls, n ≠ .const c ls) {j : Nat} (h4 : j ≠ a + 4) (h5 : j ≠ a + 5) : ¬ FoldMay (.e n) a j := by
  rintro (⟨-, h⟩ | ⟨⟨c, ls, h⟩, -⟩)
  · omega
  · exact hc c ls h

theorem read_sort {u : Nat} (hv : x.st.node? a = some (.e (.sort u))) :
    (z45 us a).getD (a + 2) 0#32 = BitVec.ofNat 32 u ∧ u < a ∧ u < 2 ^ 32 ∧ (z45 us a).getD u 0#32 = x.us0.getD u 0 := by
  have hu : (Node.e (.sort u)).units = 6 := rfl
  obtain ⟨h1, h2, -, h3⟩ := kid_e hx hi hlt hv (c := u) (by simp [Node.kids])
  have hF : u64At x.us0 (a + 2) = pack u 0 := hi.fields hx hv
  exact ⟨(own_z hx hi hlt hv (by omega) (by omega) (by omega) (by omega) (may_e (fun _ _ h => by cases h) (by omega) (by omega))).trans (u64At_pack hF h2 (by decide)).1, h1, h2, h3⟩

theorem read_fvar {i ty : Nat} (hv : x.st.node? a = some (.e (.fvar i ty))) :
    (z45 us a).getD (a + 2) 0#32 = BitVec.ofNat 32 i ∧ i < 2 ^ 32 ∧ (z45 us a).getD (a + 3) 0#32 = BitVec.ofNat 32 ty ∧ ty < a ∧ ty < 2 ^ 32 ∧ (z45 us a).getD ty 0#32 = x.us0.getD ty 0 := by
  have hu : (Node.e (.fvar i ty)).units = 6 := rfl
  obtain ⟨h1, h2, -, h3⟩ := kid_e hx hi hlt hv (c := ty) (by simp [Node.kids])
  have hF : u64At x.us0 (a + 2) = pack i ty := hi.fields hx hv
  obtain ⟨e, he, hev⟩ := node?_eq_some hv
  have hfit := hx.wf.fits a e he
  rw [hev] at hfit
  have hi32 : i < 2 ^ 32 := of_decide_eq_true hfit
  obtain ⟨p1, p2⟩ := u64At_pack hF hi32 h2
  exact ⟨(own_z hx hi hlt hv (by omega) (by omega) (by omega) (by omega) (may_e (fun _ _ h => by cases h) (by omega) (by omega))).trans p1, hi32,
    (own_z hx hi hlt hv (by omega) (by omega) (by omega) (by omega) (may_e (fun _ _ h => by cases h) (by omega) (by omega))).trans p2, h1, h2, h3⟩

theorem read_const {c ls : Nat} (hv : x.st.node? a = some (.e (.const c ls))) :
    (z2 (z45 us a) (a + 6)).getD (a + 3) 0#32 = BitVec.ofNat 32 ls ∧ ls < a ∧ ls < 2 ^ 32 ∧ (z2 (z45 us a) (a + 6)).getD ls 0#32 = x.us0.getD ls 0 := by
  have hu : (Node.e (.const c ls)).units = 8 := rfl
  obtain ⟨h1, h2, -, h3⟩ := kid_e hx hi hlt hv (c := ls) (by simp [Node.kids])
  have hF : u64At x.us0 (a + 2) = pack c ls := hi.fields hx hv
  obtain ⟨-, hc, -⟩ := kid_e hx hi hlt hv (c := c) (by simp [Node.kids])
  have hm : ¬ FoldMay (.e (.const c ls)) a (a + 3) := by
    rintro (⟨-, h⟩ | ⟨-, h⟩) <;> omega
  exact ⟨(z2_ne _ (by omega) (by omega)).trans ((own_z hx hi hlt hv (by omega) (by omega) (by omega) (by omega) hm).trans (u64At_pack hF hc h2).2), h1, h2,
    (z2_ne _ (by omega) (by omega)).trans h3⟩

theorem read_let {ty w b : Nat} (hv : x.st.node? a = some (.e (.letE ty w b))) :
    ((z45 us a).getD (a + 2) 0#32 = BitVec.ofNat 32 ty ∧ ty < a ∧ ty < 2 ^ 32 ∧ (z45 us a).getD ty 0#32 = x.us0.getD ty 0) ∧
    ((z45 us a).getD (a + 3) 0#32 = BitVec.ofNat 32 w ∧ w < a ∧ w < 2 ^ 32 ∧ (z45 us a).getD w 0#32 = x.us0.getD w 0) ∧
    ((z45 us a).getD (a + 6) 0#32 = BitVec.ofNat 32 b ∧ b < a ∧ b < 2 ^ 32 ∧ (z45 us a).getD b 0#32 = x.us0.getD b 0) := by
  have hu : (Node.e (.letE ty w b)).units = 8 := rfl
  obtain ⟨t1, t2, -, t3⟩ := kid_e hx hi hlt hv (c := ty) (by simp [Node.kids])
  obtain ⟨w1, w2, -, w3⟩ := kid_e hx hi hlt hv (c := w) (by simp [Node.kids])
  obtain ⟨b1', b2, -, b3⟩ := kid_e hx hi hlt hv (c := b) (by simp [Node.kids])
  have hF : u64At x.us0 (a + 2) = pack ty w ∧ u64At x.us0 (a + 6) = pack b 0 := hi.fields hx hv
  obtain ⟨p1, p2⟩ := u64At_pack hF.1 t2 w2
  obtain ⟨p3, -⟩ := u64At_pack hF.2 b2 (by decide)
  have ho := fun j h1 h2 h4 h5 => own_z hx hi hlt hv (j := j) h1 h2 h4 h5 (may_e (fun _ _ h => by cases h) h4 h5)
  exact ⟨⟨(ho _ (by omega) (by omega) (by omega) (by omega)).trans p1, t1, t2, t3⟩, ⟨(ho _ (by omega) (by omega) (by omega) (by omega)).trans p2, w1, w2, w3⟩,
    ⟨(ho _ (by omega) (by omega) (by omega) (by omega)).trans p3, b1', b2, b3⟩⟩

theorem read_proj {sn i e : Nat} (hv : x.st.node? a = some (.e (.proj sn i e))) :
    (z45 us a).getD (a + 3) 0#32 = BitVec.ofNat 32 e ∧ e < a ∧ e < 2 ^ 32 ∧ (z45 us a).getD e 0#32 = x.us0.getD e 0 := by
  have hu : (Node.e (.proj sn i e)).units = 8 := rfl
  obtain ⟨h1, h2, -, h3⟩ := kid_e hx hi hlt hv (c := e) (by simp [Node.kids])
  obtain ⟨-, hc, -⟩ := kid_e hx hi hlt hv (c := sn) (by simp [Node.kids])
  have hF : u64At x.us0 (a + 2) = pack sn e ∧ u64At x.us0 (a + 6) = BitVec.ofNat 64 i := hi.fields hx hv
  exact ⟨(own_z hx hi hlt hv (by omega) (by omega) (by omega) (by omega) (may_e (fun _ _ h => by cases h) (by omega) (by omega))).trans (u64At_pack hF.1 hc h2).2, h1, h2, h3⟩

theorem read_bvar {i : Nat} (hv : x.st.node? a = some (.e (.bvar i))) : u64At (z45 us a) (a + 2) = BitVec.ofNat 64 i ∧ i < 65536 := by
  have hu : (Node.e (.bvar i)).units = 6 := rfl
  have hF : u64At x.us0 (a + 2) = BitVec.ofNat 64 i := hi.fields hx hv
  obtain ⟨e, he, hev⟩ := node?_eq_some hv
  have hfit := hx.wf.fits a e he
  rw [hev] at hfit
  have hi16 : i < 2 ^ 16 := of_decide_eq_true hfit
  have ho := fun j h1 h2 h4 h5 => own_z hx hi hlt hv (j := j) h1 h2 h4 h5 (may_e (fun _ _ h => by cases h) h4 h5)
  exact ⟨(ConLecheX86.F2.Flush.Rehash.u64At_congr (ho _ (by omega) (by omega) (by omega) (by omega)) (ho _ (by omega) (by omega) (by omega) (by omega))).trans hF, hi16⟩

end

end ConLecheX86.F2.Again.Unresolve
