import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.M1.LinkBase
import ConLecheX86.M1.LinkInternAux
import X86WP.Heap.Extra

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F7

/-- `Handle` is `Nat` (an rfl lemma of this module, so that no equation lemma of `Handle` is generated here). -/
theorem handle_eq : Handle = Nat := rfl

/-! ## Live handles -/

theorem LiveE.node {st : Store} {h : Handle} (hl : LiveE st h) : ∃ v, st.node? h = some (.e v) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (st.viewE? h).isSome = true from hl)
  exact ⟨v, ConLecheX86.Link.node?_of_viewE hv⟩

/-- A live handle lies below `2^32`: `movl` keeps it. -/
theorem LiveE.lt32 {st : Store} {h : Handle} (hwf : st.WF) (hl : LiveE st h) : h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := hl.node
  exact (handle_bounds hwf hv).2

theorem LiveE.ext {st st' : Store} {h : Handle} (hx : st.Ext st') (hl : LiveE st h) : LiveE st' h := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (st.viewE? h).isSome = true from hl)
  show (st'.viewE? h).isSome = true
  rw [hx.viewE? hv]
  rfl

/-! ## Reads of a live expression node (header byte, word 1) -/

theorem viewE_entry {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = .e v :=
  node?_eq_some (ConLecheX86.Link.node?_of_viewE hv)

/-! ## What a knot call keeps -/

theorem Geom.refl (img : StoreImg) : Geom img img :=
  ⟨rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Geom.trans {a b c : StoreImg} (h1 : Geom a b) (h2 : Geom b c) : Geom a c := by
  obtain ⟨l1, t1, a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨l2, t2, b1, b2, b3, b4, b5, b6⟩ := h2
  exact ⟨l2.trans l1, Nat.le_trans t1 t2, b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5,
    b6.trans a6⟩

variable {V : KView}

theorem KGeom.refl (x : KImg V) : KGeom V x x :=
  ⟨Geom.refl _, V.tGeom_refl _, rfl, rfl, V.keptGeom_refl _⟩

theorem KGeom.trans {a b c : KImg V} (h1 : KGeom V a b) (h2 : KGeom V b c) : KGeom V a c :=
  ⟨h1.1.trans h2.1, V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    V.keptGeom_trans h1.2.2.2.2 h2.2.2.2.2⟩

section Acc

variable [X86WP.XHost]

/-- The access facts of the reduction state's bytes carry over a knot call. -/
theorem KAcc.of_geom {S B : BitVec 64} {x x' : KImg V} (h : KAcc V S B x) (hg : KGeom V x x') :
    KAcc V S B x' := by
  obtain ⟨hs, ht, he, hh, hk⟩ := h
  obtain ⟨⟨gl, -, gt⟩, gtv, genv, ghs, gk⟩ := hg
  exact ⟨StoreAcc.of_geom hs gl gt, V.tGeom_acc gtv ht, by rw [genv]; exact he, by rw [ghs]; exact hh,
    V.keptGeom_acc gk hk⟩

end Acc

/-! ## Registers -/

/-- `movl` of a register that holds a number below `2^32` keeps it. -/
theorem zx32 {v : BitVec 64} {a : Nat} (h : v.toNat = a) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 v)).toNat = a := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by lia)]

/-- A `Bool` answer in `rax` that `testl %eax, %eax` finds nonzero is `true`. -/
theorem resB_true {v : Bool} {r : BitVec 64} (h : r.toNat = v.toNat)
    (hb : (BitVec.setWidth 32 r == 0#32) = false) : v = true := by
  cases v
  · exfalso
    have e : r = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h)
    subst e; simp at hb
  · rfl

/-- A `Bool` answer in `rax` that `testl %eax, %eax` finds zero is `false`. -/
theorem resB_false {v : Bool} {r : BitVec 64} (h : r.toNat = v.toNat)
    (hb : BitVec.setWidth 32 r = 0#32) : v = false := by
  cases v
  · rfl
  · exfalso
    have := congrArg BitVec.toNat hb
    rw [BitVec.toNat_setWidth, h] at this
    simp at this

/-! ## Memory -/

/-- Every part but the frame `R` is dropped into `anyHeap`. -/
theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- One part next to `anyHeap` is absorbed into it. -/
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

/-- **The stack area at a frame of three pushed words** (`[r - 24, r)`, `r` the entry's `rsp`). -/
theorem frame3 {lo r : BitVec 64} (h : lo.toNat + 24 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
      (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 24#64).toNat - lo.toNat))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 24) h, show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + 16) = r - 24#64 := rfl
  have e2 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r.toNat - (8 + 16) - lo.toNat = (r - 24#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, show r - BitVec.ofNat 64 (8 + 8) = r - 16#64 from rfl, sepConj_assoc, sepConj_assoc]

/-! ## Runs of the model monad -/

section RMRuns

variable {α β : Type}

theorem RM.bind_ok {m : RM α} {f : α → RM β} {σ σ₁ : RState} {v : α} (h : m σ = .ok (v, σ₁)) :
    (m >>= f) σ = f v σ₁ := by
  show (do let p ← m σ; f p.1 p.2 : Except Stop (β × RState)) = _
  rw [h]; rfl

theorem RM.bind_err {m : RM α} {f : α → RM β} {σ : RState} {e : Stop} (h : m σ = .error e) :
    (m >>= f) σ = .error e := by
  show (do let p ← m σ; f p.1 p.2 : Except Stop (β × RState)) = _
  rw [h]; rfl

/-- `if ← m then pure true else r`: `m` answers `true`. -/
theorem RM.ite_true {m : RM Bool} {r : RM Bool} {σ σ₁ : RState} (h : m σ = .ok (true, σ₁)) :
    (do if ← m then pure true else r : RM Bool) σ = .ok (true, σ₁) := by
  rw [RM.bind_ok h]; rfl

theorem RM.ite_false {m : RM Bool} {r : RM Bool} {σ σ₁ : RState} (h : m σ = .ok (false, σ₁)) :
    (do if ← m then pure true else r : RM Bool) σ = r σ₁ := by
  rw [RM.bind_ok h]; rfl

end RMRuns

end ConLecheX86.Prove.F7
