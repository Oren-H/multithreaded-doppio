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

/-- A live expression node's three words lie inside the arena. -/
theorem viewE_span {st : Store} {img : StoreImg} (hok : StoreImgOK st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : h + 3 ≤ img.ws.length := by
  obtain ⟨ent, he, hn⟩ := viewE_entry hv
  have h1 := (hok.wf.span h ent he).2
  have h2 : 3 ≤ ent.node.words := by
    rw [hn]
    cases v
    all_goals first
      | exact Nat.le_refl 3
      | exact Nat.le_succ 3
      | (show 3 ≤ (if _ < 2 ^ 64 then 3 else 5 + limbs _); split <;> omega)
  have h3 := hok.wf.top_le
  have h4 := hok.arena.len
  simp only [handle_eq] at h1 ⊢
  omega

/-- The low byte of a live expression node's header word is its tag. -/
theorem viewE_tag8 {st : Store} {img : StoreImg} (hok : StoreImgOK st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : (BitVec.setWidth 8 (img.ws.getD h 0#64)).toNat = tagOf (.e v) := by
  obtain ⟨ent, he, hn⟩ := viewE_entry hv
  have := (hok.arena.node h ent he).1.tag
  rw [hn] at this
  rw [← this, BitVec.toNat_setWidth]
  show _ = (img.ws.getD h 0#64).toNat / 2 ^ 0 % 2 ^ 8
  rw [Nat.pow_zero, Nat.div_one]

/-- A sort node `sort u`: `u` is a decodable level below `2^32`, and the low half of word 1 is `u`. -/
theorem viewE_sort {st : Store} {img : StoreImg} (hok : StoreImgOK st img) {h u : Handle}
    (hv : st.viewE? h = some (.sort u)) :
    (st.decodeL u).isSome ∧ u < 2 ^ 32 ∧ (BitVec.setWidth 32 (img.ws.getD (h + 1) 0#64)).toNat = u := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv
  rw [ConLecheX86.Link.decodeE_of_view hok.wf hv] at hd
  have hl : (st.decodeL u).isSome := by simpa using hd
  have hu : u < 2 ^ 32 := by
    obtain ⟨lv, hlv⟩ := Option.isSome_iff_exists.mp hl
    have hinv := ConLecheX86.Link.decodeL_inv hlv
    have hw : ∃ w, st.viewL? u = some w := by
      cases lv with
      | zero => exact ⟨_, hinv⟩
      | succ _ => obtain ⟨_, hv, -⟩ := hinv; exact ⟨_, hv⟩
      | max _ _ => obtain ⟨_, _, hv, -⟩ := hinv; exact ⟨_, hv⟩
      | imax _ _ => obtain ⟨_, _, hv, -⟩ := hinv; exact ⟨_, hv⟩
      | param _ => obtain ⟨_, hv, -⟩ := hinv; exact ⟨_, hv⟩
    obtain ⟨w, hw⟩ := hw
    exact (handle_bounds hok.wf (ConLecheX86.Link.node?_of_viewL hw)).2
  refine ⟨hl, hu, ?_⟩
  obtain ⟨ent, he, hn⟩ := viewE_entry hv
  have hf := (hok.arena.node h ent he).2
  rw [hn] at hf
  have hf' : img.ws.getD (h + 1) 0#64 = pack u 0 := hf
  rw [hf', BitVec.toNat_setWidth, show (pack u 0).toNat = (u + 0 * 2 ^ 32) % 2 ^ 64 from BitVec.toNat_ofNat _ _]
  have hu' : (u : Nat) < 2 ^ 32 := hu
  show ((u : Nat) + 0 * 2 ^ 32) % 2 ^ 64 % 2 ^ 32 = (u : Nat)
  simp only [handle_eq] at hu' ⊢
  omega

/-- The level `zero` the intern finds (`index`) is a decodable level. -/
theorem zero_decodes {st : Store} (hwf : st.WF) {z : Handle} (hz : st.index[Node.l .zero]? = some z) :
    (st.decodeL z).isSome := by
  have hn := (hwf.index _ _).mp hz
  have hv : st.viewL? z = some .zero := ConLecheX86.Link.viewL_of_node hn
  exact ConLecheX86.Link.decodeL_isSome_of_view hwf hv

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
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega)]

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
  have e2 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by bv_omega
  have e3 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by bv_omega
  have e4 : r.toNat - (8 + 16) - lo.toNat = (r - 24#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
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
