import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.M1.LinkBase
import ConLecheX86.M1.LinkInternAux
import X86WP.Heap.Extra
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.KFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-! ## Live handles -/

/-- A live handle lies below `2^32`: `movl` keeps it. -/
theorem LiveE.lt32 {st : Store} {h : Handle} (hwf : st.WF2) (hl : LiveE st h) : h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := hl.node
  exact (handle_bounds hwf.toWF hv).2

/-! ## Reads of a live expression node (header byte, word 1) -/

/-- A live expression node's three words lie inside the arena. -/
theorem viewE_span {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : h + 3 ≤ img.us.length := by
  obtain ⟨ent, he, hn⟩ := ConLecheX86.Prove.F7.viewE_entry hv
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
  simp only [ConLecheX86.Prove.F7.handle_eq] at h1 ⊢
  omega

/-- The low byte of a live expression node's header word is its tag. -/
theorem viewE_tag8 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : (BitVec.setWidth 8 (img.us.getD h 0)).toNat = tagOf (.e v) := by
  obtain ⟨ent, he, hn⟩ := ConLecheX86.Prove.F7.viewE_entry hv
  have := (hok.arena.node h ent he).1.tag
  rw [hn] at this
  rw [← this, BitVec.toNat_setWidth]
  show _ = (hdrAt img.us h).toNat / 2 ^ 0 % 2 ^ 8
  rw [Nat.pow_zero, Nat.div_one, hdrAt, BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide))]

/-- A sort node `sort u`: `u` is a decodable level below `2^32`, and the low half of word 1 is `u`. -/
theorem viewE_sort {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h u : Handle}
    (hv : st.viewE? h = some (.sort u)) :
    (st.decodeL u).isSome ∧ u < 2 ^ 32 ∧ (BitVec.setWidth 32 (u64At img.us (h + 2))).toNat = u := by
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
  obtain ⟨ent, he, hn⟩ := ConLecheX86.Prove.F7.viewE_entry hv
  have hf := (hok.arena.node h ent he).2
  rw [hn] at hf
  have hf' : u64At img.us (h + 2) = pack u 0 := hf
  rw [hf', BitVec.toNat_setWidth, show (pack u 0).toNat = (u + 0 * 2 ^ 32) % 2 ^ 64 from BitVec.toNat_ofNat _ _]
  have hu' : (u : Nat) < 2 ^ 32 := hu
  show ((u : Nat) + 0 * 2 ^ 32) % 2 ^ 64 % 2 ^ 32 = (u : Nat)
  simp only [ConLecheX86.Prove.F7.handle_eq] at hu' ⊢
  omega

/-- The level `zero` the intern finds (`index`) is a decodable level. -/
theorem zero_decodes {st : Store} (hwf : st.WF2) {z : Handle} (hz : st.index[Node.l .zero]? = some z) :
    (st.decodeL z).isSome := by
  have hn := (hwf.index _ _).mp hz
  have hv : st.viewL? z = some .zero := ConLecheX86.Link.viewL_of_node hn
  exact ConLecheX86.Link.decodeL_isSome_of_view hwf.toWF hv

/-! ## What a knot call keeps -/

theorem Geom.refl (img : StoreImg2) : Geom img img :=
  ⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem Geom.trans {a b c : StoreImg2} (h1 : Geom a b) (h2 : Geom b c) : Geom a c := by
  obtain ⟨l1, t1, ⟨a1, a2, a3, a4, a5, a6⟩, k1, k2⟩ := h1
  obtain ⟨l2, t2, ⟨b1, b2, b3, b4, b5, b6⟩, m1, m2⟩ := h2
  exact ⟨l2.trans l1, Nat.le_trans t1 t2, ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5,
    b6.trans a6⟩, m1.trans k1, m2.trans k2⟩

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
  obtain ⟨⟨gl, -, gt, gfl⟩, gtv, genv, ghs, gk⟩ := hg
  exact ⟨StoreAcc2.of_geom hs gl gt gfl, V.tGeom_acc gtv ht, by rw [genv]; exact he, by rw [ghs]; exact hh,
    V.keptGeom_acc gk hk⟩

end Acc

/-! ## Registers -/

/-! ## Memory -/

/-! ## Runs of the model monad -/

section RMRuns

variable {α β : Type}

end RMRuns

end ConLecheX86.F2.Prove.F7
