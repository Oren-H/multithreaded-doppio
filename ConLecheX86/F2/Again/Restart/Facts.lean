import ConLecheX86.F2.Again.RestartC

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16
open ConLecheX86.F2.Flush.Rehash

namespace ConLecheX86.F2.Again.Restart

/-- The image at the call: the reading's words, the units `us`, the slots of the give-up. -/
def imgR (img0 img : StoreImg2) (us : List (BitVec 32)) : StoreImg2 :=
  { us := us, top := img0.top, limit := img0.limit, tapp := { img0.tapp with slots := img.tapp.slots }, tlam := { img0.tlam with slots := img.tlam.slots },
    tpi := { img0.tpi with slots := img.tpi.slots }, fl := img0.fl, old := img0.old }

/-- The general table at the call. -/
def genR (g0 g : GenImg) : GenImg := { g0 with slots := g.slots }

theorem storeWords_imgR (S : BitVec 64) (img0 img : StoreImg2) (us : List (BitVec 32)) : StoreWords S (imgR img0 img us) = StoreWords S img0 := rfl

theorem genWords_genR (S : BitVec 64) (g0 g : GenImg) : GenWords S (genR g0 g) = GenWords S g0 := rfl

/-- The hot tables' slots. -/
def HotSlots (img : StoreImg2) : SepProp :=
  (ConLecheX86.Prove.Store.pointsToWords32 img.tapp.base img.tapp.slots) ∗ (ConLecheX86.Prove.Store.pointsToWords32 img.tlam.base img.tlam.slots) ∗
    (ConLecheX86.Prove.Store.pointsToWords32 img.tpi.base img.tpi.slots)

theorem storeArrays_eq (B : BitVec 64) (img : StoreImg2) : StoreArrays B img = (X86WP.Heap.pointsToWords32 B img.us) ∗ HotSlots img := rfl

theorem hotSlots_imgR {img0 img : StoreImg2} (us : List (BitVec 32)) (ha : SameHot img0.tapp img.tapp) (hl : SameHot img0.tlam img.tlam) (hp : SameHot img0.tpi img.tpi) :
    HotSlots img = HotSlots (imgR img0 img us) := by
  unfold HotSlots imgR
  rw [ha.base, hl.base, hp.base]

theorem sameNodesR {st : Store} {img0 img : StoreImg2} {g0 g : GenImg} {us : List (BitVec 32)} (hlen : us.length = img0.us.length)
    (hold : ∀ j, j < st.top → us.getD j 0 = img0.us.getD j 0) (ha : SameHot img0.tapp img.tapp) (hl : SameHot img0.tlam img.tlam) (hp : SameHot img0.tpi img.tpi) (hg : SameGen g0 g) :
    SameNodes2 st img0 (imgR img0 img us) g0 (genR g0 g) where
  len := hlen
  old := hold
  top := rfl
  limit := rfl
  tapp := ⟨rfl, rfl, rfl, rfl, ha.len⟩
  tlam := ⟨rfl, rfl, rfl, rfl, hl.len⟩
  tpi := ⟨rfl, rfl, rfl, rfl, hp.len⟩
  tgen := ⟨rfl, rfl, rfl, rfl, hg.len⟩
  keep := ⟨rfl, rfl⟩

/-- Behind the reading no kept half holds a handle at all. -/
theorem cacheLow_of_zero {st : Store} {us0 : List (BitVec 32)} (hwf : st.WF2) (h : HalvesZero st us0) : CacheLow2 st st.top us0 := by
  have h2 := hwf.top_two
  have hz : ∀ {u : BitVec 32}, u = 0 → u.toNat < st.top := fun e => by rw [e]; show 0 < st.top; omega
  refine ⟨fun q n hv hsm => ⟨hz (h q _ hv _ ?_), hz (h q _ hv _ ?_)⟩, fun q l hv => hz (h q _ hv _ rfl), fun q nm us hv => ⟨hz (h q _ hv _ ?_), hz (h q _ hv _ ?_)⟩⟩
  · exact Or.inl ⟨hsm, Or.inl rfl⟩
  · exact Or.inl ⟨hsm, Or.inr rfl⟩
  · exact Or.inr ⟨⟨nm, us, rfl⟩, Or.inl rfl⟩
  · exact Or.inr ⟨⟨nm, us, rfl⟩, Or.inr rfl⟩

/-- A hot table's area is the reading's: what the call keeps, and the slots' length by the table's law. -/
theorem sameHot_of {t0 t : HotImg} (hb : t.base = t0.base ∧ t.lg = t0.lg) (hk : t.limit = t0.limit ∧ t.near = t0.near) (h0 : t0.slots.length = t0.n) (h : t.slots.length = t.n) : SameHot t0 t :=
  ⟨hb.1, hb.2, hk.1, hk.2, by rw [h, h0]; unfold HotImg.n; rw [hb.2]⟩

/-- **What the caller is told**, from the reading's image, what `cap_unresolve` left (`us`) and the pure part of `cap_rehash`'s post. -/
theorem restart_facts {st : Store} {img0 img img' : StoreImg2} {g0 g g' : GenImg} {us : List (BitVec 32)} (h : GenImgsOK2 st img0 g0) (ht : TiledTo2 st img0.us st.top)
    (hz : HalvesZero st img0.us) (hlen : us.length = img0.us.length) (hold : ∀ j, j < st.top → us.getD j 0 = img0.us.getD j 0)
    (hup : ∀ j, st.top ≤ j → us.getD j 0 = img.us.getD j 0) (ha : SameHot img0.tapp img.tapp) (hl : SameHot img0.tlam img.tlam) (hp : SameHot img0.tpi img.tpi) (hg : SameGen g0 g)
    (hpost : TablesCut2 (cutTo st st.top) (imgR img0 img us) img' (genR g0 g) g' ∧ ArenaCut2 (cutTo st st.top) st.top st.top us img'.us ∧ ArenaOK2 (cutTo st st.top) img'.us ∧
      PayloadOK2 (cutTo st st.top) img'.us ∧ img'.top = img0.top ∧ img'.limit = img0.limit) :
    GenImgsOK2 st img' g' ∧ Grow2 img0 img' ∧ (∀ j, st.top ≤ j → img'.us.getD j 0 = img.us.getD j 0) ∧ SameHot img0.tapp img'.tapp ∧ SameHot img0.tlam img'.tlam ∧
      SameHot img0.tpi img'.tpi ∧ SameGen g0 g' ∧ img'.top = img0.top ∧ img'.limit = img0.limit := by
  have hwf := h.1.wf2
  obtain ⟨hus, hok, -, hgrow⟩ := rehash_again_post h (sameNodesR hlen hold ha hl hp hg) ht (Nat.le_refl _) (cacheLow_of_zero hwf hz) (cutAt_top hwf) hpost
  obtain ⟨hT, -, -, -, htop, hlim⟩ := hpost
  obtain ⟨ka, kl, kp, kg⟩ := hT.kept
  refine ⟨hok, hgrow, fun j hj => ?_, sameHot_of hT.base_app ka h.1.tapp.len hok.1.tapp.len, sameHot_of hT.base_lam kl h.1.tlam.len hok.1.tlam.len,
    sameHot_of hT.base_pi kp h.1.tpi.len hok.1.tpi.len, ⟨hT.base_gen.1, hT.base_gen.2, kg.1, kg.2, ?_⟩, htop, hlim⟩
  · rw [hus]; exact hup j hj
  · rw [hok.2.1.len, h.2.1.len]
    unfold GenImg.n
    rw [show g'.lg = g0.lg from hT.base_gen.2]

end ConLecheX86.F2.Again.Restart
