import ConLecheX86.F2.Again.SecondFront

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Walk.Support (Supp supp_sepConj)
open ConLecheX86.F2.Compose.PinsM.Hsx (supp_bytesRO)
open ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Again

theorem ROne.drop_left {P P' Q : SepProp} (h : P ⊢ P' ∗ anyHeap) : Q ∗ P ⊢ P' ∗ anyHeap := by
  refine entails_trans (sepConj_mono (entails_anyHeap Q) h) (entails_trans (Entails.of_eq (by ac_rfl : _ = P' ∗ (anyHeap ∗ anyHeap))) (sepConj_mono_right (entails_anyHeap _)))

theorem ROne.drop_right {P P' Q : SepProp} (h : P ⊢ P' ∗ anyHeap) : P ∗ Q ⊢ P' ∗ anyHeap := by
  rw [sepConj_comm]; exact ROne.drop_left h

/-- An assertion that one heap at most satisfies, all of whose cells are read-only. -/
structure ROne (P : SepProp) : Prop where
  one : ∀ h h', P.holds h → P.holds h' → h = h'
  ro : Supp (fun _ c => ∃ b, c = .ro b) P

theorem rOne_bytes (a : BitVec 64) (bs : List (BitVec 8)) (hl : bs.length ≤ 2 ^ 64) : ROne (a ↦ᵣ bs) :=
  ⟨fun _ _ h h' => ((pointsToBytesRO_holds hl).mp h).trans ((pointsToBytesRO_holds hl).mp h').symm, supp_bytesRO a bs hl fun _ b _ => ⟨b, rfl⟩⟩

theorem ROne.sep {P Q : SepProp} (hP : ROne P) (hQ : ROne Q) : ROne (P ∗ Q) := by
  refine ⟨?_, supp_sepConj hP.ro hQ.ro⟩
  rintro _ _ ⟨h1, h2, -, rfl, p1, p2⟩ ⟨h3, h4, -, rfl, p3, p4⟩
  rw [hP.one _ _ p1 p3, hQ.one _ _ p2 p4]

/-- A read-only cell of a part is a read-only cell of the whole. -/
theorem ro_of_part {h1 h2 : Heap} (hd : h1.Disjoint h2) {x : BitVec 64} {b : BitVec 8} (h : h1.phys x = some (.ro b)) : (h1.union h2).phys x = some (.ro b) := by
  show (h1.phys x).or (h2.phys x) = _
  rw [h, Option.some_or]

/-- **Such an assertion lies outside what holds no read-only cell.** -/
theorem ROne.outside {P : SepProp} (hP : ROne P) {D : BitVec 64 → Prop} {h : Heap} (hh : (P ∗ anyHeap).holds h) (ho : ∀ x, D x → ∀ b, h.phys x ≠ some (.ro b)) :
    Supp (fun x _ => ¬ D x) P := by
  obtain ⟨h1, h2, hd, rfl, hp, -⟩ := hh
  intro g hg
  obtain rfl := hP.one g h1 hg hp
  refine ⟨fun x c hc hx => ?_, (hP.ro g hg).2⟩
  obtain ⟨b, rfl⟩ := (hP.ro g hg).1 x c hc
  exact ho x hx b (ro_of_part hd hc)

variable [XHost]

/-- The read-only parts of the junction's body, with the size of the pin data. -/
theorem frontBody_ro {a : CallArgs} {q : FrontGhost (MMi a).I} {lo r : BitVec 64} (hA : AtEntry a q.g0) :
    frontBody a q lo r ⊢ ⌜(sOf q).pst.buf.size < 2 ^ 64⌝ ∗ (((a.pins ↦ᵣ ConLecheX86.Prove.Pins.bitsOf (sOf q).pst.buf) ∗
      (ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes) ∗ ConLecheX86.Prove.PinsC16.PinTabs) ∗ anyHeap) := by
  obtain ⟨⟨st, img, tv, lsp, lw, hs, wi, cg, hg⟩, -⟩ := hA
  have hg' : gOf q = gE (mapAtOf a).M (mapAtOf a).Lw (Wof a) a.b.size st img tv lsp lw hs wi a cg := hg
  rw [frontBody_eq, hg', view_split]
  have h1 : viewFixed (mapAtOf a).M (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) a.b.size (sOf q) st hs a lsp.length wi cg ⊢
      ((a.pins ↦ᵣ ConLecheX86.Prove.Pins.bitsOf (sOf q).pst.buf) ∗ (ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes) ∗ ConLecheX86.Prove.PinsC16.PinTabs) ∗ anyHeap := by
    unfold viewFixed
    have h2 : pinsFixed (Wof a) (sOf q) (ConLecheX86.Compose.FrPost.C16.pinsEntry (Wof a) a.pins wi.sbase [] (mapAtOf a).M.cStrbuf) ⊢
        ((a.pins ↦ᵣ ConLecheX86.Prove.Pins.bitsOf (sOf q).pst.buf) ∗ (ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes) ∗ ConLecheX86.Prove.PinsC16.PinTabs) ∗ anyHeap := by
      generalize he : ConLecheX86.Compose.FrPost.C16.pinsEntry (Wof a) a.pins wi.sbase [] (mapAtOf a).M.cStrbuf = o
      have hp : o.p = a.pins := by rw [← he]; rfl
      unfold pinsFixed
      rw [hp]
      refine entails_trans (Entails.of_eq (by ac_rfl : _ = ((a.pins ↦ᵣ ConLecheX86.Prove.Pins.bitsOf (sOf q).pst.buf) ∗ (ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes) ∗
        ConLecheX86.Prove.PinsC16.PinTabs) ∗ (ConLecheX86.Prove.Pins.PinWords (Wof a) a.pins (sOf q).pst ∗ (o.W ↦₆₄* o.recs) ∗ ((o.W + 2097152#64) ↦ₛ o.pb) ∗ ((Wof a + 840#64) ↦₆₄ o.W) ∗
        ConLecheX86.Prove.Pins.ScratchCells o.W o.g.scr ∗ ((Wof a + 864#64) ↦₆₄* o.g.slot) ∗ ((Wof a + 1616#64) ↦₆₄ o.g.sbase) ∗ ((Wof a + 2176#64) ↦₆₄ BitVec.ofNat 64 o.g.cap)))) ?_
      exact sepConj_mono_right (entails_anyHeap _)
    refine ROne.drop_left (ROne.drop_left (ROne.drop_left
      (ROne.drop_left (ROne.drop_left (ROne.drop_right h2)))))
  generalize viewFixed (mapAtOf a).M (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) a.b.size (sOf q) st hs a lsp.length wi cg = V at h1 ⊢
  generalize FreeCells (mapAtOf a).M (Wof a) lsp lw wi.sbase wi.sbuf = Fr
  rintro h hh
  generalize StoreCells2 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (Wof a) img ∗ ConLecheX86.F2.Prove.View.wT.cells (Wof a) tv = St0 at hh
  generalize hp0 : ConLecheX86.F2.Compose.OuterPins.C16.PinsPure (sOf q) (ConLecheX86.Compose.FrPost.C16.pinsEntry (Wof a) a.pins wi.sbase wi.sbuf (mapAtOf a).M.cStrbuf) = p0 at hh
  generalize ConLecheX86.F2.Compose.OuterCap.CapPureM (mapAtOf a).M (mapAtOf a).Lw (sOf q) cg = p1 at hh
  generalize ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW _ _ _ _ _ _ = p2 at hh
  have hh' := (Entails.of_eq (by ac_rfl : _ = ⌜p0⌝ ∗ (V ∗ (⌜p1⌝ ∗ ⌜p2⌝ ∗ St0 ∗ Fr ∗ ConLecheX86.Prove.F1.Decl.DeclCells (Wof a) q.d ∗ ConLecheX86.Prove.F9.Decl.OrderCells (Wof a) q.ob q.os ∗
    memRegion lo (r.toNat - lo.toNat) ∗ ConLecheX86.F2.Prove.F9.ClCheckCap.topRoom (mapAtOf a).M (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a))))) h hh
  rw [pure_sepConj] at hh'
  obtain ⟨hp, hv⟩ := hh'
  rw [← hp0] at hp
  exact pure_intro hp.1.2.2.2.1.1 h (ROne.drop_right h1 h hv)

/-- **The read-only parts lie outside the work region**, where the heap that holds the junction's body has no read-only cell in it. -/
theorem roApart_of {a : CallArgs} {q : FrontGhost (MMi a).I} {lo r : BitVec 64} (hA : AtEntry a q.g0) {h : Heap} (hb : (frontBody a q lo r ∗ anyHeap).holds h)
    (hown : ∀ x, InRegion a.work a.wlen x → ∀ b, h.phys x ≠ some (.ro b)) : ROApart a q := by
  have h1 := (entails_trans (sepConj_mono_left (frontBody_ro hA)) (Entails.of_eq (by ac_rfl : _ = ⌜(sOf q).pst.buf.size < 2 ^ 64⌝ ∗
    (((a.pins ↦ᵣ ConLecheX86.Prove.Pins.bitsOf (sOf q).pst.buf) ∗ (ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes) ∗ ConLecheX86.Prove.PinsC16.PinTabs) ∗
      (anyHeap ∗ anyHeap))))) h hb
  rw [pure_sepConj] at h1
  obtain ⟨hsz, h1⟩ := h1
  have hl : (ConLecheX86.Prove.Pins.bitsOf (sOf q).pst.buf).length = (sOf q).pst.buf.size := ConLecheX86.Prove.Pins.bitsOf_length _
  have o1 := rOne_bytes a.pins (ConLecheX86.Prove.Pins.bitsOf (sOf q).pst.buf) (by rw [hl]; omega)
  have o2 := rOne_bytes ConLecheX86.Prove.F1.PsStr.clsAddr ConLecheX86.Prove.F1.PsStr.clsBytes (by rw [ConLecheX86.Prove.F1.PsStr.clsBytes_length]; decide)
  have o3 : ROne ConLecheX86.Prove.PinsC16.PinTabs := by
    unfold ConLecheX86.Prove.PinsC16.PinTabs
    exact (rOne_bytes _ _ (by rw [ConLecheX86.Prove.Pins.Tabs.dumpLits_length]; decide)).sep <| (rOne_bytes _ _ (by rw [ConLecheX86.Prove.Pins.Tabs.opHoff_length]; decide)).sep <|
      (rOne_bytes _ _ (by rw [ConLecheX86.Prove.Pins.Tabs.opHlen_length]; decide)).sep <| (rOne_bytes _ _ (by rw [ConLecheX86.Prove.Pins.Tabs.opField_length]; decide)).sep <|
      (rOne_bytes _ _ (by rw [ConLecheX86.Prove.Pins.Tabs.opLits_length]; decide)).sep <| (rOne_bytes _ _ (by rw [ConLecheX86.Prove.Pins.Tabs.blobLits_length]; decide)).sep
      (rOne_bytes _ _ (by rw [ConLecheX86.Prove.Pins.Tabs.idnameCls_length]; decide))
  generalize hP1 : (a.pins ↦ᵣ ConLecheX86.Prove.Pins.bitsOf (sOf q).pst.buf) = P1 at h1 o1
  generalize hP2 : (ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes) = P2 at h1 o2
  generalize hP3 : ConLecheX86.Prove.PinsC16.PinTabs = P3 at h1 o3
  have g1 : (P1 ∗ anyHeap).holds h := entails_trans (Entails.of_eq (by ac_rfl : _ = P1 ∗ (P2 ∗ P3 ∗ (anyHeap ∗ anyHeap)))) (sepConj_mono_right (entails_anyHeap _)) h h1
  have g2 : (P2 ∗ anyHeap).holds h := entails_trans (Entails.of_eq (by ac_rfl : _ = P2 ∗ (P1 ∗ P3 ∗ (anyHeap ∗ anyHeap)))) (sepConj_mono_right (entails_anyHeap _)) h h1
  have g3 : (P3 ∗ anyHeap).holds h := entails_trans (Entails.of_eq (by ac_rfl : _ = P3 ∗ (P1 ∗ P2 ∗ (anyHeap ∗ anyHeap)))) (sepConj_mono_right (entails_anyHeap _)) h h1
  have s1 := o1.outside g1 hown
  have s2 := o2.outside g2 hown
  have s3 := o3.outside g3 hown
  have out : ∀ {P : SepProp}, Supp (fun x _ => ¬ InRegion a.work a.wlen x) P → Supp (Kq (placesOf a q)) P := fun hs g hg =>
    ⟨fun x c hc hx => (hs g hg).1 x c hc ((outside1_iff _ x).mp hx).1, (hs g hg).2⟩
  refine ⟨Nat.le_of_lt hsz, fun x hx hi => ?_, by rw [hP2]; exact out s2, by rw [hP3]; exact out s3⟩
  obtain ⟨g, _, -, -, hg, -⟩ := g1
  have hx' : (x - a.pins).toNat < (ConLecheX86.Prove.Pins.bitsOf (sOf q).pst.buf).length := by rw [hl]; exact hx
  rw [← hP1] at hg s1
  have e := (pointsToBytesRO_holds (by rw [hl]; omega)).mp hg
  refine (s1 g hg).1 x (.ro (ConLecheX86.Prove.Pins.bitsOf (sOf q).pst.buf)[(x - a.pins).toNat]) ?_ hi
  rw [e]
  simp only [Heap.bytesK, dif_pos hx']

end ConLecheX86.F2.Again
