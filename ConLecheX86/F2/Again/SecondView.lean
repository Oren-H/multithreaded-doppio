import ConLecheX86.F2.Again.ViewSplit
import ConLecheX86.F2.Again.Second
import ConLecheX86.F2.Again.Restart.Areas
import ConLecheX86.Hand.Compose.LaterKept

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Isa.Loose ConLecheX86.Isa.OutKeep
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap small)
open ConLecheX86.F2.Prove.View (wT)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St DG)
open ConLecheX86.F2.Prove.F9.IfaceWholeM (PureW VW)
open ConLecheX86.F2.Compose.FrPostM (g0OfM OFM)
open ConLecheX86.F2.Walk.Support (Supp supp_sepConj)
open ConLecheX86.F2.Flush.Rehash (SameHot SameGen)
open ConLecheX86.Prove.F0.Layout (at')

namespace ConLecheX86.F2.Again

/-! ## What the store's image owns -/

theorem in_cons32 (a x : BitVec 64) (n : Nat) (h : 4 * (n + 1) ≤ 2 ^ 64) : InRegion a (4 * (n + 1)) x ↔ InRegion a 4 x ∨ InRegion (a + 4#64) (4 * n) x := by
  show (x - a).toNat < _ ↔ (x - a).toNat < 4 ∨ (x - (a + 4#64)).toNat < 4 * n
  constructor
  · intro h1
    by_cases h2 : (x - a).toNat < 4
    · exact Or.inl h2
    · right; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · rintro (h1 | h1)
    · lia
    · ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- A list of 32-bit words owns its stretch. -/
theorem owns_words32 : ∀ (ws : List (BitVec 32)) (a : BitVec 64), 4 * ws.length ≤ 2 ^ 64 → Owns (ConLecheX86.Prove.Store.pointsToWords32 a ws) (InRegion a (4 * ws.length))
  | [], a, _ => Owns.congr owns_emp fun x => ⟨False.elim, fun h => by have : (x - a).toNat < 0 := h; lia⟩
  | w :: ws, a, h => by
    have h' : 4 * (ws.length + 1) ≤ 2 ^ 64 := by simpa using h
    exact Owns.congr (owns_sepConj (owns_word32 a w) (owns_words32 ws (a + 4#64) (by lia))) fun x => (in_cons32 a x ws.length h').symm

theorem owns_words32H : ∀ (ws : List (BitVec 32)) (a : BitVec 64), 4 * ws.length ≤ 2 ^ 64 → Owns (X86WP.Heap.pointsToWords32 a ws) (InRegion a (4 * ws.length))
  | [], a, _ => Owns.congr owns_emp fun x => ⟨False.elim, fun h => by have : (x - a).toNat < 0 := h; lia⟩
  | w :: ws, a, h => by
    have h' : 4 * (ws.length + 1) ≤ 2 ^ 64 := by simpa using h
    exact Owns.congr (owns_sepConj (owns_word32 a w) (owns_words32H ws (a + 4#64) (by lia))) fun x => (in_cons32 a x ws.length h').symm

/-- What the store's image and the tables own: places and sizes alone. -/
def storeD (S B : BitVec 64) (nu : Nat) (ba : BitVec 64) (na : Nat) (bl : BitVec 64) (nl : Nat) (bp : BitVec 64) (np : Nat) (bg : BitVec 64) (ng : Nat) (bb : BitVec 64) (nb : Nat) : BitVec 64 → Prop :=
  fun x => (InRegion B (4 * nu) x ∨ InRegion (S + 72#64) 8 x ∨ InRegion (S + 80#64) 8 x ∨ InRegion (S + 88#64) 8 x ∨
      ((InRegion (S + 128#64) 8 x ∨ InRegion (S + 136#64) 8 x ∨ InRegion (S + 144#64) 8 x ∨ InRegion (S + 152#64) 8 x ∨ InRegion (S + 160#64) 8 x ∨ InRegion ba (4 * na) x) ∨
        InRegion (S + 2304#64) 8 x ∨ InRegion (S + 2320#64) 8 x ∨ InRegion (S + 2360#64) 4 x) ∨
      ((InRegion (S + 192#64) 8 x ∨ InRegion (S + 200#64) 8 x ∨ InRegion (S + 208#64) 8 x ∨ InRegion (S + 216#64) 8 x ∨ InRegion (S + 224#64) 8 x ∨ InRegion bl (4 * nl) x) ∨
        InRegion (S + 2328#64) 8 x ∨ InRegion (S + 2336#64) 8 x) ∨
      ((InRegion (S + 256#64) 8 x ∨ InRegion (S + 264#64) 8 x ∨ InRegion (S + 272#64) 8 x ∨ InRegion (S + 280#64) 8 x ∨ InRegion (S + 288#64) 8 x ∨ InRegion bp (4 * np) x) ∨
        InRegion (S + 2344#64) 8 x ∨ InRegion (S + 2352#64) 8 x)) ∨
    ((InRegion (S + 384#64) 8 x ∨ InRegion bb (4 * nb) x) ∨
      ((InRegion (S + 320#64) 8 x ∨ InRegion (S + 328#64) 8 x ∨ InRegion (S + 336#64) 8 x ∨ InRegion (S + 344#64) 8 x ∨ InRegion (S + 352#64) 8 x ∨ InRegion (S + 3704#64) 8 x) ∨ InRegion bg (8 * ng) x))

/-- The sizes of an image's lists are sizes of memory. -/
structure Fits (img : StoreImg2) (tv : StoreTImg) : Prop where
  us : 4 * img.us.length ≤ 2 ^ 64
  app : 4 * img.tapp.slots.length ≤ 2 ^ 64
  lam : 4 * img.tlam.slots.length ≤ 2 ^ 64
  pi : 4 * img.tpi.slots.length ≤ 2 ^ 64
  bv : 4 * tv.bv.slots.length ≤ 2 ^ 64

variable [XHost]

theorem owns_store (S B : BitVec 64) (img : StoreImg2) (tv : StoreTImg) (h : Fits img tv) :
    Owns (StoreCells2 B S img ∗ wT.cells S tv) (storeD S B img.us.length img.tapp.base img.tapp.slots.length img.tlam.base img.tlam.slots.length img.tpi.base img.tpi.slots.length tv.gen.base
      tv.gen.slots.length tv.bv.base tv.bv.slots.length) := by
  have e : wT.cells S tv = BvarCells S tv.bv ∗ (GenWords S tv.gen ∗ (tv.gen.base ↦₆₄* tv.gen.slots)) := by rw [← genCells_words]; rfl
  rw [e]
  unfold StoreCells2 HotCellsApp2 HotCellsLam2 HotCellsPi2 BvarCells GenWords
  have w := fun a v => owns_word64 a v
  exact owns_sepConj
    (owns_sepConj (owns_words32H _ _ h.us) <| owns_sepConj (w _ _) <| owns_sepConj (w _ _) <| owns_sepConj (w _ _) <|
      owns_sepConj (owns_sepConj (owns_sepConj (w _ _) <| owns_sepConj (w _ _) <| owns_sepConj (w _ _) <| owns_sepConj (w _ _) <| owns_sepConj (w _ _) (owns_words32 _ _ h.app))
        (owns_sepConj (w _ _) <| owns_sepConj (w _ _) (owns_word32 _ _))) <|
      owns_sepConj (owns_sepConj (owns_sepConj (w _ _) <| owns_sepConj (w _ _) <| owns_sepConj (w _ _) <| owns_sepConj (w _ _) <| owns_sepConj (w _ _) (owns_words32 _ _ h.lam))
        (owns_sepConj (w _ _) (w _ _)))
      (owns_sepConj (owns_sepConj (w _ _) <| owns_sepConj (w _ _) <| owns_sepConj (w _ _) <| owns_sepConj (w _ _) <| owns_sepConj (w _ _) (owns_words32 _ _ h.pi))
        (owns_sepConj (w _ _) (w _ _))))
    (owns_sepConj (owns_sepConj (w _ _) (owns_words32 _ _ h.bv))
      (owns_sepConj (owns_sepConj (w _ _) <| owns_sepConj (w _ _) <| owns_sepConj (w _ _) <| owns_sepConj (w _ _) <| owns_sepConj (w _ _) (w _ _)) (owns_words64 _ _)))

/-! ## The free stretches -/

theorem words64_region (a : BitVec 64) (ws : List (BitVec 64)) (h : 8 * ws.length ≤ 2 ^ 64) : (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  rw [memRegion_eq_bytes h, pointsToWords64_eq_pointsToBytes]
  exact entails_trans (pure_intro (unpackL_length ws)) (sepExists_intro (P := fun bs : List (BitVec 8) => ⌜bs.length = 8 * ws.length⌝ ∗ (a ↦ₛ bs)) _)

/-- A list of 32-bit words with other bytes is a list of 32-bit words. -/
theorem loose_words32 {W : Nat → Prop} : ∀ (ws : List (BitVec 32)) (a : BitVec 64),
    Loose W (X86WP.Heap.pointsToWords32 a ws) ⊢ ∃∗ ws' : List (BitVec 32), ⌜ws'.length = ws.length⌝ ∗ X86WP.Heap.pointsToWords32 a ws'
  | [], a => fun g hg => ⟨[], (pure_intro rfl) g (loose_emp g hg)⟩
  | w :: ws, a => by
    have h1 : Loose W (a ↦₃₂ w) ⊢ ∃∗ w' : BitVec 32, a ↦₃₂ w' := by
      rw [pointsTo32_eq_pointsToBytes]
      refine entails_trans loose_bytes (sepExists_elim fun bs => pure_elim fun h => ?_)
      have hl : bs.length = 4 := h.1
      match bs, hl with
      | [b0, b1, b2, b3], _ =>
        refine fun g hg => ⟨b3 ++ b2 ++ b1 ++ b0, ?_⟩
        dsimp only
        rw [pointsTo32_eq_pointsToBytes, unpack32_pack32]
        exact hg
    show Loose W ((a ↦₃₂ w) ∗ X86WP.Heap.pointsToWords32 (a + 4#64) ws) ⊢ _
    refine entails_trans loose_sepConj (entails_trans (sepConj_mono h1 (loose_words32 ws (a + 4#64))) ?_)
    rintro _ ⟨g1, g2, hd, rfl, ⟨w', h3⟩, ⟨ws', h4⟩⟩
    dsimp only at h4
    rw [pure_sepConj] at h4
    refine ⟨w' :: ws', ?_⟩
    dsimp only
    rw [pure_sepConj]
    exact ⟨by simp only [List.length_cons, h4.1], g1, g2, hd, rfl, h3, h4.2⟩

/-- The free stretches hold what they hold. -/
theorem free_stays {W : Nat → Prop} (M : LMap) (S : BitVec 64) (lsp : List (BitVec 64)) (lw : List (BitVec 32)) (sb : BitVec 64) (sbuf : List (BitVec 8)) (hl : 8 * lsp.length ≤ 2 ^ 64) :
    Loose W (FreeCells M S lsp lw sb sbuf) ⊢ ∃∗ lsp' : List (BitVec 64), ∃∗ lw' : List (BitVec 32), ∃∗ sbuf' : List (BitVec 8),
      ⌜lsp'.length = lsp.length ∧ lw'.length = lw.length ∧ sbuf'.length = sbuf.length⌝ ∗ FreeCells M S lsp' lw' sb sbuf' := by
  unfold FreeCells
  have h1 : Loose W (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S ↦₆₄* lsp) ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = lsp.length⌝ ∗ (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S ↦₆₄* ws) :=
    entails_trans (loose_to_region (words64_region _ _ hl)) (ConLecheX86.F2.Again.Restart.region_words _ _ hl)
  have h2 : Loose W (X2Fits (at' S M.x2)) ⊢ X2Fits (at' S M.x2) := loose_pure
  refine entails_trans loose_sepConj (entails_trans (sepConj_mono h2 (entails_trans loose_sepConj (sepConj_mono h1 (entails_trans loose_sepConj (sepConj_mono loose_region (entails_trans loose_sepConj (sepConj_mono (loose_words32 _ _) loose_bytes))))))) ?_)
  rintro _ ⟨g0, _, hd0, rfl, hx, g1, _, hd1, rfl, ⟨lsp', h2⟩, g3, _, hd2, rfl, h3, g5, g6, hd3, rfl, ⟨lw', h4⟩, ⟨sbuf', h5⟩⟩
  dsimp only at h2 h4 h5
  rw [pure_sepConj] at h2 h4 h5
  refine ⟨lsp', lw', sbuf', ?_⟩
  dsimp only
  rw [pure_sepConj]
  exact ⟨⟨h2.1, h4.1, h5.1.1⟩, g0, _, hd0, rfl, hx, g1, _, hd1, rfl, h2.2, g3, _, hd2, rfl, h3, g5, g6, hd3, rfl, h4.2, h5.2⟩

/-! ## The pure facts -/

theorem pureW_congr {L2 : ConLecheX86.Model.Lim2} {O : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer L2} {M : LMap} {S B : BitVec 64} {σ : St L2} {g g' : DG O} (hw : g'.w = g.w) (hp : g'.phi = g.phi)
    (h : PureW O M S B σ g) : PureW O M S B σ g' := by
  unfold PureW at h ⊢
  rw [hw, hp]; exact h

/-- **The view's pure facts with other entries in the room of the questions asked later**, when none of them counts. -/
theorem pureW_later {L2 : ConLecheX86.Model.Lim2} {O : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer L2} {M : LMap} {S B : BitVec 64} {σ : St L2} {g : DG O} {l : ConLecheX86.Hand.Kept.FrLater.Img}
    (h : PureW O M S B σ g) (hs : ConLecheX86.Hand.Kept.FrLater.Same g.w.kept.mem.fr.later l) (hn : l.n = 0#64) : PureW O M S B σ (ConLecheX86.Hand.Compose.LaterKept.gL O g l) := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hacc, h6⟩ := h
  have hl : l.ws.length = ConLecheX86.Hand.Kept.FrLater.CAP := Eq.trans hs (ConLecheX86.Hand.Compose.LaterKept.ok_later h5).1
  refine ⟨⟨h1, h2, h3, h4, ConLecheX86.Hand.Compose.LaterKept.keptOK_L h5 (ConLecheX86.Hand.Kept.FrLater.Holds.none hl hn)⟩, fun ha => ?_, h6⟩
  obtain ⟨a1, a2, a3, a4⟩ := hacc ha
  exact ⟨a1, a2, a3, ConLecheX86.Hand.Compose.LaterKept.keptAccW_L a4 hs⟩

theorem pinsPure_buf {L2 : ConLecheX86.Model.Lim2} {σ : St L2} {S pins sb : BitVec 64} {sbuf sbuf' : List (BitVec 8)} {cap : Nat} (hl : sbuf'.length = sbuf.length)
    (h : ConLecheX86.F2.Compose.OuterPins.C16.PinsPure σ (ConLecheX86.Compose.FrPost.C16.pinsEntry S pins sb sbuf cap)) :
    ConLecheX86.F2.Compose.OuterPins.C16.PinsPure σ (ConLecheX86.Compose.FrPost.C16.pinsEntry S pins sb sbuf' cap) := by
  obtain ⟨h1, h2, h3, ⟨h4, h5, h6, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, ⟨h4, h5, (show sbuf'.length = cap from hl.trans h6), h7⟩, h8⟩

theorem sat_pure_front {φ : Prop} {P : SepProp} {m : Mem 64} (h : m ⊨ ⌜φ⌝ ∗ P) : φ ∧ m ⊨ P := by
  obtain ⟨g, hp, hm⟩ := h
  rw [pure_sepConj] at hp
  exact ⟨hp.1, g, hp.2, hm⟩

/-- Places and sizes of two images are the same. -/
structure SamePlaces (img img' : StoreImg2) (tv tv' : StoreTImg) : Prop where
  us : img'.us.length = img.us.length
  app : SameHot img.tapp img'.tapp
  lam : SameHot img.tlam img'.tlam
  pi : SameHot img.tpi img'.tpi
  gen : SameGen tv.gen tv'.gen
  bvb : tv'.bv.base = tv.bv.base
  bvn : tv'.bv.slots.length = tv.bv.slots.length

theorem owns_store_again {S B : BitVec 64} {img img' : StoreImg2} {tv tv' : StoreTImg} (h : Fits img tv) (hs : SamePlaces img img' tv tv') :
    Owns (StoreCells2 B S img' ∗ wT.cells S tv') (storeD S B img.us.length img.tapp.base img.tapp.slots.length img.tlam.base img.tlam.slots.length img.tpi.base img.tpi.slots.length tv.gen.base
      tv.gen.slots.length tv.bv.base tv.bv.slots.length) := by
  have h' := owns_store S B img' tv' ⟨by rw [hs.us]; exact h.us, by rw [hs.app.len]; exact h.app, by rw [hs.lam.len]; exact h.lam, by rw [hs.pi.len]; exact h.pi, by rw [hs.bvn]; exact h.bv⟩
  rwa [hs.us, hs.app.base, hs.app.len, hs.lam.base, hs.lam.len, hs.pi.base, hs.pi.len, hs.gen.base, hs.gen.len, hs.bvb, hs.bvn] at h'

/-! ## The view once more -/

/-- **The places of the fold's start**, in the numbers of the call: what `Outside1` is asked with. -/
structure AtPlaces {L2 : ConLecheX86.Model.Lim2} (p : Places) (L : Nat) (a : CallArgs) (inl : Nat) (σ : St L2) (hs : List (BitVec 32)) (d : ConLecheX86.Prove.F1.Decl.DeclImg) (ob : BitVec 64)
    (os : List (BitVec 32)) : Prop where
  S : ConLecheX86.Prove.F9.ClCheck.Wof a = p.S
  nh : p.nh = hs.length
  hfit : 4 * hs.length ≤ 2 ^ 64
  ib : p.ib = p.S + BitVec.ofNat 64 (small L).inst
  n : p.n = 8 * (2 ^ ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM (small L) inl + 2 ^ ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM (small L) inl)
  db : p.db = d.db
  dl : p.dl = 8 * d.dw.length
  bb : p.bb = d.bb
  bl : p.bl = 8 * d.bw.length
  ob : p.ob = ob
  ol : p.ol = 4 * os.length
  dfit : p.dl ≤ 2 ^ 64
  bfit : p.bl ≤ 2 ^ 64
  ofit : p.ol ≤ 2 ^ 64
  psz : σ.pst.buf.size ≤ 2 ^ 64
  pin : ∀ x : BitVec 64, (x - a.pins).toNat < σ.pst.buf.size → ¬ InRegion p.W p.L x
  cls : Supp (Kq p) (ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes)
  tab : Supp (Kq p) ConLecheX86.Prove.PinsC16.PinTabs

/-- The fold's view with DECL, BLOCK and ORDER. -/
noncomputable def startV {L2 : ConLecheX86.Model.Lim2} (L Lw : Nat) (S B : BitVec 64) (σ : St L2) (g : DG (OFM (L2 := L2) (small L) Lw)) (d : ConLecheX86.Prove.F1.Decl.DeclImg) (ob : BitVec 64)
    (os : List (BitVec 32)) : SepProp :=
  (ConLecheX86.Prove.F1.Decl.DeclCells S d ∗ VW (OFM (L2 := L2) (small L) Lw) (small L) S B σ g) ∗ ConLecheX86.Prove.F9.Decl.OrderCells S ob os

set_option maxHeartbeats 1000000 in
/-- **The fold's view, true once more of a later memory.** `Fl` is what stands beside it and may hold any bytes (the stack, the arena's room above its limit); `Fr` is any other
assertion on the same heap: it holds with other bytes in `Outside1`. -/
theorem second_view {L2 : ConLecheX86.Model.Lim2} {p : Places} {L Lw : Nat} {B : BitVec 64} {inl : Nat} {σ : St L2} {st : ConLecheX86.Model.Store} {img img' : StoreImg2} {tv tv' : StoreTImg}
    {lsp : List (BitVec 64)} {lw : List (BitVec 32)} {hs : List (BitVec 32)} {wi : ConLecheX86.Prove.F1.PgView.LImg} {a : CallArgs} {cg : ConLecheX86.Compose.OuterCap.CapG} {d : ConLecheX86.Prove.F1.Decl.DeclImg}
    {ob : BitVec 64} {os : List (BitVec 32)} {Fl Fr G : SepProp} {m0 m1 : DataMem} (Lws : ConLecheX86.F2.Prove.View.WholeLaws L2) (hp : AtPlaces p L a inl σ hs d ob os)
    (hf : Fits img tv) (hlsp : 8 * lsp.length ≤ 2 ^ 64) (hFl : Loose (Outside1 p) Fl ⊢ Fl)
    (hk : ConLecheX86.Check.V2.DomKeep.SameKeys m0 m1) (ho : SameOut (Outside1 p) m0 m1)
    (h0 : m0 ⊨ (startV L Lw p.S B σ (gE (small L) Lw p.S inl st img tv lsp lw hs wi a cg) d ob os ∗ Fl) ∗ Fr)
    (h1 : m1 ⊨ (StoreCells2 B p.S img' ∗ wT.cells p.S tv') ∗ G) (hsp : SamePlaces img img' tv tv') (hg : Grow2 img img')
    (hi : GenImgsOK2 σ.rs.store img' tv'.gen) (hb : BvarOK σ.rs.store tv'.bv) :
    ∃ (lsp' : List (BitVec 64)) (lw' : List (BitVec 32)) (sbuf' : List (BitVec 8)), lsp'.length = lsp.length ∧ lw'.length = lw.length ∧ sbuf'.length = wi.sbuf.length ∧
      m1 ⊨ (startV L Lw p.S B σ (gE (small L) Lw p.S inl st img' tv' lsp' lw' hs { wi with sbuf := sbuf' } a cg) d ob os ∗ Fl) ∗ Loose (Outside1 p) Fr := by
  unfold startV at h0 ⊢
  rw [view_split] at h0
  have h0' := Satisfies.mono (Entails.of_eq (by ac_rfl : _ =
    (⌜PureW (OFM (L2 := L2) (small L) Lw) (small L) p.S B σ (gE (small L) Lw p.S inl st img tv lsp lw hs wi a cg)⌝ ∗
      (⌜ConLecheX86.F2.Compose.OuterPins.C16.PinsPure σ (ConLecheX86.Compose.FrPost.C16.pinsEntry p.S a.pins wi.sbase wi.sbuf (small L).cStrbuf)⌝ ∗
        (⌜ConLecheX86.F2.Compose.OuterCap.CapPureM (small L) Lw σ cg⌝ ∗
      (((StoreCells2 B p.S img ∗ wT.cells p.S tv) ∗ (FreeCells (small L) p.S lsp lw wi.sbase wi.sbuf ∗ Fl) ∗
        (ConLecheX86.Prove.F1.Decl.DeclCells p.S d ∗ ConLecheX86.Prove.F9.Decl.OrderCells p.S ob os ∗ viewFixed (small L) p.S B inl σ st hs a lsp.length wi cg)) ∗ Fr)))))) h0
  obtain ⟨p1, h2⟩ := sat_pure_front h0'
  obtain ⟨p2, h3⟩ := sat_pure_front h2
  obtain ⟨p3, h4⟩ := sat_pure_front h3
  have hB : Supp (fun x _ => ¬ Outside1 p x.toNat) (ConLecheX86.Prove.F1.Decl.DeclCells p.S d ∗ ConLecheX86.Prove.F9.Decl.OrderCells p.S ob os ∗
      viewFixed (small L) p.S B inl σ st hs a lsp.length wi cg) :=
    supp_sepConj (decl_out d hp.db hp.dl hp.bb hp.bl hp.dfit hp.bfit) (supp_sepConj (order_out ob os hp.ob hp.ol hp.ofit)
      (viewFixed_out L B inl σ st hs a lsp.length wi cg hp.S hp.nh hp.hfit hp.ib hp.n hp.psz hp.pin hp.cls hp.tab))
  have h5 := sat_again (L1 := (∃∗ lsp' : List (BitVec 64), ∃∗ lw' : List (BitVec 32), ∃∗ sbuf' : List (BitVec 8), ⌜lsp'.length = lsp.length ∧ lw'.length = lw.length ∧ sbuf'.length = wi.sbuf.length⌝ ∗ FreeCells (small L) p.S lsp' lw' wi.sbase sbuf') ∗ Fl)
    hk ho h4 h1 (owns_store _ _ _ _ hf) (owns_store_again hf hsp) (entails_trans loose_sepConj (sepConj_mono (free_stays _ _ _ _ _ _ hlsp) hFl)) hB
  have h6 := Satisfies.mono (Entails.of_eq (by ac_rfl : _ = (∃∗ lsp' : List (BitVec 64), ∃∗ lw' : List (BitVec 32), ∃∗ sbuf' : List (BitVec 8), ⌜lsp'.length = lsp.length ∧ lw'.length = lw.length ∧ sbuf'.length = wi.sbuf.length⌝ ∗
    FreeCells (small L) p.S lsp' lw' wi.sbase sbuf') ∗ ((StoreCells2 B p.S img' ∗ wT.cells p.S tv') ∗ Fl ∗
      (ConLecheX86.Prove.F1.Decl.DeclCells p.S d ∗ ConLecheX86.Prove.F9.Decl.OrderCells p.S ob os ∗ viewFixed (small L) p.S B inl σ st hs a lsp.length wi cg) ∗ Loose (Outside1 p) Fr))) h5
  rw [sepExists_sepConj] at h6
  obtain ⟨g6, ⟨lsp', h6⟩, hm6⟩ := h6
  dsimp only at h6
  rw [sepExists_sepConj] at h6
  obtain ⟨lw', h6⟩ := h6
  dsimp only at h6
  rw [sepExists_sepConj] at h6
  obtain ⟨sbuf', h6⟩ := h6
  dsimp only at h6
  rw [sepConj_assoc] at h6
  obtain ⟨⟨e1, e3, e2⟩, h7⟩ := sat_pure_front (⟨g6, h6, hm6⟩ : m1 ⊨ _)
  refine ⟨lsp', lw', sbuf', e1, e3, e2, ?_⟩
  rw [view_split]
  have q1 : PureW (OFM (L2 := L2) (small L) Lw) (small L) p.S B σ (gE (small L) Lw p.S inl st img' tv' lsp' lw' hs { wi with sbuf := sbuf' } a cg) := by
    have h8 := ConLecheX86.F2.Compose.FrPost.SecondStart.pureW_again Lws p1 (img := img') (tv := tv') (lsp := lsp') hi.1 ⟨hb, hi.2.1, hi.2.2⟩ hg ⟨hsp.bvb, hsp.gen.base, hsp.gen.lg⟩ e1
    have h9 := pureW_later (l := ⟨0#64, 0#64, 0#64, lw'⟩) h8 e3 rfl
    exact pureW_congr rfl rfl h9
  have q2 := pinsPure_buf (sbuf' := sbuf') e2 p2
  refine Satisfies.mono ?_ h7
  refine entails_trans (entails_trans (pure_intro p3) (entails_trans (pure_intro q2) (pure_intro q1))) (Entails.of_eq ?_)
  have ev : viewFixed (small L) p.S B inl σ st hs a lsp'.length { wi with sbuf := sbuf' } cg = viewFixed (small L) p.S B inl σ st hs a lsp.length wi cg := by rw [e1]; rfl
  rw [ev]
  ac_rfl

end ConLecheX86.F2.Again
