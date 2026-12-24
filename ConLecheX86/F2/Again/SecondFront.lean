import ConLecheX86.F2.Again.SecondView
import ConLecheX86.F2.Again.AtEntry
import ConLecheX86.F2.Prove.F9.ClCheckCapSmall

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Isa.Loose ConLecheX86.Isa.OutKeep
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.Store
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.Prove.F9.ClCheckCap (FrontOutRE frontPure)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap small)
open ConLecheX86.F2.Prove.View (wT)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St DG)
open ConLecheX86.F2.Prove.F9.IfaceWholeM (VW)
open ConLecheX86.F2.Compose.FrPostM (OFM)
open ConLecheX86.F2.Compose.ValueM (mapAtOf mapAtOf_M)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.PinsM (ERec2)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.F2.Walk.Support (Supp)
open ConLecheX86.F2.Flush.Rehash (SameHot SameGen)

namespace ConLecheX86.F2.Again

variable [XHost]

/-- The layout of a witness, read as what it is. -/
abbrev gOf {a : CallArgs} (q : FrontGhost (MMi a).I) : DG (OFM (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M (mapAtOf a).Lw) := q.g0

/-- Its state of the model. -/
abbrev sOf {a : CallArgs} (q : FrontGhost (MMi a).I) : St ((mapAtOf a).M.lim2 a.b.size) := q.σ0

/-- **The places of the witness**, for `Outside1`. -/
noncomputable def placesOf (a : CallArgs) (q : FrontGhost (MMi a).I) : Places where
  W := a.work
  L := a.wlen
  S := Wof a
  B := ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a
  nh := (gOf q).w.hs.length
  ib := Wof a + BitVec.ofNat 64 (mapAtOf a).M.inst
  n := 8 * (2 ^ ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM (mapAtOf a).M a.b.size + 2 ^ ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM (mapAtOf a).M a.b.size)
  db := q.d.db
  dl := 8 * q.d.dw.length
  bb := q.d.bb
  bl := 8 * q.d.bw.length
  ob := q.ob
  ol := 4 * q.os.length
  top := (sOf q).rs.store.top

/-- What stands of the read-only parts of the call: none of them lies in the work region. -/
structure ROApart (a : CallArgs) (q : FrontGhost (MMi a).I) : Prop where
  psz : (sOf q).pst.buf.size ≤ 2 ^ 64
  pin : ∀ x : BitVec 64, (x - a.pins).toNat < (sOf q).pst.buf.size → ¬ InRegion a.work a.wlen x
  cls : Supp (Kq (placesOf a q)) (ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes)
  tab : Supp (Kq (placesOf a q)) ConLecheX86.Prove.PinsC16.PinTabs

/-- The junction's body at a witness, beside the stack's area and the arena's room. -/
noncomputable def frontBody (a : CallArgs) (q : FrontGhost (MMi a).I) (lo r : BitVec 64) : SepProp :=
  ((ConLecheX86.Prove.F9.Decl.Cells (MMi a).I (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) q.d q.σ0 q.g0 ∗ ConLecheX86.Prove.F9.Decl.OrderCells (Wof a) q.ob q.os) ∗
    memRegion lo (r.toNat - lo.toNat)) ∗ ConLecheX86.F2.Prove.F9.ClCheckCap.topRoom (mapAtOf a).M (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)

/-- The body as the view's lemma takes it. -/
theorem frontBody_eq (a : CallArgs) (q : FrontGhost (MMi a).I) (lo r : BitVec 64) : frontBody a q lo r =
    ((ConLecheX86.Prove.F1.Decl.DeclCells (Wof a) q.d ∗ VW (OFM (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M (mapAtOf a).Lw) (mapAtOf a).M (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (sOf q) (gOf q)) ∗
      ConLecheX86.Prove.F9.Decl.OrderCells (Wof a) q.ob q.os) ∗
      (memRegion lo (r.toNat - lo.toNat) ∗ ConLecheX86.F2.Prove.F9.ClCheckCap.topRoom (mapAtOf a).M (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)) := by
  rw [← sepConj_assoc]; rfl

theorem frontBody_view {a : CallArgs} {q : FrontGhost (MMi a).I} {lo r : BitVec 64} {m : DataMem} (h : m ⊨ frontBody a q lo r ∗ anyHeap) :
    m ⊨ VW (OFM (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M (mapAtOf a).Lw) (mapAtOf a).M (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (sOf q) (gOf q) ∗ anyHeap := by
  rw [frontBody_eq] at h
  refine Satisfies.mono ?_ h
  generalize VW (OFM (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M (mapAtOf a).Lw) (mapAtOf a).M (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (sOf q) (gOf q) = V
  refine entails_trans (Entails.of_eq (by ac_rfl : _ = V ∗ (ConLecheX86.Prove.F1.Decl.DeclCells (Wof a) q.d ∗ ConLecheX86.Prove.F9.Decl.OrderCells (Wof a) q.ob q.os ∗ memRegion lo (r.toNat - lo.toNat) ∗
    ConLecheX86.F2.Prove.F9.ClCheckCap.topRoom (mapAtOf a).M (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗ anyHeap))) ?_
  exact sepConj_mono_right (entails_anyHeap _)

theorem second_view_at_in {L2 : ConLecheX86.Model.Lim2} {M : LMap} {p : Places} {L Lw : Nat} (hM : M = small L) {B : BitVec 64} {inl : Nat} {σ : St L2} {st : ConLecheX86.Model.Store}
    {img img' : StoreImg2} {tv tv' : StoreTImg} {lsp : List (BitVec 64)} {lw : List (BitVec 32)} {hs : List (BitVec 32)} {wi : ConLecheX86.Prove.F1.PgView.LImg} {a : CallArgs}
    {cg : ConLecheX86.Compose.OuterCap.CapG} {d : ConLecheX86.Prove.F1.Decl.DeclImg} {ob : BitVec 64} {os : List (BitVec 32)} {Fl Fr G : SepProp} {m0 m1 : DataMem} {Reg : BitVec 64 → HeapCell → Prop} {g0 : Heap} (hK : ByKind Reg) (hp : AtPlaces p L a inl σ hs d ob os)
    (hf : Fits img tv) (hlsp : 8 * lsp.length ≤ 2 ^ 64) (hFl : Loose (Outside1 p) Fl ⊢ Fl)
    (hk : ConLecheX86.Check.V2.DomKeep.SameKeys m0 m1) (ho : SameOut (Outside1 p) m0 m1)
    (hg0 : Has g0 (((ConLecheX86.Prove.F1.Decl.DeclCells p.S d ∗ VW (OFM (L2 := L2) M Lw) M p.S B σ (gE M Lw p.S inl st img tv lsp lw hs wi a cg)) ∗
      ConLecheX86.Prove.F9.Decl.OrderCells p.S ob os) ∗ Fl)) (hr : ∀ x c, g0.phys x = some c → Reg x c) (h0 : m0 ⊨ exactly g0 ∗ Fr)
    (h1 : m1 ⊨ (StoreCells2 B p.S img' ∗ wT.cells p.S tv') ∗ G) (hsp : SamePlaces img img' tv tv') (hg : Grow2 img img')
    (hi : GenImgsOK2 σ.rs.store img' tv'.gen) (hb : BvarOK σ.rs.store tv'.bv) :
    ∃ (lsp' : List (BitVec 64)) (lw' : List (BitVec 32)) (sbuf' : List (BitVec 8)), lsp'.length = lsp.length ∧ lw'.length = lw.length ∧ sbuf'.length = wi.sbuf.length ∧
      ∃ g1 : Heap, Has g1 (((ConLecheX86.Prove.F1.Decl.DeclCells p.S d ∗ VW (OFM (L2 := L2) M Lw) M p.S B σ (gE M Lw p.S inl st img' tv' lsp' lw' hs { wi with sbuf := sbuf' } a cg)) ∗
        ConLecheX86.Prove.F9.Decl.OrderCells p.S ob os) ∗ Fl) ∧ (∀ x c, g1.phys x = some c → Reg x c) ∧ m1 ⊨ exactly g1 ∗ Loose (Outside1 p) Fr := by
  subst hM
  exact second_view_in hK (ConLecheX86.F2.Prove.View.wholeLaws L2) hp hf hlsp hFl hk ho hg0 hr h0 h1 hsp hg hi hb

/-- The arena's room may hold any bytes. -/
theorem room_stays {W : Nat → Prop} (M : LMap) (S B : BitVec 64) :
    Loose W (ConLecheX86.F2.Prove.F9.ClCheckCap.topRoom M S B) ⊢ ConLecheX86.F2.Prove.F9.ClCheckCap.topRoom M S B := by
  unfold ConLecheX86.F2.Prove.F9.ClCheckCap.topRoom
  refine entails_trans loose_exists (sepExists_elim fun wt => entails_trans loose_pure_sepConj (pure_elim fun hl => ?_))
  refine entails_trans (loose_words32 _ _) (sepExists_elim fun wt' => pure_elim fun hl' => ?_)
  exact fun g hg => ⟨wt', pure_intro (hl'.trans hl) g hg⟩

/-- The routine's post says the store's image and the tables. -/
theorem post_store {x : RsArgs} {t s : MachineData} {m : DataMem} {G : SepProp} (h : m ⊨ capRestartC.post x t s ∗ G) :
    ∃ (img' : StoreImg2) (g' : GenImg) (bv : List (BitVec 32)), (GenImgsOK2 x.st img' g' ∧ Grow2 x.img0 img' ∧ SameHot x.img0.tapp img'.tapp ∧ SameHot x.img0.tlam img'.tlam ∧
      SameHot x.img0.tpi img'.tpi ∧ SameGen x.g0 g' ∧ BvarOK x.st ⟨x.tb, bv⟩) ∧ m ⊨ (StoreCells2 x.B x.S img' ∗ wT.cells x.S ⟨⟨x.tb, bv⟩, g'⟩) ∗ anyHeap := by
  obtain ⟨_, ⟨g1, g2, hd, rfl, ⟨img', g', bv, hp⟩, hG⟩, hm⟩ := h
  dsimp only at hp
  rw [pure_sepConj] at hp
  obtain ⟨⟨p1, p2, -, p4, p5, p6, p7, -, -, p10⟩, hp⟩ := hp
  refine ⟨img', g', bv, ⟨p1, p2, p4, p5, p6, p7, p10⟩, ?_⟩
  have e : wT.cells x.S ⟨⟨x.tb, bv⟩, g'⟩ = (((x.S + 384#64) ↦₆₄ x.tb) ∗ (ConLecheX86.Prove.Store.pointsToWords32 x.tb bv)) ∗ (GenWords x.S g' ∗ (g'.base ↦₆₄* g'.slots)) := by
    rw [← genCells_words]; rfl
  rw [storeCells2_words, e]
  refine Satisfies.mono ?_ (⟨_, ⟨g1, g2, hd, rfl, hp, hG⟩, hm⟩ : m ⊨ _ ∗ G)
  unfold StateW
  refine entails_trans (Entails.of_eq (by ac_rfl : _ = ((StoreWords x.S img' ∗ StoreArrays x.B img') ∗ (((x.S + 384#64) ↦₆₄ x.tb) ∗ (ConLecheX86.Prove.Store.pointsToWords32 x.tb bv)) ∗
    (GenWords x.S g' ∗ (g'.base ↦₆₄* g'.slots))) ∗ (((x.S + 2104#64) ↦₆₄ x.p0) ∗ ((x.S + 2048#64) ↦₆₄ x.s0) ∗ ((x.S + 2144#64) ↦₆₄ x.B) ∗ ((x.S + 920#64) ↦₆₄ x.ib) ∗
      ((x.S + 640#64) ↦₆₄ x.im) ∗ x.Rst ∗ ((x.S + 57737216#64) ↦₆₄* x.ws) ∗ zeroWords x.S (restartAreas.filter fun p => p.1 ≠ bvarOff) ∗ (x.ib ↦₆₄* List.replicate (x.n / 8) 0#64) ∗ G))) ?_
  exact sepConj_mono_right (entails_anyHeap _)

/-- What is the same at the witness of the second start. -/
structure SameWitness {a : CallArgs} (q q' : FrontGhost (MMi a).I) : Prop where
  st : q'.σ0 = q.σ0
  rs : q'.rs = q.rs
  d : q'.d = q.d
  ob : q'.ob = q.ob
  os : q'.os = q.os
  hs : (gOf q').w.hs = (gOf q).w.hs
  us : (gOf q').w.img.us.length = (gOf q).w.img.us.length

/-- The places of the witness are those that the view's lemma asks for. -/
theorem atPlaces_of {a : CallArgs} {L : Nat} (hM : (mapAtOf a).M = small L) (q : FrontGhost (MMi a).I) (hs : ConLecheX86.Prove.F9.Decl.DeclShape q.d) (ho : q.os.length < 2 ^ 32)
    (hh : 4 * (gOf q).w.hs.length ≤ 2 ^ 64) (hro : ROApart a q) : AtPlaces (placesOf a q) L a a.b.size (sOf q) (gOf q).w.hs q.d q.ob q.os := by
  obtain ⟨-, -, -, -, -, hb1, hb2⟩ := hs
  exact
    { S := rfl
      nh := rfl
      hfit := hh
      ib := congrArg (fun M : LMap => Wof a + BitVec.ofNat 64 M.inst) hM
      n := congrArg (fun M : LMap => 8 * (2 ^ ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM M a.b.size + 2 ^ ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM M a.b.size)) hM
      db := rfl
      dl := rfl
      bb := rfl
      bl := rfl
      ob := rfl
      ol := rfl
      dfit := by show 8 * q.d.dw.length ≤ 2 ^ 64; lia
      bfit := by show 8 * q.d.bw.length ≤ 2 ^ 64; lia
      ofit := by show 4 * q.os.length ≤ 2 ^ 64; lia
      psz := hro.psz
      pin := hro.pin
      cls := hro.cls
      tab := hro.tab }

/-- The witness with another layout. -/
abbrev withG {a : CallArgs} (q : FrontGhost (MMi a).I) (g : (MMi a).I.G) : FrontGhost (MMi a).I := { q with g0 := g }

/-- **The front's pure facts at another layout** with the same units below the top and the same stack limit. -/
theorem frontPure_again {a : CallArgs} {S B lo : BitVec 64} {q : FrontGhost (MMi a).I} {g : (MMi a).I.G} (h : frontPure (MMi a).I a.b a.pb S B lo q)
    (hu : ∀ u, u < (sOf q).rs.store.top → (gOf (withG q g)).w.img.us.getD u 0 = (gOf q).w.img.us.getD u 0) (hl : (gOf (withG q g)).lim = (gOf q).lim) :
    frontPure (MMi a).I a.b a.pb S B lo (withG q g) := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := h
  refine ⟨q1, q2, q3, q4, fun w hw => ?_, ?_, q7, q8⟩
  · obtain ⟨a1, a2, a3, a4⟩ := q5 w hw
    exact ⟨a1, a2, a3, ConLecheX86.F2.Prove.F9.IfaceWhole.StretchW.units _ hu a4⟩
  · have q6' : lo.toNat + ConLecheX86.F2.Model.Layout.C_STACK_SLACK ≤ (gOf q).lim.toNat := q6
    show lo.toNat + ConLecheX86.F2.Model.Layout.C_STACK_SLACK ≤ (gOf (withG q g)).lim.toNat
    rw [hl]; exact q6'

/-- **The junction's fact at another layout** with the same units below the top, the same constants' table and the same outer part but STRBUF's bytes. -/
theorem eRec2_again {a : CallArgs} {q : FrontGhost (MMi a).I} {g : (MMi a).I.G} (hf : (MMi a).I.P.front a.b a.pb = .ok (q.σ0, q.rs)) (h : ERec2 a q.g0)
    (hu : ∀ u, u < (sOf q).rs.store.top → (gOf (withG q g)).w.img.us.getD u 0 = (gOf q).w.img.us.getD u 0) (he : (gOf (withG q g)).w.env = (gOf q).w.env)
    (hc : (gOf (withG q g)).o.2 = (gOf q).o.2) (hp : (gOf (withG q g)).o.1.1.p = (gOf q).o.1.1.p) (hw : (gOf (withG q g)).o.1.1.W = (gOf q).o.1.1.W) : ERec2 a g := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨fun hL => ⟨?_, fun σ' rs' hf' => ?_⟩, hp.trans h2⟩, hw.trans h3⟩
  · have h4 := (h1 hL).1
    unfold ConLecheX86.F2.Compose.FrPost.FrontEnvE.FrontEnvAt at h4 ⊢
    change (gOf (withG q g)).o.2.envScan = (gOf (withG q g)).w.env.eb + BitVec.ofNat 64 (8 * (gOf (withG q g)).w.env.et) ∧ 8 * (gOf (withG q g)).w.env.et < 2 ^ 64 ∧
      (gOf (withG q g)).w.env.eb.toNat + 8 * (gOf (withG q g)).w.env.ews.length < 2 ^ 64
    rw [he, hc]; exact h4
  · have e : σ' = q.σ0 := congrArg Prod.fst (Except.ok.inj (hf'.symm.trans hf))
    subst e
    exact ConLecheX86.Model.Store.FrontPads2.frame ((h1 hL).2 _ rs' hf') rfl hu

/-- The sizes of the image's lists. -/
theorem fits_of {a : CallArgs} (hok : ElOK a) {st : ConLecheX86.Model.Store} {img : StoreImg2} {tv : StoreTImg} (hi : StoreImgOK2 st img) (ht : wT.ok st img tv)
    (hu : img.us.length = (mapAtOf a).M.arenaLimit) : Fits img tv := by
  have hMok : (mapAtOf a).M.OK (Lof a) := by rw [mapAtOf_M hok]; exact (mapOf_is hok).ok
  have hw1 := hMok.words_le
  have hw2 := hMok.limit_le
  have hC : ConLecheX86.F2.Model.Layout.C_ARENA_WORDS = 4294967296 := rfl
  have p31 : ∀ k, k ≤ 31 → 4 * 2 ^ k ≤ 2 ^ 64 := fun k hk => by
    have : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hk
    lia
  exact ⟨by rw [hu]; lia, by rw [show img.tapp.slots.length = 2 ^ img.tapp.lg from hi.tapp.len]; exact p31 _ hi.tapp.lg_le31,
    by rw [show img.tlam.slots.length = 2 ^ img.tlam.lg from hi.tlam.len]; exact p31 _ hi.tlam.lg_le31, by rw [show img.tpi.slots.length = 2 ^ img.tpi.lg from hi.tpi.len]; exact p31 _ hi.tpi.lg_le31,
    by rw [show tv.bv.slots.length = 65536 from ht.1.len]; decide⟩

/-- The small map's end and limb space are sizes of memory. -/
theorem small_fits {a : CallArgs} (hok : ElOK a) {L : Nat} (hM : (mapAtOf a).M = small L) : (mapAtOf a).M.endB ≤ 2 ^ 63 ∧ (mapAtOf a).M.cLimb ≤ 2 ^ 63 := by
  have hMok : (mapAtOf a).M.OK (Lof a) := by rw [mapAtOf_M hok]; exact (mapOf_is hok).ok
  have hw1 := hMok.words_le
  have hC : ConLecheX86.F2.Model.Layout.C_ARENA_WORDS = 4294967296 := rfl
  rw [hM] at hw1 ⊢
  have e1 : (small L).endB = ConLecheX86.F2.Model.Layout.W_ARENA_SM + 2 ^ ConLecheX86.F2.Model.Layout.EL_UNIT_SHIFT * (small L).arenaWords := rfl
  have e2 : ConLecheX86.F2.Model.Layout.W_ARENA_SM = 10267656192 := rfl
  have e3 : 2 ^ ConLecheX86.F2.Model.Layout.EL_UNIT_SHIFT = 4 := rfl
  have e4 : (small L).cLimb = 536871424 := rfl
  exact ⟨by rw [e1, e2, e3]; lia, by rw [e4]; decide⟩

theorem second_start_in {a : CallArgs} {L : Nat} (hok : ElOK a) (hM : (mapAtOf a).M = small L) (q : FrontGhost (MMi a).I) {lo r : BitVec 64}
    (hq : frontPure (MMi a).I a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) lo q) (hE : ERec2 a q.g0) (hA : AtEntry a q.g0) (hro : ROApart a q)
    {m0 m1 : DataMem} {Fr G : SepProp} {Reg : BitVec 64 → HeapCell → Prop} {g0 : Heap} (hK : ByKind Reg) (hk : ConLecheX86.Check.V2.DomKeep.SameKeys m0 m1) (ho : SameOut (Outside1 (placesOf a q)) m0 m1)
    (hg0 : (frontBody a q lo r).holds g0) (hr : ∀ x c, g0.phys x = some c → Reg x c) (h0 : m0 ⊨ exactly g0 ∗ Fr) {x : RsArgs} {t s : MachineData} (hxS : x.S = Wof a) (hxB : x.B = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
    (hx0 : x.img0 = (gOf q).w.img) (hxg : x.g0 = (gOf q).w.tv.gen) (hxst : x.st = (sOf q).rs.store) (htb : x.tb = (gOf q).w.tv.bv.base) (h1 : m1 ⊨ capRestartC.post x t s ∗ G) :
    ∃ q' : FrontGhost (MMi a).I, SameWitness q q' ∧ frontPure (MMi a).I a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) lo q' ∧ ERec2 a q'.g0 ∧ AtEntry a q'.g0 ∧
      ∃ g1 : Heap, (frontBody a q' lo r).holds g1 ∧ (∀ x c, g1.phys x = some c → Reg x c) ∧ m1 ⊨ exactly g1 ∗ Loose (Outside1 (placesOf a q)) Fr := by
  have hg0 : Has g0 (frontBody a q lo r) := hg0
  obtain ⟨img', g', bv, ⟨p1, p2, p4, p5, p6, p7, p10⟩, h2⟩ := post_store h1
  rw [hxS, hxB] at h2
  rw [hx0] at p2 p4 p5 p6
  rw [hxg] at p7
  rw [hxst] at p1 p10
  rw [htb] at p10 h2
  obtain ⟨⟨hio, htv, -, -, hko⟩, hhs⟩ := ConLecheX86.F2.Prove.F9.IfaceWholeM.inv_ofW _ _ _ _ _ _ _ _ (frontBody_view (Satisfies.mono (sepConj_mono (by rintro _ rfl; exact hg0) (entails_anyHeap _)) h0))
  obtain ⟨hend, hlim⟩ := small_fits hok hM
  obtain ⟨⟨st, img, tv, lsp, lw, hs, wi, cg, hg⟩, hSP⟩ := hA
  have hf := fits_of hok hio htv hSP.us
  have hP := atPlaces_of hM q hq.2.1 hq.2.2.1 (by lia) hro
  have hl8 : 8 * (gOf q).w.kept.lsp.length ≤ 2 ^ 64 := by rw [hko.2.limbLen]; lia
  have htop : (gOf q).w.img.top = (sOf q).rs.store.top := hio.top
  have hbl : bv.length = (gOf q).w.tv.bv.slots.length := p10.len.trans htv.1.len.symm
  have hold : ∀ u, u < (sOf q).rs.store.top → img'.us.getD u 0 = (gOf q).w.img.us.getD u 0 := fun u hu => p2.old u (htop ▸ hu)
  rw [frontBody_eq] at hg0
  have hg' : gOf q = gE (mapAtOf a).M (mapAtOf a).Lw (Wof a) a.b.size st img tv lsp lw hs wi a cg := hg
  have e1 : (gOf q).w.img = img := by rw [hg']; rfl
  have e2 : (gOf q).w.tv = tv := by rw [hg']; rfl
  have e3 : (gOf q).w.hs = hs := by rw [hg']; rfl
  have e4 : (gOf q).w.kept.lsp = lsp := by rw [hg']; rfl
  rw [hg'] at hg0
  rw [e1] at p2 p4 p5 p6 hf
  rw [e2] at p7 p10 h2 hbl hf
  rw [e3] at hP
  rw [e4] at hl8
  obtain ⟨lsp', lw', sbuf', f1, f2, f3, g1, h3, hr1, hm1⟩ := second_view_at_in (p := placesOf a q) (L2 := (mapAtOf a).M.lim2 a.b.size) (Lw := (mapAtOf a).Lw) (B := ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
    (tv' := ⟨⟨tv.bv.base, bv⟩, g'⟩) (Fl := memRegion lo (r.toNat - lo.toNat) ∗ ConLecheX86.F2.Prove.F9.ClCheckCap.topRoom (mapAtOf a).M (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a))
    hM hK hP hf hl8 (entails_trans loose_sepConj (sepConj_mono loose_region (room_stays _ _ _))) hk ho hg0 hr h0 h2 ⟨p2.len, p4, p5, p6, p7, rfl, hbl⟩ p2 p1 p10
  refine ⟨withG q (gE (mapAtOf a).M (mapAtOf a).Lw (Wof a) a.b.size st img' ⟨⟨tv.bv.base, bv⟩, g'⟩ lsp' lw' hs { wi with sbuf := sbuf' } a cg), ⟨rfl, rfl, rfl, rfl, rfl, e3.symm, ?_⟩,
    frontPure_again hq hold ?_, eRec2_again hq.1 hE hold ?_ ?_ ?_ ?_, ⟨⟨st, img', _, lsp', lw', hs, _, cg, rfl⟩, ?_⟩, g1, ?_, hr1, hm1⟩
  · rw [e1]; exact p2.len
  · rw [hg']; rfl
  · rw [hg']; rfl
  · rw [hg']; rfl
  · rw [hg']; rfl
  · rw [hg']; rfl
  · change StorePlaces (mapAtOf a).M (Wof a) (gOf q).w.img (gOf q).w.tv at hSP
    rw [e1, e2] at hSP
    exact ⟨p2.len.trans hSP.us, p4.base.trans hSP.app, Nat.le_trans (Nat.le_of_eq p4.lg) hSP.appLg, p5.base.trans hSP.lam, Nat.le_trans (Nat.le_of_eq p5.lg) hSP.lamLg,
      p6.base.trans hSP.pi, Nat.le_trans (Nat.le_of_eq p6.lg) hSP.piLg, p7.base.trans hSP.gen, Nat.le_trans (Nat.le_of_eq p7.lg) hSP.genLg, hSP.bv⟩
  · show Has g1 _
    rw [frontBody_eq]; exact h3

end ConLecheX86.F2.Again
