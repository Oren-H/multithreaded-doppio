import ConLecheX86.F2.Prove.F1.OwnRec
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.Prove.F9.FlushIface
import ConLecheX86.M2.FlushEnv
import ConLecheX86.F2.Flush.TiledS2Flush
import ConLecheX86.F2.Store.TiledEnd2
import ConLecheX86.F2.Store.PackedEdge2
import ConLecheX86.F2.Store.PadsBelow2
import ConLecheX86.F2.Store.BehindKeep
import ConLecheX86.F2.Prove.F9.DeclStepInl
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.Prove.F11.BelowKeep.Base
import ConLecheX86.Compose.BelowTop.Final
import ConLecheX86.Prove.F9.DeclStepNames
import ConLecheX86.Prove.F9.BoolsLow
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.TiledS2
import ConLecheX86.Prove.F9.FlushInstW
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeMR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Store
open_if_ns ConLecheX86.F2.Model
open ConLecheX86.Link.Kept (DecKept RenAt mapM_ren)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR RecLiveW RecHandlesW LiveN LiveE LiveW GrowsW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Prove.F9.FlushInst
open_if_ns ConLecheX86.Prove.F9.FlushInst
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.FlushInst

end ConLecheX86.F2.Prove.F9.FlushInst

namespace ConLecheX86.F2.Prove.F9.FlushInst
open_if_ns ConLecheX86.Prove.F9.FlushInst
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.FlushInst

section
variable [X86WP.XHost] {L2 : Lim2} (O : Outer L2)

/-! ## 2. The cap words, the tiling fact, the persistent records, the flush's store part -/

/-- **The two cap words the flush interface reads**, as projections of the outer part's ghost: the promotion top
(`S_PROMO_TOP`) and the scratch base (`S_SCR_BASE`, the word at `S + 2048`). An install keeps both (only
`cap_tiers` and the flush write them). -/
structure CapView where
  pt : O.O → Nat
  sb : O.O → Nat
  pt_grows : ∀ σ o σ' o', O.grows σ o σ' o' → pt o' = pt o
  sb_grows : ∀ σ o σ' o', O.grows σ o σ' o' → sb o' = sb o
  /-- the promotion limit (`S_PROMO_LIMIT`), which `cap_tiers` sets to the scratch base -/
  pl : O.O → Nat
  pl_grows : ∀ σ o σ' o', O.grows σ o σ' o' → pl o' = pl o
  /-- the scan mark (`S_ENV_SCAN`) as the word the cap part holds; no declaration step writes it -/
  es : O.O → BitVec 64
  es_grows : ∀ σ o σ' o', O.grows σ o σ' o' → es o' = es o
  ae : O.O → Nat
  ae_grows : ∀ σ o σ' o', O.grows σ o σ' o' → ae o' = ae o

variable {O} (C : CapView O)

/-- **The well-known names and the two inline handles lie below `P`.** -/
abbrev WkInlBelow (σ : St L2) (P : Nat) : Prop := (∀ k, σ.wk.get k < P) ∧ σ.inl.1 < P ∧ σ.inl.2 < P

/-- **The scan mark as a CREC word offset in ENV**: `(S_ENV_SCAN - eb) / 8`. -/
def scanW (g : DG O) : Nat := (C.es g.o - g.w.env.eb).toNat / 8

/-- **The records below the scan mark**: the
first `n` records of ENV, where record `n` starts at the scan mark. Each of them has its handles below `sb`, its words below the top, and, if it is an IND with a table, its table's
words below the top and the table's handles below `sb`. Stated with the bounds so that a step which keeps ENV's words
below the old top keeps it (`ScanBelow.step`); with the offsets increasing (`EnvRep.off_mono`) it gives the facts by
offset (`ScanBelow.of_lt`). -/
def ScanBelow (σ : St L2) (e : ConLecheX86.Prove.Env.EnvImg) (ss sb : Nat) : Prop :=
  ∃ n, n ≤ e.off.length ∧ n ≤ σ.env.consts.size ∧ (e.off[n]?).getD e.et = ss ∧
    ∀ k, k < n → ∀ (c : CInfoH) (o : Nat), σ.env.consts[k]? = some c → e.off[k]? = some o →
      (∀ h ∈ CInfoH.hs c, h < sb) ∧ o + 6 ≤ e.et ∧
      (ConLecheX86.Prove.Env.kindOf e.ews o = 4 → ConLecheX86.Prove.Env.c5Of e.ews o ≠ 0 →
        ConLecheX86.Prove.Env.c5Of e.ews o + ConLecheX86.Prove.Env.tableWords
            (ConLecheX86.Prove.Store.fld (e.ews.getD (ConLecheX86.Prove.Env.c5Of e.ews o) 0) 32 32) ≤ e.et ∧
          ∀ h ∈ ProjTableH.hs (ConLecheX86.Prove.Env.tableAt e.ews (ConLecheX86.Prove.Env.c5Of e.ews o) c), h < sb)

/-- **A step that grows ENV keeps the records below the scan mark**: the constants and the offsets as prefixes, the
first new record at the old top, ENV's words below the old top in place, the top not lower. -/
theorem ScanBelow.step {σ σ' : St L2} {e e' : ConLecheX86.Prove.Env.EnvImg} {ss sb : Nat}
    (hcons : σ.env.consts.toList <+: σ'.env.consts.toList) (hoff : e.off <+: e'.off)
    (hnew : (e'.off[e.off.length]?).getD e'.et = e.et)
    (hews : ∀ j, j < e.et → e'.ews.getD j 0#64 = e.ews.getD j 0#64) (het : e.et ≤ e'.et)
    (h : ScanBelow σ e ss sb) : ScanBelow σ' e' ss sb := by
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ := h
  have hlc : σ.env.consts.size ≤ σ'.env.consts.size := by
    have := hcons.length_le
    simp only [Array.length_toList] at this
    exact this
  refine ⟨n, Nat.le_trans hn1 hoff.length_le, Nat.le_trans hn2 hlc, ?_, ?_⟩
  · rcases Nat.lt_or_ge n e.off.length with hlt | hge
    · rw [ConLecheX86.Prove.F9.FlushInst.prefix_get? hoff hlt]
      rw [List.getElem?_eq_getElem hlt] at hn3 ⊢
      exact hn3
    · have hn : n = e.off.length := Nat.le_antisymm hn1 hge
      rw [hn, hnew]
      rw [hn, List.getElem?_eq_none (Nat.le_refl _)] at hn3
      exact hn3
  · intro k hk c o hc ho
    have hk1 : k < e.off.length := Nat.lt_of_lt_of_le hk hn1
    have hk2 : k < σ.env.consts.toList.length := by
      simp only [Array.length_toList]; exact Nat.lt_of_lt_of_le hk hn2
    have hc0 : σ.env.consts[k]? = some c := by
      rw [← Array.getElem?_toList] at hc ⊢
      rw [ConLecheX86.Prove.F9.FlushInst.prefix_get? hcons hk2] at hc
      exact hc
    have ho0 : e.off[k]? = some o := by
      rw [ConLecheX86.Prove.F9.FlushInst.prefix_get? hoff hk1] at ho
      exact ho
    obtain ⟨a1, a2, a3⟩ := hn4 k hk c o hc0 ho0
    have hw : ConLecheX86.Prove.Env.AgreeBelow e.ews e'.ews e.et := fun j hj => hews j hj
    have hkind : ConLecheX86.Prove.Env.kindOf e'.ews o = ConLecheX86.Prove.Env.kindOf e.ews o := by
      unfold ConLecheX86.Prove.Env.kindOf; rw [hw o (by omega)]
    have hc5 : ConLecheX86.Prove.Env.c5Of e'.ews o = ConLecheX86.Prove.Env.c5Of e.ews o := by
      unfold ConLecheX86.Prove.Env.c5Of; rw [hw (o + 5) (by omega)]
    refine ⟨a1, by omega, fun h4 h5 => ?_⟩
    rw [hkind] at h4
    rw [hc5] at h5 ⊢
    obtain ⟨b1, b2⟩ := a3 h4 h5
    have hhead : e'.ews.getD (ConLecheX86.Prove.Env.c5Of e.ews o) 0 =
        e.ews.getD (ConLecheX86.Prove.Env.c5Of e.ews o) 0 :=
      hw _ (by unfold ConLecheX86.Prove.Env.tableWords at b1; omega)
    rw [hhead, ConLecheX86.Prove.Env.tableAt_frame c b1 hw]
    exact ⟨by omega, b2⟩

/-- **The records below the scan mark, by offset**: with the offsets increasing, a record whose offset is below the
mark is one of the first `n`. -/
theorem ScanBelow.of_lt {σ : St L2} {e : ConLecheX86.Prove.Env.EnvImg} {ss sb : Nat} (h : ScanBelow σ e ss sb)
    (hmono : e.off.Pairwise (· < ·)) {k : Nat} {c : CInfoH} {o : Nat} (hc : σ.env.consts[k]? = some c)
    (ho : e.off[k]? = some o) (hlt : o < ss) :
    (∀ h ∈ CInfoH.hs c, h < sb) ∧ o + 6 ≤ e.et ∧
      (ConLecheX86.Prove.Env.kindOf e.ews o = 4 → ConLecheX86.Prove.Env.c5Of e.ews o ≠ 0 →
        ConLecheX86.Prove.Env.c5Of e.ews o + ConLecheX86.Prove.Env.tableWords
            (ConLecheX86.Prove.Store.fld (e.ews.getD (ConLecheX86.Prove.Env.c5Of e.ews o) 0) 32 32) ≤ e.et ∧
          ∀ h ∈ ProjTableH.hs (ConLecheX86.Prove.Env.tableAt e.ews (ConLecheX86.Prove.Env.c5Of e.ews o) c), h < sb) := by
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ := h
  have hko : k < e.off.length := by
    rcases Nat.lt_or_ge k e.off.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at ho; cases ho
  have hkn : k < n := by
    rcases Nat.lt_or_ge k n with h' | h'
    · exact h'
    · exfalso
      have hnl : n < e.off.length := Nat.lt_of_le_of_lt h' hko
      rw [List.getElem?_eq_getElem hnl] at hn3
      simp only [Option.getD_some] at hn3
      rw [List.getElem?_eq_getElem hko] at ho
      have ho' : e.off[k] = o := Option.some.inj ho
      rcases Nat.eq_or_lt_of_le h' with he | hlt'
      · subst he; omega
      · have := List.pairwise_iff_getElem.mp hmono n k hnl hko hlt'
        omega
  exact hn4 k hkn c o hc ho

/-- **The scan mark sits at a record** when it is below ENV's top. -/
theorem ScanBelow.scan_at {σ : St L2} {e : ConLecheX86.Prove.Env.EnvImg} {ss sb : Nat} (h : ScanBelow σ e ss sb)
    (hlt : ss < e.et) : ∃ k : Nat, e.off[k]? = some ss := by
  obtain ⟨n, hn1, -, hn3, -⟩ := h
  rcases Nat.lt_or_ge n e.off.length with h' | h'
  · refine ⟨n, ?_⟩
    rw [List.getElem?_eq_getElem h'] at hn3 ⊢
    simp only [Option.getD_some] at hn3
    rw [hn3]
  · rw [List.getElem?_eq_none h'] at hn3
    simp only [Option.getD_none] at hn3
    omega

/-- **The scan facts at ENV's top** (`ss = et`, every record): at the entry (`entry_layout` writes
`S_ENV_SCAN := S_ENV_TOP`) and after the promotion (`afterG` writes `S_ENV_SCAN := eb + 8 * et`). The record
bounds come from the environment relation (`crec`, `tables_in`); the handles of the constants and tables from
the caller. -/
theorem ScanBelow.top_of_rep {σ : St L2} {st V img} {e : ConLecheX86.Prove.Env.EnvImg} {sb : Nat}
    (hrep : F2.Prove.Env.EnvRep st V img e) (hcs : σ.env.consts = V.base.consts)
    (hc : ∀ c ∈ V.base.consts.toList, ∀ h ∈ CInfoH.hs c, h < sb)
    (ht : ∀ t ∈ V.base.tables.toList, ∀ h ∈ ProjTableH.hs t, h < sb) :
    ScanBelow σ e e.et sb := by
  refine ⟨e.off.length, Nat.le_refl _, ?_, ?_, ?_⟩
  · simp [hcs, hrep.off_len]
  · rw [List.getElem?_eq_none (Nat.le_refl _)]
    rfl
  · intro k hk c o hc' ho
    rw [hcs] at hc'
    refine ⟨hc c (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hc')), (hrep.crec k c o hc' ho).1,
      fun h4 h5 => ⟨hrep.tables_in k c o hc' ho h4 h5, ht _ ?_⟩⟩
    have hk' : k < V.base.consts.size := by rw [← hrep.off_len]; exact hk
    rw [hrep.tables]
    refine List.mem_filterMap.mpr ⟨k, List.mem_range.mpr hk', ?_⟩
    unfold ConLecheX86.Prove.Env.tableOfK
    simp [hc', ho, h4, h5]

structure TiledB (σ : St L2) (g : DG O) : Prop where
  tiled : σ.rs.store.TiledS2 (C.pt g.o)
  pos : 1 ≤ C.pt g.o
  pt_sb : C.pt g.o ≤ C.sb g.o
  sb_lt : C.sb g.o ≤ 2 ^ 32
  sb_cap : C.sb g.o ≤ σ.rs.store.cap
  wkinl : WkInlBelow σ (C.pt g.o)
  /-- the promotion limit is the scratch base (`cap_tiers` writes both; nothing else writes `S_PROMO_LIMIT`) -/
  pl_sb : C.pl g.o = C.sb g.o
  /-- the scan mark is a CREC word address in ENV: `S_ENV_SCAN - eb` is a multiple of 8 -/
  es_dvd : 8 ∣ (C.es g.o - g.w.env.eb).toNat
  /-- the scan mark is at or below ENV's top (`ZoneOK.scan`) -/
  ss_le : (C.es g.o - g.w.env.eb).toNat / 8 ≤ g.w.env.et
  /-- ENV's words lie below `2^64` -/
  env_fit : g.w.env.eb.toNat + 8 * g.w.env.ews.length < 2 ^ 64
  /-- the records below the scan mark -/
  scan_below : ScanBelow σ g.w.env (scanW C g) (C.sb g.o)
  /-- TiledW stage 2: no node in the zone between the promotion top
  and the scratch base. Set where the store is retopped to the scratch base (the entry, the flush's zero step),
  kept by a declaration step because it changes nothing below the old top. -/
  z_empty : ∀ h : Handle, C.pt g.o ≤ h → h < C.sb g.o → σ.rs.store.nodes[h]? = none
  /-- the store's top is at or above the scratch base (the retop writes it; a declaration step only grows it) -/
  sb_top : C.sb g.o ≤ σ.rs.store.top
  /-- the store's nodes lie below its top and its index points at its nodes -/
  stok : ConLecheX86.Prove.F11.BelowKeep.StOK σ.rs.store
  /-- every constant's name is below the promotion top: names are the front's handles, a step's new constant is named by
  its `LiveF` record, and the promotion keeps every handle below the scratch base -/
  names_low : ∀ (k : Nat) (c : CInfoH), σ.env.consts[k]? = some c → c.cv.name < C.pt g.o
  /-- the dead fire records at or above the scan mark have live handles, for any words agreeing with ENV below its
  top and any store whose top is not lower and which keeps this one's nodes -/
  fire_dead : ∀ (k o : Nat), g.w.env.off[k]? = some o → scanW C g ≤ o →
    ∀ (ws : List (BitVec 64)) (st : Store), (∀ j, j < g.w.env.et → ws.getD j 0#64 = g.w.env.ews.getD j 0#64) →
      σ.rs.store.top ≤ st.top → (∀ x, (σ.rs.store.node? x).isSome → (st.node? x).isSome) →
        ConLecheX86.Prove.Env.Laid.FireDead ws st o
  cap_end : σ.rs.store.cap = C.ae g.o
  /-- **the empty level list and the two boolean constants are interned below the promotion top**: one existential, by
  NODE VALUE, so a step pays it from the node agreement below the top alone (`BoolsLow.mono`). That EVERY
  handle holding such a node is below the top follows at the consumer from the store's interning, so it is not
  a field here -/
  bools_low : ConLecheX86.Prove.Cap16.ZeroAfter.BoolsLow σ.rs.store σ.wk (C.pt g.o)
  /-- **the two inline handles decode**: the
  anonymous name sits at `σ.inl.1` and the zero level at `σ.inl.2`. `wkinl` (the sixth field) says WHERE the two
  handles sit; this says WHAT they decode to, which no other field gives. It is `BInv.inl`'s statement at this
  state -/
  inl : ConLecheX86.Link.InlineOK σ.rs.store σ.inl.1 σ.inl.2
  /-- **every pinned slot that decodes holds a handle below the promotion top**: a raw slot (`BV.r`) is read by `Dec` as a bare number, with no store and
  no decode, so it is kept for free and is excluded from the statement rather than bounded -/
  pins_low : PinsLow g.w.hs (C.pt g.o)
  pt_edge : ConLecheX86.Model.Store.EdgeZAt σ.rs.store g.w.img.us (C.pt g.o)
  pt_pads : ConLecheX86.Model.Store.PadsBelow σ.rs.store g.w.img.us (C.pt g.o)
  /-- **behind every node of three units that ends below the promotion top three more units lie below the scratch
  base**: the promotion's look-ups behind the younger child stay in the zone. Set at the first entry by the zone's
  size, at the promotion's end by the promoted image's `behind`, kept by a step that keeps the nodes below the top -/
  pt_room : ConLecheX86.Prove.Store.RoomAt σ.rs.store (C.pt g.o) (C.sb g.o)
  /-- **the scratch base lies at least two units below the arena's end** (true by the map's numbers at the first entry;
  both words are never written again): the units behind a node that ends at the promotion top are units of the arena -/
  sb_room : C.sb g.o + 2 ≤ C.ae g.o
  /-- **the arena's floor lies at or below the promotion top** (set at the first entry, where the promotion top is the front's top; the floor never moves and the promotion top never goes down) -/
  fl_pt : g.w.img.fl ≤ C.pt g.o

/-- **The tiling fact between two records**: `TiledB`, and the pairs' second home is empty at the present number (`drv_fold` raises the number behind every record). The flush needs it: it leaves
the second home's words as they are, and its state's second home is the empty one. -/
structure TiledW (σ : St L2) (g : DG O) : Prop extends TiledB C σ g where
  second : σ.rs.second = ∅

/-- **The scan mark is `eb + 8 * scanW`**: `ScanCell`'s address form, from `TiledW.es_dvd`. -/
theorem TiledW.es_eq {σ : St L2} {g : DG O} (h : TiledW C σ g) :
    C.es g.o = g.w.env.eb + BitVec.ofNat 64 (8 * scanW C g) := by
  unfold scanW
  rw [Nat.mul_div_cancel' h.es_dvd]
  have hb : BitVec.ofNat 64 (C.es g.o - g.w.env.eb).toNat = C.es g.o - g.w.env.eb :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (C.es g.o - g.w.env.eb).isLt])
  rw [hb, BitVec.add_comm, BitVec.sub_add_cancel]

/-- **A live record of the persistent tier** (`FlushI.LiveF` at the whole view). -/
def LiveFW (σ : St L2) (g : DG O) (r : DeclH) : Prop := ConLecheX86.F2.Prove.F9.IfaceWhole.LiveGW O σ g r ∧ ConLecheX86.Prove.F9.FlushInst.RecBelow (C.pt g.o) r

/-- **What a flush does to the store**, as the two flush laws read it: the promotion top does not go down, the
decodes and the nodes below the old top are kept, and the new state is tiled at the new top. -/
def FlStoreW (σ : St L2) (g : DG O) (σ' : St L2) (g' : DG O) : Prop :=
  C.pt g.o ≤ C.pt g'.o ∧ DecKept σ.rs.store σ'.rs.store (fun h => decide (h < C.pt g.o)) ∧
    (∀ h, h < C.pt g.o → σ'.rs.store.node? h = σ.rs.store.node? h) ∧ TiledW C σ' g'

/-- The outer part's growth out of `GrowsW`. -/
theorem growsW_o {L2 : Lim2} {O : Outer L2} {σ σ' : St L2} {g g' : DG O} (h : GrowsW O σ g σ' g') : O.grows σ g.o σ' g'.o := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -, -⟩ := h
  exact h

/-- **A step that writes words of the kept part alone**: the store, the environment, the names, the pins, the cursor and every other image stay, and the pairs' second home stays empty where it was. -/
def WordsW (σ : St L2) (g : DG O) (σ' : St L2) (g' : DG O) : Prop :=
  ∃ (rs : RState) (k : ConLecheX86.F2.Prove.View.KeptW), rs.store = σ.rs.store ∧ (σ.rs.second = ∅ → rs.second = ∅) ∧ σ' = { σ with core := rs } ∧ g' = { g with w := { g.w with kept := k } }

/-- What is said over the store's part alone goes over such a step. -/
theorem WordsW.elim {L2 : Lim2} {O : Outer L2} {σ σ' : St L2} {g g' : DG O} (h : WordsW σ g σ' g') {P : St L2 → DG O → Prop}
    (hP : ∀ (rs : RState) (k : ConLecheX86.F2.Prove.View.KeptW), P { σ with core := { rs with store := σ.core.store } } { g with w := { g.w with kept := k } }) : P σ' g' := by
  obtain ⟨rs, k, hs, -, rfl, rfl⟩ := h
  have h1 := hP rs k
  have h2 : ({ rs with store := σ.core.store } : RState) = rs := by rw [show σ.core.store = rs.store from hs.symm]
  rwa [h2] at h1

theorem WordsW.second {L2 : Lim2} {O : Outer L2} {σ σ' : St L2} {g g' : DG O} (h : WordsW σ g σ' g') (hs : σ.rs.second = ∅) : σ'.rs.second = ∅ := by
  obtain ⟨rs, k, -, h2, rfl, rfl⟩ := h
  exact h2 hs

/-- **A step of the flush relation**: the flush's store part, or words alone. -/
def FlMoveW (σ : St L2) (g : DG O) (σ' : St L2) (g' : DG O) : Prop := FlStoreW C σ g σ' g' ∨ WordsW σ g σ' g'

/-! ## 3. The laws -/

/-- A declaration step keeps the tiling fact but for the second home (`TiledB`): the store grows (`TiledTo.of_ext`), the cap words stay. -/
theorem tiledW_step {σ σ' : St L2} {g g' : DG O} (hT : TiledW C σ g) (hg : GrowsW O σ g σ' g')
    (hl : σ'.inl = σ.inl)
    (hkb : ConLecheX86.Prove.F11.BelowKeep.StOK σ.rs.store → ConLecheX86.Prove.F11.BelowKeep.StOK σ'.rs.store ∧
      (∀ h : Handle, h < σ.rs.store.top → σ'.rs.store.nodes[h]? = σ.rs.store.nodes[h]?) ∧
      σ.rs.store.top ≤ σ'.rs.store.top)
    {r : DeclH} (hrb : ConLecheX86.Prove.F9.FlushInst.RecBelow (C.pt g.o) r)
    (hnm : ∀ (k : Nat) (c : CInfoH), σ'.env.consts[k]? = some c → σ.env.consts[k]? = some c ∨ c.cv.name ∈ r.names)
    (hwf : σ.rs.store.WF2) :
    TiledB C σ' g' := by
  have hp := C.pt_grows _ _ _ _ (growsW_o hg)
  have hs := C.sb_grows _ _ _ _ (growsW_o hg)
  have hq := C.pl_grows _ _ _ _ (growsW_o hg)
  have hE := C.es_grows _ _ _ _ (growsW_o hg)
  have hA := C.ae_grows _ _ _ _ (growsW_o hg)
  have heb : g'.w.env.eb = g.w.env.eb := hg.2.2.2.2.1.1
  have het : g.w.env.et ≤ g'.w.env.et := hg.2.2.2.2.2.1
  have hlen : g'.w.env.ews.length = g.w.env.ews.length := hg.2.2.2.2.1.2.1
  have hss : scanW C g' = scanW C g := by unfold scanW; rw [hE, heb]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22,
    h23, h24, h25⟩ := hT.toTiledB
  obtain ⟨k1, k2, k3⟩ := hkb h14
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, k1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp]
    exact ConLecheX86.Model.Store.TiledS2.of_ext hg.1
      (fun h ent he hn => Nat.le_of_not_lt (fun hlt => by rw [k2 h hlt, hn] at he; cases he))
      (Nat.le_trans h3 h13) h1
  · rw [hp]; exact h2
  · rw [hp, hs]; exact h3
  · rw [hs]; exact h4
  · rw [hs, hg.1.cap]; exact h5
  · rw [hp]
    exact ⟨fun k => by rw [hg.2.2.1]; exact h6.1 k, by rw [hl]; exact h6.2.1, by rw [hl]; exact h6.2.2⟩
  · rw [hq, hs]; exact h7
  · rw [hE, heb]; exact h8
  · rw [hE, heb]; exact Nat.le_trans h9 het
  · rw [heb, hlen]; exact h10
  · rw [hss, hs]
    exact ScanBelow.step hg.2.1 hg.2.2.2.2.2.2.2.1 hg.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hg.2.2.2.2.2.2.1 het h11
  · rw [hp, hs]
    intro h ha hb
    rw [k2 h (Nat.lt_of_lt_of_le hb h13)]
    exact h12 h ha hb
  · rw [hs]; exact Nat.le_trans h13 k3
  · rw [hp]
    intro k c hc
    rcases hnm k c hc with h | h
    · exact h15 k c h
    · exact hrb _ (ConLecheX86.Prove.F9.FlushInst.names_mem_hs h)
  ·
    rw [hss]
    intro k o ho hle ws st hws htop hnode
    by_cases hb : g.w.env.off.length ≤ k
    · exact hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k o hb ho ws st hws htop hnode
    · have hlt : k < g.w.env.off.length := Nat.lt_of_not_le hb
      have hob : g.w.env.off[k]? = some o := by
        obtain ⟨t, ht⟩ := hg.2.2.2.2.2.2.2.1
        rw [← ht, List.getElem?_append_left hlt] at ho; exact ho
      exact h16 k o hob hle ws st
        (fun j hj => (hws j (Nat.lt_of_lt_of_le hj het)).trans (hg.2.2.2.2.2.2.1 j hj))
        (Nat.le_trans hg.1.top htop)
        (fun x hx => hnode x (ConLecheX86.Prove.F9.IfaceWhole.ext_node_isSome hg.1 hx))
  ·
    rw [hg.1.cap, hA]; exact h17
  ·
    exact ConLecheX86.Prove.Cap16.ZeroAfter.BoolsLow.mono (fun _ _ _ e => hg.1.node? e) hg.2.2.1
      (Nat.le_of_eq hp.symm) h18
  ·
    rw [hl]; exact ConLecheX86.Link.InlineOK.ext hg.1 h19
  ·
    rw [hg.2.2.2.2.2.2.2.2.2.2.2.1, hp]; exact h20
  ·
    rw [hp]
    intro h e he hend
    have hPT : C.pt g.o ≤ σ.rs.store.top := Nat.le_trans h3 h13
    have hu := ConLecheX86.Model.Node.units_pos e.node
    have hlt : h < σ.rs.store.top := by ((try simp only [Handle] at *); omega)
    have hold : σ.rs.store.nodes[h]? = some e := by rw [← k2 h hlt]; exact he
    have hpad := ConLecheX86.F2.Store.PackedEdge.TiledS2.padAt_edge hwf h1 hold hend
    have hpad' : σ'.rs.store.PadAt (C.pt g.o - 1) := by
      refine ⟨hpad.1, fun q e' hq hcov => ?_⟩
      have hq' : q < σ.rs.store.top := by ((try simp only [Handle] at *); omega)
      rw [k2 q hq'] at hq
      exact hpad.2 q e' hq hcov
    rw [hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (C.pt g.o - 1) (by ((try simp only [Handle] at *); omega)) hpad']
    exact h21 h e hold hend
  ·
    rw [hp]
    have hPT : C.pt g.o ≤ σ.rs.store.top := Nat.le_trans h3 h13
    refine ConLecheX86.Model.Store.PadsBelow.of_grow h22 h21 hPT (fun h e he => ?_) (fun h e he => ?_)
      hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · have hlt : h < σ.rs.store.top := hwf.toWF.lt_top he
      rw [k2 h hlt]; exact he
    · rcases Nat.lt_or_ge h σ.rs.store.top with hlt | hge
      · left; rw [← k2 h hlt]; exact he
      · right; exact hge
  ·
    rw [hp, hs]
    refine h23.of_below (fun h hh => ?_)
    show (σ'.rs.store.nodes[h]?).map _ = (σ.rs.store.nodes[h]?).map _
    rw [k2 h (Nat.lt_of_lt_of_le hh (Nat.le_trans h3 h13))]
  ·
    rw [hs, hA]; exact h24
  ·
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hh, -⟩ := hg
    rw [hp, hh.2.1]; exact h25

omit [X86WP.XHost] in
/-- A node handle below the old top: its node and its liveness are kept. -/
theorem liveW_kept {σ σ' : St L2} {P : Nat} (hn : ∀ h, h < P → σ'.rs.store.node? h = σ.rs.store.node? h)
    {h : Handle} (hP : h < P) (hl : LiveW σ h) : LiveW σ' h := by
  obtain ⟨h1, h2⟩ := hl
  exact ⟨by rw [hn h hP]; exact h1, h2⟩

omit [X86WP.XHost] in
theorem liveN_kept {σ σ' : St L2} {P : Nat} (hn : ∀ h, h < P → σ'.rs.store.node? h = σ.rs.store.node? h)
    {h : Handle} (hP : h < P) (hl : LiveN σ h) : LiveN σ' h := by
  obtain ⟨h1, v, h2⟩ := hl
  exact ⟨liveW_kept hn hP h1, v, by rw [hn h hP]; exact h2⟩

omit [X86WP.XHost] in
theorem liveE_kept {σ σ' : St L2} {P : Nat} (hn : ∀ h, h < P → σ'.rs.store.node? h = σ.rs.store.node? h)
    (hk : DecKept σ.rs.store σ'.rs.store (fun h => decide (h < P))) {h : Handle} (hP : h < P) (hl : LiveE σ h) :
    LiveE σ' h := by
  obtain ⟨h1, h2⟩ := hl
  refine ⟨liveW_kept hn hP h1, ?_⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h2
  rw [hk.e h x (by simpa using hP) hx]
  rfl

omit [X86WP.XHost] in
/-- **The record stays live across a flush**: its handles are below the old top, where the flush keeps every
decode and every node. -/
theorem recLiveW_kept {σ σ' : St L2} {P : Nat} (hn : ∀ h, h < P → σ'.rs.store.node? h = σ.rs.store.node? h)
    (hk : DecKept σ.rs.store σ'.rs.store (fun h => decide (h < P))) {r : DeclH} (hb : ConLecheX86.Prove.F9.FlushInst.RecBelow P r)
    (hl : RecLiveW σ r) : RecLiveW σ' r := by
  obtain ⟨hd, hh, hctx⟩ := hl
  refine ⟨?_, ?_, hk.ctx.trans hctx⟩
  · obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp hd
    rw [ConLecheX86.Prove.F9.FlushInst.decD_kept hk (fun h hm => by simpa using hb h hm) hD]
    rfl
  · cases r with
    | axiomDecl cvF2 =>
      obtain ⟨a, b⟩ := hh
      exact ⟨liveN_kept hn (hb _ (by simp [ConLecheX86.Model.DeclH.hs, CValH.hs])) a,
        liveE_kept hn hk (hb _ (by simp [ConLecheX86.Model.DeclH.hs, CValH.hs])) b⟩
    | defnDecl cvF2 v hint =>
      obtain ⟨⟨a, b⟩, c⟩ := hh
      exact ⟨⟨liveN_kept hn (hb _ (by simp [ConLecheX86.Model.DeclH.hs, CValH.hs])) a,
        liveE_kept hn hk (hb _ (by simp [ConLecheX86.Model.DeclH.hs, CValH.hs])) b⟩,
        liveE_kept hn hk (hb _ (by simp [ConLecheX86.Model.DeclH.hs])) c⟩
    | thmDecl cvF2 v =>
      obtain ⟨⟨a, b⟩, c⟩ := hh
      exact ⟨⟨liveN_kept hn (hb _ (by simp [ConLecheX86.Model.DeclH.hs, CValH.hs])) a,
        liveE_kept hn hk (hb _ (by simp [ConLecheX86.Model.DeclH.hs, CValH.hs])) b⟩,
        liveE_kept hn hk (hb _ (by simp [ConLecheX86.Model.DeclH.hs])) c⟩
    | opaqueDecl cvF2 v =>
      obtain ⟨⟨a, b⟩, c⟩ := hh
      exact ⟨⟨liveN_kept hn (hb _ (by simp [ConLecheX86.Model.DeclH.hs, CValH.hs])) a,
        liveE_kept hn hk (hb _ (by simp [ConLecheX86.Model.DeclH.hs, CValH.hs])) b⟩,
        liveE_kept hn hk (hb _ (by simp [ConLecheX86.Model.DeclH.hs])) c⟩
    | quotDecl k cvF2 =>
      obtain ⟨a, b⟩ := hh
      exact ⟨liveN_kept hn (hb _ (by simp [ConLecheX86.Model.DeclH.hs, CValH.hs])) a,
        liveE_kept hn hk (hb _ (by simp [ConLecheX86.Model.DeclH.hs, CValH.hs])) b⟩
    | indDecl b nP => trivial

theorem stretchW_of {σ σ' : St L2} {g g' : DG O} {r : DeclH} (hr : RecHandlesW σ r)
    (hs : ∀ b (e : Entry), σ.rs.store.nodes[b]? = some e → b ∈ r.hs → (ConLecheX86.F2.Prove.F9.IfaceWhole.StretchW O σ g r → σ.rs.store.Stretch g.w.img.us 2 b) → ConLecheX86.F2.Prove.F9.IfaceWhole.StretchW O σ g r → σ'.rs.store.Stretch g'.w.img.us 2 b)
    (h : ConLecheX86.F2.Prove.F9.IfaceWhole.StretchW O σ g r) : ConLecheX86.F2.Prove.F9.IfaceWhole.StretchW O σ' g' r := by
  cases r with
  | defnDecl cv v hint =>
    obtain ⟨⟨e, he⟩, hm⟩ := ConLecheX86.F2.Prove.F9.IfaceWhole.max_root hr.1.2 hr.2
    exact hs _ e he (by rcases hm with hm | hm <;> rw [hm] <;> simp [ConLecheX86.Model.DeclH.hs, CValH.hs]) (fun h => h) h
  | thmDecl cv v =>
    obtain ⟨⟨e, he⟩, hm⟩ := ConLecheX86.F2.Prove.F9.IfaceWhole.max_root hr.1.2 hr.2
    exact hs _ e he (by rcases hm with hm | hm <;> rw [hm] <;> simp [ConLecheX86.Model.DeclH.hs, CValH.hs]) (fun h => h) h
  | opaqueDecl cv v =>
    obtain ⟨⟨e, he⟩, hm⟩ := ConLecheX86.F2.Prove.F9.IfaceWhole.max_root hr.1.2 hr.2
    exact hs _ e he (by rcases hm with hm | hm <;> rw [hm] <;> simp [ConLecheX86.Model.DeclH.hs, CValH.hs]) (fun h => h) h
  | _ => trivial

/-- **A flush keeps a live record of the persistent tier.** -/
theorem liveFW_flush {σ σ' : St L2} {g g' : DG O} {r : DeclH} (hl : LiveFW C σ g r) (hF : FlStoreW C σ g σ' g') :
    LiveFW C σ' g' r := by
  obtain ⟨hpt, hk, hn, hT⟩ := hF
  have hr := ConLecheX86.F2.Prove.F9.IfaceWhole.LiveGW.rec O hl.1
  refine ⟨(recLiveW_kept hn hk hl.2 hr).withStretch O (stretchW_of hr.2.1 (fun b e he hb h1 h2 => ?_) hl.1.2.2.2), fun h hm => Nat.lt_of_lt_of_le (hl.2 h hm) hpt⟩
  exact (h1 h2).keep hn (Nat.le_trans hpt (Nat.le_trans hT.pt_sb hT.sb_top)) (fun u hu => hT.pt_pads u (Nat.lt_of_lt_of_le hu hpt)) he (hl.2 b hb)

/-- Words of the kept part alone: what is said of the tiling behind a record stays. -/
theorem tiledB_words {σ σ' : St L2} {g g' : DG O} (hT : TiledB C σ g) (h : WordsW σ g σ' g') : TiledB C σ' g' :=
  h.elim (P := TiledB C) fun _ _ => { hT with }

/-- Words of the kept part alone: the tiling stays. -/
theorem tiledW_words {σ σ' : St L2} {g g' : DG O} (hT : TiledW C σ g) (h : WordsW σ g σ' g') : TiledW C σ' g' :=
  ⟨tiledB_words C hT.toTiledB h, h.second hT.second⟩

/-- **A step of the flush relation keeps a live record of the persistent tier.** -/
theorem liveFW_move {σ σ' : St L2} {g g' : DG O} {r : DeclH} (hl : LiveFW C σ g r) (hF : FlMoveW C σ g σ' g') : LiveFW C σ' g' r :=
  hF.elim (liveFW_flush C hl) fun h => h.elim (P := fun s d => LiveFW C s d r) fun _ _ => hl

theorem valRoots_hs {r : DeclH} : ∀ h ∈ ConLecheX86.F2.Prove.F1.Masks.valRoots r, h ∈ r.hs := by
  cases r <;> simp [ConLecheX86.F2.Prove.F1.Masks.valRoots, DeclH.hs, CValH.hs]

/-- **What the names bit says of such a record stays**: the nodes below the old promotion top stay, and both terms lie below it. -/
theorem ownRec_move {σ σ' : St L2} {g g' : DG O} {r : DeclH} (hl : LiveFW C σ g r) (ho : ConLecheX86.F2.Prove.F1.Masks.OwnRec σ.core.store r) (hF : FlMoveW C σ g σ' g') :
    ConLecheX86.F2.Prove.F1.Masks.OwnRec σ'.core.store r :=
  hF.elim (fun h => ho.below hl.1.1 (fun x hx => hl.2 x (valRoots_hs x hx)) h.2.2.1) fun h =>
    h.elim (P := fun s _ => ConLecheX86.F2.Prove.F1.Masks.OwnRec s.core.store r) fun _ _ => ho

/-- **And the tiling.** -/
theorem tiledW_move {σ σ' : St L2} {g g' : DG O} (hT : TiledW C σ g) (hF : FlMoveW C σ g σ' g') : TiledW C σ' g' :=
  hF.elim (fun h => h.2.2.2) (tiledW_words C hT)

end

/-! ## 4. The interface -/

section
variable [X86WP.XHost] (M : LMap) {L2 : Lim2} (O : Outer L2) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

/-- A declaration step at the per-map interface keeps a live record of the persistent tier: liveness by the model
law `live_kind`, the handles below the top because the top stays. -/
theorem liveFW_step (C : CapView O) {σ σ' : St L2} {g g' : DG O} {r r0 : DeclH} (hl : LiveFW C σ g r)
    (hs : ConLecheX86.Model.declStep (F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L).P r0 σ = .ok ((), σ'))
    (hg : GrowsW O σ g σ' g') : LiveFW C σ' g' r := by
  refine ⟨(F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L).live_kind σ g σ' g' r hl.1 hg, ?_⟩
  rw [ConLecheX86.Prove.F9.FlushInst.RecBelow, C.pt_grows _ _ _ _ (growsW_o hg)]
  exact hl.2

end

end ConLecheX86.F2.Prove.F9.FlushInst
