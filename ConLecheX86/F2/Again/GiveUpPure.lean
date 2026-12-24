import ConLecheX86.F2.Again.GiveUpMem
import ConLecheX86.F2.Again.AtEntry
import ConLecheX86.F2.Again.AtReading
import ConLecheX86.F2.Flush.Rehash.Again2
import ConLecheX86.F2.Store.TiledEnd2
import ConLecheX86.F2.Compose.Bridge.CcvArmsAM
import ConLecheX86.F2.Compose.FrPost.AreasZero
import ConLecheX86.Isa.Loose

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.Isa.OutKeep (SameOut)

namespace ConLecheX86.F2.Again

/-! ## The bytes of the units -/

/-- The address of byte `i` of unit `j`. -/
def unitAt (B : BitVec 64) (j i : Nat) : BitVec 64 := B + BitVec.ofNat 64 (4 * j + i)

/-- **A byte of a unit** in a memory that satisfies the units. -/
theorem unit_byte {m : DataMem} {B : BitVec 64} {us : List (BitVec 32)} {F : SepProp} (h : m ⊨ (X86WP.Heap.pointsToWords32 B us) ∗ F) {j i : Nat} (hj : j < us.length) (hi : i < 4) :
    m[unitAt B j i]? = some (UInt8.ofBitVec ((us.getD j 0#32).extractLsb' (8 * i) 8)) := by
  rw [X86WP.Heap.WordList.words32_cell B us j hj, sepConj_assoc, pointsTo32_eq_pointsToBytes] at h
  have e : (unitAt B j i - (B + BitVec.ofNat 64 (4 * j))).toNat = i := by
    unfold unitAt
    rw [← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega
  have hb := ConLecheX86.Isa.Loose.sat_byte h (x := unitAt B j i) (by rw [e]; exact hi)
  rw [hb]
  simp only [e]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl

/-- One byte of two units the same: its bits the same. -/
theorem bits_of_byte {a b : BitVec 32} {i : Nat} (h : a.extractLsb' (8 * i) 8 = b.extractLsb' (8 * i) 8) {k : Nat} (hk : k < 8) : a.getLsbD (8 * i + k) = b.getLsbD (8 * i + k) := by
  have := congrArg (fun v => v.getLsbD k) h
  simpa only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and] using this

/-- Bytes 0, 2 and 3 the same: the units differ in byte 1 at most. -/
theorem but1_of_bytes {a b : BitVec 32} (h : ∀ i, i < 4 → i ≠ 1 → a.extractLsb' (8 * i) 8 = b.extractLsb' (8 * i) 8) : But1 a b := by
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
  by_cases h1 : k / 8 = 1
  · have key : ∀ x : Fin 32, x.val / 8 = 1 → (0xFFFF00FF#32).getLsbD x.val = false := by decide
    rw [key ⟨k, hk⟩ h1, Bool.and_false, Bool.and_false]
  · have := bits_of_byte (h (k / 8) (by omega) h1) (Nat.mod_lt k (by decide))
    rw [Nat.div_add_mod] at this
    rw [this]

/-- All four bytes the same. -/
theorem unit_of_bytes {a b : BitVec 32} (h : ∀ i, i < 4 → a.extractLsb' (8 * i) 8 = b.extractLsb' (8 * i) 8) : a = b := by
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  have := bits_of_byte (h (k / 8) (by omega)) (Nat.mod_lt k (by decide))
  rwa [Nat.div_add_mod] at this

/-! ## The units of a node -/

variable {st : Store} {h : Handle} {v : Node} {j : Nat}

/-- What the fold may write lies inside the node, behind its first unit. -/
theorem foldMay_span (hm : FoldMay v h j) : h < j ∧ j < h + v.units := by
  have hu : (match v with
      | .e n => ((Node.e n).small = false → 6 ≤ (Node.e n).units) ∧ ((∃ c us, n = .const c us) → 8 ≤ (Node.e n).units)
      | .l x => 5 ≤ (Node.l x).units
      | .n x => 5 ≤ (Node.n x).units
      | _ => True) := by
    cases v with
    | e x => cases x <;> simp [Node.units, Node.words, Node.small] <;> (try split) <;> omega
    | l x => cases x <;> simp [Node.units, Node.words, Node.small]
    | n x => cases x <;> simp [Node.units, Node.words, Node.small]
    | _ => trivial
  cases v with
  | e n =>
    rcases hm with ⟨hs, hj⟩ | ⟨hc, hj⟩
    · have := hu.1 hs; simp only [Handle] at *; omega
    · have := hu.2 hc; simp only [Handle] at *; omega
  | l x => have : j = h + 4 := hm; simp only [Handle] at *; omega
  | n x => have : j = h + 4 := hm; simp only [Handle] at *; omega
  | _ => exact hm.elim

/-- No node begins inside another. -/
theorem no_inner (hwf : st.WF2) (hn : st.node? h = some v) (h1 : h < j) (h2 : j < h + v.units) {w : Node} : st.node? j ≠ some w := by
  intro hj
  obtain ⟨e1, he1, rfl⟩ := node?_eq_some hn
  obtain ⟨e2, he2, rfl⟩ := node?_eq_some hj
  have := hwf.apart h e1 j e2 he1 he2 h1
  simp only [Handle] at *
  omega

/-! ## The units at the give-up -/

/-- **The units at the give-up against those behind the reading.** -/
theorem sameBut_of_out {W : Nat → Prop} {m0 mg : DataMem} {B : BitVec 64} {us0 us : List (BitVec 32)} {F0 F : SepProp} (hwf : st.WF2) (hlen : us.length = us0.length)
    (hP : st.top ≤ us0.length) (h0 : m0 ⊨ (X86WP.Heap.pointsToWords32 B us0) ∗ F0) (hg : mg ⊨ (X86WP.Heap.pointsToWords32 B us) ∗ F) (ho : SameOut W m0 mg)
    (hW : MayWrite B st W) : SameBut st st.top us0 us := by
  have hb : ∀ {j i : Nat}, j < st.top → i < 4 → ¬ (((∃ n : NodeE, st.node? j = some (.e n)) ∧ i = 1) ∨ ∃ (h : Handle) (v : Node), st.node? h = some v ∧ FoldMay v h j) →
      (us.getD j 0#32).extractLsb' (8 * i) 8 = (us0.getD j 0#32).extractLsb' (8 * i) 8 := by
    intro j i hj hi hn
    have e := ho (unitAt B j i) fun hw => hn (hW j hj i hi hw)
    rw [unit_byte hg (by omega) hi, unit_byte h0 (by omega) hi] at e
    exact congrArg UInt8.toBitVec (Option.some.inj e)
  refine ⟨hlen, fun h n hn hlt => ?_, fun j hj hne hnm => ?_⟩
  · refine but1_of_bytes fun i hi h1 => hb hlt hi ?_
    rintro (⟨-, e⟩ | ⟨h', v', hn', hm⟩)
    · exact h1 e
    · have hs := foldMay_span hm
      exact no_inner hwf hn' hs.1 hs.2 hn
  · refine unit_of_bytes fun i hi => hb hj hi ?_
    rintro (⟨⟨n', hn'⟩, -⟩ | ⟨h', v', hn', hm⟩)
    · exact hne n' hn'
    · exact hnm h' v' hn' hm

/-! ## Behind the reading -/

open ConLecheX86.F2.Prove.F10.BiInit (ElW2 ConstW3 BiTabs) in
/-- **The kept halves are 0**: of an expression or a level by `ElW2`, of a constant's second word by `ConstW3`, of a name's declaration by `FlagsOK`. -/
theorem halvesZero_of {us : List (BitVec 32)} (hwf : st.WF2) (hf : ConLecheX86.F2.Prove.F10.FrMainC16.FlagsOK st us) (he : ElW2 st us) (hc : ConstW3 st us) : HalvesZero st us := by
  intro h v hn j hm
  have small : v.small = false → st.smallAt h = false := fun hs => by unfold Store.smallAt; rw [hn]; exact hs
  cases v with
  | e n =>
    rcases hm with ⟨hs, rfl | rfl⟩ | ⟨⟨c, us', rfl⟩, rfl | rfl⟩
    · exact (he h (.inl ⟨_, hn⟩) (small hs)).1
    · exact (he h (.inl ⟨_, hn⟩) (small hs)).2
    · exact (hc h ⟨_, _, hn⟩).1
    · exact (hc h ⟨_, _, hn⟩).2
  | l x =>
    obtain rfl : j = h + 4 := hm
    exact (he h (.inr ⟨_, hn⟩) (small rfl)).1
  | n x =>
    obtain rfl : j = h + 4 := hm
    obtain ⟨ent, hent, hx⟩ := node?_eq_some hn
    have hd := hwf.decodes h ent hent
    rw [hx] at hd
    obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp (show (st.decodeN h).isSome from hd)
    exact (hf.1 h N hN).1
  | _ => exact hm.elim

section Front

open ConLecheX86.F2.Prove.F10.BiInit (BiTabs)
open ConLecheX86.F2.Prove.F10.Prep (HoistSpec)
open ConLecheX86.F2.Prove.F10.FrMainC16 (Args Out)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.F2.Prove.F10.HoistRoom (hoistV)
open ConLecheX86.F2.Prove.F1.PgView (lineFc)
open ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5 (xgJ5)
open ConLecheX86.Model.Parse ConLecheX86.Model.Builtin

variable [XHost]

/-- **Behind `fr_main`**, for every ghost whose table run is the pinned one from the empty store. -/
theorem atReading_of_postFactsJ {T : BiTabs} {F : ConLecheX86.F2.Prove.F1.PgView.RestFam} {H : HoistSpec} {room : Room} {preB : List (BitVec 8)} {x : Args T F H} {g : Out T F H}
    {S B : BitVec 64} {cap : Nat} (hc1 : 2 ≤ cap) (hc2 : cap ≤ 2 ^ 32) (hbs : x.bi.bs = biStrs) (hws : x.bi.mws = biSteps) (hr0 : x.bi.r0 = ⟨Store.empty2 cap, emptyH, []⟩)
    (h : ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ room preB x g S B) : AtReading g.p3.st g.img.us := by
  have hmk := ConLecheX86.F2.Compose.FrPost.FrontMarked.marked_of_postFactsJ hc1 hc2 hbs hws hr0 h
  obtain ⟨hr, h0, h1, h2, h3, -, -, hgap, hfr, -⟩ := h
  rw [hbs, hws, hr0] at hr
  have hwf : g.p3.st.WF2 := by obtain ⟨_, hG⟩ := hgap; exact hG.st.wf2
  have hl : InternsMkF2 (Store.empty2 cap) g.p3.st :=
    (ConLecheX86.Link.runSteps_internsMkF2 hr).trans (ConLecheX86.F2.Compose.FrPost.FrontMarked.frontInterns h0 h1 h2 h3)
  exact ⟨hmk, halvesZero_of hwf hfr.2.1 hfr.2.2.1 hfr.2.2.2.1, ConLecheX86.Model.Store.TiledTo2.of_splitOK hwf hl.tiled_of_empty2 hfr.2.2.2.2.2⟩

/-- **Behind `fr_main` at the call's ghost.** -/
theorem atReading_of_postJ5 {room : Room} {preB : List (BitVec 8)} (a : CallArgs) (hok : ElOK a)
    (g : Out (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a)) (lineFc (mapOf a).cStrbuf) hoistV) (S B : BitVec 64)
    (h : ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ room preB (xgJ5 a) g S B) : AtReading g.p3.st g.img.us :=
  have hc := (mapOf_is hok).limit_range2
  atReading_of_postFactsJ (cap := (mapOf a).arenaLimit) hc.1 hc.2 rfl
    (ConLecheX86.F2.Compose.Bridge.FrPreGhost.biG_mws _
      (ConLecheX86.F2.Compose.Bridge.FrPreSplit12J.viOfLM (mapOf a) (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size) a)
    rfl h

end Front

/-! ## The view's facts -/

open ConLecheX86.F2.Flush.Rehash (ZeroOK2)

/-- The two names of the tables' geometry say the same. -/
theorem zeroOK2_of {img : StoreImg2} {g : GenImg} (h : TabsZeroOK2 img g) : ZeroOK2 img g :=
  ⟨h.lg_app, h.lg_lam, h.lg_pi, h.lg_gen, h.al_app, h.al_lam, h.al_pi, h.al_gen, h.wrap_app, h.wrap_lam, h.wrap_pi, h.wrap_gen⟩

/-- **What the view says of the store, its image and the general table.** -/
theorem view_facts [XHost] {L2 : Lim2} {O : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer L2} {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {S B : BitVec 64}
    {σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St L2} {g : ConLecheX86.F2.Prove.F9.IfaceWhole.DG O} (h : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g) :
    GenImgsOK2 σ.rs.store g.w.img g.w.tv.gen ∧ ZeroOK2 g.w.img g.w.tv.gen := by
  obtain ⟨⟨hi, ht, -⟩, -, -, -, hz, -⟩ := h
  exact ⟨⟨hi, ht.2.1, ht.2.2⟩, zeroOK2_of hz⟩

/-! ## The view out of the front's output -/

section View

open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.Prove.Exit (Saved)
open ConLecheX86.F2.Prove.F0.LayoutMap (small LMap)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.F2.Compose.HostT (OutAt)
open ConLecheX86.F2.Compose.HostT2 (FrontAt viewImg)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.ValueM (mapAtOf mapAtOf_M mapAtOf_ok)
open ConLecheX86.F2.Prove.F9.IfaceWholeM (VW PureW)
open ConLecheX86.F2.Compose.OuterCap (CapPureM)
open ConLecheX86.Hand.Prove.F0.MemoLayout (lgInstM)
open ConLecheX86.Isa.OutKeep (SameOut)
open ConLecheX86.Isa.Loose (words_getD)

/-- What holds, holds beside anything. -/
theorem with_any (P : SepProp) : P ⊢ P ∗ anyHeap := by
  conv => lhs; rw [← sepConj_emp P]
  exact sepConj_mono_right (entails_anyHeap _)

variable [XHost] {a : CallArgs} {E : (MMi a).I.G → Prop} {q : FrontGhost (MMi a).I} {b pb : ByteArray} {S B lo r : BitVec 64}

/-- **The view out of the front's output.** -/
theorem front_view : FrontAt (MMi a).I E b pb S B lo r q ⊢ VW (OutAt a) (mapAtOf a).M S B q.σ0 q.g0 ∗ anyHeap := by
  unfold FrontAt
  exact pure_elim fun _ => drop_right (drop_right (drop_left (with_any _)))

/-- Its cells and the rest. -/
theorem front_whole : FrontAt (MMi a).I E b pb S B lo r q ⊢
    (ConLecheX86.F2.Prove.View.WholeM.WholeCells (mapAtOf a).M S B (viewImg a q.g0) ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW (OutAt a) (mapAtOf a).M S B q.σ0 q.g0) ∗ anyHeap :=
  entails_trans front_view (sepConj_mono_left (Entails.of_eq (ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole (OutAt a) (mapAtOf a).M S B q.σ0 q.g0)))

/-- **The units.** -/
theorem front_units : FrontAt (MMi a).I E b pb S B lo r q ⊢ (X86WP.Heap.pointsToWords32 B (imgAt a q).us) ∗ anyHeap :=
  entails_trans front_whole (drop_right (drop_right (drop_right (sepConj_mono_right (entails_anyHeap _)))))

omit [XHost] in
theorem memo_shape {A A' B C D : SepProp} : ((A ∗ A') ∗ B) ∗ (C ∗ D) ⊢ (A ∗ C) ∗ anyHeap := by
  have e : ((A ∗ A') ∗ B) ∗ (C ∗ D) = (A ∗ C) ∗ (A' ∗ (B ∗ D)) := by ac_rfl
  rw [e]; exact sepConj_mono_right (entails_anyHeap _)

/-- The words of the instantiation memo in the kept tables' cells: its place, and the mask of its bytes. -/
theorem kept_memo (M : LMap) (S B : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) :
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B k ⊢ (((S + 920#64) ↦₆₄ k.mem.base) ∗ ((S + 640#64) ↦₆₄ k.mem.zmask)) ∗ anyHeap := by
  unfold ConLecheX86.F2.Prove.View.WholeM.keptCellsW
  iterate 19 refine drop_left ?_
  unfold ConLecheX86.F2.Prove.View.irTailW ConLecheX86.F2.Prove.Kept.MemoTable.tblAll ConLecheX86.F2.Prove.Kept.MemoTable.tblCells ConLecheX86.F2.Prove.Kept.MemoTable.tbl1Cells
    ConLecheX86.F2.Prove.Kept.MemoTable.tblRest
  exact drop_left memo_shape

theorem front_memo : FrontAt (MMi a).I E b pb S B lo r q ⊢ (((S + 920#64) ↦₆₄ (viewImg a q.g0).kept.mem.base) ∗ ((S + 640#64) ↦₆₄ (viewImg a q.g0).kept.mem.zmask)) ∗ anyHeap :=
  entails_trans front_whole (drop_right (drop_right (drop_left (drop_left (drop_left (drop_left (kept_memo _ _ _ _)))))))

omit [XHost] in
theorem small_shape {P C A B : SepProp} (h : C = A ∗ B) : P ∗ C ⊢ (P ∗ A) ∗ anyHeap := by
  rw [h, ← sepConj_assoc]; exact sepConj_mono_right (entails_anyHeap _)

/-- **The word at `S + 2184`**, with what the view says of it. -/
theorem front_small : FrontAt (MMi a).I E b pb S B lo r q ⊢
    (⌜CapPureM (mapAtOf a).M (mapAtOf a).Lw q.σ0 q.g0.o.2⌝ ∗ ((S + 2184#64) ↦₆₄ q.g0.o.2.small)) ∗ anyHeap := by
  refine entails_trans front_whole (drop_right (drop_left ?_))
  unfold ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW
  refine drop_left (drop_right ?_)
  refine entails_trans (Entails.of_eq (ConLecheX86.F2.Compose.OuterCap.theOuterCM_cells _ _ _ _ _ _ _ _)) (drop_left ?_)
  exact small_shape (ConLecheX86.F2.Compose.OuterCap.capWords_small _ _)

/-! ## All clauses -/

variable {ws : List (BitVec 64)} {w : Saved} {v : BitVec 64} {W : Nat → Prop} {hF : Heap} {m0 mg : DataMem}

/-- **The map is the small one**: the flag is the block's word at `2184`, which is 0 on the full map. -/
theorem GaveUp.small (h : GaveUp a E q ws w v W hF m0 mg) : mapOf a = small (Lof a) := by
  have h1 := Satisfies.mono (drop_right front_small) h.front
  have ht := ConLecheX86.Prove.F9.IfaceWhole.sat_pure_ofW h1
  have h2 : m0 ⊨ ((Wof a + BitVec.ofNat 64 (8 * 273)) ↦₆₄ q.g0.o.2.small) ∗ anyHeap :=
    Satisfies.mono (sepConj_mono_left (pure_elim fun _ => entails_refl _)) h1
  have e := words_getD h.block (i := 273) (by rw [h.len]; decide) h2
  have hv : ConLecheX86.Compose.OuterCap.smallBit (Lof a) ≠ 0#64 := by
    rw [← show (mapAtOf a).Lw = Lof a by rw [mapAtOf_ok h.el], ← ht.2.1, ← e, ← h.vEq]; exact h.vne
  show (if ConLecheX86.F2.Model.Layout.W_END ≤ Lof a then _ else _) = _
  exact ite_eq_right fun hle => hv (ConLecheX86.Compose.OuterCap.smallBit_full hle)

omit [XHost] in
/-- **The instantiation memo's bytes**, by its mask word: both tables of the entry. -/
theorem memoBytes_entry {M : LMap} {L inl : Nat} {W : BitVec 64} (hM : M.Is L) (hal : W.toNat % 8 = 0) (hW : W.toNat + M.endB ≤ 2 ^ 64) :
    memoBytes (ConLecheX86.Hand.KeptTblEntry.tblEntry M W inl).zmask = (ConLecheX86.F2.Compose.FrPost.AreasZero.instArea M inl).2 := by
  have h := (ConLecheX86.Hand.KeptTblEntry.tblGeom_entry M L hM W inl hal hW).2.2.2.2.2.2.2.2.2
  unfold memoBytes
  rw [h]
  simp only [ConLecheX86.Hand.KeptTblEntry.tblEntry, List.length_replicate]
  rfl

/-- **The facts that speak of no memory but the units at the give-up**, from what is given of the two memories, the layout at the entry and what is true behind the reading. -/
theorem headPure (h : GaveUp a E q ws w v W hF m0 mg) (hA : AtEntry a q.g0) (hR : AtReadingQ a q) :
    HeadPure a q ws mg ∧ memoBytes (ws.getD 80 0#64) = (ConLecheX86.F2.Compose.FrPost.AreasZero.instArea (mapOf a) a.b.size).2 := by
  have hs := h.small
  have hM : (mapAtOf a).M = small (Lof a) := (mapAtOf_M h.el).trans hs
  obtain ⟨hn1, hn2, hn3⟩ := h.nums
  obtain ⟨hg, hP⟩ := hA
  repeat (obtain ⟨_, hg⟩ := hg)
  have hpu : PureW (OutAt a) (mapAtOf a).M (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) q.σ0 q.g0 :=
    ConLecheX86.F2.Compose.Bridge.CcvArmsAM.pureW_of_sat _ (Satisfies.mono (drop_right front_view) h.front)
  obtain ⟨hi, hz⟩ := view_facts hpu
  have hbase : (viewImg a q.g0).kept.mem.base = (ConLecheX86.Hand.KeptTblEntry.tblEntry (mapAtOf a).M (Wof a) a.b.size).base := by rw [hg]; rfl
  have hmask : (viewImg a q.g0).kept.mem.zmask = (ConLecheX86.Hand.KeptTblEntry.tblEntry (mapAtOf a).M (Wof a) a.b.size).zmask := by rw [hg]; rfl
  have h3 := Satisfies.mono (drop_right front_memo) h.front
  rw [hbase, hmask] at h3
  have e115 := words_getD h.block (i := 115) (by rw [h.len]; decide) (Satisfies.mono (Entails.of_eq (sepConj_assoc _ _ _)) h3)
  have e80 := words_getD h.block (i := 80) (by rw [h.len]; decide)
    (Satisfies.mono (Entails.of_eq (by ac_rfl : _ = ((Wof a + 640#64) ↦₆₄ (ConLecheX86.Hand.KeptTblEntry.tblEntry (mapAtOf a).M (Wof a) a.b.size).zmask) ∗
      (((Wof a + 920#64) ↦₆₄ (ConLecheX86.Hand.KeptTblEntry.tblEntry (mapAtOf a).M (Wof a) a.b.size).base) ∗ anyHeap))) h3)
  have hbytes : memoBytes (ws.getD 80 0#64) = (ConLecheX86.F2.Compose.FrPost.AreasZero.instArea (mapOf a) a.b.size).2 := by
    rw [e80, mapAtOf_M h.el]
    exact memoBytes_entry (mapOf_is h.el) (by omega) (Nat.le_trans (Nat.add_le_add_left (mapOf_is h.el).ok.endB_le _) hn1)
  have hk : 10 ≤ lgInstM (mapOf a) a.b.size ∧ lgInstM (mapOf a) a.b.size ≤ 20 := by
    rw [hs]
    have hc : ConLecheX86.F2.Model.Layout.C_SIDE_MINLOG ≤ (small (Lof a)).sideMaxLog := (by decide : ConLecheX86.F2.Model.Layout.C_SIDE_MINLOG ≤ ConLecheX86.F2.Model.Layout.C_SIDE_MAXLOG_SM)
    exact ⟨(ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM_range hc _).1,
      Nat.le_trans (ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM_le_side _ _) (ConLecheX86.Hand.Prove.F0.MemoLayout.lgSideM_range hc _).2⟩
  have hsz : ∃ j : Nat, 1 ≤ j ∧ (ConLecheX86.F2.Compose.FrPost.AreasZero.instArea (mapOf a) a.b.size).2 = 64 * j ∧ 64 * j ≤ 16777216 := by
    show ∃ j : Nat, 1 ≤ j ∧ 8 * (2 ^ lgInstM (mapOf a) a.b.size + 2 ^ lgInstM (mapOf a) a.b.size) = 64 * j ∧ 64 * j ≤ 16777216
    generalize lgInstM (mapOf a) a.b.size = k at hk ⊢
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
    have hp : 2 ^ (i + 2) ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) hk.2
    have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    rw [Nat.pow_succ, Nat.pow_succ] at hp ⊢
    exact ⟨2 ^ i, h1, by omega, by omega⟩
  obtain ⟨j, hj1, hj2, hj3⟩ := hsz
  have hP : StorePlaces (mapAtOf a).M (Wof a) (imgAt a q) (viewImg a q.g0).tv := hP
  rw [hM] at hP
  refine ⟨⟨hs, ⟨hP.app, hP.appLg⟩, ⟨hP.lam, hP.lamLg⟩, ⟨hP.pi, hP.piLg⟩, ⟨hP.gen, hP.genLg⟩, hP.bv, Nat.le_of_eq hP.us, ?_, ?_, ?_, ?_, hi, hz, hR.tiled, hR.marks, hR.halves, ?_⟩, hbytes⟩
  · rw [e115, hM]; rfl
  · rw [hbytes, hj2]; omega
  · rw [hbytes, hj2]; omega
  · rw [hbytes, hj2]; exact hj3
  · intro us hl hm
    exact sameBut_of_out hi.1.wf2 hl (Nat.le_trans hi.1.wf2.top_le (Nat.le_of_eq hi.1.arena.len.symm)) (Satisfies.mono (drop_right front_units) h.front) hm h.out h.may

end View

end ConLecheX86.F2.Again
