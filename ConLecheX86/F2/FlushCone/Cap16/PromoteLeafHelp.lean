import ConLecheX86.F2.FlushCone.Cap16.PromoteGoTable2
import ConLecheX86.F2.FlushCone.Cap16.ScratchCarry
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoEntry2
import ConLecheX86.F2.FlushCone.Cap16.PromoteLeafStep
import ConLecheX86.F2.FlushCone.Cap16.PromoteLeafHelpCZ
import ConLecheX86.F2.Roots.FlushCone.Cap16.PromoteLeafHelp
import ConLecheX86.FlushCone.Cap16.PromoteLeafHelp
import ConLecheX86.FlushCone.Cap16.PartSrcBelow
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.F2.Flush.PromoteGo2
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16.GoLeafArms
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.GoLeafArms
open ConLecheX86.F2.Flush.Promote

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.GoCuts ConLecheX86.F2.Prove.Cap16.GoTable
open_if_ns ConLecheX86.F2.Prove.Cap16

/-! ## The node at the arm head -/

/-- A node's units lie in `[2, top)`. -/
theorem span_of_node2 {st : Store} (hwf : st.WF2) {h : Handle} {v : Node} (hn : st.node? h = some v) :
    2 ≤ h ∧ h + v.units ≤ st.top :=
  cz_span2 hwf hn

/-- The low unit of word 1 of the node at `b`, as `movl 8(%r15,%rbx,4)` reads it (unit `b + 2`). -/
abbrev rdLo8 (us : List (BitVec 32)) (b : BitVec 64) : BitVec 64 :=
  BitVec.setWidth 64 (us.getD (b.toNat + 2) 0#32)

theorem rd8 {us : List (BitVec 32)} {b : BitVec 64} {u v : Nat} (hb : b.toNat < 2 ^ 32) (hu : u < 2 ^ 32)
    (hw : u64At us (b.toNat + 2) = pack u v) : (rdLo8 us b).toNat = u := by
  have hl := u64At_low us (b.toNat + 2)
  rw [hw] at hl
  have e : (us.getD (b.toNat + 2) 0#32) = us.getD (b.toNat + 2) 0 := rfl
  show (BitVec.setWidth 64 (us.getD (b.toNat + 2) 0#32)).toNat = u
  rw [e, BitVec.toNat_setWidth, ← hl]
  simp only [pack, BitVec.toNat_ofNat]
  omega

/-- `Grow2` composes (store's `Grow2.trans`). -/
theorem grow_trans' {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c :=
  Grow2.trans h1 h2

/-! ## GoDone, the hand-over of an arm -/

variable [XHost]

omit [XHost] in
/-- **What an arm hands to `out`**: the cells at the new images, the promotion's facts in the pure part. -/
theorem goDone_intro {V : Tables2} {x : GoArgs V} {t s : MachineData} {st' : Store} {img' : StoreImg2}
    {vi' : V.Img}
    (hφ : Promoted x.src x.st st' x.sb t.regs.rdi.toBitVec.toNat s.regs.rax.toBitVec.toNat ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      LitResOK st' x.lr ∧ ScratchOK x.src img'.us x.sus ∧ SrcAgree x.src st' x.sb ∧ st'.decl = x.st.decl ∧
      (∀ (h : Handle) (v : NodeN), st'.node? h = some (.n v) → x.st.node? h = none →
        ConLecheX86.F2.Prove.Env.nw img'.us h = 0) ∧
      CacheZero2 st' img'.us x.st.top ∧ ConLecheX86.Model.Store.PadsOK2 st' img'.us) :
    x.cells t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' (t.regs.rsp.toBitVec - 8#64) ⊢ GoDone x t s :=
  fun h hp => ⟨st', img', vi', (pure_intro hφ) h hp⟩

omit [XHost] in
/-- A promoted handle is a 32-bit word. -/
theorem promoted_lt32 {src st st' : Store} {sb h h' : Handle} (hp : Promoted src st st' sb h h') :
    h' < 2 ^ 32 :=
  Nat.lt_of_lt_of_le hp.live (Nat.le_trans hp.wf.toWF.top_le hp.wf.toWF.cap_le)

/-! ## The scratch tier: one unit list for the reads (store's unit forms, `GoEntry`) -/

omit [XHost] in
theorem len_limit {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) : img.us.length = img.limit :=
  GoEntry.len_limit hok

omit [XHost] in
/-- The makers' units and the scratch tier's units, one list. -/
theorem arena_join {B : BitVec 64} {us sus : List (BitVec 32)} {lim : Nat} (h : us.length = lim) :
    ((X86WP.Heap.pointsToWords32 B us) ∗ ScratchCells2 B lim sus) = (X86WP.Heap.pointsToWords32 B (us ++ sus)) :=
  GoEntry.arena_join h

/-- **The access fact of the joined list**, from `StoreAcc2` (write, so read) and `ScratchAcc` (read). -/
theorem joinAcc {B S : BitVec 64} {st : Store} {img : StoreImg2} {sus : List (BitVec 32)}
    (hok : StoreImgOK2 st img) (hsa : StoreAcc2 B S img) (hsc : ScratchAcc B img.limit sus) :
    RdOK B (4 * (img.us ++ sus).length) :=
  GoEntry.joinAcc hok hsa hsc

omit [XHost] in
/-- The fields of a read-store node sit in the joined list (`ScratchOK`'s `ArenaOK2`). -/
theorem fields_of_src {src : Store} {us sus : List (BitVec 32)} (hs : ScratchOK src us sus)
    {h : Handle} {v : Node} (hn : src.node? h = some v) : FieldsOK2 (us ++ sus) h v := by
  unfold Store.node? at hn
  obtain ⟨ent, he, rfl⟩ := Option.map_eq_some_iff.mp hn
  exact (hs.2.1.node h ent he).2

omit [XHost] in
/-- The joined list is as long as the read store's capacity. -/
theorem joined_len {src : Store} {us sus : List (BitVec 32)} (hs : ScratchOK src us sus) :
    (us ++ sus).length = src.cap :=
  GoEntry.joined_len hs

/-- `StoreCells2` but its arena units (store's `GoEntry.StoreRest`). -/
abbrev StoreRest (S : BitVec 64) (img : StoreImg2) : SepProp := GoEntry.StoreRest S img

omit [XHost] in
/-- **The cells with the joined arena first**: the form the reads of a source node's units step in. -/
theorem cells_join {V : Tables2} (x : GoArgs V) (B S : BitVec 64) (img : StoreImg2) (vi : V.Img)
    (r : BitVec 64) (h : img.us.length = x.img.limit) :
    x.cells B S img vi r = ((X86WP.Heap.pointsToWords32 B (img.us ++ x.sus)) ∗ (StoreRest S img ∗ (V.cells S vi ∗
      ((S + BitVec.ofNat 64 O_SCR_BASE) ↦₆₄ BitVec.ofNat 64 x.sb) ∗
      LitCell S x.lr ∗ ConLecheX86.Prove.F7.LimitCell S x.lim ∗ memRegion x.lo (r.toNat - x.lo.toNat)))) :=
  GoEntry.cells_join x B S img vi r h

/-- The name-word clause: every name node of `st` that `st0` does not have has a zero declaration word in `img`. -/
def NwZero (st0 st : Store) (img : StoreImg2) : Prop :=
  ∀ (h : Handle) (v : NodeN), st.node? h = some (.n v) → st0.node? h = none →
    ConLecheX86.F2.Prove.Env.nw img.us h = 0

omit [XHost] in
theorem nwZero_refl (st : Store) (img : StoreImg2) : NwZero st st img :=
  fun _ _ h1 h0 => by rw [h1] at h0; cases h0

omit [XHost] in
theorem nw_old {st1 : Store} {img1 img2 : StoreImg2} (hwf1 : st1.WF) (hok1 : StoreImgOK2 st1 img1)
    (hgr : Grow2 img1 img2) {h : Handle} {v : NodeN} (hn : st1.node? h = some (.n v))
    (hw : ConLecheX86.F2.Prove.Env.nw img1.us h = 0) : ConLecheX86.F2.Prove.Env.nw img2.us h = 0 := by
  rw [ConLecheX86.F2.Prove.Env.nw_grow hok1 hgr hn]
  exact hw

omit [XHost] in
/-- **A maker keeps the name-word clause**: an old name node keeps its word, and a new one is the maker's own
node, whose word 2 the maker's `Fresh02 _ _ _ 2` zeroes. -/
theorem nwZero_intern {st0 st1 st2 : Store} {img1 img2 : StoreImg2} {v' : Node} {h' : Handle}
    (hi : st1.intern2 v' = some (h', st2)) (hwf1 : st1.WF) (hok1 : StoreImgOK2 st1 img1) (hgr : Grow2 img1 img2)
    (hfresh : ∀ v, v' = .n v → Fresh02 img1 img2 h' 2) (h1 : NwZero st0 st1 img1) : NwZero st0 st2 img2 := by
  intro h v hn2 hn0
  rcases ConLecheX86.Link.intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
  · exact nw_old hwf1 hok1 hgr hn2 (h1 h v hn2 hn0)
  · rw [ConLecheX86.Link.addNode2_node?] at hn2
    split at hn2
    · rename_i heq
      subst heq
      have hv : v' = .n v := Option.some.inj hn2
      have hf := hfresh v hv (by rw [hok1.top]; exact top_le_place _ _)
      unfold ConLecheX86.F2.Prove.Env.nw
      rw [show placeU st1.top v' + 4 = placeU st1.top v' + 2 * 2 from rfl, hf]
      simp [ConLecheX86.Prove.Store.fld]
    · exact nw_old hwf1 hok1 hgr hn2 (h1 h v hn2 hn0)

omit [XHost] in
/-- **The name-word clause across a second kid**: a name node the first kid's store already has keeps its zero
word (`nw_old`); a node only the second kid made is covered by the second kid's own clause. -/
theorem nwZero_trans {st0 st1 st2 : Store} {img1 img2 : StoreImg2} (hwf1 : st1.WF)
    (hok1 : StoreImgOK2 st1 img1) (hgr : Grow2 img1 img2) (hX : Store.Ext st1 st2)
    (h1 : NwZero st0 st1 img1) (h2 : NwZero st1 st2 img2) : NwZero st0 st2 img2 := by
  intro h v hn2 hn0
  cases hn1 : st1.node? h with
  | none => exact h2 h v hn2 hn1
  | some w =>
    obtain rfl : Node.n v = w := Option.some.inj (hn2.symm.trans (hX.node? hn1))
    exact nw_old hwf1 hok1 hgr hn1 (h1 h v hn1 hn0)

omit [XHost] in
/-- **A maker keeps the cache clause** (`nwZero_intern`'s twin): an old node keeps its units (`cz_old`), and a
new one is the maker's own node at `placeU st1.top v'`, whose cache words the maker's `Fresh02` zeroes: word 2 for
an expression node that is not 12 bytes, a level or a name node (`hfr2`), word 3 for a constant (`hfr3`). At an
arm both are lookups in the maker's own `fw` list, or vacuous (app, lam and pi are 12 bytes: no word 2). -/
theorem cz_intern {st1 st2 : Store} {img1 img2 : StoreImg2} {v' : Node} {h' : Handle} {P : Nat}
    (hi : st1.intern2 v' = some (h', st2)) (hwf1 : st1.WF) (hok1 : StoreImgOK2 st1 img1) (hgr : Grow2 img1 img2)
    (hfr2 : ((∃ e, v' = .e e ∧ (Node.e e).small = false) ∨ (∃ l, v' = .l l) ∨ (∃ v, v' = .n v)) →
      Fresh02 img1 img2 h' 2)
    (hfr3 : (∃ n us, v' = .e (.const n us)) → Fresh02 img1 img2 h' 3)
    (h1 : CacheZero2 st1 img1.us P) : CacheZero2 st2 img2.us P := by
  have h1' := cz_old hwf1 hok1 hgr h1
  rcases ConLecheX86.Link.intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
  · exact h1'
  · intro h hP ht
    have hle : img1.top ≤ placeU st1.top v' := by rw [hok1.top]; exact top_le_place _ _
    by_cases heq : placeU st1.top v' = h
    · subst heq
      have hn0 := ConLecheX86.Link.addNode2_node? st1 v' (placeU st1.top v')
      rw [if_pos rfl] at hn0
      refine ⟨fun hk => ?_, fun hk => ?_⟩
      · have hf := hfr2 (by
          rcases hk with ⟨e, he, hs⟩ | ⟨l, hl⟩ | ⟨v, hv⟩
          · rw [hn0] at he; exact Or.inl ⟨e, Option.some.inj he, hs⟩
          · rw [hn0] at hl; exact Or.inr (Or.inl ⟨l, Option.some.inj hl⟩)
          · rw [hn0] at hv; exact Or.inr (Or.inr ⟨v, Option.some.inj hv⟩)) hle
        exact hf
      · obtain ⟨n, us, hc⟩ := hk
        rw [hn0] at hc
        exact hfr3 ⟨n, us, Option.some.inj hc⟩ hle
    · have hnode := ConLecheX86.Link.addNode2_node? st1 v' h
      rw [if_neg heq] at hnode
      have hlt_of : ∀ w, st1.node? h = some w → h < st1.top := fun w hw => by
        have hsp := (cz_span hwf1 hw).2
        have := Node.words_pos w
        omega
      refine ⟨fun hk => ?_, fun hk => ?_⟩
      · rw [hnode] at hk
        have hlt : h < st1.top := by
          rcases hk with ⟨e, hn, _⟩ | ⟨l, hn⟩ | ⟨v, hn⟩
          · exact hlt_of _ hn
          · exact hlt_of _ hn
          · exact hlt_of _ hn
        exact (h1' h hP hlt).1 hk
      · rw [hnode] at hk
        obtain ⟨n, us, hn⟩ := hk
        exact (h1' h hP (hlt_of _ hn)).2 ⟨n, us, hn⟩

omit [XHost] in
theorem done4 {V : Tables2} {x : GoArgs V} {st1 st2 : Store} {img1 img2 : StoreImg2} {v' : Node} {h' : Handle}
    (hi : st1.intern2 v' = some (h', st2)) (hwf1 : st1.WF) (hok1 : StoreImgOK2 st1 img1)
    (hgr : Grow2 img1 img2)
    (hfresh : ((∃ e, v' = .e e ∧ (Node.e e).small = false) ∨ (∃ l, v' = .l l) ∨ (∃ v, v' = .n v)) →
      Fresh02 img1 img2 h' 2)
    (hsok1 : ScratchOK x.src img1.us x.sus) (hsag1 : SrcAgree x.src st1 x.sb) (hlim1 : img1.limit ≤ x.sb)
    (hdecl1 : st1.decl = x.st.decl) (hnw1 : NwZero x.st st1 img1)
    (hcz1 : CacheZero2 st1 img1.us x.st.top)
    (hfr3 : (∃ n us, v' = .e (.const n us)) → Fresh02 img1 img2 h' 3)
    (hpz1 : ConLecheX86.Model.Store.PadsOK2 st1 img1.us)
    (hpk : ConLecheX86.Model.Store.PadsOK2 st1 img1.us → ConLecheX86.Model.Store.PadsOK2 st2 img2.us) :
    ScratchOK x.src img2.us x.sus ∧ SrcAgree x.src st2 x.sb ∧ st2.decl = x.st.decl ∧ NwZero x.st st2 img2 ∧
      CacheZero2 st2 img2.us x.st.top ∧ ConLecheX86.Model.Store.PadsOK2 st2 img2.us := by
  have hX : Ext st1 st2 := by
    rcases ConLecheX86.Link.intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
    · exact Ext.refl _
    · exact ConLecheX86.Link.addNode2_ext hwf1 v'
  exact ⟨ConLecheX86.F2.Prove.Cap16.Scratch.scratch_carry hsok1 hok1 hsag1 hlim1 hgr,
    ConLecheX86.Prove.Cap16.Scratch.srcAgree_ext hsag1 hX,
    (decl_intern hi).trans hdecl1,
    nwZero_intern hi hwf1 hok1 hgr (fun v hv => hfresh (Or.inr (Or.inr ⟨v, hv⟩))) hnw1,
    cz_intern hi hwf1 hok1 hgr hfresh hfr3 hcz1, hpk hpz1⟩

omit [XHost] in
/-- The limit is the store's capacity, which an extension keeps. -/
theorem limit_ext {st st' : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img) (hok' : StoreImgOK2 st' img')
    (hX : Ext st st') : img'.limit = img.limit := by
  rw [hok'.limit, hok.limit, hX.cap]

end ConLecheX86.F2.Prove.Cap16.GoLeafArms
