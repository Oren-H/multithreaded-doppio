import ConLecheX86.F2.Prove.F11.Iota.AnnIdentK
import ConLecheX86.F2.Prove.F11.Iota.AnnIdentModel
import ConLecheX86.F2.Prove.F11.Iota.AnnIdentCode
import ConLecheX86.F2.Prove.F7.M2c.CtorView
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.M2c.Code
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Prove.Store.MakerTail2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Gen.PruneB
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP.Heap hiding fld fld_lt
open X86WP X86WP.Mech X86WP.Loop X86WP.Heap.SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.Parts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open ConLecheX86.Prove.Store (fld pack FieldsOK2 StoreImgOK2 u64At hdrAt u64At_pack unit_val)
open ConLecheX86.Prove.F7.M2c.CtorView (wpS_rd rd_fld rd_fld0 rdok_fld rdok_fld0 zx_ofNat32 ofNat_eq_lit
  ofNat_ne_lit end_any fld_lt sw_fld)

/-! ## The text -/

/-! ## Facts of the store and of the environment image -/

section Facts

open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

/-- A node of the store, read in the arena image. -/
theorem node_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : Node}
    (hn : st.node? h = some v) :
    fld (hdrAt img.us h) 0 8 = tagOf v ∧ FieldsOK2 img.us h v ∧ h + v.units ≤ img.us.length ∧
      h < 2 ^ 32 ∧ v.fits = true := by
  obtain ⟨ent, he, rfl⟩ := node?_eq_some hn
  obtain ⟨hH, hF⟩ := hok.arena.node h ent he
  have h1 := hok.wf2.span h ent he
  have h2 := Node.units_pos ent.node
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  have h5 := hok.arena.len
  refine ⟨hH.tag, hF, ?_, ?_, hok.wf2.fits h ent he⟩ <;> simp only [Handle] at h1 ⊢ <;> lia

theorem arena_len {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) : img.us.length ≤ 2 ^ 32 := by
  rw [hok.arena.len]; exact hok.wf2.cap_le

theorem arena_len4 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) : 4 * img.us.length ≤ 2 ^ 64 := by
  have := arena_len hok; lia

/-- The kids of a node are below it. -/
theorem kid_lt2 {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hn : st.node? h = some v) {c : Handle}
    (hc : c ∈ v.kids) : c < h :=
  hwf.kids_lt hn c hc

/-- The two kids of a binder are live expression nodes. -/
theorem lam_kids {st : Store} (hwf : st.WF) {h ty b : Handle} (hv : st.viewE? h = some (.lam ty b)) :
    LiveE st ty ∧ LiveE st b := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hd
  constructor <;> apply liveE_of_decodeE <;>
    cases h1 : st.decodeE ty <;> cases h2 : st.decodeE b <;> simp_all [opt2]

/-- A level is a level node. -/
theorem viewL_of_decodeL {st : Store} {u : Handle} (hd : (st.decodeL u).isSome) : ∃ lu, st.viewL? u = some lu := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hd
  have hi := ConLecheX86.Link.decodeL_inv hl
  cases l with
  | zero => exact ⟨_, hi⟩
  | succ _ => obtain ⟨_, h, -⟩ := hi; exact ⟨_, h⟩
  | max _ _ => obtain ⟨_, _, h, -⟩ := hi; exact ⟨_, h⟩
  | imax _ _ => obtain ⟨_, _, h, -⟩ := hi; exact ⟨_, h⟩
  | param _ => obtain ⟨_, h, -⟩ := hi; exact ⟨_, h⟩

/-- A sort's level is a level node. -/
theorem sort_kid {st : Store} (hwf : st.WF) {h u : Handle} (hv : st.viewE? h = some (.sort u)) :
    ∃ lu, st.viewL? u = some lu := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hd
  apply viewL_of_decodeL
  cases h1 : st.decodeL u <;> simp_all

/-- A constant's name is a name node and its levels a level-list node. -/
theorem const_kids {st : Store} (hwf : st.WF) {h n us : Handle} (hv : st.viewE? h = some (.const n us)) :
    (st.decodeN n).isSome ∧ ∃ l, st.viewLs? us = some l := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hd
  have hn : (st.decodeN n).isSome := by
    cases h1 : st.decodeN n <;> cases h2 : st.decodeLs us <;> simp_all [opt2]
  have hu : (st.decodeLs us).isSome := by
    cases h1 : st.decodeN n <;> cases h2 : st.decodeLs us <;> simp_all [opt2]
  obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp hu
  obtain ⟨hs, hv', -⟩ := ConLecheX86.Link.decodeLs_inv hls
  exact ⟨hn, hs, hv'⟩

/-- A name that decodes is a name node below `2^32`. -/
theorem name_node {st : Store} (hwf : st.WF) {n : Handle} (hd : (st.decodeN n).isSome) :
    (∃ v, st.node? n = some (.n v)) ∧ n < 2 ^ 32 := by
  obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.mp hd
  have hinv := ConLecheX86.Link.decodeN_inv hnm
  have hw : ∃ w, st.viewN? n = some w := by
    cases nm with
    | anonymous => exact ⟨_, hinv⟩
    | str _ _ => obtain ⟨_, _, hv, -⟩ := hinv; exact ⟨_, hv⟩
    | num _ _ => obtain ⟨_, hv, -⟩ := hinv; exact ⟨_, hv⟩
  obtain ⟨w, hw⟩ := hw
  have hnode := ConLecheX86.Link.node?_of_viewN hw
  exact ⟨⟨w, hnode⟩, (handle_bounds hwf hnode).2⟩

/-- Where a found CREC lies, with its list base `rdx`: one word list `ws` at `base`. -/
theorem crec_where [XHost] {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH}
    {R base : BitVec 64} (hc : CRecAt e c R base) (hr : EnvRep st V img e) (ha : EnvAcc e) :
    ∃ (ws : List (BitVec 64)) (lim o : Nat), R = base + BitVec.ofNat 64 (8 * o) ∧ CRecOK ws lim o c ∧
      lim ≤ ws.length ∧ WrOK base (8 * ws.length) ∧ base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧
      ∀ S, EnvCells S e ⊢ (base ↦₆₄* ws) ∗ anyHeap :=
  F2.Prove.F7.M2c.CtorView.crec_split hc hr ha

/-! ### Tags -/

theorem tag8_eq {w : BitVec 64} {k : Nat} (hk : k < 256) (ht : BitVec.ofNat 8 (fld w 0 8) = BitVec.ofNat 8 k) :
    fld w 0 8 = k :=
  ofNat_eq_lit ht (fld_lt _ _ _) hk

theorem tag8_ne {w : BitVec 64} {k : Nat} (hk : k < 256)
    (ht : (BitVec.ofNat 8 (fld w 0 8) == BitVec.ofNat 8 k) = false) : fld w 0 8 ≠ k :=
  ofNat_ne_lit ht (fld_lt _ _ _) hk

theorem lam_of_tag {vv : NodeE} (h : tagOf (.e vv) = 6) : ∃ t b, vv = .lam t b := by
  cases vv <;> simp [ConLecheX86.Prove.Store.tagOf] at h ⊢
theorem etag_ne_lam {vv : NodeE} (h : tagOf (.e vv) ≠ 6) : ConLecheX86.Prove.F11.Iota.etag vv ≠ .lam := by
  cases vv <;> simp_all [ConLecheX86.Prove.Store.tagOf, ConLecheX86.Prove.F11.Iota.etag]
theorem sort_of_tag {vv : NodeE} (h : tagOf (.e vv) = 3) : ∃ u, vv = .sort u := by
  cases vv <;> simp [ConLecheX86.Prove.Store.tagOf] at h ⊢
theorem etag_ne_sort {vv : NodeE} (h : tagOf (.e vv) ≠ 3) : ConLecheX86.Prove.F11.Iota.etag vv ≠ .sort := by
  cases vv <;> simp_all [ConLecheX86.Prove.Store.tagOf, ConLecheX86.Prove.F11.Iota.etag]
theorem bvar_of_tag {vv : NodeE} (h : tagOf (.e vv) = 1) : ∃ j, vv = .bvar j := by
  cases vv <;> simp [ConLecheX86.Prove.Store.tagOf] at h ⊢
theorem etag_ne_bvar {vv : NodeE} (h : tagOf (.e vv) ≠ 1) : ConLecheX86.Prove.F11.Iota.etag vv ≠ .bvar := by
  cases vv <;> simp_all [ConLecheX86.Prove.Store.tagOf, ConLecheX86.Prove.F11.Iota.etag]
theorem const_of_tag {vv : NodeE} (h : tagOf (.e vv) = 4) : ∃ n us, vv = .const n us := by
  cases vv <;> simp [ConLecheX86.Prove.Store.tagOf] at h ⊢
theorem etag_ne_const {vv : NodeE} (h : tagOf (.e vv) ≠ 4) : ConLecheX86.Prove.F11.Iota.etag vv ≠ .const := by
  cases vv <;> simp_all [ConLecheX86.Prove.Store.tagOf, ConLecheX86.Prove.F11.Iota.etag]
theorem param_of_tag {lu : NodeL} (h : tagOf (.l lu) = 20) : ∃ p, lu = .param p := by
  cases lu <;> simp [ConLecheX86.Prove.Store.tagOf] at h ⊢
theorem not_param_of_tag {lu : NodeL} (h : tagOf (.l lu) ≠ 20) : ∀ p, lu ≠ .param p := by
  cases lu <;> simp_all [ConLecheX86.Prove.Store.tagOf]

/-! ### Reads of the arena at `r15 + 4 * idx` -/

theorem ar_rd0 {P F : SepProp} {B r idx : BitVec 64} {us : List (BitVec 32)} {h : Nat}
    (hP : P ⊢ (X86WP.Heap.pointsToWords32 B us) ∗ F) (hr : r = B) (hi : idx.toNat = h) (hj : h < us.length) :
    MemRd (Satisfies P) (r + idx * 4#64) .W8 (BitVec.ofNat 8 (fld (hdrAt us h) 0 8)) := by
  subst hr
  exact ConLecheX86.F2.Prove.F7.M2c.CtorView.rd_hdr8 hP (ConLecheX86.F2.Prove.F7.M2c.CtorView.ix4_addr0 _ _ hi) hj

theorem ar_rd {P F : SepProp} {B r idx : BitVec 64} {us : List (BitVec 32)} {h q c : Nat}
    (hP : P ⊢ (X86WP.Heap.pointsToWords32 B us) ∗ F) (hr : r = B) (hi : idx.toNat = h) (hc : c = 4 * q)
    (hj : h + q < us.length) (hN : 4 * us.length ≤ 2 ^ 64) :
    MemRd (Satisfies P) (r + idx * 4#64 + BitVec.ofNat 64 c) .W32 (us.getD (h + q) 0#32) := by
  subst hr
  exact ConLecheX86.F2.Prove.F7.M2c.CtorView.rd_unit hP (ConLecheX86.F2.Prove.F7.M2c.CtorView.ix4_addr0 _ _ hi) hc
    hj hN

/-- `movq 8(%r15,%idx,4)` / `cmpq $k, 8(%r15,%idx,4)`: units `h + 2`, `h + 3` as one 64-bit word. -/
theorem ar_rd64 {P F : SepProp} {B r idx : BitVec 64} {us : List (BitVec 32)} {h : Nat}
    (hP : P ⊢ (X86WP.Heap.pointsToWords32 B us) ∗ F) (hr : r = B) (hi : idx.toNat = h) (hj : h + 3 < us.length) :
    MemRd (Satisfies P) (r + idx * 4#64 + BitVec.ofNat 64 8) .W64 (u64At us (h + 2)) := by
  subst hr
  have e : r + idx * 4#64 + BitVec.ofNat 64 8 = r + BitVec.ofNat 64 (4 * (h + 2)) := by
    rw [show 4 * (h + 2) = 4 * h + 8 by lia, ConLecheX86.F2.Prove.F7.M2c.CtorView.ix4_addr0 _ _ hi,
      BitVec.ofNat_add, BitVec.add_assoc]
  rw [e]
  exact ConLecheX86.Prove.Store.MemRd.of_words32_pairU hP (by lia)

theorem ar_ok0 [XHost] {B r idx : BitVec 64} {N h n : Nat} (hw : RdOK B N) (hr : r = B) (hi : idx.toNat = h)
    (hb : 4 * h + n ≤ N) (hN : N ≤ 2 ^ 64) : RdOK (r + idx * 4#64) n := by
  subst hr
  exact ConLecheX86.F2.Prove.F7.M2c.CtorView.rdok_unit0 hw (ConLecheX86.F2.Prove.F7.M2c.CtorView.ix4_addr0 _ _ hi)
    hb hN

theorem ar_ok [XHost] {B r idx : BitVec 64} {N h c n : Nat} (hw : RdOK B N) (hr : r = B) (hi : idx.toNat = h)
    (hb : 4 * h + c + n ≤ N) (hN : N ≤ 2 ^ 64) : RdOK (r + idx * 4#64 + BitVec.ofNat 64 c) n := by
  subst hr
  exact ConLecheX86.F2.Prove.F7.M2c.CtorView.rdok_unit hw (ConLecheX86.F2.Prove.F7.M2c.CtorView.ix4_addr0 _ _ hi)
    hb hN

/-- **The reads of a node's first three units** at `r15 + 4 * idx` (every node has at least 3): the tag byte, unit
`h + 1`, unit `h + 2`. -/
theorem arena_rds {P F : SepProp} {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {B r idx : BitVec 64}
    {h : Nat} {v : Node} (hP : P ⊢ (X86WP.Heap.pointsToWords32 B img.us) ∗ F) (hn : st.node? h = some v)
    (h3 : 3 ≤ v.units) (hr : r = B) (hi : idx.toNat = h) :
    MemRd (Satisfies P) (r + idx * 4#64) .W8 (BitVec.ofNat 8 (fld (hdrAt img.us h) 0 8)) ∧
    MemRd (Satisfies P) (r + idx * 4#64 + BitVec.ofNat 64 4) .W32 (img.us.getD (h + 1) 0#32) ∧
    MemRd (Satisfies P) (r + idx * 4#64 + BitVec.ofNat 64 8) .W32 (img.us.getD (h + 2) 0#32) := by
  obtain ⟨-, -, hs, -, -⟩ := node_facts hok hn
  have hN := arena_len4 hok
  exact ⟨ar_rd0 hP hr hi (by lia), ar_rd (q := 1) hP hr hi rfl (by lia) hN,
    ar_rd (q := 2) hP hr hi rfl (by lia) hN⟩

/-- **The reads of a node of 4 units or more**: unit `h + 3`, and units `h + 2`, `h + 3` as one 64-bit word. -/
theorem arena_rds4 {P F : SepProp} {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {B r idx : BitVec 64}
    {h : Nat} {v : Node} (hP : P ⊢ (X86WP.Heap.pointsToWords32 B img.us) ∗ F) (hn : st.node? h = some v)
    (h4 : 4 ≤ v.units) (hr : r = B) (hi : idx.toNat = h) :
    MemRd (Satisfies P) (r + idx * 4#64 + BitVec.ofNat 64 12) .W32 (img.us.getD (h + 3) 0#32) ∧
    MemRd (Satisfies P) (r + idx * 4#64 + BitVec.ofNat 64 8) .W64 (u64At img.us (h + 2)) := by
  obtain ⟨-, -, hs, -, -⟩ := node_facts hok hn
  have hN := arena_len4 hok
  exact ⟨ar_rd (q := 3) hP hr hi rfl (by lia) hN, ar_rd64 hP hr hi (by lia)⟩

/-- **The access facts of those reads.** -/
theorem arena_oks [XHost] {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {B r idx : BitVec 64}
    {h : Nat} {v : Node} (hw : RdOK B (4 * img.us.length)) (hn : st.node? h = some v) (h3 : 3 ≤ v.units)
    (hr : r = B) (hi : idx.toNat = h) :
    RdOK (r + idx * 4#64) 1 ∧ RdOK (r + idx * 4#64 + BitVec.ofNat 64 4) 4 ∧
    RdOK (r + idx * 4#64 + BitVec.ofNat 64 8) 4 := by
  obtain ⟨-, -, hs, -, -⟩ := node_facts hok hn
  have hl := arena_len4 hok
  exact ⟨ar_ok0 hw hr hi (by lia) hl, ar_ok hw hr hi (by lia) hl, ar_ok hw hr hi (by lia) hl⟩

theorem arena_oks4 [XHost] {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {B r idx : BitVec 64}
    {h : Nat} {v : Node} (hw : RdOK B (4 * img.us.length)) (hn : st.node? h = some v) (h4 : 4 ≤ v.units)
    (hr : r = B) (hi : idx.toNat = h) :
    RdOK (r + idx * 4#64 + BitVec.ofNat 64 12) 4 ∧ RdOK (r + idx * 4#64 + BitVec.ofNat 64 8) 8 := by
  obtain ⟨-, -, hs, -, -⟩ := node_facts hok hn
  have hl := arena_len4 hok
  exact ⟨ar_ok hw hr hi (by lia) hl, ar_ok hw hr hi (by lia) hl⟩

/-- A node that is not 12 bytes: twice its words. -/
theorem units_of_big {v : Node} (h : v.small = false) : v.units = 2 * v.words := by
  simp only [Node.units, h, Bool.false_eq_true, ite_false]

theorem words_e (v : NodeE) : 2 ≤ (Node.e v).words := by
  cases v <;> simp only [Node.words] <;> (try split) <;> lia
theorem words_l (v : NodeL) : 2 ≤ (Node.l v).words := by simp [Node.words]
theorem words_ls (us : List Handle) : 2 ≤ (Node.ls us).words := by simp [Node.words]

theorem units_e (v : NodeE) : 3 ≤ (Node.e v).units := by
  have := words_e v
  unfold Node.units; split <;> lia
theorem units_l (v : NodeL) : 4 ≤ (Node.l v).units := by
  have := words_l v
  rw [units_of_big (v := .l v) rfl]; lia
theorem units_ls (us : List Handle) : 4 ≤ (Node.ls us).units := by
  have := words_ls us
  rw [units_of_big (v := .ls us) rfl]; lia
theorem units_bvar (j : Nat) : 4 ≤ (Node.e (.bvar j)).units := by
  have := words_e (.bvar j)
  rw [units_of_big (v := .e (.bvar j)) rfl]; lia
theorem units_const (n us : Handle) : 4 ≤ (Node.e (.const n us)).units := by
  have := words_e (.const n us)
  rw [units_of_big (v := .e (.const n us)) rfl]; lia

/-- A 32-bit field read and zero-extended is its value. -/
theorem zx_fld {w : BitVec 64} {k : Nat} : (BitVec.setWidth 64 (BitVec.ofNat 32 (fld w k 32))).toNat = fld w k 32 :=
  zx_ofNat32 (fld_lt _ _ _)

/-- The bytes of `"missing"`. -/
theorem miss_bytes : strBytes "missing" = [0x6d#8, 0x69#8, 0x73#8, 0x73#8, 0x69#8, 0x6e#8, 0x67#8] := by
  decide

/-- The word the text writes into its frame slot is `"missing"` and a zero byte. -/
theorem miss_split (a : BitVec 64) :
    (a ↦₆₄ 29113321788762477#64) = (a ↦ₛ strBytes "missing") ∗ ((a + 7#64) ↦ₛ [0#8]) := by
  rw [pointsTo64_eq, miss_bytes]
  have e : [(29113321788762477#64).extractLsb' 0 8, (29113321788762477#64).extractLsb' 8 8,
      (29113321788762477#64).extractLsb' 16 8, (29113321788762477#64).extractLsb' 24 8,
      (29113321788762477#64).extractLsb' 32 8, (29113321788762477#64).extractLsb' 40 8,
      (29113321788762477#64).extractLsb' 48 8, (29113321788762477#64).extractLsb' 56 8] =
      [0x6d#8, 0x69#8, 0x73#8, 0x73#8, 0x69#8, 0x6e#8, 0x67#8] ++ [0#8] := by decide
  rw [e, pointsToBytes_append]
  rfl

end Facts

section Env

variable [XHost] (W : ConLecheX86.F2.Prove.F7.KView)

/-- The environment's cells inside the knot's cells (CtorView's `kcells_env` at `KView.withEnvL W`). -/
theorem kcells_envL {S B : BitVec 64} {x : KImg (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W)} {P F A : SepProp}
    (hP : P ⊢ KCells (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) S B x ∗ F) (hE : EnvCells S x.env ⊢ A ∗ anyHeap) :
    P ⊢ A ∗ anyHeap := by
  open ConLecheX86.Prove.F7.M2c.CtorView in
  have h0 : KCells (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) S B x ⊢ EnvCells S x.env ∗ anyHeap := by
    show ConLecheX86.Prove.Store.StoreCells2 B S x.img ∗ (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W).T.cells S x.tv ∗ EnvCells S x.env ∗ _ ∗ _ ⊢ _
    exact any_skip (any_skip any_here)
  open ConLecheX86.Prove.F7.M2c.CtorView in
  exact any_chain (any_chain (SepProp.entails_trans hP any_here) h0) hE

end Env

open Lean Elab Tactic Meta in
elab "omega_only " "[" hs:ident,* "]" : tactic => do
  let g ← getMainGoal
  let g' ← g.withContext do
    let keep ← hs.getElems.mapM fun h => return (← getLocalDeclFromUserName h.getId).fvarId
    let mut drop : Array FVarId := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      unless keep.contains d.fvarId do drop := drop.push d.fvarId
    g.tryClearMany drop
  replaceMainGoal [g']
  evalTactic (← `(tactic| omega))

section Region

variable [XHost] (W : ConLecheX86.F2.Prove.F7.KView) (I : IndCtx RState)

/-- The function's contract at the view `KView.withEnvL W` and the instance `I`. -/
abbrev aiC (nd n : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) AI) := @annIdentC _ (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) I (32 + nd) n

/-- The callees' knot forms at `KView.withEnvL W` and `I`. -/
abbrev bvarKV (nd : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) N1) :=
  rmC (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) { regs := N1.regs, res := resH, need := nd }
    (fun x _ _ => @internBVarEF2 RState I x.v) fuelTop

abbrev sigStr (nd : Nat) : KSig StrA Handle :=
  { regs := StrA.regs, res := resStr, xcells := fun a => a.p ↦ₛ strBytes a.x,
    xacc := fun a => RdOK a.p (strBytes a.x).length, need := nd }

abbrev strKV (nd : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) StrA) :=
  rmC (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) (sigStr nd) (fun a _ _ => Red.runW (·.internSC2 a.x)) fuelTop

abbrev nstrKV (nd : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) NS) :=
  rmC (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) { regs := NS.regs, res := resName, need := nd }
    (fun a _ _ => Red.runW (·.mkNStr2 a.p a.s)) fuelTop

inductive Cut | entry

def cuts2 (nd n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) AI) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts Cut where
  lab | .entry => "ib_ann_ident"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (aiC W I nd n).args x s ∧ (aiC W I nd n).acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗
          ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗ ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 0

/-- **The return** of `ib_ann_ident` (the frame of three words, the slot unwritten or given back, returned to the
stack area). -/
theorem ai_ret {nd n : Nat} {x : KArgs (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) AI} {R : SepProp} {ra : Int64} {t s st : MachineData}
    (v : Bool) (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W)) (φ' : Nat) {w2 w3 : BitVec 64}
    (hsp : s.regs.rsp = t.regs.rsp) (h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : (@Ind.annIdentF2 RState I x.fe x.a.n x.a.ar : AM RState Bool) x.σ = .ok (v, σ'))
    (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrep : KRep (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) x.fe x' σ') (hgeo : KGeom (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) x.x x')
    (hext : x.σ.store.Ext σ'.store) (hφ : φ' ≤ x.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : st.dmem ⊨ KCells (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) x.S x.B x' ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗
        (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ' ∗ (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat) ∗ memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗
      ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ w2) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ w3) ∗
      (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) :
    (aiC W I nd n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) v σ' x' φ' (by rw [hrsp, hsp]) hdf hsaved hkept
    ⟨hM, hrax, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  rw [← hsp, frame3 h24]
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))))) hm
  simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, emp_sepConj]
  xsep hm'

/-- The return with the frame slot holding `"missing"` and its zero byte (the witness path). -/
theorem ai_retS {nd n : Nat} {x : KArgs (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) AI} {R : SepProp} {ra : Int64} {t s st : MachineData}
    (v : Bool) (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W)) (φ' : Nat) {w2 w3 : BitVec 64}
    (hsp : s.regs.rsp = t.regs.rsp) (h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : (@Ind.annIdentF2 RState I x.fe x.a.n x.a.ar : AM RState Bool) x.σ = .ok (v, σ'))
    (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrep : KRep (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) x.fe x' σ') (hgeo : KGeom (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) x.x x')
    (hext : x.σ.store.Ext σ'.store) (hφ : φ' ≤ x.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : st.dmem ⊨ KCells (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) x.S x.B x' ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗
        (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ' ∗ (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat) ∗
      (((s.regs.rsp.toBitVec - 24#64) ↦ₛ strBytes "missing") ∗ ((s.regs.rsp.toBitVec - 17#64) ↦ₛ [0#8])) ∗
      ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ w2) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ w3) ∗
      (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) :
    (aiC W I nd n).Outcome 0 x R ra t ⟨st, ra⟩ :=
  ai_ret W I v σ' x' φ' hsp h24 hrsp hdf hsaved hkept hM hrax hrep hgeo hext hφ hext_pk
    (Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (by rw [show s.regs.rsp.toBitVec - 17#64 = s.regs.rsp.toBitVec - 24#64 + 7#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), ← miss_split]
          exact pointsTo64_memRegion _ _))))) hm)

set_option hygiene false in
macro "ai_leafS " v:term:max σ':term:max x':term:max φ':term:max hM:term:max hrep:term:max hgeo:term:max
    hext:term:max hφ:term:max hpk:term:max : tactic =>
  `(tactic| (xend; exact ai_retS W I $v $σ' $x' $φ' (w2 := s.regs.rbp.toBitVec)
                        (w3 := s.regs.rbx.toBitVec) hsp h24 rfl (by first | rfl | exact hdf) hsaved hkept $hM rfl
                        $hrep $hgeo $hext $hφ $hpk (by xsep hm)))

set_option hygiene false in
macro "ai_leaf " v:term:max σ':term:max x':term:max φ':term:max hM:term:max hrep:term:max hgeo:term:max
    hext:term:max hφ:term:max hpk:term:max : tactic =>
  `(tactic| (xend; exact ai_ret W I $v $σ' $x' $φ' (w2 := s.regs.rbp.toBitVec)
                        (w3 := s.regs.rbx.toBitVec) hsp h24 rfl (by first | rfl | exact hdf) hsaved hkept $hM rfl
                        $hrep $hgeo $hext $hφ $hpk (by xsep hm)))

set_option maxHeartbeats 400000000 in
theorem r_entry (hI : ILaw I) (hset : ∀ s st, I.setStore s st = { s with store := st })
    {k : Nat} (hk : XInfixAt AnnIdentT.code k) (nd n : Nat)
    (hfind : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hbvar : (bvarKV W I nd).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (hstr : (strKV W nd).Meets 0 (Kraken.Labels.label! "st_intern_str"))
    (hnstr : (nstrKV W nd).Meets 0 (Kraken.Labels.label! "st_mk_nstr"))
    (x : KArgs (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) AI) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 W I nd n x R ra t).Region ((aiC W I nd n).Outcome 0 x R ra t) .entry := by
  have hbA : XInfixAt AnnIdentT.b1 (k + AnnIdentT.b0.length) :=
    X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left hk)))
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hnmd⟩, hrep, hφn, hφt, hlim, hneed⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hneed' : x.lo.toNat + (32 + nd) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have h32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hok := hrep.1
  rw [frame3 h24]
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by lia)
  have hr24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
    have := harea.below (n := 32) h32
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 24#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hal' : (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0 := by lia
  obtain ⟨hnN, hn32⟩ := name_node hok.wf hnmd
  have hφ64 : x.φ < 2 ^ 64 := by unfold fuelTop at hφt; lia
  xrunH hk
  refine wpS_callEnvFindL W (F := ?F1) (by xtgt) hfind x x.x x.σ x.φ emp x.a.n ?hmem1 ?h14a ?h15a ?hrdi1 hnN
    hrep hφ64 hacc ?harea1 ?hlo1 ?hal1 ?hdf1 ?hret1 ?hend1
  case hmem1 =>
    simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xent
  case h14a => exact h14
  case h15a => exact h15
  case hrdi1 => exact hdi
  case harea1 => exact harea'
  case hlo1 => show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; lia
  case hal1 => exact hal'
  case hdf1 => first | rfl | exact hdf
  case hend1 =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
      (end_any hm' (by xent))))
  case hret1 =>
    intro s1 φ1 hφ1 hans1 hdi1 h91 h101 h111
    simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, emp_sepConj]
    unfold FindAns at hans1
    cases hf1 : x.fe.findV x.σ.store x.a.n with
    | none =>
      simp only [hf1] at hans1
      have hrax1 : s1.regs.rax.toBitVec = 0#64 := hans1.1
      bv_hiddenK (xstep 2)
      all_goals try (show X86WP.ExitS _ (Kraken.Labels.label! "ib_ann_ident__no") _ _; xrunH hk)
      all_goals try (have hz : (s1.regs.rax.toBitVec == 0#64) = false := by assumption
                     rw [hrax1] at hz
                     exact absurd hz (by decide))
      xend
      exact ai_ret W I false x.σ x.x φ1 (w2 := s.regs.rbp.toBitVec) (w3 := s.regs.rbx.toBitVec) hsp h24 rfl
        (by first | rfl | exact hdf) hsaved hkept
        (AnnIdentM.ai_nodef hI x.fe (by intro cvF2 v hh h; rw [hf1] at h; cases h)) rfl hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _)
        (Store.Ext.refl _) hφ1 (fun _ _ _ => rfl) (by xsep hm)
    | some c =>
      simp only [hf1] at hans1
      have hans1' : CRecAt x.x.env c s1.regs.rax.toBitVec s1.regs.rdx.toBitVec := hans1
      have hER := hrep.2.2.1.rep
      have hne1 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero hER hans1'
      obtain ⟨ws1, lim1, o1, hR1, hc1, hlim1, hw1, hg1, hE1⟩ := crec_where hans1' hER hacc.2.2.1
      have hb1 := hc1.1
      have ha4 : RdOK s1.regs.rax.toBitVec 1 := rdok_fld0 hw1 hR1 (by lia) (by lia)
      have ha12 : RdOK (s1.regs.rax.toBitVec + BitVec.ofNat 64 12) 4 := rdok_fld hw1 hR1 (by lia) (by lia)
      have ha20 : RdOK (s1.regs.rax.toBitVec + BitVec.ofNat 64 20) 4 := rdok_fld hw1 hR1 (by lia) (by lia)
      refine wpS_rd (rd_fld0 (w := .W8) (kcells_envL W (x := x.x) (S := x.S) (B := x.B) (by xent) (hE1 _)) hR1 (by lia) (by decide))
        (fun hr4 => ?_)
      refine wpS_rd (rd_fld (j := 1) (b := 4) (c := 12) (w := .W32) (kcells_envL W (x := x.x) (S := x.S) (B := x.B) (by xent) (hE1 _)) hR1 rfl
        (by decide) (by lia)) (fun hr12 => ?_)
      refine wpS_rd (rd_fld (j := 2) (b := 4) (c := 20) (w := .W32) (kcells_envL W (x := x.x) (S := x.S) (B := x.B) (by xent) (hE1 _)) hR1 rfl
        (by decide) (by lia)) (fun hr20 => ?_)
      bv_hiddenK (xstep 6)
      all_goals try (show X86WP.ExitS _ (Kraken.Labels.label! "ib_ann_ident__no") _ _; clear hr4 hr12 hr20; xrunH hk)
      all_goals try (have hz : s1.regs.rax.toBitVec = 0#64 := by assumption
                     exact absurd hz hne1)
      ·
        have hne2 : kindOf ws1 o1 ≠ 2 := tag8_ne (by decide) (by assumption)
        xend
        exact ai_ret W I false x.σ x.x φ1 (w2 := s.regs.rbp.toBitVec) (w3 := s.regs.rbx.toBitVec) hsp h24 rfl
          (by first | rfl | exact hdf) hsaved hkept
          (AnnIdentM.ai_nodef hI x.fe (by intro cvF2 v hh h; rw [hf1] at h; cases h; exact hne2 hc1.kind)) rfl
          hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) hφ1 (fun _ _ _ => rfl) (by xsep hm)
      have hk2 : kindOf ws1 o1 = 2 := tag8_eq (by decide) (by assumption)
      obtain ⟨cvF2, v, hint, rfl⟩ := ckOf_eq_defn.mp (hc1.kind.symm.trans hk2)
      obtain ⟨hb6, -, hlps, -, -, hv1, -⟩ := hc1
      obtain ⟨hlw, hcnt, hel⟩ := hlps
      have hlw' : fld (ws1.getD (o1 + 1) 0#64) 32 32 + listWords cvF2.lps.length ≤ lim1 := hlw
      have hlW : 1 ≤ listWords cvF2.lps.length := by unfold listWords; lia
      have hcnt' : fld (ws1.getD (fld (ws1.getD (o1 + 1) 0#64) 32 32) 0#64) 0 32 = cvF2.lps.length := by
        exact hcnt
      have hRc : s1.regs.rdx.toBitVec +
          BitVec.setWidth 64 (BitVec.ofNat 32 (fld (ws1.getD (o1 + 1) 0#64) 32 32)) * 8#64 =
          s1.regs.rdx.toBitVec + BitVec.ofNat 64 (8 * fld (ws1.getD (o1 + 1) 0#64) 32 32) :=
        (ConLecheX86.Prove.F7.ProjLit.ix_addr0 _ _ _ zx_fld).symm
      have hc0 : RdOK (s1.regs.rdx.toBitVec +
          BitVec.setWidth 64 (BitVec.ofNat 32 (fld (ws1.getD (o1 + 1) 0#64) 32 32)) * 8#64) 4 :=
        rdok_fld0 hw1 hRc (by lia) (by lia)
      have hc4 : RdOK (s1.regs.rdx.toBitVec +
          BitVec.setWidth 64 (BitVec.ofNat 32 (fld (ws1.getD (o1 + 1) 0#64) 32 32)) * 8#64 + BitVec.ofNat 64 4) 4 :=
        rdok_fld hw1 hRc (by lia) (by lia)
      refine wpS_rd (rd_fld0 (w := .W32) (kcells_envL W (x := x.x) (S := x.S) (B := x.B) (by xent) (hE1 _)) hRc
        (by lia) (by decide)) (fun hrc0 => ?_)
      refine wpS_rd (rd_fld (j := 0) (b := 4) (c := 4) (w := .W32)
        (kcells_envL W (x := x.x) (S := x.S) (B := x.B) (by xent) (hE1 _)) hRc rfl (by decide) (by lia))
        (fun hrc4 => ?_)
      have hDL : ConLecheX86.Prove.F11.Iota.Parts.DefLive x.σ.store x.fe := defLive_of_view W hrep.2.2.1
      obtain ⟨vv, hvv⟩ := Option.isSome_iff_exists.mp (hDL x.a.n cvF2 v hint hf1)
      have hvn := ConLecheX86.Link.node?_of_viewE hvv
      obtain ⟨hvt, hvf, -, hv32, -⟩ := node_facts hok hvn
      have hBw : RdOK x.B (4 * x.x.img.us.length) := hacc.1.2.1
      have hiv : (BitVec.setWidth 64 (BitVec.ofNat 32 (fld (ws1.getD (o1 + 2) 0#64) 32 32))).toNat = v :=
        zx_fld.trans hv1
      obtain ⟨hav0, hav4, hav8⟩ := arena_oks hok hBw hvn (units_e _) h15 hiv
      refine wpS_rd (arena_rds hok (F2.Prove.F7.M2c.CtorView.kcells_arena _ (x := x.x) (S := x.S)
        (B := x.B) (by xent)) hvn (units_e _) h15 hiv).1 (fun hrv0 => ?_)
      bv_hiddenK (xstep 6)
      all_goals try (show X86WP.ExitS _ (Kraken.Labels.label! "ib_ann_ident__no") _ _; clear hr4 hr12 hr20 hrc0 hrc4 hrv0; xrunH hk)
      ·
        have hn1 : cvF2.lps.length ≠ 1 := by
          rw [← hcnt']; exact ofNat_ne_lit (n := 32) (by assumption) (fld_lt _ _ _) (by decide)
        xend
        exact ai_ret W I false x.σ x.x φ1 (w2 := s.regs.rbp.toBitVec) (w3 := s.regs.rbx.toBitVec) hsp h24 rfl
          (by first | rfl | exact hdf) hsaved hkept
          ((AnnIdentM.ai_def hI x.fe hf1).trans (AnnIdentM.aiv_len hI x.fe hn1)) rfl
          hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) hφ1 (fun _ _ _ => rfl) (by xsep hm)
      ·
        have hc1' : cvF2.lps.length = 1 := by
          rw [← hcnt']; exact ofNat_eq_lit (n := 32) (by assumption) (fld_lt _ _ _) (by decide)
        have htn : ConLecheX86.Prove.Store.tagOf (.e vv) ≠ 6 := by
          rw [← hvt]; exact tag8_ne (by decide) (by assumption)
        xend
        exact ai_ret W I false x.σ x.x φ1 (w2 := s.regs.rbp.toBitVec) (w3 := s.regs.rbx.toBitVec) hsp h24 rfl
          (by first | rfl | exact hdf) hsaved hkept
          ((AnnIdentM.ai_def hI x.fe hf1).trans (AnnIdentM.aiv_nlam hI x.fe hc1' hvv (etag_ne_lam htn))) rfl
          hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) hφ1 (fun _ _ _ => rfl) (by xsep hm)
      have hc1' : cvF2.lps.length = 1 := by
        rw [← hcnt']; exact ofNat_eq_lit (n := 32) (by assumption) (fld_lt _ _ _) (by decide)
      have htl : ConLecheX86.Prove.Store.tagOf (.e vv) = 6 := by
        rw [← hvt]; exact tag8_eq (by decide) (by assumption)
      obtain ⟨ty, b, rfl⟩ := lam_of_tag htl
      have hty_lt : ty < v := kid_lt2 hok.wf hvn (by simp [Node.kids])
      have hb_lt : b < v := kid_lt2 hok.wf hvn (by simp [Node.kids])
      have hty32 : ty < 2 ^ 32 := Nat.lt_trans hty_lt hv32
      have hb32 : b < 2 ^ 32 := Nat.lt_trans hb_lt hv32
      have hw1v : x.x.img.us.getD (v + 1) 0 = BitVec.ofNat 32 ty ∧ x.x.img.us.getD (v + 2) 0 = BitVec.ofNat 32 b := hvf
      obtain ⟨hlty, hlb⟩ := lam_kids hok.wf hvv
      obtain ⟨vt, hvt2⟩ := Option.isSome_iff_exists.mp hlty
      have htn2 := ConLecheX86.Link.node?_of_viewE hvt2
      obtain ⟨htt, htf, -, -, -⟩ := node_facts hok htn2
      have hity : (BitVec.setWidth 64 (x.x.img.us.getD (v + 1) 0#32)).toNat = ty := unit_val hw1v.1 hty32
      obtain ⟨hat0, -, hat8⟩ := arena_oks hok hBw htn2 (units_e _) h15 hity
      refine wpS_rd (arena_rds hok (F2.Prove.F7.M2c.CtorView.kcells_arena _ (x := x.x) (S := x.S)
        (B := x.B) (by xent)) htn2 (units_e _) h15 hity).1 (fun hrt0 => ?_)
      refine wpS_rd (arena_rds hok (F2.Prove.F7.M2c.CtorView.kcells_arena _ (x := x.x) (S := x.S)
        (B := x.B) (by xent)) hvn (units_e _) h15 hiv).2.2 (fun hrv12 => ?_)
      refine wpS_rd (arena_rds hok (F2.Prove.F7.M2c.CtorView.kcells_arena _ (x := x.x) (S := x.S)
        (B := x.B) (by xent)) hvn (units_e _) h15 hiv).2.1 (fun hrv8 => ?_)
      bv_hiddenK (xstep 4)
      all_goals try (show X86WP.ExitS _ (Kraken.Labels.label! "ib_ann_ident__no") _ _; clear hr4 hr12 hr20 hrc0 hrc4 hrv0 hrv8 hrv12 hrt0; xrunH hk)
      ·
        have htn : ConLecheX86.Prove.Store.tagOf (.e vt) ≠ 3 := by
          rw [← htt]; exact tag8_ne (by decide) (by assumption)
        xend
        exact ai_ret W I false x.σ x.x φ1 (w2 := s.regs.rbp.toBitVec) (w3 := s.regs.rbx.toBitVec) hsp h24 rfl
          (by first | rfl | exact hdf) hsaved hkept
          ((AnnIdentM.ai_def hI x.fe hf1).trans (AnnIdentM.aiv_nsort hI x.fe hc1' hvv hvt2 (etag_ne_sort htn))) rfl
          hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) hφ1 (fun _ _ _ => rfl) (by xsep hm)
      have htl2 : ConLecheX86.Prove.Store.tagOf (.e vt) = 3 := by
        rw [← htt]; exact tag8_eq (by decide) (by assumption)
      obtain ⟨u, rfl⟩ := sort_of_tag htl2
      have hu_lt : u < ty := kid_lt2 hok.wf htn2 (by simp [Node.kids])
      have hu32 : u < 2 ^ 32 := Nat.lt_trans hu_lt hty32
      have hw1t : x.x.img.us.getD (ty + 2) 0 = BitVec.ofNat 32 u :=
        (u64At_pack (show u64At x.x.img.us (ty + 2) = pack u 0 from htf) hu32 (by decide)).1
      obtain ⟨lu, hlu⟩ := sort_kid hok.wf hvt2
      have hun := ConLecheX86.Link.node?_of_viewL hlu
      obtain ⟨hut, huf, -, -, -⟩ := node_facts hok hun
      have hiu : (BitVec.setWidth 64 (x.x.img.us.getD (ty + 2) 0#32)).toNat = u := unit_val hw1t hu32
      obtain ⟨hau0, -, hau8⟩ := arena_oks hok hBw hun (Nat.le_trans (by decide) (units_l _)) h15 hiu
      obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb
      have hbn := ConLecheX86.Link.node?_of_viewE hvb
      obtain ⟨hbt, hbf, -, -, hbfit⟩ := node_facts hok hbn
      have hib : (BitVec.setWidth 64 (x.x.img.us.getD (v + 2) 0#32)).toNat = b := unit_val hw1v.2 hb32
      obtain ⟨hab0, hab4, hab8⟩ := arena_oks hok hBw hbn (units_e _) h15 hib
      refine wpS_rd (arena_rds hok (F2.Prove.F7.M2c.CtorView.kcells_arena _ (x := x.x) (S := x.S)
        (B := x.B) (by xent)) hbn (units_e _) h15 hib).2.2 (fun hrb12 => ?_)
      refine wpS_rd (arena_rds hok (F2.Prove.F7.M2c.CtorView.kcells_arena _ (x := x.x) (S := x.S)
        (B := x.B) (by xent)) hbn (units_e _) h15 hib).2.1 (fun hrb8 => ?_)
      refine wpS_rd (arena_rds hok (F2.Prove.F7.M2c.CtorView.kcells_arena _ (x := x.x) (S := x.S)
        (B := x.B) (by xent)) hbn (units_e _) h15 hib).1 (fun hrb0 => ?_)
      refine wpS_rd (arena_rds hok (F2.Prove.F7.M2c.CtorView.kcells_arena _ (x := x.x) (S := x.S)
        (B := x.B) (by xent)) hun (Nat.le_trans (by decide) (units_l _)) h15 hiu).2.2 (fun hru8 => ?_)
      refine wpS_rd (arena_rds hok (F2.Prove.F7.M2c.CtorView.kcells_arena _ (x := x.x) (S := x.S)
        (B := x.B) (by xent)) hun (Nat.le_trans (by decide) (units_l _)) h15 hiu).1 (fun hru0 => ?_)
      refine wpS_rd (arena_rds hok (F2.Prove.F7.M2c.CtorView.kcells_arena _ (x := x.x) (S := x.S)
        (B := x.B) (by xent)) htn2 (units_e _) h15 hity).2.2 (fun hrt8 => ?_)
      clear hr4 hr12 hr20 hrc0 hrv0 hrv8 hrv12 hrt0 ha4 ha12 ha20 hc0 hav0 hav4 hav8 hat0
      clear hlw hlw' hlW hcnt hcnt' hb1 hlim1 hw1 hg1 hE1 hR1 hRc hne1 hans1 hans1' hER hb6 hty_lt hb_lt hu_lt hvn htn2 hw1v
        hw1t hiv hity hvt hvf htt htf hv32 hDL
      bv_hiddenK (xstep 11)
      all_goals try (show X86WP.ExitS _ (Kraken.Labels.label! "ib_ann_ident__no") _ _; clear hrt8 hru0 hru8 hrb0 hrb8 hrb12; xrunH hk)
      all_goals try (show X86WP.ExitS _ _ _ _; refine X86WP.Loop.exit_goto_at hbA (X86WP.Loop.label_head hbA rfl) rfl ?_; bv_hiddenK (xstep 3))
      all_goals try (show X86WP.ExitS _ (Kraken.Labels.label! "ib_ann_ident__no") _ _; clear hrt8 hru0 hru8 hrb0 hrb8 hrb12; xrunH hk)
      all_goals have hcv := AnnIdentM.ai_def (n := x.a.n) (ar := x.a.ar) hI x.fe hf1
      all_goals try (
        have htn : ConLecheX86.Prove.Store.tagOf (.l lu) ≠ 20 := by
          rw [← hut]; exact tag8_ne (by decide) (by assumption)
        ai_leaf false x.σ x.x φ1
          (hcv.trans (AnnIdentM.aiv_nparam hI x.fe hc1' hvv hvt2 hlu (not_param_of_tag htn)))
          hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) hφ1 (fun _ _ _ => rfl))
      all_goals
        have htl3 : ConLecheX86.Prove.Store.tagOf (.l lu) = 20 := by
          rw [← hut]; exact tag8_eq (by decide) (by assumption)
        obtain ⟨p', rfl⟩ := param_of_tag htl3
        have hp_lt : p' < u := kid_lt2 hok.wf hun (by simp [Node.kids])
        have hp32 : p' < 2 ^ 32 := Nat.lt_trans hp_lt hu32
        have hw1u : x.x.img.us.getD (u + 2) 0 = BitVec.ofNat 32 p' :=
          (u64At_pack (show u64At x.x.img.us (u + 2) = pack p' 0 from huf) hp32 (by decide)).1
        have hfp' : x.x.img.us.getD (u + 2) 0#32 = BitVec.ofNat 32 p' := hw1u
        have hcvp := hcv.trans (AnnIdentM.aiv_param hI x.fe hc1' hvv hvt2 hlu)
        have hp0 : fld (ws1.getD (fld (ws1.getD (o1 + 1) 0#64) 32 32) 0#64) 32 32 = cvF2.lps.getD 0 default := by
          have h0 := hel 0 (show 0 < cvF2.lps.length by lia)
          rw [List.getD_eq_getElem?_getD (l := cvF2.lps), List.getElem?_eq_getElem (by lia : 0 < cvF2.lps.length),
            Option.getD_some]
          exact h0
        clear huf
      all_goals try (
        have har : x.a.ar = 1 := by
          have e := (by assumption : s.regs.rsi.toBitVec = 1#64); rw [← hsi, e]; try rfl
        have htn : ConLecheX86.Prove.Store.tagOf (.e vb) ≠ 1 := by
          rw [← hbt]; exact tag8_ne (by decide) (by assumption)
        ai_leaf false x.σ x.x φ1
          (hcvp.trans (har ▸ AnnIdentM.aib1_nbvar hI x.fe hvb (etag_ne_bvar htn)))
          hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) hφ1 (fun _ _ _ => rfl))
      all_goals try (
        have h1 : x.a.ar ≠ 1 := by
          rw [← hsi]; intro e
          have := (by assumption : (s.regs.rsi.toBitVec == 1#64) = false)
          rw [show s.regs.rsi.toBitVec = 1#64 from BitVec.eq_of_toNat_eq (by simp [e])] at this
          exact absurd this (by decide)
        have h2 : x.a.ar ≠ 2 := by
          rw [← hsi]; intro e
          have := (by assumption : (s.regs.rsi.toBitVec == 2#64) = false)
          rw [show s.regs.rsi.toBitVec = 2#64 from BitVec.eq_of_toNat_eq (by simp [e])] at this
          exact absurd this (by decide)
        ai_leaf false x.σ x.x φ1
          (hcvp.trans (AnnIdentM.aib_nar hI x.fe h1 h2))
          hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) hφ1 (fun _ _ _ => rfl))
      all_goals try (
        have har : x.a.ar = 2 := by
          have e := (by assumption : s.regs.rsi.toBitVec = 2#64); rw [← hsi, e]; try rfl
        have htn : ConLecheX86.Prove.Store.tagOf (.e vb) ≠ 6 := by
          rw [← hbt]; exact tag8_ne (by decide) (by assumption)
        ai_leaf false x.σ x.x φ1
          (hcvp.trans (har ▸ AnnIdentM.aib2_nlam hI x.fe hvb (etag_ne_lam htn)))
          hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) hφ1 (fun _ _ _ => rfl))
      all_goals try (
        have har : x.a.ar = 1 := by
          have e := (by assumption : s.regs.rsi.toBitVec = 1#64); rw [← hsi, e]; try rfl
        have htl : ConLecheX86.Prove.Store.tagOf (.e vb) = 1 := by
          rw [← hbt]; exact tag8_eq (by decide) (by assumption)
        obtain ⟨j, rfl⟩ := bvar_of_tag htl
        have hj16 : j < 2 ^ 16 := by simpa [Node.fits] using hbfit
        have hfj : u64At x.x.img.us (b + 2) = BitVec.ofNat 64 j := hbf.1
        clear hbf
        obtain ⟨-, hab8q⟩ := arena_oks4 hok hBw hbn (units_bvar j) h15 hib
        refine wpS_rd (arena_rds4 hok (F2.Prove.F7.M2c.CtorView.kcells_arena _ (x := x.x) (S := x.S)
        (B := x.B) (by xent)) hbn (units_bvar j) h15 hib).2 (fun hrb8q => ?_)
        clear hrt8 hru0 hrb0 hrb8 hrb12 hat8 hau0 hab0 hab4 hab8
        xrunHB hk
        all_goals try (
          have hj0 : j ≠ 0 := by
            have := (by with_reducible assumption : (u64At x.x.img.us (b + 2) == 0#64) = false)
            rw [hfj] at this; exact ofNat_ne_lit this (Nat.lt_trans hj16 (by decide)) (by decide)
          ai_leaf false x.σ x.x φ1
            (hcvp.trans (har ▸ AnnIdentM.aib1_j hI x.fe hvb hj0))
            hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) hφ1 (fun _ _ _ => rfl))
        all_goals (
          have hj0 : j = 0 := by
            have := (by with_reducible assumption : u64At x.x.img.us (b + 2) = 0#64)
            rw [hfj] at this; exact ofNat_eq_lit this (Nat.lt_trans hj16 (by decide)) (by decide)
          subst hj0)
        all_goals try (
          have hpp : (cvF2.lps.getD 0 default == p') = false := by
            have h0 := (by assumption : (BitVec.ofNat 32 (fld (ws1.getD (fld (ws1.getD (o1 + 1) 0#64) 32 32) 0#64) 32 32) == x.x.img.us.getD (u + 2) 0#32) = false)
            rw [hfp'] at h0
            have := ofNat_ne_lit (n := 32) h0 (fld_lt _ _ _) hp32
            rw [hp0] at this
            simpa using this
          ai_leaf false x.σ x.x φ1
            (hcvp.trans ((har ▸ AnnIdentM.aib1_yes hI x.fe hvb).trans
              (by rw [show (cvF2.levelParams.getD 0 default == p') = false from hpp])))
            hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) hφ1 (fun _ _ _ => rfl))
        all_goals (
          have hpp : (cvF2.lps.getD 0 default == p') = true := by
            have h0 := (by assumption : BitVec.ofNat 32 (fld (ws1.getD (fld (ws1.getD (o1 + 1) 0#64) 32 32) 0#64) 32 32) = x.x.img.us.getD (u + 2) 0#32)
            rw [hfp'] at h0
            have := ofNat_eq_lit (n := 32) h0 (fld_lt _ _ _) hp32
            rw [hp0] at this
            simpa using this
          ai_leaf true x.σ x.x φ1
            (hcvp.trans ((har ▸ AnnIdentM.aib1_yes hI x.fe hvb).trans
              (by rw [show (cvF2.levelParams.getD 0 default == p') = true from hpp])))
            hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) hφ1 (fun _ _ _ => rfl)))
      have har : x.a.ar = 2 := by
        have e := (by assumption : s.regs.rsi.toBitVec = 2#64); rw [← hsi, e]; try rfl
      have htlb : ConLecheX86.Prove.Store.tagOf (.e vb) = 6 := by
        rw [← hbt]; exact tag8_eq (by decide) (by assumption)
      obtain ⟨D, c, rfl⟩ := lam_of_tag htlb
      have hD_lt : D < b := kid_lt2 hok.wf hbn (by simp [Node.kids])
      have hc_lt : c < b := kid_lt2 hok.wf hbn (by simp [Node.kids])
      have hD32 : D < 2 ^ 32 := Nat.lt_trans hD_lt hb32
      have hc32 : c < 2 ^ 32 := Nat.lt_trans hc_lt hb32
      have hw1b : x.x.img.us.getD (b + 1) 0 = BitVec.ofNat 32 D ∧ x.x.img.us.getD (b + 2) 0 = BitVec.ofNat 32 c := hbf
      obtain ⟨hlD, hlc⟩ := lam_kids hok.wf hvb
      obtain ⟨vc, hvc⟩ := Option.isSome_iff_exists.mp hlc
      have hcn := ConLecheX86.Link.node?_of_viewE hvc
      obtain ⟨hct, hcf, -, -, hcfit⟩ := node_facts hok hcn
      have hic : (BitVec.setWidth 64 (x.x.img.us.getD (b + 2) 0#32)).toNat = c := unit_val hw1b.2 hc32
      have hfD : x.x.img.us.getD (b + 1) 0#32 = BitVec.ofNat 32 D := hw1b.1
      clear hbf
      obtain ⟨hac0, -, -⟩ := arena_oks hok hBw hcn (units_e _) h15 hic
      refine wpS_rd (arena_rds hok (F2.Prove.F7.M2c.CtorView.kcells_arena _ (x := x.x) (S := x.S)
        (B := x.B) (by xent)) hcn (units_e _) h15 hic).1 (fun hrc0 => ?_)
      clear hrt8 hru0 hrb0 hat8 hau0 hab0
      bv_hiddenK (xstep 2)
      all_goals try (show X86WP.ExitS _ _ _ _; xrunHB hk)
      all_goals try (
        have htn : ConLecheX86.Prove.Store.tagOf (.e vc) ≠ 1 := by
          rw [← hct]; exact tag8_ne (by decide) (by assumption)
        ai_leaf false x.σ x.x φ1
          (hcvp.trans (har ▸ AnnIdentM.aib2_nbvar hI x.fe hvb hvc (etag_ne_bvar htn)))
          hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) hφ1 (fun _ _ _ => rfl))
      have htlc : ConLecheX86.Prove.Store.tagOf (.e vc) = 1 := by
        rw [← hct]; exact tag8_eq (by decide) (by assumption)
      obtain ⟨j, rfl⟩ := bvar_of_tag htlc
      have hj16 : j < 2 ^ 16 := by simpa [Node.fits] using hcfit
      have hfj : u64At x.x.img.us (c + 2) = BitVec.ofNat 64 j := hcf.1
      clear hcf
      obtain ⟨-, hac8q⟩ := arena_oks4 hok hBw hcn (units_bvar j) h15 hic
      refine wpS_rd (arena_rds4 hok (F2.Prove.F7.M2c.CtorView.kcells_arena _ (x := x.x) (S := x.S)
        (B := x.B) (by xent)) hcn (units_bvar j) h15 hic).2 (fun hrc8q => ?_)
      clear hrc0 hac0
      xrunHB hk
      all_goals try (
        have hj1 : j ≠ 1 := by
          have := (by with_reducible assumption : (u64At x.x.img.us (c + 2) == 1#64) = false)
          rw [hfj] at this; exact ofNat_ne_lit this (Nat.lt_trans hj16 (by decide)) (by decide)
        ai_leaf false x.σ x.x φ1
          (hcvp.trans (har ▸ AnnIdentM.aib2_j hI x.fe hvb hvc hj1))
          hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) hφ1 (fun _ _ _ => rfl))
      all_goals (
        have hj1 : j = 1 := by
          have := (by with_reducible assumption : u64At x.x.img.us (c + 2) = 1#64)
          rw [hfj] at this; exact ofNat_eq_lit this (Nat.lt_trans hj16 (by decide)) (by decide)
        subst hj1)
      all_goals try (
        have hpp : cvF2.levelParams.getD 0 default ≠ p' := by
          have h0 := (by assumption : (BitVec.ofNat 32 (fld (ws1.getD (fld (ws1.getD (o1 + 1) 0#64) 32 32) 0#64) 32 32) == x.x.img.us.getD (u + 2) 0#32) = false)
          rw [hfp'] at h0
          have := ofNat_ne_lit (n := 32) h0 (fld_lt _ _ _) hp32
          rw [hp0] at this
          exact this
        ai_leaf false x.σ x.x φ1
          (hcvp.trans (har ▸ AnnIdentM.aib2_p hI x.fe hvb hvc hpp))
          hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) hφ1 (fun _ _ _ => rfl))
      have hpp : cvF2.levelParams.getD 0 default = p' := by
        have h0 := (by assumption : BitVec.ofNat 32 (fld (ws1.getD (fld (ws1.getD (o1 + 1) 0#64) 32 32) 0#64) 32 32) = x.x.img.us.getD (u + 2) 0#32)
        rw [hfp'] at h0
        have := ofNat_eq_lit (n := 32) h0 (fld_lt _ _ _) hp32
        rw [hp0] at this
        exact this
      subst hpp
      xcallK hbvar with (F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) x x.x x.σ φ1 (⟨0⟩ : N1))
        (frame := F2)
      case hmem =>
        simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
          F2.Prove.F7.KArgs.next]
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs => first | rfl | simp [N1.regs]
      case hrep => exact hrep
      case hn => exact Nat.le_trans hφ1 hφt
      case htop => exact Nat.le_trans hφ1 hφt
      case hlo => exact hlim
      case hneed => show x.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; lia
      case hacc => exact hacc
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal'
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
          (end_any hm' (by xent))))
      case hret =>
        intro s2 z σ1 x1 φ2 hM1 hres1 hrep1 hgeo1 hext1 hφ2 hext1_pk
        simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, emp_sepConj]
        have hz : s2.regs.rax.toBitVec.toNat = z := hres1.1
        have hlz : LiveE σ1.store z := hres1.2
        have hok1 : StoreImgOK2 σ1.store x1.img := hrep1.1
        have hz32 : z < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok1.wf2 hlz
        have hφ2' : φ2 ≤ x.φ := Nat.le_trans hφ2 hφ1
        have hgo := hcvp.trans (har ▸ AnnIdentM.aib2_go hI x.fe hvb hvc hM1)
        clear hrc4 hc4 hru8 hau8 hrb8 hab4 hrb12 hab8 hrc8q hac8q hib hiu hic hun hbn hcn hbt hut hct hw1u hfp' hfj hp0 hel
        bv_hiddenK (xstep 2)
        all_goals try (show X86WP.ExitS _ _ _ _; xrunHB hk)
        ·
          have hDz : D = z := by
            have e := (by assumption : x.x.img.us.getD (b + 1) 0#32 =
              BitVec.setWidth 32 s2.regs.rax.toBitVec)
            rw [hfD] at e
            have e2 := congrArg BitVec.toNat e
            simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth] at e2
            rw [Nat.mod_eq_of_lt hD32, hz, Nat.mod_eq_of_lt hz32] at e2
            exact e2
          ai_leaf true σ1 x1 φ2 (hgo.trans (if_pos hDz)) hrep1 hgeo1 hext1 hφ2' hext1_pk
        have hDz : D ≠ z := by
          have f := (by assumption : (x.x.img.us.getD (b + 1) 0#32 ==
            BitVec.setWidth 32 s2.regs.rax.toBitVec) = false)
          intro e
          have : BitVec.setWidth 32 s2.regs.rax.toBitVec = x.x.img.us.getD (b + 1) 0#32 := by
            rw [hfD]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
            rw [hz, e]
          rw [this] at f; simp at f
        have hgw := hgo.trans (if_neg hDz)
        have hacc1 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc hgeo1
        have hBw1 : RdOK x.B (4 * x1.img.us.length) := hacc1.1.2.1
        obtain ⟨vD, hvD⟩ := Option.isSome_iff_exists.mp hlD
        have hvD1 : σ1.store.viewE? D = some vD := hext1.viewE? hvD
        have hDn1 := ConLecheX86.Link.node?_of_viewE hvD1
        obtain ⟨hDt, hDf, -, -, -⟩ := node_facts hok1 hDn1
        have hiD : (BitVec.setWidth 64 (x.x.img.us.getD (b + 1) 0#32)).toNat = D := unit_val hw1b.1 hD32
        obtain ⟨haD0, -, haD8⟩ := arena_oks hok1 hBw1 hDn1 (units_e _) h15 hiD
        refine wpS_rd (arena_rds hok1 (F2.Prove.F7.M2c.CtorView.kcells_arena _ (x := x1) (S := x.S)
          (B := x.B) (by xent)) hDn1 (units_e _) h15 hiD).1 (fun hrD0 => ?_)
        bv_hiddenK (xstep 2)
        all_goals try (show X86WP.ExitS _ _ _ _; xrunHB hk)
        ·
          have htn : ConLecheX86.Prove.Store.tagOf (.e vD) ≠ 4 := by
            rw [← hDt]; exact tag8_ne (by decide) (by assumption)
          ai_leaf false σ1 x1 φ2 (hgw.trans (AnnIdentM.aw_nconst hI x.fe hvD1 (etag_ne_const htn)))
            hrep1 hgeo1 hext1 hφ2' hext1_pk
        have htlD : ConLecheX86.Prove.Store.tagOf (.e vD) = 4 := by
          rw [← hDt]; exact tag8_eq (by decide) (by assumption)
        obtain ⟨nn, us, rfl⟩ := const_of_tag htlD
        have hnn_lt : nn < D := kid_lt2 hok1.wf hDn1 (by simp [Node.kids])
        have hus_lt : us < D := kid_lt2 hok1.wf hDn1 (by simp [Node.kids])
        have hnn32 : nn < 2 ^ 32 := Nat.lt_trans hnn_lt hD32
        have hus32 : us < 2 ^ 32 := Nat.lt_trans hus_lt hD32
        have hw1D := u64At_pack (show u64At x1.img.us (D + 2) = pack nn us from hDf) hnn32 hus32
        clear hDf
        obtain ⟨haD12, -⟩ := arena_oks4 hok1 hBw1 hDn1 (units_const nn us) h15 hiD
        refine wpS_rd (arena_rds4 hok1 (F2.Prove.F7.M2c.CtorView.kcells_arena _ (x := x1) (S := x.S)
          (B := x.B) (by xent)) hDn1 (units_const nn us) h15 hiD).1 (fun hrD12 => ?_)
        clear hrD0 haD0
        obtain ⟨hdn, l, hls⟩ := const_kids hok1.wf hvD1
        have husn := ConLecheX86.Link.node?_of_viewLs hls
        obtain ⟨-, husf, -, -, husfit⟩ := node_facts hok1 husn
        have hl32 : l.length < 2 ^ 32 := by simpa [Node.fits] using husfit
        have hius : (BitVec.setWidth 64 (x1.img.us.getD (D + 3) 0#32)).toNat = us := unit_val hw1D.2 hus32
        obtain ⟨-, haus8q⟩ := arena_oks4 hok1 hBw1 husn (units_ls _) h15 hius
        refine wpS_rd (arena_rds4 hok1 (F2.Prove.F7.M2c.CtorView.kcells_arena _ (x := x1) (S := x.S)
          (B := x.B) (by xent)) husn (units_ls _) h15 hius).2 (fun hrus8 => ?_)
        have hfl : u64At x1.img.us (us + 2) = BitVec.ofNat 64 l.length := husf.1
        clear husf
        xrunHB hk
        rotate_left
        ·
          have hl : l.length ≠ 0 := by
            have := (by with_reducible assumption : (u64At x1.img.us (us + 2) == 0#64) = false)
            rw [hfl] at this; exact ofNat_ne_lit this (Nat.lt_trans hl32 (by decide)) (by decide)
          ai_leaf false σ1 x1 φ2 (hgw.trans (AnnIdentM.aw_nzero hI x.fe hvD1 hls hl)) hrep1 hgeo1 hext1 hφ2' hext1_pk
        have hl0 : l = [] := by
          have := (by with_reducible assumption : u64At x1.img.us (us + 2) = 0#64)
          rw [hfl] at this; exact List.eq_nil_of_length_eq_zero (ofNat_eq_lit this (Nat.lt_trans hl32 (by decide)) (by decide))
        subst hl0
        xcallK hstr with (F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) x x1 σ1 φ2
            (⟨s.regs.rsp.toBitVec - 24#64, "missing"⟩ : StrA)) (frame := F3)
        case hmem =>
          rw [miss_split]
          simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          xent
        case h14 => exact h14
        case h15 => exact h15
        case hregs =>
          refine ⟨rfl, ?_⟩
          show (7#64).toNat = (strBytes "missing").length
          rw [miss_bytes]; rfl
        case hrep => exact hrep1
        case hn => exact Nat.le_trans hφ2' hφt
        case htop => exact Nat.le_trans hφ2' hφt
        case hlo => exact hlim
        case hneed => show x.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; omega_only [hneed', hr24]
        case hacc => exact hacc1
        case hxacc =>
          show RdOK (s.regs.rsp.toBitVec - 24#64) (strBytes "missing").length
          rw [miss_bytes]
          have := hsr.sub 0 7 (by omega_only [])
          simpa using this
        case harea => exact harea'
        case hal => exact hal'
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
            (end_any hm' (by xent))))
        case hret =>
        intro s3 sv σ2 x2 φ3 hM2 hres2 hrep2 hgeo2 hext2 hφ3 hext2_pk
        simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        have hsv : s3.regs.rax.toBitVec.toNat = sv := hres2.1
        have hok2 : StoreImgOK2 σ2.store x2.img := hrep2.1
        obtain ⟨str, hstr'⟩ := Option.isSome_iff_exists.mp hres2.2
        have hsv32 : (sv : Nat) < 2 ^ 32 := (ConLecheX86.Prove.Store.handle_bounds hok2.wf (ConLecheX86.Link.node?_of_viewS hstr')).2
        have hs2 := AnnIdentM.runW_internS hI.store hset hM2
        have hφ3' : φ3 ≤ x.φ := Nat.le_trans hφ3 hφ2'
        have hext12 : x.σ.store.Ext σ2.store := Store.Ext.trans hext1 hext2
        have hext12_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
        have hgeo12 : KGeom (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) x.x x2 := ConLecheX86.F2.Prove.F7.KGeom.trans hgeo1 hgeo2
        have hacc2 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc1 hgeo2
        have hBw2 : RdOK x.B (4 * x2.img.us.length) := hacc2.1.2.1
        have hvD2 : σ2.store.viewE? D = some (.const nn us) := hext2.viewE? hvD1
        have hDn2 := ConLecheX86.Link.node?_of_viewE hvD2
        obtain ⟨-, hDf2, -, -, -⟩ := node_facts hok2 hDn2
        have hw1D2 := u64At_pack (show u64At x2.img.us (D + 2) = pack nn us from hDf2) hnn32 hus32
        obtain ⟨-, -, haD8'⟩ := arena_oks hok2 hBw2 hDn2 (units_e _) h15 hiD
        xnorm
        clear hrD12 haD12 hrus8 haus8q haD8
        refine wpS_rd (arena_rds hok2 (F2.Prove.F7.M2c.CtorView.kcells_arena _ (x := x2) (S := x.S)
          (B := x.B) (by xent)) hDn2 (units_e _) h15 hiD).2.2 (fun hrD8 => ?_)
        xrunHB hk
        have hnn2 : (σ2.store.decodeN nn).isSome := by
          obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.mp hdn
          rw [ConLecheX86.Link.decodeN_ext hext2 hnm]; rfl
        xcallK hnstr with (F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) x x2 σ2 φ3
            (⟨nn, sv⟩ : NS)) (frame := F4)
        case hmem =>
          simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          xent
        case h14 => exact h14
        case h15 => exact h15
        case hregs =>
          refine ⟨?_, ?_, hnn2, hres2.2⟩
          · first
            | exact unit_val hw1D2.1 hnn32
            | (show (BitVec.setWidth 64 (x2.img.us.getD (D + 2) 0#32)).toNat = nn
               exact unit_val hw1D2.1 hnn32)
          · first
            | (simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hsv]; omega_only [hsv32])
            | (show (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat = sv
               have hN : @LT.lt Nat instLTNat sv (2 ^ 32) := hsv32
               rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hsv]; omega_only [hN])
        case hrep => exact hrep2
        case hn => exact Nat.le_trans hφ3' hφt
        case htop => exact Nat.le_trans hφ3' hφt
        case hlo => exact hlim
        case hneed => show x.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; omega_only [hneed', hr24]
        case hacc => exact hacc2
        case hxacc => trivial
        case harea => exact harea'
        case hal => exact hal'
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
            (end_any hm' (by xent))))
        case hret =>
        intro s4 mh σ3 x3 φ4 hM3 hres3 hrep3 hgeo3 hext3 hφ4 hext3_pk
        simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, emp_sepConj]
        have hmh : s4.regs.rax.toBitVec.toNat = mh := hres3.1
        have hok3 : StoreImgOK2 σ3.store x3.img := hrep3.1
        obtain ⟨hnm3, hmh32⟩ := name_node hok3.wf hres3.2
        have hmh32' : (mh : Nat) < 2 ^ 32 := hmh32
        have hm3 := AnnIdentM.runW_mkNStr hI.store hset hM3
        have hφ4' : φ4 ≤ x.φ := Nat.le_trans hφ4 hφ3'
        have hext13 : x.σ.store.Ext σ3.store := Store.Ext.trans hext12 hext3
        have hext13_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext12 hext3 hext12_pk hext3_pk)
        have hgeo13 : KGeom (ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) x.x x3 := ConLecheX86.F2.Prove.F7.KGeom.trans hgeo12 hgeo3
        have hacc3 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc2 hgeo3
        have hgw3 := hgw.trans (AnnIdentM.aw_go hI x.fe hvD1 hls hs2 hm3)
        have hφ64' : φ4 < 2 ^ 64 := by omega_only [hφ4', hφ64]
        clear hrD8 haD8'
        xrunHB hk
        refine wpS_callEnvFindL W (F := ?F5) (by xtgt) hfind x x3 σ3 φ4 emp mh ?hmem5 ?h14b ?h15b ?hrdi5 hnm3
          hrep3 hφ64' hacc3 ?harea5 ?hlo5 ?hal5 ?hdf5 ?hret5 ?hend5
        case hmem5 =>
          simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          xent
        case h14b => exact h14
        case h15b => exact h15
        case hrdi5 =>
          first
          | (simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hmh]; omega_only [hmh32'])
          | (show (BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec)).toNat = mh
             have hN : @LT.lt Nat instLTNat mh (2 ^ 32) := hmh32
             rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hmh]; omega_only [hN])
        case harea5 => exact harea'
        case hlo5 => show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; omega_only [h32, hr24]
        case hal5 => exact hal'
        case hdf5 => first | rfl | exact hdf
        case hend5 =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
            (end_any hm' (by xent))))
        case hret5 =>
        intro s5 φ5 hφ5 hans5 hdi5 h95 h105 h115
        simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, emp_sepConj]
        have hφ5' : φ5 ≤ x.φ := Nat.le_trans hφ5 hφ4'
        unfold FindAns at hans5
        cases hf5 : x.fe.findV σ3.store mh with
        | none =>
          simp only [hf5] at hans5
          have hrax5 : s5.regs.rax.toBitVec = 0#64 := hans5.1
          bv_hiddenK (xstep 2)
          all_goals try (show X86WP.ExitS _ _ _ _; xrunHB hk)
          all_goals try (have hz : (s5.regs.rax.toBitVec == 0#64) = false := by with_reducible assumption
                         rw [hrax5] at hz
                         exact absurd hz (by decide))
          ai_leafS false σ3 x3 φ5 (hgw3.trans (by rw [hf5])) hrep3 hgeo13 hext13 hφ5' hext13_pk
        | some c2 =>
          simp only [hf5] at hans5
          have hans5' : CRecAt x3.env c2 s5.regs.rax.toBitVec s5.regs.rdx.toBitVec := hans5
          have hER5 := hrep3.2.2.1.rep
          have hne5 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero hER5 hans5'
          obtain ⟨ws5, lim5, o5, hR5, hc5, hlim5, hw5, hg5, hE5⟩ := crec_where hans5' hER5 hacc3.2.2.1
          obtain ⟨hb65, -, hlps5, hty5, -⟩ := hc5
          obtain ⟨hlw5, hcnt5, -⟩ := hlps5
          have hlw5' : fld (ws5.getD (o5 + 1) 0#64) 32 32 + listWords c2.cv.lps.length ≤ lim5 := hlw5
          have hlW5 : 1 ≤ listWords c2.cv.lps.length := by unfold listWords; omega_only []
          have hcnt5' : fld (ws5.getD (fld (ws5.getD (o5 + 1) 0#64) 32 32) 0#64) 0 32 = c2.cv.lps.length := by
            exact hcnt5
          have ha16 : RdOK (s5.regs.rax.toBitVec + BitVec.ofNat 64 16) 4 := rdok_fld hw5 hR5 (by omega_only [hb65, hlim5, hg5]) (by omega_only [hb65, hlim5, hg5])
          have ha12' : RdOK (s5.regs.rax.toBitVec + BitVec.ofNat 64 12) 4 := rdok_fld hw5 hR5 (by omega_only [hb65, hlim5, hg5]) (by omega_only [hb65, hlim5, hg5])
          refine wpS_rd (rd_fld (j := 2) (b := 0) (c := 16) (w := .W32)
            (kcells_envL W (x := x3) (S := x.S) (B := x.B) (by xent) (hE5 _)) hR5 rfl
            (by decide) (by omega_only [hb65, hlim5, hg5])) (fun hr16 => ?_)
          refine wpS_rd (rd_fld (j := 1) (b := 4) (c := 12) (w := .W32)
            (kcells_envL W (x := x3) (S := x.S) (B := x.B) (by xent) (hE5 _)) hR5 rfl
            (by decide) (by omega_only [hb65, hlim5, hg5])) (fun hr12' => ?_)
          have hRc5 : s5.regs.rdx.toBitVec +
              BitVec.setWidth 64 (BitVec.ofNat 32 (fld (ws5.getD (o5 + 1) 0#64) 32 32)) * 8#64 =
              s5.regs.rdx.toBitVec + BitVec.ofNat 64 (8 * fld (ws5.getD (o5 + 1) 0#64) 32 32) :=
            (ConLecheX86.Prove.F7.ProjLit.ix_addr0 _ _ _ zx_fld).symm
          have hc05 : RdOK (s5.regs.rdx.toBitVec +
              BitVec.setWidth 64 (BitVec.ofNat 32 (fld (ws5.getD (o5 + 1) 0#64) 32 32)) * 8#64) 4 :=
            rdok_fld0 hw5 hRc5 (by omega_only [hlw5', hlW5, hlim5, hg5]) (by omega_only [hlw5', hlW5, hlim5, hg5])
          refine wpS_rd (rd_fld0 (w := .W32) (kcells_envL W (x := x3) (S := x.S) (B := x.B) (by xent) (hE5 _))
            hRc5 (by omega_only [hlw5', hlW5, hlim5, hg5]) (by decide)) (fun hrc05 => ?_)
          xrunHB hk
          all_goals try (have hz : s5.regs.rax.toBitVec = 0#64 := by with_reducible assumption
                         exact absurd hz hne5)
          all_goals have hty5' : fld (ws5.getD (o5 + 2) 0#64) 0 32 = c2.cv.type := hty5
          all_goals first
            |
              (have hneT : c2.toConstantVal.type ≠ D := by
                 first
                 | (have h0 := (by with_reducible assumption :
                      (x.x.img.us.getD (b + 1) 0#32 ==
                        BitVec.ofNat 32 (fld (ws5.getD (o5 + 2) 0#64) 0 32)) = false)
                    rw [hfD] at h0
                    have h := ofNat_ne_lit (n := 32) h0 hD32 (fld_lt _ _ _)
                    rw [hty5'] at h; exact fun e => h e.symm)
                 | (have h0 := (by with_reducible assumption :
                      (BitVec.ofNat 32 (fld (ws5.getD (o5 + 2) 0#64) 0 32) ==
                        x.x.img.us.getD (b + 1) 0#32) = false)
                    rw [hfD] at h0
                    have h := ofNat_ne_lit (n := 32) h0 (fld_lt _ _ _) hD32
                    rw [hty5'] at h; exact h)
               have hb : (c2.toConstantVal.type == D && c2.toConstantVal.levelParams.length == 0) = false := by
                 rw [beq_false_of_ne hneT, Bool.false_and]
               ai_leafS false σ3 x3 φ5 (hgw3.trans (by simp only [hf5, hb])) hrep3 hgeo13 hext13 hφ5' hext13_pk)
            |
              (have hneL : c2.toConstantVal.levelParams.length ≠ 0 := by
                 have h := ofNat_ne_lit (n := 32) (by with_reducible assumption :
                   (BitVec.ofNat 32 (fld (ws5.getD (fld (ws5.getD (o5 + 1) 0#64) 32 32) 0#64) 0 32) == 0#32) = false)
                   (fld_lt _ _ _) (by decide)
                 rw [hcnt5'] at h; exact h
               have hb : (c2.toConstantVal.type == D && c2.toConstantVal.levelParams.length == 0) = false := by
                 rw [beq_false_of_ne hneL, Bool.and_false]
               ai_leafS false σ3 x3 φ5 (hgw3.trans (by simp only [hf5, hb])) hrep3 hgeo13 hext13 hφ5' hext13_pk)
            |
              (have hT : c2.toConstantVal.type = D := by
                 first
                 | (have h0 := (by with_reducible assumption :
                      x.x.img.us.getD (b + 1) 0#32 =
                        BitVec.ofNat 32 (fld (ws5.getD (o5 + 2) 0#64) 0 32))
                    rw [hfD] at h0
                    have h := ofNat_eq_lit (n := 32) h0 hD32 (fld_lt _ _ _)
                    rw [hty5'] at h; exact h.symm)
                 | (have h0 := (by with_reducible assumption :
                      BitVec.ofNat 32 (fld (ws5.getD (o5 + 2) 0#64) 0 32) =
                        x.x.img.us.getD (b + 1) 0#32)
                    rw [hfD] at h0
                    have h := ofNat_eq_lit (n := 32) h0 (fld_lt _ _ _) hD32
                    rw [hty5'] at h; exact h)
               have hL : c2.toConstantVal.levelParams.length = 0 := by
                 have h := ofNat_eq_lit (n := 32) (by with_reducible assumption :
                   BitVec.ofNat 32 (fld (ws5.getD (fld (ws5.getD (o5 + 1) 0#64) 32 32) 0#64) 0 32) = 0#32)
                   (fld_lt _ _ _) (by decide)
                 rw [hcnt5'] at h; exact h
               have hb : (c2.toConstantVal.type == D && c2.toConstantVal.levelParams.length == 0) = true := by
                 rw [hT, hL]; simp
               ai_leafS true σ3 x3 φ5 (hgw3.trans (by simp only [hf5, hb])) hrep3 hgeo13 hext13 hφ5' hext13_pk)

end Region

/-! ## The function meets its contract -/

section Meets

variable [XHost]

theorem annIdent_meets_code (W : ConLecheX86.F2.Prove.F7.KView) (I : IndCtx RState) (hI : ILaw I)
    (hset : ∀ s st, I.setStore s st = { s with store := st }) {k : Nat} (hk : XInfixAt AnnIdentT.code k)
    (nd n : Nat)
    (hfind : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hbvar : (bvarKV W I nd).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (hstr : (strKV W nd).Meets 0 (Kraken.Labels.label! "st_intern_str"))
    (hnstr : (nstrKV W nd).Meets 0 (Kraken.Labels.label! "st_mk_nstr")) :
    (aiC W I nd n).Meets 0 (Kraken.Labels.label! "ib_ann_ident") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [aiC, ConLecheX86.F2.Prove.F11.Iota.annIdentC, ConLecheX86.F2.Prove.F7.rmC, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, BitVec.ofNat_eq_ofNat,
    BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  exact (cuts2 W I nd n x R ra t).runs_label
    (fun | .entry => r_entry W I hI hset hk nd n hfind hbvar hstr hnstr x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end Meets

end ConLecheX86.F2.Prove.F11.Iota.Parts
