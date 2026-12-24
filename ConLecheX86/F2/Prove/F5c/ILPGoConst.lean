import ConLecheX86.F2.Prove.F5c.ILPGoSort
import ConLecheX86.F2.Prove.F5c.ILPGoCuts
import ConLecheX86.F2.Prove.F5c.LPModelT
import ConLecheX86.F2.Prove.Walk.LiftGoFacts
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.Prove.F5c.ILPGoConst
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)
open ConLecheX86.F2.Prove.Store (mkConstVC mkLListVC)
open ConLecheX86.Prove.F5c (LPLists ULoc kILP WalkCells StackCells StackFit LvOK)
open ConLecheX86.Prove.F5c.ILPGo (Frame7 bufAt stackCells_room stackCells_split stackCells_below)
open ConLecheX86.Prove.F5c.ILPGo.Const (fr_addr limitCell_eq name_lt32 const_kids ofNat_toNat_of_lt region_w32
  exitS_carve drop_of ls_elem_dec isSomeL_ext take_set_succ w32_region buf_split buf_merge ce_rdi' wpS_rd_intro)
open ConLecheX86.F2.Prove.F5c.ILPGo.Sort (SRest storeCells_eq lvlSubstC_pre_eq lvlSubstC_post_eq ofArgs_eq ce_r15'
  ce_r14' ce_rsp' get_rsp wpS_open3 drop_to area_at lvl_lt32)

namespace ConLecheX86.F2.Prove.F5c.ILPGo.Const

open ConLecheX86.F2.Prove.F5c ConLecheX86.F2.Prove.F5c.ILPGo

variable [XHost]

/-! ## The frame from the arm's stack pointer -/

omit [XHost] in
/-- `Mem7` with the frame at `r` (= the entry's stack pointer `- 56`), the arena's units out of the store's cells. -/
theorem mem7_fr {V : Tables2} {x : LPArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {w0 w1 w2 w3 r : BitVec 64} (hr : r = t.regs.rsp.toBitVec - BitVec.ofNat 64 56) :
    Mem7 x R ra t ls w0 w1 w2 w3 =
      (((r + 56#64) ↦₆₄ ra.toBitVec) ∗
        (((r + 48#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ ((r + 40#64) ↦₆₄ slotAddr x t) ∗
          ((r + 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 24#64) ↦₆₄ w3) ∗
          ((r + 16#64) ↦₆₄ w2) ∗ ((r + 8#64) ↦₆₄ w1) ∗ (r ↦₆₄ w0)) ∗
        StackCells x.lo r ∗
        ((((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec ls.img.us) ∗ SRest t.regs.r14.toBitVec ls.img) ∗
          V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
          WalkCells t.regs.r14.toBitVec x.gen x.wbase ls.ws) ∗ R)) := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := fr_addr hr
  unfold Mem7 Pushed Frame7 LSCells
  rw [storeCells_eq, e1, e2, e3, e4, e5, e6, e7, e0]

theorem mkConst_pre_eq {V : Tables2} (y : MkArgs2 V) (u : MachineData) :
    (mkConstVC V).pre y u = ((X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec y.img.us) ∗
      SRest u.regs.r14.toBitVec y.img) ∗ V.cells u.regs.r14.toBitVec y.vi ∗ emp := rfl

theorem mkConst_post_eq {V : Tables2} (y : MkArgs2 V) (u v : MachineData) :
    (mkConstVC V).post y u v = (∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
      ⌜y.st.mkConst2 u.regs.rdi.toBitVec.toNat u.regs.rsi.toBitVec.toNat = some (v.regs.rax.toBitVec.toNat, st') ∧
        StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc u.regs.r14.toBitVec vi' ∧ Grow2 y.img img' ∧
        (∀ w ∈ [2, 3], Fresh02 y.img img' v.regs.rax.toBitVec.toNat w) ∧
        (Store.PadsOK2 y.st y.img.us → Store.PadsOK2 st' img'.us)⌝ ∗
      (((X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec img'.us) ∗ SRest u.regs.r14.toBitVec img') ∗
        V.cells u.regs.r14.toBitVec vi' ∗ emp)) := rfl

/-! ## Model facts -/

omit [XHost] in
/-- **A level-list node's units in the image**: its header unit, its fields (`FieldsOK2`: the length as the 64-bit
value at unit `h+2`, the handles as units from `h+4`), inside the arena, the handle and the length below `2^32`. -/
theorem ls_words {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {hs : List Handle}
    (hv : st.viewLs? h = some hs) :
    (∃ res, HdrOK (hdrAt img.us h) (.ls hs) (st.hdrD h) res) ∧ FieldsOK2 img.us h (.ls hs) ∧
      h + 4 + hs.length ≤ img.us.length ∧ h < 2 ^ 32 ∧ hs.length < 2 ^ 32 := by
  have hn := ConLecheX86.Link.node?_of_viewLs hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  obtain ⟨hhdr, hf⟩ := hok.arena.node h ent hent
  have hd : st.hdrD h = ent.hdr := by
    simp only [Store.hdrD, Store.hdr?, hent, Option.map_some, Option.getD_some]
  have hspan := hok.wf2.span h ent hent
  have h2 := hok.wf2.top_le
  have h3 := hok.wf2.cap_le
  have h4 := hok.arena.len
  have hfit := hok.wf2.fits h ent hent
  rw [hev] at hhdr hf hspan hfit
  have hu : (Node.ls hs).units = 2 * (2 + (hs.length + 1) / 2) := by
    simp [Node.units, Node.small, Node.words]
  rw [hu] at hspan
  obtain ⟨-, hs2⟩ := hspan
  have hlen : hs.length < 2 ^ 32 := by simpa [Node.fits] using hfit
  refine ⟨⟨st.resBit h, by rw [hd]; exact hhdr⟩, hf, ?_, ?_, hlen⟩ <;>
    (try simp only [ConLecheX86.Model.Handle] at hs2 h2 h3 h4 ⊢) <;> lia

omit [XHost] in
/-- **The cutoff test of the text on a level list** (`testl $512, 0(%r15,%rax,4)`: bit 9 of the header unit) is
the model's `hasLP`. -/
theorem lp_iff_ls {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {c : Nat} {hs : List Handle}
    (hv : st.viewLs? c = some hs) :
    (img.us.getD c 0#32 &&& 512#32 = 0#32) ↔ st.hasLP c = false := by
  obtain ⟨⟨res, hh⟩, -⟩ := ls_words hok hv
  have hlp : (fld (hdrAt img.us c) 9 1 = 1) = ((st.hdrD c).lp = true) := hh.lp
  have hf : fld (hdrAt img.us c) 9 1 = (img.us.getD c 0#32).toNat / 2 ^ 9 % 2 ^ 1 := by
    show (hdrAt img.us c).toNat / 2 ^ 9 % 2 ^ 1 = _
    rw [toNat_hdrAtU]; rfl
  have e : (img.us.getD c 0#32 &&& 512#32).toNat = (img.us.getD c 0#32).toNat / 2 ^ 9 % 2 ^ 1 * 2 ^ 9 := by
    rw [BitVec.toNat_and, show (512#32).toNat = (2 ^ 1 - 1) <<< 9 by decide, ConLecheX86.Prove.Store.and_mask]
  show _ ↔ (st.hdrD c).lp = false
  constructor
  · intro h0
    have h1 : (img.us.getD c 0#32).toNat / 2 ^ 9 % 2 ^ 1 = 0 := by
      have := congrArg BitVec.toNat h0
      rw [e] at this
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
      lia
    cases hb : (st.hdrD c).lp
    · rfl
    · have : fld (hdrAt img.us c) 9 1 = 1 := by rw [hlp, hb]
      lia
  · intro h0
    have h1 : fld (hdrAt img.us c) 9 1 ≠ 1 := fun h => by rw [hlp, h0] at h; cases h
    apply BitVec.eq_of_toNat_eq
    rw [e]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod]
    lia

omit [XHost] in
/-- The name and the list handle of a `const` node as the units `h+2`, `h+3` (`FieldsOK2`: `u64At us (h+2) =
pack n vs`, `n < 2^32`). -/
theorem const_units {us : List (BitVec 32)} {h n vs : Nat} (hf : u64At us (h + 2) = pack n vs) (hn : n < 2 ^ 32) :
    us.getD (h + 2) 0#32 = BitVec.ofNat 32 n ∧ us.getD (h + 3) 0#32 = BitVec.ofNat 32 vs := by
  refine ⟨?_, ?_⟩
  · rw [← WordsU.u64At_lo, hf, pack_loU]
  · rw [show h + 3 = h + 2 + 1 by lia, ← WordsU.u64At_hi, hf, pack_hiU hn]

omit [XHost] in
theorem setWidth_ofNat32 {n : Nat} (hn : n < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

/-! ## The loop: the list's elements, the buffer's cells, the made list -/

omit [XHost] in
/-- What `internLsC2` (`st_mk_llist`'s model, the chunk maker) gives: a larger store (found: the same or the top
padded; added), a handle below `2^32`, a list that decodes. -/
theorem internLs_facts {st st' : Store} {l : List Handle} {r : Handle} (hwf : st.WF) (hwf' : st'.WF)
    (hi : st.internLsC2 l = some (r, st')) : Ext st st' ∧ r < 2 ^ 32 ∧ (st'.decodeLs r).isSome := by
  have hi' : st.internC2 (.ls l) = some (r, st') := hi
  have hn : st'.node? r = some (.ls l) := by
    rcases internC2_cases hi' with ⟨hx, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩ | ⟨_, _, _, rfl, rfl⟩
    · exact (hwf.index (.ls l) r).mp hx
    · rw [hitSt_node?]; exact (hwf.index (.ls l) r).mp hx
    · exact ConLecheX86.Link.addNode2_node_place st (.ls l)
  refine ⟨?_, (handle_bounds hwf' hn).2,
    ConLecheX86.Link.decodeLs_isSome_of_view hwf' (ConLecheX86.Link.viewLs_of_node hn)⟩
  rcases internC2_cases hi' with ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩ | ⟨_, _, _, _, rfl⟩
  · exact Ext.refl _
  · exact hitSt_ext st _
  · exact ConLecheX86.Link.addNode2_ext hwf _

omit [XHost] in
/-- What `internE2` gives: a handle below `2^32`. -/
theorem internE2_lt32 {st st' : Store} {v : NodeE} {r : Handle} (hwf : st.WF) (hwf' : st'.WF)
    (hi : st.internE2 v = some (r, st')) : r < 2 ^ 32 := by
  have hi' : st.intern2 (.e v) = some (r, st') := hi
  have hn : st'.node? r = some (.e v) := by
    rcases ConLecheX86.Link.intern2_cases hi' with ⟨hx, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
    · exact (hwf.index (.e v) r).mp hx
    · exact ConLecheX86.Link.addNode2_node_place st (.e v)
  exact (handle_bounds hwf' hn).2

omit [XHost] in
/-- **The u32 element `i` of a level-list node** (`movl 16(%rdx,%rcx,4)`, `rdx = B + 4 vs` the node's address) is
`hs[i]`: unit `vs + 4 + i`. -/
theorem rd_lvl {P F : SepProp} {B : BitVec 64} {us : List (BitVec 32)} {vs i : Nat} {hs : List Handle}
    (h : P ⊢ (X86WP.Heap.pointsToWords32 B us) ∗ F)
    (hf : ∀ j (hj : j < hs.length), (us.getD (vs + 4 + j) 0).toNat = hs[j])
    (hi : i < hs.length) (hlen : vs + 4 + i < us.length) {ea : BitVec 64}
    (hea : (ea - B).toNat = 4 * vs + 16 + 4 * i) :
    X86WP.MemRd (Satisfies P) ea .W32 (BitVec.ofNat 32 (hs.getD i 0)) := by
  have hg : hs.getD i 0 = hs[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hfi := hf i hi
  have e4 : (4 * vs + 16 + 4 * i) / 4 = vs + 4 + i := by lia
  have hm := X86WP.Heap.MemRd.of_words32_in h hea (by lia) (by rw [e4]; exact hlen)
  have hv : us.getD ((4 * vs + 16 + 4 * i) / 4) 0#32 = BitVec.ofNat 32 (hs.getD i 0) := by
    rw [e4]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hg, ← hfi, Nat.mod_eq_of_lt (BitVec.isLt _)]
    rfl
  rw [← hv]; exact hm

theorem mkLList_pre_eq {V : Tables2} (hs : List (BitVec 32)) (y : MkArgs2 V) (u : MachineData) :
    (mkLListVC V hs).pre y u = ((X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec y.img.us) ∗
      SRest u.regs.r14.toBitVec y.img) ∗
      V.cells u.regs.r14.toBitVec y.vi ∗ ConLecheX86.Prove.Store.pointsToWords32 u.regs.rdi.toBitVec hs := rfl

theorem mkLList_post_eq {V : Tables2} (hs : List (BitVec 32)) (y : MkArgs2 V) (u v : MachineData) :
    (mkLListVC V hs).post y u v = (∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
      ⌜y.st.internLsC2 (hs.map (·.toNat)) = some (v.regs.rax.toBitVec.toNat, st') ∧
        StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc u.regs.r14.toBitVec vi' ∧ Grow2 y.img img' ∧
        (∀ w ∈ ([] : List Nat), Fresh02 y.img img' v.regs.rax.toBitVec.toNat w) ∧
        (Store.PadsOK2 y.st y.img.us → Store.PadsOK2 st' img'.us)⌝ ∗
      (((X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec img'.us) ∗ SRest u.regs.r14.toBitVec img') ∗
        V.cells u.regs.r14.toBitVec vi' ∗ ConLecheX86.Prove.Store.pointsToWords32 u.regs.rdi.toBitVec hs)) := rfl

omit [XHost] in
/-- `MemLoop` with the frame at `r` (= the entry's stack pointer `- 56`). -/
theorem memLoop_fr {V : Tables2} {x : LPArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {n vs i need : Nat} {cells : List (BitVec 32)} {r : BitVec 64}
    (hr : r = t.regs.rsp.toBitVec - BitVec.ofNat 64 56) :
    MemLoop x R ra t ls n vs i need cells =
      (((r + 56#64) ↦₆₄ ra.toBitVec) ∗
        (((r + 48#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ ((r + 40#64) ↦₆₄ slotAddr x t) ∗
          ((r + 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 24#64) ↦₆₄ BitVec.ofNat 64 need) ∗
          ((r + 16#64) ↦₆₄ BitVec.ofNat 64 i) ∗ ((r + 8#64) ↦₆₄ BitVec.ofNat 64 vs) ∗
          (r ↦₆₄ BitVec.ofNat 64 n)) ∗
        (ConLecheX86.Prove.Store.pointsToWords32 (r - BitVec.ofNat 64 need) cells) ∗
        StackCells x.lo (r - BitVec.ofNat 64 need) ∗
        ((((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec ls.img.us) ∗ SRest t.regs.r14.toBitVec ls.img) ∗
          V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗ ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          WalkCells t.regs.r14.toBitVec x.gen x.wbase ls.ws) ∗ R)) := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := fr_addr hr
  unfold MemLoop Pushed Frame7 LSCells bufAt
  rw [storeCells_eq, limitCell_eq, e1, e2, e3, e4, e5, e6, e7, e0]

end ConLecheX86.F2.Prove.F5c.ILPGo.Const

namespace ConLecheX86.F2.Prove.F5c.ILPGo

open ConLecheX86.F2.Prove.F5c ILPGo.Const

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_constMk {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5c.ILPCode.code k)
    (H : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (n vs vs' : Nat) (ls : LS V)
    (w2 w3 : BitVec 64) :
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.constMk n vs vs' ls w2 w3) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlimt⟩, hmiss, hv, hsub, hvs32, hdls, hls, hws⟩ := hpre
  obtain ⟨hdft, ⟨⟨hpp, htab, hrbx, hrbp, hr12, hrdi, ⟨E, hdecE⟩, hlp, hfit⟩, hbnd⟩, hacc, hal⟩ := id hF
  obtain ⟨hok, hvok, hLok, hwl, hwb, hsl⟩ := id hpp
  obtain ⟨hsa, hva, hla, hwa, harea⟩ := id hacc
  have hcs : cStackSlack = 331776 := rfl
  have hfit1 := hfit.1
  have hdm := H.callees.dm_le
  obtain ⟨hdn, -⟩ := const_kids hok.wf hv
  have hdn' := isSomeN_ext hls.ext hdn
  have hn32 := name_lt32 hok.wf hdn
  have hsp' : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 56 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hfr : StackAt 56 t.regs.rsp.toBitVec := harea.guard (by lia)
  have hfw : WrOK s.regs.rsp.toBitVec 64 := by rw [hsp]; exact hfr.2
  have hfr' : RdOK s.regs.rsp.toBitVec 64 := by rw [hsp]; exact hfr.1
  rw [mem7_fr hsp, ← h15, ← h14, stackCells_room x.lo _ (by lia)]
  xrunH hk
  xcallRe H.callees.const with (⟨ls.st, ls.img, ls.vi⟩ : MkArgs2 V)
  case room => exact s.regs.rsp.toBitVec.toNat - x.lo.toNat
  case hroom => lia
  case hD => lia
  case hmem =>
    simp only [mkConst_pre_eq, ce_r15', ce_r14', get_rsp]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => exact hdf
  case hargs =>
    refine ⟨hls.img, hls.vok, H.callees.decl _ _ _ hls.vok, ?_, ?_⟩
    · change (ls.st.decodeN (BitVec.ofNat 64 n).toNat).isSome
      rw [ofNat_toNat_of_lt hn32]; exact hdn'
    · change (ls.st.decodeLs (BitVec.ofNat 64 vs').toNat).isSome
      rw [ofNat_toNat_of_lt hvs32]; exact hdls
  case hacc =>
    change StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img ∧ V.acc s.regs.r14.toBitVec ls.vi ∧ True
    rw [h15, h14]; exact ⟨hsa.of_grow hls.step.1, hls.vacc, trivial⟩
  case hstk =>
    show StackAt dm (s.regs.rsp.toBitVec - 8#64)
    rw [hsp, show t.regs.rsp.toBitVec - 56#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact area_at harea (by lia)
  case hend =>
    intro ra' a' s' hg hm'
    obtain ⟨rfl, -, h14', h15', hdf', hk'⟩ := hg
    exact Runs.done (Or.inl (go_exh GiveUp.exhausted (h14'.trans h14) (h15'.trans h15) hdf'
      (kept_trans hkept hk') (drop_to (by xent) hm')))
  case hret =>
    intro s2 _
    rw [mkConst_post_eq]
    refine wpS_open3 (fun st2 img2 vi2 hφ => ?_)
    obtain ⟨hmk, hok2, hvok2, hva2, hg2, hfw2, -⟩ := hφ
    change ls.st.internE2 (.const (BitVec.ofNat 64 n).toNat (BitVec.ofNat 64 vs').toNat) =
      some (s2.regs.rax.toBitVec.toNat, st2) at hmk
    rw [ofNat_toNat_of_lt hn32, ofNat_toNat_of_lt hvs32] at hmk
    change V.acc s.regs.r14.toBitVec vi2 at hva2
    rw [h14] at hva2
    have hrun0 := go_const_run (ks := x.L.ksL) (us := x.L.vsL) (s := LS.ms x (LS.ofArgs x)) hmiss hv hsub
      (internF2_of hmk)
    have hrun : instLPGoTF2 x.L.ksL x.L.vsL (hOf t) (LS.ms x (LS.ofArgs x)) =
        some (s2.regs.rax.toBitVec.toNat,
          (LS.ms x ⟨st2, img2, vi2, ls.ws⟩).put (hOf t) s2.regs.rax.toBitVec.toNat) := by
      rw [hrun0]
      show some (_, ({ st := st2, tab := lpTabOf x.gen x.ws } : ILPS).put _ _) =
        some (_, ({ st := st2, tab := lpTabOf x.gen ls.ws } : ILPS).put _ _)
      rw [hws]
    have hr2 := internE2_lt32 hls.img.wf hok2.wf hmk
    have hls2 : LS.OK x t.regs.r14.toBitVec ⟨st2, img2, vi2, ls.ws⟩ :=
      LS.OK.ofMk (v := .const n vs') hls ⟨hdn', hdls⟩ hmk hok2 hvok2 hva2 hg2 (fun w hw => hfw2 w hw)
    xrunH hk
    xcut (.out s2.regs.rax.toBitVec.toNat ⟨st2, img2, vi2, ls.ws⟩)
    · exact ⟨⟨by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hbx, hbp, h12, h14, h15, rfl, hkept, hF, hlimt⟩, hrun, rfl, hr2, hls2⟩
    · refine SepProp.Satisfies.mono (mem7_mem3 (w0 := BitVec.ofNat 64 n) (w1 := BitVec.ofNat 64 vs') (w2 := w2)
        (w3 := w3) (by lia)) ?_
      rw [mem7_fr hsp, ← h15, ← h14, stackCells_room x.lo _ (by lia)]
      xsep hm

set_option linter.unusedVariables false in
set_option maxHeartbeats 4000000 in
theorem r_const {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5c.ILPCode.code k)
    (H : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (n vs : Nat)
    (w0 w1 w2 w3 : BitVec 64) :
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.const n vs w0 w1 w2 w3) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlimt⟩, h13, hmiss⟩, hv⟩ := hpre
  obtain ⟨hdft, ⟨⟨hpp, htab, hrbx, hrbp, hr12, hrdi, ⟨E, hdecE⟩, hlp, hfit⟩, hbnd⟩, hacc, hal⟩ := id hF
  obtain ⟨hok, hvok, hLok, hwl, hwb, hsl⟩ := id hpp
  obtain ⟨hsa, hva, hla, hwa, harea⟩ := id hacc
  have hcs : cStackSlack = 331776 := rfl
  have hfit1 := hfit.1
  obtain ⟨-, hfl, hwd, hh32⟩ := ConLecheX86.F2.Prove.Walk.LiftGo.node_words hok hv
  have hfl' : u64At x.img.us (s.regs.r13.toBitVec.toNat + 2) = pack n vs := by rw [h13]; exact hfl
  have hu8 : (Node.e (.const n vs)).units = 8 := by simp [Node.units, Node.small, Node.words]
  have hwd2 : t.regs.rdi.toBitVec.toNat + 8 ≤ x.img.us.length := by rw [hu8] at hwd; exact hwd
  have hwd' : s.regs.r13.toBitVec.toNat + 3 < x.img.us.length := by rw [h13]; lia
  have hB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hsa.arena
  obtain ⟨hdn, hdls⟩ := const_kids hok.wf hv
  have hn32 := name_lt32 hok.wf hdn
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hdls
  obtain ⟨hs, hvl, -, -⟩ := ConLecheX86.Link.decodeLs_inv hL
  obtain ⟨-, ⟨hfl1, hfli⟩, hlw, hvs32, hlen32⟩ := ls_words hok hvl
  obtain ⟨eN0, eV0⟩ := const_units hfl' hn32
  have eT : BitVec.setWidth 64 (x.img.us.getD (s.regs.r13.toBitVec.toNat + 3) 0#32) = BitVec.ofNat 64 vs := by
    rw [eV0]; exact setWidth_ofNat32 hvs32
  have eL : BitVec.setWidth 64 (x.img.us.getD (s.regs.r13.toBitVec.toNat + 2) 0#32) = BitVec.ofNat 64 n := by
    rw [eN0]; exact setWidth_ofNat32 hn32
  have hT : (BitVec.setWidth 64 (x.img.us.getD (s.regs.r13.toBitVec.toNat + 3) 0#32)).toNat = vs := by
    rw [eT]; exact ofNat_toNat_of_lt hvs32
  have haw : (BitVec.setWidth 64 (x.img.us.getD (s.regs.r13.toBitVec.toNat + 3) 0#32)).toNat < x.img.us.length := by
    rw [hT]; lia
  have haw3 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.r13.toBitVec.toNat + 3) 0#32)).toNat + 2 + 1 <
      x.img.us.length := by
    rw [hT]; lia
  have hsp' : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 56 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hfr : StackAt 56 t.regs.rsp.toBitVec := harea.guard (by lia)
  have hfw : WrOK s.regs.rsp.toBitVec 64 := by rw [hsp]; exact hfr.2
  have hfr' : RdOK s.regs.rsp.toBitVec 64 := by rw [hsp]; exact hfr.1
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  obtain ⟨need, hneed⟩ : ∃ need, need = 16 * ((4 * hs.length + 15) / 16) := ⟨_, rfl⟩
  have eN : u64At x.img.us ((BitVec.setWidth 64 (x.img.us.getD (s.regs.r13.toBitVec.toNat + 3) 0#32)).toNat + 2) *
      4#64 + 15#64 &&& 18446744073709551600#64 = BitVec.ofNat 64 need := by
    rw [hT, hfl1]
    apply BitVec.eq_of_toNat_eq
    rw [LiftGo.and_m16_toNat]
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    lia
  have hOK0 : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := LS.OK.ofArgs hpp htab hva
  rw [mem7_fr hsp, ← h15, ← h14, ofArgs_eq, limitCell_eq]
  bv_hiddenK xstep 7
  ·
    rename_i _ hz
    rw [hT] at hz
    have hc : x.st.hasLP vs = false := (lp_iff_ls hok hvl).1 hz
    xcut (.constMk n vs vs (LS.ofArgs x) w2 w3)
    · exact ⟨⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlimt⟩, hmiss, hv, lsnode_cut hc, hvs32, hdls, hOK0,
        rfl⟩
    · rw [mem7_fr hsp, ← h15, ← h14, ofArgs_eq, limitCell_eq]
      rw [eT, eL] at hm
      xsep hm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hB (fun hUl => ?_)
  obtain ⟨rn, an⟩ := hUl.pair (BitVec.setWidth 64 (x.img.us.getD (s.regs.r13.toBitVec.toNat + 3) 0#32)) 8 2 rfl haw3
  xrunH hk
  ·
    xend
    exact go_exh GiveUp.exhausted h14 h15 hdf hkept (drop_of (by xent) hm)
  ·
    xend
    exact go_exh GiveUp.exhausted h14 h15 hdf hkept (drop_of (by xent) hm)
  ·
    rename_i _ hz _ hu1 hu2
    rw [hT] at hz
    have hne : ¬ (x.img.us.getD vs 0#32 &&& 512#32 = 0#32) := by
      intro h; rw [h] at hz; exact absurd hz (by decide)
    have hlpv : x.st.hasLP vs = true := by
      cases hb : x.st.hasLP vs
      · exact absurd ((lp_iff_ls hok hvl).2 hb) hne
      · rfl
    rw [eN] at hu2
    have hu1' : ¬ s.regs.rsp.toBitVec.toNat < x.lim.toNat := by
      intro h; simp only [BitVec.ult, decide_eq_false_iff_not] at hu1; exact hu1 h
    have hneed64 : need < 2 ^ 64 := by lia
    have hu2' : need ≤ s.regs.rsp.toBitVec.toNat - x.lim.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hu2
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at hu2
      lia
    have hroom : x.lo.toNat + need ≤ s.regs.rsp.toBitVec.toNat := by lia
    rw [stackCells_below hroom]
    refine exitS_carve (b := s.regs.rsp.toBitVec - BitVec.ofNat 64 need) (n := need) (k := need / 4)
      (by xent) (by lia) (by lia) (fun cells hcl => ?_)
    xcut (.constLoop n vs hs need 0 cells (LS.ofArgs x))
    · refine ⟨?_, hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlimt, hmiss, hv, hlpv, hvl, hlen32, hneed,
        by lia, by lia, by lia, ?_, ?_, hOK0, rfl⟩
      · rw [eN, hsp]; rfl
      · show substLsWF2 x.L.ksL x.L.vsL x.st (hs.take 0) =
          some ((cells.take 0).map (·.toNat), (LS.ofArgs x).st)
        simp only [List.take_zero, List.map_nil]; exact substLsW_nil _
      · intro c hc; simp at hc
    · rw [memLoop_fr hsp, ← h15, ← h14, ofArgs_eq]
      rw [eN, eT, eL] at hm
      xsep hm

set_option maxHeartbeats 4000000 in
theorem r_constLoop {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5c.ILPCode.code k)
    (H : Hyps V dm N) (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (n vs : Nat) (hs : List Handle)
    (need i : Nat) (cells : List (BitVec 32)) (ls : LS V) :
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.constLoop n vs hs need i cells ls) := by
  xenter hk
  obtain ⟨hsp, h13, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlimt, hmiss, hv, hlpv, hvl, hlen32, hneed, hroom,
    hi, hcl, hsub, hdc, hls, hws⟩ := hpre
  obtain ⟨hdft, ⟨⟨hpp, htab, hrbx, hrbp, hr12, hrdi, ⟨E, hdecE⟩, hlp, hfit⟩, hbnd⟩, hacc, hal⟩ := id hF
  obtain ⟨hok, hvok, hLok, hwl, hwb, hsl⟩ := id hpp
  obtain ⟨hsa, hva, hla, hwa, harea⟩ := id hacc
  have hcs : cStackSlack = 331776 := rfl
  have hfit1 := hfit.1
  have hdm := H.callees.dm_le
  have hvl' : ls.st.viewLs? vs = some hs :=
    ConLecheX86.Link.viewLs_of_node (hls.ext.node? (ConLecheX86.Link.node?_of_viewLs hvl))
  obtain ⟨-, ⟨hfl1, hfli⟩, hlw, hvs32, -⟩ := ls_words hls.img hvl'
  have hB : RdOK s.regs.r15.toBitVec (4 * ls.img.us.length) := by
    rw [h15]; exact (hsa.of_grow hls.step.1).arena
  have h13' : s.regs.r13.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 56 := by rw [h13]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hfr : StackAt 56 t.regs.rsp.toBitVec := harea.guard (by lia)
  have hfw : WrOK s.regs.r13.toBitVec 64 := by rw [h13]; exact hfr.2
  have hfr' : RdOK s.regs.r13.toBitVec 64 := by rw [h13]; exact hfr.1
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  have hbuf : s.regs.r13.toBitVec - BitVec.ofNat 64 need = s.regs.rsp.toBitVec := by rw [h13, hsp]; rfl
  have hvs32' : vs < 2 ^ 32 := hvs32
  have hvn : (BitVec.ofNat 64 vs).toNat = vs := ofNat_toNat_of_lt hvs32
  have hvl1 : (BitVec.ofNat 64 vs).toNat + 2 + 1 < ls.img.us.length := by rw [hvn]; lia
  have hK : u64At ls.img.us ((BitVec.ofNat 64 vs).toNat + 2) = BitVec.ofNat 64 hs.length := by
    rw [hvn]; exact hfl1
  have hsp' : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 56 - need := by
    rw [hsp]; unfold bufAt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hs8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hs8e : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 (64 + need) := by
    apply BitVec.eq_of_toNat_eq
    rw [hs8]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [hs8e]; exact harea.below (by lia)
  have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hbw : WrOK s.regs.rsp.toBitVec (56 + need + 8) := by
    have h1 := (harea.guard (slack := 56 + need) (by lia)).2
    have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 (56 + need) = s.regs.rsp.toBitVec := by
      apply BitVec.eq_of_toNat_eq
      rw [hsp']; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    rw [e] at h1
    exact h1
  have hdls : (x.st.decodeLs vs).isSome := (const_kids hok.wf hv).2
  rw [memLoop_fr h13, ← h15, ← h14, hbuf, stackCells_split h8]
  by_cases hil : i < hs.length
  · have hne1 : ¬ (BitVec.ofNat 64 i = u64At ls.img.us ((BitVec.ofNat 64 vs).toNat + 2)) := by
      rw [hK]; intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this; lia
    have hne2 : ¬ (BitVec.ofNat 64 i - u64At ls.img.us ((BitVec.ofNat 64 vs).toNat + 2) = 0#64) := by
      intro h; exact hne1 (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    have hdu : (ls.st.decodeL (hs.getD i 0)).isSome := by
      refine isSomeL_ext hls.ext (ls_elem_dec hvl hdls _ ?_)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
      exact List.getElem_mem hil
    have hu32 : @LT.lt Nat _ (hs.getD i 0) (2 ^ 32) := lvl_lt32 hls.img.wf2 hdu
    have hi32 : i < 2 ^ 32 := by lia
    have hu_nat : (BitVec.setWidth 64 (BitVec.ofNat 32 (hs.getD i 0))).toNat = hs.getD i 0 := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
    have hLls : ConLecheX86.F2.Prove.F5c.LPLists.OK x.L ls.st ls.img x.n :=
      LPLists.OK.step hLok hls.step.1 hls.ext
    have hic : i < cells.length := by lia
    have hin : (BitVec.ofNat 64 i).toNat = i := by simp only [BitVec.toNat_ofNat]; lia
    refine wpS_rd_intro (a := s.regs.r15.toBitVec + BitVec.ofNat 64 vs * 4#64 + BitVec.ofNat 64 i * 4#64 + 16#64)
      (w := .W32) (v := BitVec.ofNat 32 (hs.getD i 0))
      (rd_lvl (B := s.regs.r15.toBitVec) (F := ?_) (by xent) hfli hil (by lia) ?_) (fun hrd => ?_)
    · have e : s.regs.r15.toBitVec + BitVec.ofNat 64 vs * 4#64 + BitVec.ofNat 64 i * 4#64 + 16#64 -
          s.regs.r15.toBitVec = BitVec.ofNat 64 (4 * vs + 16 + 4 * i) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        lia
      rw [e, BitVec.toNat_ofNat]; lia
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := ls.img.us) (by xent) hB (fun hUl => ?_)
    obtain ⟨rn, an⟩ := hUl.pair (BitVec.ofNat 64 vs) 8 2 rfl hvl1
    xrunH hk
    xcallRe H.callees.subst with (⟨ls.st, ls.img, ls.vi, x.L, x.lim, x.lo⟩ : SubstArgs V)
    case room => exact 8
    case hroom => lia
    case hD => decide
    case hmem =>
      simp only [lvlSubstC_pre_eq, ce_r15', ce_r14', ce_rsp', get_rsp, limitCell_eq]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => exact hdf
    case hargs =>
      refine ⟨hls.img, hls.vok, ?_, ?_, ?_, ?_⟩
      · change ConLecheX86.F2.Prove.F5c.LPLists.OK x.L ls.st ls.img s.regs.r12.toBitVec.toNat
        rw [h12, hr12]; exact hLls
      · change s.regs.rbx.toBitVec = x.L.ks.addr s.regs.r15.toBitVec x.L.xb ∧
          s.regs.rbp.toBitVec = x.L.vs.addr s.regs.r15.toBitVec x.L.xb ∧
          s.regs.r12.toBitVec.toNat = s.regs.r12.toBitVec.toNat
        rw [hbx, hbp, h15]; exact ⟨hrbx, hrbp, rfl⟩
      · change (ls.st.decodeL (BitVec.setWidth 64 (BitVec.ofNat 32 (hs.getD i 0))).toNat).isSome
        rw [hu_nat]; exact hdu
      · change StackFit x.lo x.lim (s.regs.rsp.toBitVec - 8#64) 32
        exact ⟨hfit1, by rw [hs8]; lia⟩
    case hacc =>
      change StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img ∧ V.acc s.regs.r14.toBitVec ls.vi ∧
        x.L.acc ∧ StackArea x.lo (s.regs.rsp.toBitVec - 8#64)
      rw [h15, h14]; exact ⟨hsa.of_grow hls.step.1, hls.vacc, hla, harea8⟩
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      rw [hs8e]; exact area_at harea (by lia)
    case hend =>
      intro ra' a' s' hg hm'
      obtain ⟨hga, h14', h15', hdf', hk'⟩ := hg
      exact Runs.done (Or.inl (go_exh hga (h14'.trans h14) (h15'.trans h15) hdf' (kept_trans hkept hk')
        (drop_to (by xent) hm')))
    case hret =>
      intro s1 _
      rw [lvlSubstC_post_eq]
      refine wpS_open3 (fun st1 img1 vi1 hφ => ?_)
      obtain ⟨hsb, hok1, hvok1, hva1, hstep1⟩ := hφ
      change substLWF2 ls.st x.L.ksL x.L.vsL (BitVec.setWidth 64 (BitVec.ofNat 32 (hs.getD i 0))).toNat =
        some (s1.regs.rax.toBitVec.toNat, st1) at hsb
      rw [hu_nat] at hsb
      change V.acc s.regs.r14.toBitVec vi1 at hva1
      rw [h14] at hva1
      change StoreStep2 ls.st st1 ls.img img1 at hstep1
      obtain ⟨hwf1, hx1, hdl1⟩ := substLW_grows _ ls.st _ st1 hls.img.wf2 (lvOK_of_OK hLls) hdu hsb
      have hr32 : @LT.lt Nat _ s1.regs.rax.toBitVec.toNat (2 ^ 32) := lvl_lt32 hwf1 hdl1
      have hv32 : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = s1.regs.rax.toBitVec.toNat := by
        simp only [BitVec.toNat_setWidth]; lia
      have hls1 := LS.OK.ofStep hls hx1 hok1 hvok1 hva1 hstep1
      xrunH hk
      rw [show (BitVec.ofNat 64 i * 4#64).toNat / 4 = i by
          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia,
        show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) by
          rw [show (1#64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]]
      xcut (.constLoop n vs hs need (i + 1) (cells.set i (BitVec.setWidth 32 s1.regs.rax.toBitVec))
        ⟨st1, img1, vi1, ls.ws⟩)
      · refine ⟨hsp, h13, hbx, hbp, h12, h14, h15, rfl, hkept, hF, hlimt, hmiss, hv, hlpv, hvl, hlen32, hneed,
          hroom, by lia, hcl, ?_, ?_, hls1, hws⟩
        · show substLsWF2 x.L.ksL x.L.vsL x.st (hs.take (i + 1)) =
            some (((cells.set i (BitVec.setWidth 32 s1.regs.rax.toBitVec)).take (i + 1)).map (·.toNat), st1)
          rw [take_set_succ cells i _ hic, List.map_append, List.map_cons, List.map_nil, hv32]
          exact substLsW_take_succ hil hsub hsb
        · show ∀ c ∈ (cells.set i (BitVec.setWidth 32 s1.regs.rax.toBitVec)).take (i + 1),
            (st1.decodeL c.toNat).isSome
          rw [take_set_succ cells i _ hic]
          intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · exact isSomeL_ext hx1 (hdc c hc)
          · rw [List.mem_singleton] at hc
            rw [hc, hv32]; exact hdl1
      · rw [memLoop_fr h13, ← h15, ← h14, hbuf, stackCells_split h8]
        rw [limitCell_eq] at hm
        xsep hm
      · lia
  · have hieq : i = hs.length := by lia
    have hEq1 : BitVec.ofNat 64 i = u64At ls.img.us ((BitVec.ofNat 64 vs).toNat + 2) := by
      rw [hK, hieq]
    have hEq2 : BitVec.ofNat 64 i - u64At ls.img.us ((BitVec.ofNat 64 vs).toNat + 2) = 0#64 := by
      rw [← hEq1, BitVec.sub_self]
    have hti : hs.take i = hs := by rw [hieq]; exact List.take_length
    have hcl4 : 4 * hs.length ≤ need := by lia
    have htl : (cells.take i).length = i := by rw [List.length_take]; lia
    have hr13 : s.regs.rsp.toBitVec + BitVec.ofNat 64 need = s.regs.r13.toBitVec := by
      rw [← hbuf, BitVec.sub_add_cancel]
    rw [← stackCells_split h8, stackCells_room x.lo _ (by lia), buf_split s.regs.rsp.toBitVec cells i]
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := ls.img.us) (by xent) hB (fun hUl => ?_)
    obtain ⟨rn, an⟩ := hUl.pair (BitVec.ofNat 64 vs) 8 2 rfl hvl1
    xstep 3
    xstep 1
    refine X86WP.wpS_jcc (fun _ => ?_) (fun hc => ?_)
    · xrunH hk
      xcallRe (H.callees.llist (cells.take i)) with (⟨ls.st, ls.img, ls.vi⟩ : MkArgs2 V)
      case room => exact s.regs.rsp.toBitVec.toNat - x.lo.toNat
      case hroom => lia
      case hD => lia
      case hmem =>
        simp only [mkLList_pre_eq, ce_r15', ce_r14', ce_rdi', get_rsp]
        xent
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf => exact hdf
      case hargs =>
        refine ⟨hls.img, hls.vok, hdc, ?_⟩
        show (u64At ls.img.us ((BitVec.ofNat 64 vs).toNat + 2)).toNat = (cells.take i).length
        rw [hK, htl, BitVec.toNat_ofNat]; lia
      case hacc =>
        change StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img ∧ V.acc s.regs.r14.toBitVec ls.vi ∧
          RdOK s.regs.rsp.toBitVec (4 * (cells.take i).length)
        rw [h15, h14]
        exact ⟨hsa.of_grow hls.step.1, hls.vacc, fun j hj => RdOK.of_wr hbw j (by rw [htl] at hj; lia)⟩
      case hstk =>
        show StackAt dm (s.regs.rsp.toBitVec - 8#64)
        rw [hs8e]; exact area_at harea (by lia)
      case hend =>
        intro ra' a' s' hg hm'
        obtain ⟨rfl, -, h14', h15', hdf', hk'⟩ := hg
        exact Runs.done (Or.inl (go_exh GiveUp.exhausted (h14'.trans h14) (h15'.trans h15) hdf'
          (kept_trans hkept hk') (drop_to (by xent) hm')))
      case hret =>
        intro s2 _
        rw [mkLList_post_eq]
        refine wpS_open3 (fun st2 img2 vi2 hφ => ?_)
        obtain ⟨hmk, hok2, hvok2, hva2, hg2, -, -⟩ := hφ
        change V.acc s.regs.r14.toBitVec vi2 at hva2
        rw [h14] at hva2
        obtain ⟨hx2, hr32, hdls2⟩ := internLs_facts hls.img.wf hok2.wf hmk
        have hkids : ls.st.KidsOK (.ls ((cells.take i).map (·.toNat))) := by
          intro u hu
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hu
          exact hdc c hc
        have hls2 := LS.OK.ofStep hls hx2 hok2 hvok2 hva2
          (StoreStep.of_internLs hls.img.wf hkids hmk hg2)
        have hsub' : substLsWF2 x.L.ksL x.L.vsL x.st hs = some ((cells.take i).map (·.toNat), ls.st) := by
          rw [← hti]; exact hsub
        have hnode := lsnode_run hlpv hvl hsub' hmk
        xrunH hk
        xcut (.constMk n vs s2.regs.rax.toBitVec.toNat ⟨st2, img2, vi2, ls.ws⟩ (BitVec.ofNat 64 i)
          (BitVec.ofNat 64 need))
        · refine ⟨⟨?_, hbx, hbp, h12, h14, h15, rfl, hkept, hF, hlimt⟩, hmiss, hv, hnode, hr32, hdls2, hls2, hws⟩
          show BitVec.ofNat 64 need + s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 56
          rw [hsp]; unfold bufAt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · have ho : (BitVec.ofNat 64 need + s.regs.rsp.toBitVec + 8#64 - (s.regs.r13.toBitVec + 8#64)).toNat = 0 := by
            rw [← hr13]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          rw [ho, putW_W64] at hm
          have hm2 := buf_merge (a := s.regs.rsp.toBitVec) (cs := cells) (i := i) (by xent) (by lia) hm
          rw [hcl] at hm2
          have ew : BitVec.ofNat 64 s2.regs.rax.toBitVec.toNat = s2.regs.rax.toBitVec := by simp
          rw [mem7_fr h13, ← h15, ← h14, limitCell_eq, ew,
            stackCells_below (n := need) (r := s.regs.r13.toBitVec) (by lia), hbuf,
            stackCells_room x.lo _ (by lia)]
          xsep hm2
        · lia
    · exfalso
      dsimp only at hc
      rw [X86WP.Cond.e_sub, ← hEq1] at hc
      simp at hc

end ConLecheX86.F2.Prove.F5c.ILPGo
