import ConLecheX86.Hand.Prove.F5c.ILPXConst2
import ConLecheX86.Hand.Prove.F5c.GxEntry2
import ConLecheX86.F2.Prove.Lvl.SubstFacts
import ConLecheX86.F2.Prove.F5c.ILPTopIdl

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)
open ConLecheX86.F2.Prove.Store (mkConstVC mkLListVC)
open ConLecheX86.Prove.F5c (LPLists ULoc WalkCells StackCells StackFit LvOK u32Of)
open ConLecheX86.Prove.F5c.ILPGo (Frame7 bufAt stackCells_room stackCells_split stackCells_below)
open ConLecheX86.Prove.F5c.ILPGo.Const (fr_addr limitCell_eq name_lt32 const_kids ofNat_toNat_of_lt region_w32
  exitS_carve drop_of ls_elem_dec isSomeL_ext take_set_succ w32_region buf_split buf_merge ce_rdi' wpS_rd_intro)
open ConLecheX86.Hand.Prove.F5c.ILPX.Put2 (lxPutW2 lxslot2_cells lxslot2_join lxImg_put2 recN_cell ks_ne_of_rec
  pa_lt_of_rec rdTag2 rdKS2 rdR2)
open ConLecheX86.Hand.Prove.F5c.ILPX.Sort (SRest storeCells_eq lvlSubstC_pre_eq lvlSubstC_post_eq ofArgs_eq ce_r15'
  ce_r14' ce_rsp' get_rsp wpS_open3 drop_to area_at lvl_lt32)
open ConLecheX86.F2.Prove.F5c.ILPTop (lvl_fact tag20 setW64 u32eq ofNat32_inj getD_mem_take rdTagU rdNameU rdU32 rdW64RO)

namespace ConLecheX86.Hand.Prove.F5c.ILPX.Loop

open ConLecheX86.Hand.Lx
open ConLecheX86.F2.Prove.F5c ConLecheX86.Hand.Prove.F5c.ILPX ILPX.Const ConLecheX86.Hand.Prove.F5c.GxFacts

/-! ## The model: one level -/

/-- The header unit's bit 9 of a decoded level is its `hasLP`. -/
theorem lp_bitL {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hd : (st.decodeL h).isSome) :
    ((img.us.getD h 0#32 &&& 512#32) == 0#32) = !st.hasLP h := by
  have e : img.us.getD h 0#32 = BitVec.setWidth 32 (hdrAt img.us h) := by
    apply BitVec.eq_of_toNat_eq
    simp only [hdrAt, BitVec.toNat_setWidth]
    have := (img.us.getD h 0#32).isLt
    show _ = (img.us.getD h 0#32).toNat % 2 ^ 64 % 2 ^ 32
    omega
  rw [e, ConLecheX86.Prove.F5c.ILPTop.bit9]
  obtain ⟨lv, hv, -⟩ := lvl_fact hok hd
  cases hq : st.nodes[h]? with
  | none => exfalso; simp only [Store.viewL?, Store.node?, hq, Option.map_none, reduceCtorEq] at hv
  | some ent =>
    have hlp : (fld (hdrAt img.us h) 9 1 = 1) = (ent.hdr.lp = true) := (hok.arena.node h ent hq).1.lp
    have e : st.hasLP h = ent.hdr.lp := by
      show ((st.nodes[h]?.map Entry.hdr).getD {}).lp = _
      rw [hq]; rfl
    rw [e]
    by_cases hb : fld (hdrAt img.us h) 9 1 = 1
    · have := hlp ▸ hb; rw [decide_eq_true hb, this]
    · have h2 : ¬ ent.hdr.lp = true := fun h' => hb (hlp ▸ h')
      rw [decide_eq_false hb, Bool.eq_false_iff.mpr h2]

/-- A name alone has a name in it. -/
theorem lp_param {st : Store} (hwf : st.WF) {h p : Handle} (hd : (st.decodeL h).isSome) (hv : st.viewL? h = some (.param p)) : st.hasLP h = true := by
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hd
  rw [ConLecheX86.Link.hasLP_specL hwf hL]
  cases L with
  | param _ => rfl
  | zero => have := ConLecheX86.Link.decodeL_inv hL; rw [hv] at this; cases this
  | succ _ => obtain ⟨a, hv', -⟩ := ConLecheX86.Link.decodeL_inv hL; rw [hv] at hv'; cases hv'
  | max _ _ => obtain ⟨a, b, hv', -⟩ := ConLecheX86.Link.decodeL_inv hL; rw [hv] at hv'; cases hv'
  | imax _ _ => obtain ⟨a, b, hv', -⟩ := ConLecheX86.Link.decodeL_inv hL; rw [hv] at hv'; cases hv'

/-- The look: the first name that is `p` gives its level. -/
theorem lookup_first {p : Handle} : ∀ {ks us : List Handle} {j : Nat}, j < min ks.length us.length → ks.getD j 0 = p → (∀ q, q < j → ks.getD q 0 ≠ p) →
    lpLookupS ks us p = some (us.getD j 0)
  | [], _, j, h, _, _ => absurd h (by simp)
  | _ :: _, [], j, h, _, _ => absurd h (by simp)
  | k :: ks, u :: us, 0, _, h, _ => by
    simp only [List.getD_cons_zero] at h ⊢
    simp [lpLookupS, h]
  | k :: ks, u :: us, j + 1, hj, h, hb => by
    have h0 := hb 0 (Nat.succ_pos j)
    simp only [List.getD_cons_zero] at h0
    simp only [List.getD_cons_succ] at h ⊢
    simp only [lpLookupS, beq_iff_eq, h0, ite_false]
    exact lookup_first (by simp only [List.length_cons] at hj; omega) h (fun q hq => by have := hb (q + 1) (by omega); simpa only [List.getD_cons_succ] using this)

theorem lookup_none {p : Handle} : ∀ {ks us : List Handle}, (∀ q, q < min ks.length us.length → ks.getD q 0 ≠ p) → lpLookupS ks us p = none
  | [], _, _ => by simp [lpLookupS]
  | _ :: _, [], _ => by simp [lpLookupS]
  | k :: ks, u :: us, hb => by
    have h0 := hb 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    simp only [lpLookupS, beq_iff_eq, h0, ite_false]
    exact lookup_none (fun q hq => by have := hb (q + 1) (by simp only [List.length_cons]; omega); simpa only [List.getD_cons_succ] using this)

theorem take_succ_getD {hs : List Handle} {i : Nat} (hi : i < hs.length) : hs.take (i + 1) = hs.take i ++ [hs.getD i 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

variable [XHost]

/-! ## What every round knows -/

/-- The facts of a round, of the machine's numbers. -/
structure Rd {V : Tables2} (x : GXArgs V) (t : MachineData) (vs : Nat) (hs : List Handle) (need i : Nat) (cells : List (BitVec 32)) (ls : LS V) (s : MachineData) : Prop where
  hS : WrOK s.regs.r14.toBitVec 4096
  hB : RdOK s.regs.r15.toBitVec (4 * ls.img.us.length)
  hfw : WrOK s.regs.r13.toBitVec 64
  hfr : RdOK s.regs.r13.toBitVec 64
  hbuf : s.regs.r13.toBitVec - BitVec.ofNat 64 need = s.regs.rsp.toBitVec
  h13n : s.regs.r13.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 56
  hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 56 - need
  hs8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8
  hs8e : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 (64 + need)
  h64 : 64 + need ≤ t.regs.rsp.toBitVec.toNat
  hroom : x.lo.toNat + 331776 + need + 56 ≤ t.regs.rsp.toBitVec.toNat
  harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64)
  h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat
  hbw : WrOK s.regs.rsp.toBitVec (56 + need + 8)
  hvl : ls.st.viewLs? vs = some hs
  hfl1 : u64At ls.img.us (vs + 2) = BitVec.ofNat 64 hs.length
  hfli : ∀ j (hj : j < hs.length), (ls.img.us.getD (vs + 4 + j) 0).toNat = hs[j]
  hlw : vs + 4 + hs.length ≤ ls.img.us.length
  hvs32 : vs < 2 ^ 32
  hdu : (ls.st.decodeL (hs.getD i 0)).isSome
  hu32 : @LT.lt Nat _ (hs.getD i 0) (2 ^ 32)
  hLls : ConLecheX86.F2.Prove.F5c.LPLists.OK x.L ls.st ls.img x.n
  hlv : LvOK x.L.ksL x.L.vsL ls.st = true
  hic : i < cells.length
  hal : s.regs.rsp.toBitVec.toNat % 16 = 0

theorem rd_of {V : Tables2} {N : Nat} {x : GXArgs V} {t : MachineData} {n vs : Nat} {hs : List Handle} {need i : Nat} {cells : List (BitVec 32)} {ls : LS V} {s : MachineData}
    (hR : LoopR V N x t n vs hs need i cells s) (hls : LS.OK x t.regs.r14.toBitVec ls) : Rd x t vs hs need i cells ls s := by
  obtain ⟨hsp, h13, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlimt, hmiss, hv, hlpv, hlmiss, hvl, hlen32, hneed, hroom, hi, hcl, hrsi, hr10, hr9⟩ := hR
  obtain ⟨hdft, ⟨⟨hpp, hpairs, hsh, htab, hlxb, hrbx, hrbp, hr12, hrdi, ⟨E, hdecE⟩, hlp, hfit⟩, hbnd⟩, hacc, hal⟩ := hF
  obtain ⟨hok, hvok, hLok, hwl, hwb, hsl⟩ := hpp
  obtain ⟨⟨hsa, hva, hla, hwa, harea⟩, hlxacc⟩ := hacc
  have hcs : cStackSlack = 331776 := rfl
  have hfit1 := hfit.1
  have hvl' : ls.st.viewLs? vs = some hs :=
    ConLecheX86.Link.viewLs_of_node (hls.ext.node? (ConLecheX86.Link.node?_of_viewLs hvl))
  obtain ⟨-, ⟨hfl1, hfli⟩, hlw, hvs32, -⟩ := ls_words hls.img hvl'
  have hB : RdOK s.regs.r15.toBitVec (4 * ls.img.us.length) := by
    rw [h15]; exact (hsa.of_grow hls.step.1).arena
  have hfr : StackAt 56 t.regs.rsp.toBitVec := harea.guard (by omega)
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 56 - need := by
    rw [hsp]; unfold bufAt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hs8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hs8e : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 (64 + need) := by
    apply BitVec.eq_of_toNat_eq
    rw [hs8]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hbw : WrOK s.regs.rsp.toBitVec (56 + need + 8) := by
    have h1 := (harea.guard (slack := 56 + need) (by omega)).2
    have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 (56 + need) = s.regs.rsp.toBitVec := by
      apply BitVec.eq_of_toNat_eq
      rw [hspn]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [e] at h1
    exact h1
  have hdls : (x.st.decodeLs vs).isSome := (const_kids hok.wf hv).2
  have hdu : (ls.st.decodeL (hs.getD i 0)).isSome := by
    refine isSomeL_ext hls.ext (ls_elem_dec hvl hdls _ ?_)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have hLls : ConLecheX86.F2.Prove.F5c.LPLists.OK x.L ls.st ls.img x.n :=
    ConLecheX86.F2.Prove.F5c.ILPGo.LPLists.OK.step hLok hls.step.1 hls.ext
  exact {
    hS := by rw [h14]; exact hsa.1
    hB := hB
    hfw := by rw [h13]; exact hfr.2
    hfr := by rw [h13]; exact hfr.1
    hbuf := by rw [h13, hsp]; rfl
    h13n := by rw [h13]; bv_omega
    hspn := hspn
    hs8 := hs8
    hs8e := hs8e
    h64 := by omega
    hroom := by omega
    harea8 := by rw [hs8e]; exact harea.below (by omega)
    h8 := by omega
    hbw := hbw
    hvl := hvl'
    hfl1 := hfl1
    hfli := hfli
    hlw := hlw
    hvs32 := hvs32
    hdu := hdu
    hu32 := lvl_lt32 hls.img.wf2 hdu
    hLls := hLls
    hlv := ConLecheX86.F2.Prove.F5c.ILPGo.lvOK_of_OK hLls
    hic := by omega
    hal := by omega }

theorem LoopR.keep {V : Tables2} {N : Nat} {x : GXArgs V} {t s : MachineData} {n vs : Nat} {hs : List Handle} {need i : Nat} {cells : List (BitVec 32)}
    (h : LoopR V N x t n vs hs need i cells s) {A C D : BitVec 64} {f : StatusFlags} {dm : DataMem} :
    LoopR V N x t n vs hs need i cells { regs := { s.regs with rax := ⟨A⟩, rcx := ⟨C⟩, rdx := ⟨D⟩ }, zmms := s.zmms, status := f, df := s.df, dmem := dm } := h

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
/-- **A round begins**: the level is read, its tag says whether it is a name alone. -/
theorem r_el {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (_H : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (n vs : Nat) (hs : List Handle)
    (need i : Nat) (cells : List (BitVec 32)) (ls : LS V) (w2 : BitVec 64) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.el n vs hs need i cells ls w2) := by
  xenter hk
  obtain ⟨hR, hM⟩ := hpre
  have F := rd_of hR hM.2.2
  obtain ⟨hsp, h13, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlimt, hmiss, hv, hlpv, hlmiss, hvl, hlen32, hneed, hroom, hi, hcl, hrsi, hr10, hr9⟩ := id hR
  obtain ⟨lv, hview, htag, hv3, hv32, hpar⟩ := lvl_fact hM.2.2.img F.hdu
  have hn1 : 1 ≤ x.n := hF.2.1.1.2.1.2.2.2.2.2.2.2.2.2.2.1
  have hlw := F.hlw
  have hvs32 := F.hvs32
  have hB := F.hB
  have hrb := hB
  rw [memLoop_fr h13, ← h15, ← h14, F.hbuf, stackCells_split F.h8]
  have hea : (s.regs.r10.toBitVec + s.regs.r9.toBitVec * 4#64 - s.regs.r15.toBitVec).toNat = 4 * vs + 16 + 4 * i := by
    rw [hr10, hr9, h15]
    have := t.regs.r15.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hokL : RdOK (s.regs.r10.toBitVec + s.regs.r9.toBitVec * 4#64) 4 := hrb.within (by rw [hea]; omega)
  refine wpS_rd_intro (a := s.regs.r10.toBitVec + s.regs.r9.toBitVec * 4#64) (w := .W32) (v := BitVec.ofNat 32 (hs.getD i 0))
    (rd_lvl (B := s.regs.r15.toBitVec) (F := ?_) (by xent) F.hfli hi (by omega) hea) (fun hrd => ?_)
  xstep 2
  clear hrd hokL
  rw [setW64 F.hu32]
  have hw9' : (BitVec.ofNat 64 (hs.getD i 0)).toNat = hs.getD i 0 := ofNat_toNat_of_lt F.hu32
  obtain ⟨w9, hw⟩ : ∃ w, BitVec.ofNat 64 (hs.getD i 0) = w := ⟨_, rfl⟩
  rw [hw] at hw9' ⊢
  have hu32 := F.hu32
  have heaT : (s.regs.r15.toBitVec + w9 * 4#64 - s.regs.r15.toBitVec).toNat = 4 * hs.getD i 0 := by
    have := s.regs.r15.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9']; omega
  have hokT : RdOK (s.regs.r15.toBitVec + w9 * 4#64) 1 := hrb.within (by rw [heaT]; omega)
  refine wpS_rd_intro (a := s.regs.r15.toBitVec + w9 * 4#64) (w := .W8) (v := BitVec.setWidth 8 (ls.img.us.getD w9.toNat 0#32))
    (rdTagU (F := ?_) (by xent) hw9' (by omega) (by omega)) (fun hrdT => ?_)
  have hX : (BitVec.setWidth 8 (ls.img.us.getD w9.toNat 0#32)).toNat = tagOf (.l lv) := by
    rw [hw9', BitVec.toNat_setWidth]; exact htag
  xstep 2
  all_goals clear hrdT hokT heaT
  ·
    rename_i hb
    refine X86WP.Loop.exit_cut (C := cuts V N x R ra t) (.np n vs hs need i cells ls w2) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
    case pre =>
      refine ⟨LoopR.keep hR, hM, hw9', ?_⟩
      rintro ⟨p, hp⟩
      rw [hview] at hp; cases hp
      exact (beq_eq_false_iff_ne.mp hb) (BitVec.eq_of_toNat_eq (by rw [hX]; rfl))
    case mem => show SepProp.Satisfies (MemLoop x R ra t ls n vs w2 need cells) m; rw [memLoop_fr h13, ← h15, ← h14, F.hbuf, stackCells_split F.h8]; exact hm
    case meas => show (2 ^ 33 - i) * 2 ^ 34 - 1 < (2 ^ 33 - i) * 2 ^ 34; omega
  ·
    rename_i hb
    obtain ⟨p, rfl⟩ : ∃ p, lv = .param p := by
      have h1 := congrArg BitVec.toNat hb
      rw [hX] at h1
      exact tag20 (by rw [h1]; rfl)
    obtain ⟨hpv, hu2⟩ := hpar p rfl
    have hp32 : @LT.lt Nat _ p (2 ^ 32) := Nat.lt_trans hpv hv32
    have heaN : (s.regs.r15.toBitVec + w9 * 4#64 + 8#64 - s.regs.r15.toBitVec).toNat = 4 * hs.getD i 0 + 8 := by
      have := s.regs.r15.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9']; omega
    have hokN : RdOK (s.regs.r15.toBitVec + w9 * 4#64 + 8#64) 4 := hrb.within (by rw [heaN]; omega)
    refine wpS_rd_intro (a := s.regs.r15.toBitVec + w9 * 4#64 + 8#64) (w := .W32) (v := BitVec.ofNat 32 p)
      (rdNameU (F := ?_) (by xent) hw9' (by omega) (by omega) hu2) (fun hrdN => ?_)
    xstep 1
    clear hrdN hokN heaN
    rw [setW64 hp32]
    xrun hk
    refine X86WP.Loop.exit_cut (C := cuts V N x R ra t) (.look n vs hs need i cells ls w2 p 0) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
    case pre => exact ⟨LoopR.keep hR, hM, hw9', hview, hp32, rfl, rfl, hn1, fun q hq => absurd hq (Nat.not_lt_zero q)⟩
    case mem => show SepProp.Satisfies (MemLoop x R ra t ls n vs w2 need cells) m; rw [memLoop_fr h13, ← h15, ← h14, F.hbuf, stackCells_split F.h8]; exact hm
    case meas => show (2 ^ 33 - i) * 2 ^ 34 - 1 - 0 < (2 ^ 33 - i) * 2 ^ 34; omega

/-! ## One level done -/

omit [XHost] in
/-- The list loop's model, one level further. -/
theorem LoopM.step {V : Tables2} {x : GXArgs V} {S : BitVec 64} {hs rs : List Handle} {i : Nat} {ls ls' : LS V} {r : Handle} (hM : LoopM x S (hs.take i) rs ls) (hi : i < hs.length)
    (h1 : lvX (slOf x.key) x.key x.L.ksL x.L.vsL (hs.getD i 0) (LS.msX x ls) = some (r, LS.msX x ls')) (hx : Ext ls.st ls'.st) (hd : (ls'.st.decodeL r).isSome)
    (hls' : LS.OK x S ls') : LoopM x S (hs.take (i + 1)) (rs ++ [r]) ls' := by
  obtain ⟨hm, hdc, -⟩ := hM
  refine ⟨by rw [take_succ_getD hi]; exact lvsX_snoc hm h1, fun q hq => ?_, hls'⟩
  rcases List.mem_append.mp hq with hq | hq
  · exact isSomeL_ext hx (hdc q hq)
  · rw [List.mem_singleton] at hq; rw [hq]; exact hd

omit [XHost] in
/-- A name alone, looked for. -/
theorem LoopM.param {V : Tables2} {x : GXArgs V} {S : BitVec 64} {hs rs : List Handle} {i : Nat} {ls : LS V} {p : Handle} (hM : LoopM x S (hs.take i) rs ls) (hi : i < hs.length)
    (hdu : (ls.st.decodeL (hs.getD i 0)).isSome) (hv : ls.st.viewL? (hs.getD i 0) = some (.param p))
    (hd : (ls.st.decodeL ((lpLookupS x.L.ksL x.L.vsL p).getD (hs.getD i 0))).isSome) :
    LoopM x S (hs.take (i + 1)) (rs ++ [(lpLookupS x.L.ksL x.L.vsL p).getD (hs.getD i 0)]) ls := by
  have hls := hM.2.2
  have h1 := ConLecheX86.F2.Prove.Lvl.Subst.substLW_param (ks := x.L.ksL) (us := x.L.vsL) (lp_param hls.img.wf hdu hv) hv
  exact LoopM.step hM hi (lvX_plain (s := LS.msX x ls) (.inr ⟨p, hv⟩) h1) (Ext.refl _) hd hls

omit [XHost] in
/-- The lists' cells: the pool alone. -/
theorem cells_eq {V : Tables2} {x : GXArgs V} (hks : x.L.ks = .ext x.pa) (hvs : x.L.vs = .arena (x.us + 4)) : x.L.cells = (x.L.xb ↦₆₄ᵣ* x.L.xws) := by
  unfold LPLists.cells; rw [hks, hvs]; simp only [ULoc.cells, sepConj_emp]

set_option maxHeartbeats 4000000 in
/-- **The look**: the call's names one after the other. -/
theorem r_look {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (_H : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (n vs : Nat) (hs : List Handle)
    (need i : Nat) (cells : List (BitVec 32)) (ls : LS V) (w2 : BitVec 64) (p j : Nat) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.look n vs hs need i cells ls w2 p j) := by
  xenter hk
  obtain ⟨hR, hM, hax, hview, hp32, hdx, hcx, hjn, hno⟩ := hpre
  have F := rd_of hR hM.2.2
  obtain ⟨hsp, h13, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlimt, hmiss, hv, hlpv, hlmiss, hvl, hlen32, hneed, hroom, hi, hcl, hrsi, hr10, hr9⟩ := id hR
  obtain ⟨-, ⟨⟨-, hpairs, -, -, -, hrbx, -, hr12, -⟩, -⟩, ⟨⟨-, -, hla, -⟩, -⟩, -⟩ := id hF
  obtain ⟨-, hks, hvs, -, -, -, -, -, -, hus, hn1, hn32⟩ := id hpairs
  obtain ⟨hmin, hkh, hvh, hdec, -⟩ := id F.hLls
  rw [hks] at hkh hrbx
  obtain ⟨hql, hkv⟩ := hkh
  rw [memLoop_fr h13, ← h15, ← h14, F.hbuf, stackCells_split F.h8, cells_eq hks hvs]
  have hea : (s.regs.rbx.toBitVec + s.regs.rcx.toBitVec * 4#64 - x.L.xb).toNat = 4 * (x.pa + j) := by
    rw [hbx, hrbx, hcx]; show (x.L.xb + BitVec.ofNat 64 (4 * x.pa) + _ - _).toNat = _
    have := x.L.xb.isLt
    have := F.hLls.2.2.2.2
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hokK : RdOK (s.regs.rbx.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 := hla.1.within (by rw [hea]; omega)
  refine wpS_rd_intro (a := s.regs.rbx.toBitVec + s.regs.rcx.toBitVec * 4#64) (w := .W32) (v := BitVec.ofNat 32 (x.L.ksL.getD j 0))
    (rdW64RO (F := ?_) (by xent) hea (by omega) (hkv j hjn)) (fun hrdK => ?_)
  have hklt : @LT.lt Nat _ (x.L.ksL.getD j 0) (2 ^ 32) := by rw [← hkv j hjn]; unfold u32Of; exact Nat.mod_lt _ (by decide)
  have hdx32 : BitVec.setWidth 32 s.regs.rdx.toBitVec = BitVec.ofNat 32 p := by
    rw [hdx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hn12 : BitVec.setWidth 32 s.regs.r12.toBitVec = BitVec.ofNat 32 x.n := by
    rw [h12, hr12]; exact ConLecheX86.Hand.Prove.F5c.GxFacts.keyW_lo hus hn32
  xstep 3
  all_goals clear hrdK hokK
  ·
    rename_i hb
    rw [hdx32] at hb
    have hpk : x.L.ksL.getD j 0 = p := ((ConLecheX86.F2.Prove.F5c.ILPTop.ofNat32_inj hp32 hklt).mp hb).symm
    have hlk := lookup_first (ks := x.L.ksL) (us := x.L.vsL) (by omega) hpk hno
    have hdr : (ls.st.decodeL (x.L.vsL.getD j 0)).isSome := hdec _ (getD_mem_take hjn (by omega))
    refine X86WP.Loop.exit_cut (C := cuts V N x R ra t) (.found n vs hs need i cells ls w2 j) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
    case pre =>
      have h2 := LoopM.param hM hi F.hdu hview (by rw [hlk]; exact hdr)
      rw [hlk] at h2
      exact ⟨LoopR.keep hR, hM, hcx, hjn, h2⟩
    case mem => show SepProp.Satisfies (MemLoop x R ra t ls n vs w2 need cells) m; rw [memLoop_fr h13, ← h15, ← h14, F.hbuf, stackCells_split F.h8, cells_eq hks hvs]; exact hm
    case meas => show (2 ^ 33 - i) * 2 ^ 34 - 2 ^ 33 < (2 ^ 33 - i) * 2 ^ 34 - 1 - j; omega
  · rename_i hb
    have hpk : x.L.ksL.getD j 0 ≠ p := by
      intro h
      rw [hdx32, h] at hb; simp at hb
    have hno' : ∀ q, q < j + 1 → x.L.ksL.getD q 0 ≠ p := fun q hq => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with h | h
      · exact hno q h
      · rw [h]; exact hpk
    have hcx1 : s.regs.rcx.toBitVec + 1#64 = BitVec.ofNat 64 (j + 1) := by rw [hcx, show (1#64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]
    xrun hk
    ·
      rename_i hc
      refine X86WP.Loop.exit_cut (C := cuts V N x R ra t) (.look n vs hs need i cells ls w2 p (j + 1)) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
      case pre =>
        refine ⟨LoopR.keep hR, hM, hax, hview, hp32, hdx, hcx1, ?_, hno'⟩
        have : j + 1 ≠ x.n := fun h => (beq_eq_false_iff_ne.mp hc) (by
          rw [hcx1, hn12, h]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
        omega
      case mem => show SepProp.Satisfies (MemLoop x R ra t ls n vs w2 need cells) m; rw [memLoop_fr h13, ← h15, ← h14, F.hbuf, stackCells_split F.h8, cells_eq hks hvs]; exact hm
      case meas => show (2 ^ 33 - i) * 2 ^ 34 - 1 - (j + 1) < (2 ^ 33 - i) * 2 ^ 34 - 1 - j; omega
    ·
      rename_i hc
      have hjl : j + 1 = x.n := by
        rw [hcx1, hn12] at hc
        have := congrArg BitVec.toNat hc
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; omega
      have hlk := lookup_none (p := p) (ks := x.L.ksL) (us := x.L.vsL) (fun q hq => hno' q (by omega))
      refine X86WP.Loop.exit_cut (C := cuts V N x R ra t) (.put n vs hs need i cells (hs.getD i 0) ls w2) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
      case pre =>
        have h2 := LoopM.param hM hi F.hdu hview (by rw [hlk]; exact F.hdu)
        rw [hlk] at h2
        exact ⟨LoopR.keep hR, h2, hax, F.hu32⟩
      case mem => show SepProp.Satisfies (MemLoop x R ra t ls n vs w2 need cells) m; rw [memLoop_fr h13, ← h15, ← h14, F.hbuf, stackCells_split F.h8, cells_eq hks hvs]; exact hm
      case meas => show (2 ^ 33 - i) * 2 ^ 34 - 2 ^ 33 - 1 < (2 ^ 33 - i) * 2 ^ 34 - 1 - j; omega

set_option maxHeartbeats 4000000 in
/-- **Found**: the level at the same place of the call's levels. -/
theorem r_found {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (_H : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (n vs : Nat) (hs : List Handle)
    (need i : Nat) (cells : List (BitVec 32)) (ls : LS V) (w2 : BitVec 64) (j : Nat) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.found n vs hs need i cells ls w2 j) := by
  xenter hk
  obtain ⟨hR, hM, hcx, hjn, hM2⟩ := hpre
  have F := rd_of hR hM.2.2
  obtain ⟨hsp, h13, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlimt, hmiss, hv, hlpv, hlmiss, hvl, hlen32, hneed, hroom, hi, hcl, hrsi, hr10, hr9⟩ := id hR
  obtain ⟨-, ⟨⟨-, hpairs, -, -, -, -, hrbp, -⟩, -⟩, -⟩ := id hF
  obtain ⟨-, hks, hvs, -, -, -, -, -, -, hus, hn1, hn32⟩ := id hpairs
  obtain ⟨hmin, hkh, hvh, hdec, -⟩ := id F.hLls
  rw [hvs] at hvh hrbp
  obtain ⟨hql, hvv⟩ := hvh
  have h2 := hM.2.2.img.wf2.top_le
  have h3 := hM.2.2.img.wf2.cap_le
  have h4 := hM.2.2.img.arena.len
  have h5 := hM.2.2.img.top
  have htop : x.us + 4 + x.n ≤ ls.img.us.length := by (try simp only [Handle] at h2 h3 h4 h5); omega
  have hB := F.hB
  rw [memLoop_fr h13, ← h15, ← h14, F.hbuf, stackCells_split F.h8]
  have hea : (s.regs.rbp.toBitVec + s.regs.rcx.toBitVec * 4#64 - s.regs.r15.toBitVec).toNat = 4 * (x.us + 4 + j) := by
    rw [hbp, hrbp, hcx, h15]; show (t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (x.us + 4)) + _ - _).toNat = _
    have := t.regs.r15.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hokV : RdOK (s.regs.rbp.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 := hB.within (by rw [hea]; omega)
  refine wpS_rd_intro (a := s.regs.rbp.toBitVec + s.regs.rcx.toBitVec * 4#64) (w := .W32) (v := BitVec.ofNat 32 (x.L.vsL.getD j 0))
    (rdU32 (F := ?_) (by xent) hea (by omega) (hvv j hjn)) (fun hrdV => ?_)
  have hlt : @LT.lt Nat _ (x.L.vsL.getD j 0) (2 ^ 32) := by rw [← hvv j hjn]; exact BitVec.isLt _
  xrun hk
  rw [setW64 hlt]
  refine X86WP.Loop.exit_cut (C := cuts V N x R ra t) (.put n vs hs need i cells (x.L.vsL.getD j 0) ls w2) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
  case pre => exact ⟨LoopR.keep hR, hM2, ofNat_toNat_of_lt hlt, hlt⟩
  case mem => show SepProp.Satisfies (MemLoop x R ra t ls n vs w2 need cells) m; rw [memLoop_fr h13, ← h15, ← h14, F.hbuf, stackCells_split F.h8]; exact hm
  case meas => show (2 ^ 33 - i) * 2 ^ 34 - 2 ^ 33 - 1 < (2 ^ 33 - i) * 2 ^ 34 - 2 ^ 33; omega

omit [XHost] in
/-- The header unit of the node at `w9`. -/
theorem rdHdr {P F : SepProp} {B w9 : BitVec 64} {us : List (BitVec 32)} {j : Nat} (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hw : w9.toNat = j) (hj : j < us.length)
    (hj4 : 4 * j < 2 ^ 64) : X86WP.MemRd (SepProp.Satisfies P) (B + w9 * 4#64) .W32 (us.getD j 0#32) := by
  have hB := B.isLt
  have hea : (B + w9 * 4#64 - B).toNat = 4 * j := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw]; omega
  have hr := X86WP.Heap.MemRd.of_words32_in h hea (by omega) (by rw [Nat.mul_div_cancel_left _ (by decide)]; exact hj)
  rw [Nat.mul_div_cancel_left _ (by decide)] at hr
  exact hr

set_option maxHeartbeats 4000000 in
/-- **Another level than a name alone**: without a name in it, it is its own answer; else LX is asked. -/
theorem r_np {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (_H : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (n vs : Nat) (hs : List Handle)
    (need i : Nat) (cells : List (BitVec 32)) (ls : LS V) (w2 : BitVec 64) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.np n vs hs need i cells ls w2) := by
  xenter hk
  obtain ⟨hR, hM, hax, hnp⟩ := hpre
  have F := rd_of hR hM.2.2
  have hls := hM.2.2
  obtain ⟨hsp, h13, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlimt, hmiss, hv, hlpv, hlmiss, hvl, hlen32, hneed, hroom, hi, hcl, hrsi, hr10, hr9⟩ := id hR
  obtain ⟨-, ⟨⟨-, hpairs, -, -, hlxb, hrbx, -, hr12, -⟩, -⟩, ⟨-, hlxacc⟩, -⟩ := id hF
  obtain ⟨hxb, hks, hvs, hvlu, hpool, hpa1, hrec, hrecN, hus0, hus, hn1, hn32⟩ := id hpairs
  obtain ⟨lv, hview, htag, hv3, hv32, hpar⟩ := lvl_fact hls.img F.hdu
  have hB := F.hB
  have hu32 := F.hu32
  rw [memLoop_fr h13, ← h15, ← h14, F.hbuf, stackCells_split F.h8]
  have heaT : (s.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64 - s.regs.r15.toBitVec).toNat = 4 * hs.getD i 0 := by
    have := s.regs.r15.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hax]; omega
  have hokT : RdOK (s.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64) 4 := hB.within (by rw [heaT]; omega)
  refine wpS_rd_intro (a := s.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64) (w := .W32) (v := ls.img.us.getD (hs.getD i 0) 0#32)
    (rdHdr (F := ?_) (by xent) hax (by omega) (by omega)) (fun hrdT => ?_)
  have hbit := lp_bitL hls.img F.hdu
  xstep 3
  all_goals clear hrdT hokT heaT
  ·
    rename_i hb
    have hnl : ls.st.hasLP (hs.getD i 0) = false := by
      rw [hb] at hbit; simpa using hbit
    have h1 := ConLecheX86.F2.Prove.Lvl.Subst.substLW_noLP (ks := x.L.ksL) (us := x.L.vsL) hnl
    refine X86WP.Loop.exit_cut (C := cuts V N x R ra t) (.put n vs hs need i cells (hs.getD i 0) ls w2) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
    case pre => exact ⟨LoopR.keep hR, LoopM.step hM hi (lvX_plain (s := LS.msX x ls) (.inl hnl) h1) (Ext.refl _) F.hdu hls, hax, hu32⟩
    case mem => show SepProp.Satisfies (MemLoop x R ra t ls n vs w2 need cells) m; rw [memLoop_fr h13, ← h15, ← h14, F.hbuf, stackCells_split F.h8]; exact hm
    case meas => show (2 ^ 33 - i) * 2 ^ 34 - 2 ^ 33 - 1 < (2 ^ 33 - i) * 2 ^ 34 - 1; omega
  · rename_i hb
    have hyl : ls.st.hasLP (hs.getD i 0) = true := by
      rw [hb] at hbit; simpa using hbit
    have hnpl : ¬ Plain ls.st (hs.getD i 0) := by
      rintro (h | h)
      · rw [hyl] at h; cases h
      · exact hnp h
    have hk12 : s.regs.r12.toBitVec = keyW x.us x.n := by rw [h12]; exact hr12
    have hax' : s.regs.rax.toBitVec = BitVec.ofNat 64 (hs.getD i 0) := by
      apply BitVec.eq_of_toNat_eq; rw [hax]; exact (ofNat_toNat_of_lt hu32).symm
    have hksv : s.regs.rbx.toBitVec = x.L.xb + BitVec.ofNat 64 (4 * x.pa) := by rw [hbx, hrbx, hks]; rfl
    have hpa4 : 4 * x.pa < 2 ^ 32 := pa_lt_of_rec hpool hrec
    have hoff : BitVec.setWidth 64 (BitVec.setWidth 32 (((s.regs.r12.toBitVec ^^^ s.regs.rax.toBitVec) * LHK) >>> 20) &&& 16777200#32) =
        BitVec.ofNat 64 (16 * slOf (keyAt x.L.xws x.us x.n x.pa) (hs.getD i 0)) := by
      rw [hk12, hax']; exact ConLecheX86.Hand.Prove.F5c.GxFacts.lx_off _
    xstep 5
    rw [hoff]
    simp only [LxTCells, TblCells, oLxBase]
    have hlxl : ls.lxws.length = 2097152 := hls.shape.1
    have hj20 : slOf (keyAt x.L.xws x.us x.n x.pa) (hs.getD i 0) < 2 ^ 20 := lxSlot_lt _
    have hlx : x.lxb = s.regs.r14.toBitVec + oLxTab := by rw [h14]; exact hlxacc.2.2
    obtain ⟨j, hj⟩ : ∃ j, slOf (keyAt x.L.xws x.us x.n x.pa) (hs.getD i 0) = j := ⟨_, rfl⟩
    rw [hj] at hj20 ⊢
    have hea0 : (s.regs.r14.toBitVec + BitVec.ofNat 64 (16 * j) + 301989888#64 - x.lxb).toNat = 16 * j := lx_ea0 hlx hj20
    have hea8 : (s.regs.r14.toBitVec + BitVec.ofNat 64 (16 * j) + 301989896#64 - x.lxb).toNat = 16 * j + 8 := lx_ea8 hlx hj20
    have hea12 : (s.regs.r14.toBitVec + BitVec.ofNat 64 (16 * j) + 301989900#64 - x.lxb).toNat = 16 * j + 12 := lx_ea12 hlx hj20
    obtain ⟨o, ho⟩ : ∃ o, BitVec.ofNat 64 (16 * j) = o := ⟨_, rfl⟩
    rw [ho] at hea0 hea8 hea12 ⊢
    have hlxw : x.lxb.toNat + 8 * 4194304 ≤ 2 ^ 64 := hlxb
    have hok0 : RdOK (s.regs.r14.toBitVec + o + 301989888#64) 8 := RdOK.within_wr hlxacc.1 (by rw [hea0]; simp only [lxWordsN]; omega)
    refine wpS_rd_intro (a := s.regs.r14.toBitVec + o + 301989888#64) (w := .W64) (v := lxTag ls.lxws j)
      (rdTag2 (F := ?_) (by xent) hea0 (by omega)) (fun hrdT => ?_)
    xstep 2
    all_goals clear hrdT hok0 hea0
    ·
      rename_i hb
      have hne : lxTag ls.lxws j ≠ keyW x.us x.n ^^^ BitVec.ofNat 64 (hs.getD i 0) := by rw [← hk12, ← hax']; exact beq_eq_false_iff_ne.mp hb
      have hlm : lxHit (slOf x.key) x.key (lxImg x.L.xb ls.lxws x.L.xws) (hs.getD i 0) = none :=
        lxHit_none_of_ne (k := x.key) hj hu32 hus hn32 hls.shape hj20 (Or.inl hne)
      refine X86WP.Loop.exit_cut (C := cuts V N x R ra t) (.new n vs hs need i cells ls w2) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
      case pre => exact ⟨LoopR.keep hR, hM, hax, hnpl, hlm⟩
      case mem => show SepProp.Satisfies (MemLoop x R ra t ls n vs w2 need cells) m; rw [memLoop_fr h13, ← h15, ← h14, F.hbuf, stackCells_split F.h8]; exact hm
      case meas => show (2 ^ 33 - i) * 2 ^ 34 - 2 < (2 ^ 33 - i) * 2 ^ 34 - 1; omega
    · have hok8 : RdOK (s.regs.r14.toBitVec + o + 301989896#64) 4 := RdOK.within_wr hlxacc.1 (by rw [hea8]; simp only [lxWordsN]; omega)
      refine wpS_rd_intro (a := s.regs.r14.toBitVec + o + 301989896#64) (w := .W32) (v := lxKS ls.lxws j)
        (rdKS2 (F := ?_) (by xent) hea8 (by omega)) (fun hrdK => ?_)
      xstep 2
      all_goals clear hrdK hok8 hea8
      ·
        rename_i hT' hKS
        have hne : lxKS ls.lxws j ≠ (x.L.xb + BitVec.ofNat 64 (4 * x.pa)).setWidth 32 := by
          rw [← hksv]; exact beq_eq_false_iff_ne.mp hKS
        have hlm : lxHit (slOf x.key) x.key (lxImg x.L.xb ls.lxws x.L.xws) (hs.getD i 0) = none :=
          lxHit_none_of_ne (k := x.key) hj hu32 hus hn32 hls.shape hj20 (Or.inr hne)
        refine X86WP.Loop.exit_cut (C := cuts V N x R ra t) (.new n vs hs need i cells ls w2) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
        case pre => exact ⟨LoopR.keep hR, hM, hax, hnpl, hlm⟩
        case mem => show SepProp.Satisfies (MemLoop x R ra t ls n vs w2 need cells) m; rw [memLoop_fr h13, ← h15, ← h14, F.hbuf, stackCells_split F.h8]; exact hm
        case meas => show (2 ^ 33 - i) * 2 ^ 34 - 2 < (2 ^ 33 - i) * 2 ^ 34 - 1; omega
      · have hok12 : RdOK (s.regs.r14.toBitVec + o + 301989900#64) 4 := RdOK.within_wr hlxacc.1 (by rw [hea12]; simp only [lxWordsN]; omega)
        refine wpS_rd_intro (a := s.regs.r14.toBitVec + o + 301989900#64) (w := .W32) (v := lxR ls.lxws j)
          (rdR2 (F := ?_) (by xent) hea12 (by omega)) (fun hrdR => ?_)
        xstep 1
        clear hrdR hok12 hea12
        xrun hk
        rename_i hT' hKS
        have hT2 : lxTag ls.lxws j = keyW x.us x.n ^^^ BitVec.ofNat 64 (hs.getD i 0) := by rw [← hk12, ← hax']; exact hT'
        have hks' : lxKS ls.lxws j = (x.L.xb + BitVec.ofNat 64 (4 * x.pa)).setWidth 32 := by rw [← hksv]; exact hKS
        have hN : u32Of x.L.xws (x.pa - 1) = x.n := by rw [← recN_cell]; exact hrecN
        have hh : lxHit (slOf x.key) x.key (lxImg x.L.xb ls.lxws x.L.xws) (hs.getD i 0) = some (lxR ls.lxws j).toNat :=
          lxHit_of_match (k := x.key) hj hu32 hus hn32 hpa4 rfl hN hT2 hks' (by rw [hks']; exact ks_ne_of_rec hpa1 hrec)
        have hdr := ConLecheX86.Hand.Lx.lxHit_decL hls.dec hh F.hdu
        refine X86WP.Loop.exit_cut (C := cuts V N x R ra t) (.put n vs hs need i cells (lxR ls.lxws j).toNat ls w2) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
        case pre =>
          refine ⟨LoopR.keep hR, LoopM.step hM hi (lvX_hit (s := LS.msX x ls) hnpl hh) (Ext.refl _) hdr hls, ?_, (lxR ls.lxws j).isLt⟩
          show (BitVec.setWidth 64 (lxR ls.lxws j)).toNat = _
          rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans (lxR ls.lxws j).isLt (by decide))
        case mem => show SepProp.Satisfies (MemLoop x R ra t ls n vs w2 need cells) m; rw [memLoop_fr h13, ← h15, ← h14, F.hbuf, stackCells_split F.h8]; exact hm
        case meas => show (2 ^ 33 - i) * 2 ^ 34 - 2 ^ 33 - 1 < (2 ^ 33 - i) * 2 ^ 34 - 1; omega

omit [XHost] in
/-- Two u32 cells side by side are one word. -/
theorem halves_join (a : BitVec 64) (u v : BitVec 32) : ((a ↦₃₂ u) ∗ ((a + 4#64) ↦₃₂ v)) = (a ↦₆₄ (v ++ u)) := by
  rw [X86WP.Heap.pointsTo64_halves]
  have e1 : (v ++ u).extractLsb' 0 32 = u := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_append, Nat.shiftRight_zero]
    rw [Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt u.isLt]; have := u.isLt; omega
  have e2 : (v ++ u).extractLsb' 32 32 = v := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_append]
    rw [Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt u.isLt, Nat.shiftRight_eq_div_pow]; have := u.isLt; have := v.isLt; omega
  rw [e1, e2]

/-- The list loop's registers behind a call of the round, `rsi`, `r10`, `r9` made again from the frame. -/
theorem LoopR.again {V : Tables2} {N : Nat} {x : GXArgs V} {t s : MachineData} {n vs : Nat} {hs : List Handle} {need i : Nat} {cells : List (BitVec 32)}
    (h : LoopR V N x t n vs hs need i cells s) {A DI E8 E11 : UInt64} {C D S9 S10 SI : BitVec 64} {f : StatusFlags} {df : Bool} {dm : DataMem} {z : RegZmms} (hdf : df = false)
    (hsi : SI = BitVec.ofNat 64 hs.length) (h10 : S10 = t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * vs + 16)) (h9 : S9 = BitVec.ofNat 64 i) :
    LoopR V N x t n vs hs need i cells
      { regs := { s.regs with rax := A, rcx := ⟨C⟩, rdx := ⟨D⟩, rsi := ⟨SI⟩, rdi := DI, r8 := E8, r9 := ⟨S9⟩, r10 := ⟨S10⟩, r11 := E11 }, zmms := z, status := f, df := df, dmem := dm } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, -, -, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, -, -, -⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, hdf, Kept.intro, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, hsi, h10, h9⟩

set_option maxHeartbeats 4000000 in
/-- **A level that LX does not know**: `lvl_subst` makes its answer, the entry is written. -/
theorem r_new {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (H : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (n vs : Nat) (hs : List Handle)
    (need i : Nat) (cells : List (BitVec 32)) (ls : LS V) (w2 : BitVec 64) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.new n vs hs need i cells ls w2) := by
  xenter hk
  obtain ⟨hR, hM, hax, hnpl, hlm⟩ := hpre
  have F := rd_of hR hM.2.2
  have hls := hM.2.2
  obtain ⟨hsp, h13, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlimt, hmiss, hv, hlpv, hlmiss, hvl, hlen32, hneed, hroom, hi, hcl, hrsi, hr10, hr9⟩ := id hR
  obtain ⟨hdft, ⟨⟨hpp, hpairs, hsh, htab, hlxb, hrbx, hrbp, hr12, hrdi, ⟨E, hdecE⟩, hlp, hfit⟩, hbnd⟩, ⟨⟨hsa, hva, hla, hwa, harea⟩, hlxacc⟩, hal0⟩ := id hF
  obtain ⟨hxb, hks, hvs, hvlu, hpool, hpa1, hrec, hrecN, hus0, hus, hn1, hn32⟩ := id hpairs
  have hfit1 := hfit.1
  have hcs : cStackSlack = 331776 := rfl
  have hu32 := F.hu32
  have hdu := F.hdu
  have hfw := F.hfw
  have hfr := F.hfr
  have hS := F.hS
  have hB := F.hB
  have hs8 := F.hs8
  have hs8e := F.hs8e
  have hroom' := F.hroom
  have h8 := F.h8
  have hdm := H.callees.dm_le
  have hbw := F.hbw
  have hsaR := F.hal
  have e20 : s.regs.r13.toBitVec + 16#64 + 4#64 = s.regs.r13.toBitVec + 20#64 := by bv_omega
  rw [memLoop_fr h13, ← h15, ← h14, F.hbuf, stackCells_split F.h8, X86WP.Heap.pointsTo64_halves (s.regs.r13.toBitVec + 16#64) w2, e20]
  have hu32n : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = hs.getD i 0 := by
    simp only [BitVec.toNat_setWidth, hax]; omega
  xrunH hk
  xcallRe H.callees.subst with (⟨ls.st, ls.img, ls.vi, x.L, x.lim, x.lo⟩ : SubstArgs V)
  case room => exact 8
  case hroom => omega
  case hD => decide
  case hmem =>
    simp only [lvlSubstC_pre_eq, ce_r15', ce_r14', ce_rsp', get_rsp, limitCell_eq]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; exact F.hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨hls.img, hls.vok, ?_, ?_, ?_, ?_⟩
    · change ConLecheX86.F2.Prove.F5c.LPLists.OK x.L ls.st ls.img
        (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec)).toNat
      rw [h12, r12_lo hr12 hus hn32]; exact F.hLls
    · change s.regs.rbx.toBitVec = x.L.ks.addr s.regs.r15.toBitVec x.L.xb ∧
        s.regs.rbp.toBitVec = x.L.vs.addr s.regs.r15.toBitVec x.L.xb ∧
        (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec)).toNat =
          (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec)).toNat
      rw [hbx, hbp, h15]; exact ⟨hrbx, hrbp, rfl⟩
    · change (ls.st.decodeL (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat).isSome
      rw [hu32n]; exact hdu
    · change StackFit x.lo x.lim (s.regs.rsp.toBitVec - 8#64) 32
      exact ⟨hfit1, by rw [hs8, F.hspn]; omega⟩
  case hacc =>
    change StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img ∧ V.acc s.regs.r14.toBitVec ls.vi ∧
      x.L.acc ∧ StackArea x.lo (s.regs.rsp.toBitVec - 8#64)
    rw [h15, h14]; exact ⟨hsa.of_grow hls.step.1, hls.vacc, hla, F.harea8⟩
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    rw [hs8e]; exact area_at harea (by omega)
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
    change substLWF2 ls.st x.L.ksL x.L.vsL (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat =
      some (s1.regs.rax.toBitVec.toNat, st1) at hsb
    rw [hu32n] at hsb
    change V.acc s.regs.r14.toBitVec vi1 at hva1
    rw [h14] at hva1
    change StoreStep2 ls.st st1 ls.img img1 at hstep1
    obtain ⟨hwf1, hx1, hdl1⟩ := substLW_grows _ ls.st _ st1 hls.img.wf2 F.hlv hdu hsb
    have hr32 : @LT.lt Nat _ s1.regs.rax.toBitVec.toNat (2 ^ 32) := lvl_lt32 hwf1 hdl1
    have hls1 := LS.OK.ofStep hls hx1 hok1 hvok1 hva1 hstep1
    have F1 := rd_of hR hls1
    have hvn : (BitVec.ofNat 64 vs).toNat = vs := ofNat_toNat_of_lt F.hvs32
    have hB1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := F1.hB
    have hlw1 : vs + 4 + hs.length ≤ img1.us.length := F1.hlw
    have hvl1 : (BitVec.ofNat 64 vs).toNat + 2 + 1 < img1.us.length := by rw [hvn]; omega
    have hK : u64At img1.us ((BitVec.ofNat 64 vs).toNat + 2) = BitVec.ofNat 64 hs.length := by rw [hvn]; exact F1.hfl1
    have hnmin : x.n ≤ x.L.vsL.length := by have := F.hLls.1; omega
    have hpa4 : 4 * x.pa < 2 ^ 32 := pa_lt_of_rec hpool hrec
    have hks0 := ks_ne_of_rec hpa1 hrec
    have hN : u32Of x.L.xws (x.pa - 1) = x.n := by rw [← recN_cell]; exact hrecN
    have hlen : ls.lxws.length = lxTblWordsN := hls.shape.1
    have hjlt := ConLecheX86.Hand.Prove.F5c.GxFacts.lxSlot_lt (keyW x.us x.n ^^^ BitVec.ofNat 64 (hs.getD i 0))
    have hj : 2 * slOf (keyAt x.L.xws x.us x.n x.pa) (hs.getD i 0) + 1 < ls.lxws.length := by
      rw [hls.shape.1]; show 2 * lxSlot (keyW x.us x.n ^^^ BitVec.ofNat 64 (hs.getD i 0)) + 1 < 2097152; omega
    have hwA : WrOK (x.lxb + BitVec.ofNat 64 (16 * slOf (keyAt x.L.xws x.us x.n x.pa) (hs.getD i 0))) 16 :=
      hlxacc.1.sub _ 16 (by show 16 * lxSlot (keyW x.us x.n ^^^ BitVec.ofNat 64 (hs.getD i 0)) + 16 ≤ 8 * 4194304; omega)
    have hk12 : s.regs.r12.toBitVec = keyW x.us x.n := by rw [h12]; exact hr12
    have hrdx : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec) ^^^ s.regs.r12.toBitVec = keyW x.us x.n ^^^ BitVec.ofNat 64 (hs.getD i 0) := by
      rw [hk12, BitVec.xor_comm]; congr 1
      apply BitVec.eq_of_toNat_eq; rw [hu32n]; exact (ofNat_toNat_of_lt hu32).symm
    have hoff : BitVec.setWidth 64 (BitVec.setWidth 32 (((keyW x.us x.n ^^^ BitVec.ofNat 64 (hs.getD i 0)) * LHK) >>> 20) &&& 16777200#32) =
        BitVec.ofNat 64 (16 * slOf (keyAt x.L.xws x.us x.n x.pa) (hs.getD i 0)) :=
      ConLecheX86.Hand.Prove.F5c.GxFacts.lx_off _
    have hksv : s.regs.rbx.toBitVec = x.L.xb + BitVec.ofNat 64 (4 * x.pa) := by
      rw [hbx, hrbx, hks]; rfl
    xstep 8
    unfold LxTCells TblCells
    rw [hrdx, hoff, lxslot2_cells x.lxb _ ls.lxws (slOf (keyAt x.L.xws x.us x.n x.pa) (hs.getD i 0)) rfl hj]
    have hlx : x.lxb = s.regs.r14.toBitVec + oLxTab := by rw [h14]; exact hlxacc.2.2
    have ea0 := ConLecheX86.Hand.Prove.F5c.GxFacts.lx_ad0 hlx (BitVec.ofNat 64 (16 * slOf (keyAt x.L.xws x.us x.n x.pa) (hs.getD i 0)))
    have ea8 := ConLecheX86.Hand.Prove.F5c.GxFacts.lx_ad8 hlx (BitVec.ofNat 64 (16 * slOf (keyAt x.L.xws x.us x.n x.pa) (hs.getD i 0)))
    have ea12 := ConLecheX86.Hand.Prove.F5c.GxFacts.lx_ad12 hlx (BitVec.ofNat 64 (16 * slOf (keyAt x.L.xws x.us x.n x.pa) (hs.getD i 0)))
    obtain ⟨A, hA⟩ : ∃ A, x.lxb + BitVec.ofNat 64 (16 * slOf (keyAt x.L.xws x.us x.n x.pa) (hs.getD i 0)) = A := ⟨_, rfl⟩
    rw [hA] at hwA ea0 ea8 ea12 ⊢
    obtain ⟨o, ho⟩ : ∃ o, BitVec.ofNat 64 (16 * slOf (keyAt x.L.xws x.us x.n x.pa) (hs.getD i 0)) = o := ⟨_, rfl⟩
    rw [ho] at ea0 ea8 ea12 ⊢
    have hw0 : WrOK (s.regs.r14.toBitVec + o + 301989888#64) 8 := by rw [ea0]; exact hwA.within (by simp)
    have hw8 : WrOK (s.regs.r14.toBitVec + o + 301989896#64) 4 := by rw [ea8]; exact hwA.sub 8 4 (by decide)
    have hw12 : WrOK (s.regs.r14.toBitVec + o + 301989900#64) 4 := by rw [ea12]; exact hwA.sub 12 4 (by decide)
    rw [← ea8, ← ea12, ← ea0]
    have hR32 : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = s1.regs.rax.toBitVec.toNat := by
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt hr32
    have himg : lxImg x.L.xb (lxPutW2 ls.lxws (slOf (keyAt x.L.xws x.us x.n x.pa) (hs.getD i 0))
        (keyW x.us x.n ^^^ BitVec.ofNat 64 (hs.getD i 0)) ((x.L.xb + BitVec.ofNat 64 (4 * x.pa)).setWidth 32)
        (BitVec.setWidth 32 s1.regs.rax.toBitVec)) x.L.xws =
        lxPut (slOf x.key) x.key (lxImg x.L.xb ls.lxws x.L.xws) (hs.getD i 0) s1.regs.rax.toBitVec.toNat := by
      rw [lxImg_put2 hlen hus hn32 hu32 hpa4 hks0 hN, hR32]
      rfl
    have hdu1 : (st1.decodeL (hs.getD i 0)).isSome := isSomeL_ext hx1 hdu
    have hls2 : LS.OK x t.regs.r14.toBitVec ⟨st1, img1, vi1, lxPutW2 ls.lxws (slOf (keyAt x.L.xws x.us x.n x.pa) (hs.getD i 0))
        (keyW x.us x.n ^^^ BitVec.ofNat 64 (hs.getD i 0)) ((x.L.xb + BitVec.ofNat 64 (4 * x.pa)).setWidth 32) (BitVec.setWidth 32 s1.regs.rax.toBitVec)⟩ := by
      refine ⟨hls1.img, hls1.vok, hls1.vacc, hls1.step, hls1.ext, ?_, ?_⟩
      · exact ConLecheX86.Hand.Prove.F5c.ILPX.Put2.LxShape.put2 hls1.shape hus hus0 hn32 hn1 hu32 hpa4 hpa1 hrec
          hN (viewLs_ext hls1.ext hvlu) hnmin _
      · show LxDec st1 (lxImg x.L.xb (lxPutW2 ls.lxws (slOf (keyAt x.L.xws x.us x.n x.pa) (hs.getD i 0))
          (keyW x.us x.n ^^^ BitVec.ofNat 64 (hs.getD i 0)) ((x.L.xb + BitVec.ofNat 64 (4 * x.pa)).setWidth 32)
          (BitVec.setWidth 32 s1.regs.rax.toBitVec)) x.L.xws)
        rw [himg]
        exact ConLecheX86.Hand.Lx.LxDec.put hls1.dec (Or.inr (Or.inr ⟨hdu1, hdl1⟩))
    have hM2 : LoopM x t.regs.r14.toBitVec (hs.take (i + 1)) (got cells i ++ [s1.regs.rax.toBitVec.toNat]) ⟨st1, img1, vi1, lxPutW2 ls.lxws (slOf (keyAt x.L.xws x.us x.n x.pa) (hs.getD i 0))
        (keyW x.us x.n ^^^ BitVec.ofNat 64 (hs.getD i 0)) ((x.L.xb + BitVec.ofNat 64 (4 * x.pa)).setWidth 32) (BitVec.setWidth 32 s1.regs.rax.toBitVec)⟩ := by
      refine LoopM.step hM hi ?_ hx1 hdl1 hls2
      rw [lvX_miss (s := LS.msX x ls) hnpl hlm hsb]
      simp only [LS.msX]
      rw [himg]
    have h9e : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r9.toBitVec) = BitVec.ofNat 64 i := by
      rw [hr9]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have h10e : s.regs.r15.toBitVec + BitVec.ofNat 64 vs * 4#64 + 16#64 = t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * vs + 16) := by
      rw [h15]; have := F.hvs32
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    xrunH hk
    refine X86WP.Loop.exit_cut (C := cuts V N x R ra t) (.put n vs hs need i cells s1.regs.rax.toBitVec.toNat ⟨st1, img1, vi1, lxPutW2 ls.lxws (slOf (keyAt x.L.xws x.us x.n x.pa) (hs.getD i 0))
        (keyW x.us x.n ^^^ BitVec.ofNat 64 (hs.getD i 0)) ((x.L.xb + BitVec.ofNat 64 (4 * x.pa)).setWidth 32) (BitVec.setWidth 32 s1.regs.rax.toBitVec)⟩
        (BitVec.setWidth 32 s.regs.rax.toBitVec ++ BitVec.setWidth 32 s.regs.r9.toBitVec)) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
    case pre => exact ⟨LoopR.again hR rfl hK h10e h9e, hM2, rfl, hr32⟩
    case meas => show (2 ^ 33 - i) * 2 ^ 34 - 2 ^ 33 - 1 < (2 ^ 33 - i) * 2 ^ 34 - 2; omega
    case mem =>
      show SepProp.Satisfies (MemLoop x R ra t _ n vs _ need cells) m
      rw [memLoop_fr h13, ← h15, ← h14, F.hbuf, stackCells_split F.h8, ← halves_join, e20]
      unfold LxTCells TblCells
      rw [hksv, ea0, ea8, ea12] at hm
      rw [limitCell_eq] at hm
      rw [← lxslot2_join x.lxb A ls.lxws (slOf (keyAt x.L.xws x.us x.n x.pa) (hs.getD i 0)) hA.symm hj]
      xsep hm

/-- The list loop's registers at the next level. -/
theorem LoopR.next {V : Tables2} {N : Nat} {x : GXArgs V} {t s : MachineData} {n vs : Nat} {hs : List Handle} {need i : Nat} {cells cells' : List (BitVec 32)}
    (h : LoopR V N x t n vs hs need i cells s) {S9 : BitVec 64} {f : StatusFlags} {dm : DataMem} (hi : i + 1 < hs.length) (hc : 4 * cells'.length = need) (h9 : S9 = BitVec.ofNat 64 (i + 1)) :
    LoopR V N x t n vs hs need (i + 1) cells' { regs := { s.regs with r9 := ⟨S9⟩ }, zmms := s.zmms, status := f, df := s.df, dmem := dm } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, -, -, b1, b2, -⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, hi, hc, b1, b2, h9⟩

set_option maxHeartbeats 4000000 in
/-- **The answer stored**: on to the next level, or, behind the last one, the list is made and its own entry written. -/
theorem r_put {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (H : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (n vs : Nat) (hs : List Handle)
    (need i : Nat) (cells : List (BitVec 32)) (r : Nat) (ls : LS V) (w2 : BitVec 64) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.put n vs hs need i cells r ls w2) := by
  xenter hk
  obtain ⟨hR, hM, hax, hr32⟩ := hpre
  have F := rd_of hR hM.2.2
  have hls := hM.2.2
  obtain ⟨hsp, h13, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlimt, hmiss, hv, hlpv, hlmiss, hvl, hlen32, hneed, hroom, hi, hcl, hrsi, hr10, hr9⟩ := id hR
  obtain ⟨hdft, ⟨⟨hpp, hpairs, hsh, htab, hlxb, hrbx, hrbp, hr12, hrdi, ⟨E, hdecE⟩, hlp, hfit⟩, hbnd⟩, ⟨⟨hsa, hva, hla, hwa, harea⟩, hlxacc⟩, hal0⟩ := id hF
  obtain ⟨hxb, hks, hvs, hvlu, hpool, hpa1, hrec, hrecN, hus0, hus, hn1, hn⟩ := id hpairs
  have hfit1 := hfit.1
  have hcs : cStackSlack = 331776 := rfl
  have hfw := F.hfw
  have hfr := F.hfr
  have hS := F.hS
  have hB := F.hB
  have hs8 := F.hs8
  have hs8e := F.hs8e
  have hroom' := F.hroom
  have h8 := F.h8
  have hdm := H.callees.dm_le
  have hbw := F.hbw
  have hic := F.hic
  have hsaR := F.hal
  have hspn := F.hspn
  have h13n := F.h13n
  have hi32 : i < 2 ^ 32 := by omega
  have hv32 : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = r := by
    simp only [BitVec.toNat_setWidth, hax]; omega
  have hgot : got (cells.set i (BitVec.setWidth 32 s.regs.rax.toBitVec)) (i + 1) = got cells i ++ [r] := by
    show ((cells.set i (BitVec.setWidth 32 s.regs.rax.toBitVec)).take (i + 1)).map (·.toNat) = _
    rw [take_set_succ cells i _ hic, List.map_append, List.map_cons, List.map_nil, hv32]
  have hix : (s.regs.r9.toBitVec * 4#64).toNat / 4 = i := by
    rw [hr9]; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hr91 : s.regs.r9.toBitVec + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [hr9, show (1#64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]
  have hr94 : (s.regs.r9.toBitVec * 4#64).toNat = 4 * i := by
    rw [hr9]; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hr9n : s.regs.r9.toBitVec.toNat = i := by rw [hr9]; simp only [BitVec.toNat_ofNat]; omega
  have heaW : (s.regs.rsp.toBitVec + s.regs.r9.toBitVec * 4#64 - s.regs.rsp.toBitVec).toNat = 4 * i := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr9n]; omega
  have hokW : WrOK (s.regs.rsp.toBitVec + s.regs.r9.toBitVec * 4#64) 4 := hbw.within (by rw [heaW]; omega)
  rw [memLoop_fr h13, ← h15, ← h14, F.hbuf, stackCells_split F.h8]
  xrunH hk
  ·
    rename_i hc
    have hne : i + 1 ≠ hs.length := fun h => (beq_eq_false_iff_ne.mp hc) (by rw [hr91, hrsi, h])
    refine X86WP.Loop.exit_cut (C := cuts V N x R ra t) (.el n vs hs need (i + 1) (cells.set i (BitVec.setWidth 32 s.regs.rax.toBitVec)) ls w2) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
    case pre => exact ⟨LoopR.next hR (by omega) (by rw [List.length_set]; exact hcl) hr91, by rw [hgot]; exact hM⟩
    case mem =>
      show SepProp.Satisfies (MemLoop x R ra t ls n vs w2 need _) m
      rw [memLoop_fr h13, ← h15, ← h14, F.hbuf, stackCells_split F.h8]
      rw [hix] at hm
      xsep hm
    case meas => show (2 ^ 33 - (i + 1)) * 2 ^ 34 < (2 ^ 33 - i) * 2 ^ 34 - 2 ^ 33 - 1; omega
  ·
    rename_i hc
    have hieq : i + 1 = hs.length := by
      rw [hr91, hrsi] at hc
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat] at this; omega
    rw [hix]
    obtain ⟨cells', hc'⟩ : ∃ cells', cells.set i (BitVec.setWidth 32 s.regs.rax.toBitVec) = cells' := ⟨_, rfl⟩
    rw [hc'] at hgot ⊢
    have hcl' : 4 * cells'.length = need := by rw [← hc', List.length_set]; exact hcl
    have hcl4 : 4 * hs.length ≤ need := by omega
    have htl : (cells'.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
    have hdc' : ∀ c ∈ cells'.take (i + 1), (ls.st.decodeL c.toNat).isSome := fun c hc => hM.2.1 _ (by rw [← hgot]; exact List.mem_map.mpr ⟨c, hc, rfl⟩)
    have hrun : lvsX (slOf x.key) x.key x.L.ksL x.L.vsL hs (LS.msX x (LS.ofArgs x)) = some ((cells'.take (i + 1)).map (·.toNat), LS.msX x ls) := by
      have := hM.1
      rw [← hgot, hieq, List.take_length] at this
      rw [hieq]; exact this
    have hdls : (x.st.decodeLs vs).isSome := (const_kids hpp.1.wf hv).2
    rw [← stackCells_split h8, stackCells_room x.lo _ (by omega), buf_split s.regs.rsp.toBitVec cells' (i + 1)]
    xcallRe (H.callees.llist (cells'.take (i + 1))) with (⟨ls.st, ls.img, ls.vi⟩ : MkArgs2 V)
    case room => exact s.regs.rsp.toBitVec.toNat - x.lo.toNat
    case hroom => omega
    case hD => omega
    case hmem =>
      simp only [mkLList_pre_eq, ce_r15', ce_r14', ce_rdi', get_rsp]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; exact F.hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨hls.img, hls.vok, hdc', ?_⟩
      show s.regs.rsi.toBitVec.toNat = (cells'.take (i + 1)).length
      rw [hrsi, htl, BitVec.toNat_ofNat]; omega
    case hacc =>
      change StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img ∧ V.acc s.regs.r14.toBitVec ls.vi ∧
        RdOK s.regs.rsp.toBitVec (4 * (cells'.take (i + 1)).length)
      rw [h15, h14]
      exact ⟨hsa.of_grow hls.step.1, hls.vacc, fun j hj => RdOK.of_wr hbw j (by rw [htl] at hj; omega)⟩
    case hstk =>
      show StackAt dm (s.regs.rsp.toBitVec - 8#64)
      rw [hs8e]; exact area_at harea (by omega)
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
      have hkids : ls.st.KidsOK (.ls ((cells'.take (i + 1)).map (·.toNat))) := by
        intro u hu
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hu
        exact hdc' c hc
      obtain ⟨hx2, hr32, hdls2⟩ := internLs_facts hls.img.wf hkids hmk
      have hls2 := LS.OK.ofStep hls hx2 hok2 hvok2 hva2
        (ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.of_internLs hls.img.wf hkids hmk hg2)
      have hlsx := lsx_run (sl := slOf x.key) (k := x.key) (ks := x.L.ksL) (us := x.L.vsL)
        (s := LS.msX x (LS.ofArgs x)) hlpv hlmiss hvl hrun hmk
      have hnmin : x.n ≤ x.L.vsL.length := by have := F.hLls.1; omega
      have hpa4 : 4 * x.pa < 2 ^ 32 := pa_lt_of_rec hpool hrec
      have hks0 := ks_ne_of_rec hpa1 hrec
      have hN : u32Of x.L.xws (x.pa - 1) = x.n := by rw [← recN_cell]; exact hrecN
      have hlen : ls.lxws.length = lxTblWordsN := hls.shape.1
      have hvs32' := F.hvs32
      have hr13 : s.regs.rsp.toBitVec + BitVec.ofNat 64 need = s.regs.r13.toBitVec := by rw [← F.hbuf, BitVec.sub_add_cancel]
      have hjlt := ConLecheX86.Hand.Prove.F5c.GxFacts.lxSlot_lt (keyW x.us x.n ^^^ BitVec.ofNat 64 vs)
      have hj : 2 * slOf (keyAt x.L.xws x.us x.n x.pa) vs + 1 < ls.lxws.length := by
        rw [hls.shape.1]; show 2 * lxSlot (keyW x.us x.n ^^^ BitVec.ofNat 64 vs) + 1 < 2097152; omega
      have hwA : WrOK (x.lxb + BitVec.ofNat 64 (16 * slOf (keyAt x.L.xws x.us x.n x.pa) vs)) 16 :=
        hlxacc.1.sub _ 16 (by show 16 * lxSlot (keyW x.us x.n ^^^ BitVec.ofNat 64 vs) + 16 ≤ 8 * 4194304; omega)
      have hk12 : s.regs.r12.toBitVec = keyW x.us x.n := by rw [h12]; exact hr12
      have hrdx : BitVec.ofNat 64 vs ^^^ s.regs.r12.toBitVec = keyW x.us x.n ^^^ BitVec.ofNat 64 vs := by rw [hk12, BitVec.xor_comm]
      have hoff : BitVec.setWidth 64 (BitVec.setWidth 32 (((keyW x.us x.n ^^^ BitVec.ofNat 64 vs) * LHK) >>> 20) &&& 16777200#32) =
          BitVec.ofNat 64 (16 * slOf (keyAt x.L.xws x.us x.n x.pa) vs) :=
        ConLecheX86.Hand.Prove.F5c.GxFacts.lx_off _
      have hksv : s.regs.rbx.toBitVec = x.L.xb + BitVec.ofNat 64 (4 * x.pa) := by
        rw [hbx, hrbx, hks]; rfl
      xstep 1
      rw [show BitVec.ofNat 64 need + s.regs.rsp.toBitVec = s.regs.r13.toBitVec by rw [← hr13, BitVec.add_comm]]
      xstep 5
      unfold LxTCells TblCells
      rw [hrdx, hoff, lxslot2_cells x.lxb _ ls.lxws (slOf (keyAt x.L.xws x.us x.n x.pa) vs) rfl hj]
      have hlx : x.lxb = s.regs.r14.toBitVec + oLxTab := by rw [h14]; exact hlxacc.2.2
      have ea0 : s.regs.r14.toBitVec + BitVec.ofNat 64 (16 * slOf (keyAt x.L.xws x.us x.n x.pa) vs) + 301989888#64 =
          x.lxb + BitVec.ofNat 64 (16 * slOf (keyAt x.L.xws x.us x.n x.pa) vs) :=
        ConLecheX86.Hand.Prove.F5c.GxFacts.lx_ad0 hlx _
      have ea8 : s.regs.r14.toBitVec + BitVec.ofNat 64 (16 * slOf (keyAt x.L.xws x.us x.n x.pa) vs) + 301989896#64 =
          x.lxb + BitVec.ofNat 64 (16 * slOf (keyAt x.L.xws x.us x.n x.pa) vs) + 8#64 :=
        ConLecheX86.Hand.Prove.F5c.GxFacts.lx_ad8 hlx _
      have ea12 : s.regs.r14.toBitVec + BitVec.ofNat 64 (16 * slOf (keyAt x.L.xws x.us x.n x.pa) vs) + 301989900#64 =
          x.lxb + BitVec.ofNat 64 (16 * slOf (keyAt x.L.xws x.us x.n x.pa) vs) + 12#64 :=
        ConLecheX86.Hand.Prove.F5c.GxFacts.lx_ad12 hlx _
      obtain ⟨A, hA⟩ : ∃ A, x.lxb + BitVec.ofNat 64 (16 * slOf (keyAt x.L.xws x.us x.n x.pa) vs) = A := ⟨_, rfl⟩
      rw [hA] at hwA ea0 ea8 ea12 ⊢
      obtain ⟨o, ho⟩ : ∃ o, BitVec.ofNat 64 (16 * slOf (keyAt x.L.xws x.us x.n x.pa) vs) = o := ⟨_, rfl⟩
      rw [ho] at ea0 ea8 ea12 ⊢
      have hw0 : WrOK (s.regs.r14.toBitVec + o + 301989888#64) 8 := by rw [ea0]; exact hwA.within (by simp)
      have hw8 : WrOK (s.regs.r14.toBitVec + o + 301989896#64) 4 := by rw [ea8]; exact hwA.sub 8 4 (by decide)
      have hw12 : WrOK (s.regs.r14.toBitVec + o + 301989900#64) 4 := by rw [ea12]; exact hwA.sub 12 4 (by decide)
      rw [← ea8, ← ea12, ← ea0]
      have hR : (BitVec.setWidth 32 s2.regs.rax.toBitVec).toNat = s2.regs.rax.toBitVec.toNat := by
        rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt hr32
      have hdlsv : (st2.decodeLs vs).isSome := isSome_decodeLs_ext hls2.ext hdls
      have himg : lxImg x.L.xb (lxPutW2 ls.lxws (slOf (keyAt x.L.xws x.us x.n x.pa) vs)
          (keyW x.us x.n ^^^ BitVec.ofNat 64 vs) ((x.L.xb + BitVec.ofNat 64 (4 * x.pa)).setWidth 32)
          (BitVec.setWidth 32 s2.regs.rax.toBitVec)) x.L.xws =
          lxPut (slOf x.key) x.key (lxImg x.L.xb ls.lxws x.L.xws) vs s2.regs.rax.toBitVec.toNat := by
        rw [lxImg_put2 hlen hus hn hvs32' hpa4 hks0 hN, hR]
        rfl
      xrunH hk
      xcut (.constMk n vs s2.regs.rax.toBitVec.toNat
        ⟨st2, img2, vi2, lxPutW2 ls.lxws (slOf (keyAt x.L.xws x.us x.n x.pa) vs) (keyW x.us x.n ^^^ BitVec.ofNat 64 vs)
          ((x.L.xb + BitVec.ofNat 64 (4 * x.pa)).setWidth 32) (BitVec.setWidth 32 s2.regs.rax.toBitVec)⟩
        w2 (BitVec.ofNat 64 need))
      · refine ⟨⟨?_, hbx, hbp, h12, h14, h15, rfl, hkept, hF, hlimt⟩, hmiss, hv, ?_, hr32, hdls2,
          ⟨hls2.img, hls2.vok, hls2.vacc, hls2.step, hls2.ext, ?_, ?_⟩⟩
        · exact h13
        · rw [hlsx]
          simp only [LS.msX, LS.ofArgs]
          rw [himg]
          rfl
        · exact ConLecheX86.Hand.Prove.F5c.ILPX.Put2.LxShape.put2 hls2.shape hus hus0 hn hn1 hvs32' hpa4 hpa1 hrec
            hN (viewLs_ext hls2.ext hvlu) hnmin _
        · have hd2 : LxDec st2 (lxImg x.L.xb ls.lxws x.L.xws) := hls2.dec
          show LxDec st2 (lxImg x.L.xb (lxPutW2 ls.lxws (slOf (keyAt x.L.xws x.us x.n x.pa) vs)
            (keyW x.us x.n ^^^ BitVec.ofNat 64 vs) ((x.L.xb + BitVec.ofNat 64 (4 * x.pa)).setWidth 32)
            (BitVec.setWidth 32 s2.regs.rax.toBitVec)) x.L.xws)
          rw [himg]
          exact ConLecheX86.Hand.Lx.LxDec.put hd2 (Or.inr (Or.inl ⟨hdlsv, hdls2⟩))
      · rw [hksv, ea0, ea8, ea12] at hm
        have hm2 := buf_merge (a := s.regs.rsp.toBitVec) (cs := cells') (i := i + 1) (by xent) (by omega) hm
        rw [hcl'] at hm2
        have ew : BitVec.ofNat 64 s2.regs.rax.toBitVec.toNat = s2.regs.rax.toBitVec := by simp
        rw [mem7_fr h13, ← h15, ← h14, limitCell_eq, ew,
          stackCells_below (n := need) (r := s.regs.r13.toBitVec) (by omega), F.hbuf,
          stackCells_room x.lo _ (by omega)]
        unfold LxTCells TblCells
        rw [← lxslot2_join x.lxb A ls.lxws (slOf (keyAt x.L.xws x.us x.n x.pa) vs) hA.symm hj]
        xsep hm2
      · omega

end ConLecheX86.Hand.Prove.F5c.ILPX.Loop
