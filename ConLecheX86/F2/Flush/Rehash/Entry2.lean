import ConLecheX86.F2.Flush.Rehash.Test2
import ConLecheX86.FlushCone.Prove.Cap16.RehashEntry
import ConLecheX86.F2.Store.FvrFacts2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env.Halves
open ConLecheX86.Prove.Cap16

namespace ConLecheX86.F2.Flush.Rehash

/-- No node starts below unit 2 (`WF2.span`). -/
theorem nodes_lt_two {st : Store} (hwf : st.WF2) (h : Nat) (hh : h < 2) : st.nodes[h]? = none := by
  cases hq : st.nodes[h]? with
  | none => rfl
  | some e =>
    exfalso
    have hs := (hwf.span h e hq).1
    ((try simp only [Handle] at *); lia)

/-- No handle below unit 2 decodes. -/
theorem node?_lt_two {st : Store} (hwf : st.WF2) (h : Nat) (hh : h < 2) : st.node? h = none := by
  unfold ConLecheX86.Model.Store.node?
  rw [nodes_lt_two hwf h hh]
  rfl

/-- **The store cut below unit 2 decodes nothing.** -/
theorem node?_cutTo_two {st : Store} (hwf : st.WF2) (h : Handle) : (cutTo st 2).node? h = none := by
  rw [cutTo, ConLecheX86.Link.restrict_node?]
  split
  · rename_i hk
    have h2 : (h : Nat) < 2 := by simpa using hk
    rw [node?_lt_two hwf h h2]
  · rfl

/-- **An empty hot table stands for the store cut below 2**. -/
theorem hotOK_clear2 {keyOf : Node → Option (BitVec 64)} {st : Store} (hwf : st.WF2) (t : HotImg)
    (hlg : 1 ≤ t.lg) (hlg56 : t.lg ≤ 56) (hlim : t.limit < t.n) :
    HotOK keyOf (cutTo st 2) (clearHot t) where
  lg_pos := hlg
  lg_le := hlg56
  len := clearHot_len t
  count := (occ_clearHot t).symm
  limit := Nat.zero_le _
  limit_lt := hlim
  sound := by
    intro i _ hne
    exact absurd (clearHot_slot t i) hne
  complete := by
    intro h v k hn _
    rw [node?_cutTo_two hwf h] at hn
    exact absurd hn (by simp)

/-- The same in the form of the store's image: no node is in its second place either. -/
theorem hotOKx_clear2 {keyOf : Node → Option (BitVec 64)} {Ex : HotImg → Nat → Node → Prop} {st : Store} (hwf : st.WF2)
    (t : HotImg) (hlg : 1 ≤ t.lg) (hlg56 : t.lg ≤ 56) (hlim : t.limit < t.n) :
    ConLecheX86.Hand.Prove.Store.HotNear.HotOKx keyOf Ex (cutTo st 2) (clearHot t) :=
  ConLecheX86.Hand.Prove.Store.HotNear.HotOKx.of_hotOK (hotOK_clear2 hwf t hlg hlg56 hlim)

/-- The same for T_APP, whose path is the fixed sequence of places. -/
theorem hotOKs_clear2 {keyOf : Node → Option (BitVec 64)} {Ex : HotImg → Nat → Node → Prop} {st : Store} (hwf : st.WF2)
    (t : HotImg) (hlg : 1 ≤ t.lg) (hlg31 : t.lg ≤ 31) (hlim : t.limit < t.n)
    (hn : t.near ≤ t.limit) :
    ConLecheX86.Hand.Prove.Store.HotSeq.HotOKs keyOf Ex (cutTo st 2) (clearHot t) :=
  .of_empty (hotOKx_clear2 (keyOf := keyOf) (Ex := Ex) hwf t hlg (Nat.le_trans hlg31 (by decide)) hlim) hlg31 hn
    (fun i _ => clearHot_slot t i) (node?_cutTo_two hwf)

/-- The same for T_LAM and T_PI, whose paths are fixed sequences of places too. -/
theorem hotOKw_clear2 {W : ConLecheX86.Hand.Prove.Store.HotWay.Way} {keyOf : Node → Option (BitVec 64)} {Ex : HotImg → Nat → Node → Prop} {st : Store} (hwf : st.WF2)
    (t : HotImg) (hlg : 1 ≤ t.lg) (hlg31 : t.lg ≤ 31) (hlim : t.limit < t.n)
    (hf : t.near ≤ t.n) :
    ConLecheX86.Hand.Prove.Store.HotWay.HotOKw W keyOf Ex (cutTo st 2) (clearHot t) :=
  .of_empty (hotOKx_clear2 (keyOf := keyOf) (Ex := Ex) hwf t hlg (Nat.le_trans hlg31 (by decide)) hlim) hlg31 hf
    (fun i _ => clearHot_slot t i) (node?_cutTo_two hwf)

/-- No node below unit 2, none entered. -/
theorem enterCount_two {st : Store} (hwf : st.WF2) (keyOf : Node → Option (BitVec 64)) : enterCount st 2 keyOf = 0 := by
  rw [show (2 : Nat) = 1 + 1 from rfl, enterCount_pad (nodes_lt_two hwf 1 (by lia)),
    show (1 : Nat) = 0 + 1 from rfl, enterCount_pad (nodes_lt_two hwf 0 (by lia))]
  rfl

theorem genEnterCount_two {st : Store} (hwf : st.WF2) : genEnterCount st 2 = 0 := by
  rw [show (2 : Nat) = 1 + 1 from rfl, genEnterCount_pad (nodes_lt_two hwf 1 (by lia)),
    show (1 : Nat) = 0 + 1 from rfl, genEnterCount_pad (nodes_lt_two hwf 0 (by lia))]
  rfl

/-- **An empty T_GEN stands for the store cut below 2**. -/
theorem genOK_clear2 {st : Store} (hwf : st.WF2) (t : GenImg) (hg : GenGeo t) :
    GenOKx (cutTo st 2) (clearGen t) where
  lg_pos := Nat.le_trans (by decide) hg.lg_ge3
  lg_le31 := hg.lg_le31
  len := clearGen_len t
  count := (occ_clearGen t).symm
  limit := Nat.zero_le _
  limit_lt := hg.limit_lt
  sound := by
    intro i _ hne
    exact absurd (clearGen_slot t i) hne
  complete := by
    intro h v hn _
    rw [node?_cutTo_two hwf h] at hn
    exact absurd hn (by simp)
  lg_ge3 := hg.lg_ge3
  al8 := hg.al8
  nowrap := hg.nowrap
  flg_ge3 := hg.flg_ge3
  flg_le := hg.flg_le

/-- The image after the three hot tables are zeroed (the arena units are not touched by the calls). -/
def clearImg2 (img : StoreImg2) : StoreImg2 :=
  { img with tapp := clearHot img.tapp, tlam := clearHot img.tlam, tpi := clearHot img.tpi }

@[simp] theorem clearImg2_us (img : StoreImg2) : (clearImg2 img).us = img.us := rfl
@[simp] theorem clearImg2_top (img : StoreImg2) : (clearImg2 img).top = img.top := rfl
@[simp] theorem clearImg2_limit (img : StoreImg2) : (clearImg2 img).limit = img.limit := rfl

/-- **The scan's invariant at its first handle, unit 2**. -/
theorem scanInv2_two {st : Store} {img : StoreImg2} {g : GenImg} (sb : Nat)
    (hok : NodesOK2 st img g) : ScanInv2 st sb 2 2 img (clearImg2 img) g (clearGen g) where
  tables :=
    { tapp := hotOKs_clear2 hok.1.wf2 _ hok.2.1.tapp.lg_pos hok.2.1.tapp.lg_le31 hok.2.1.tapp.limit_lt hok.2.1.near_app
      tlam := hotOKw_clear2 hok.1.wf2 _ hok.2.1.tlam.lg_pos hok.2.1.tlam.lg_le31 hok.2.1.tlam.limit_lt hok.2.1.tlam.near_le
      tpi := hotOKw_clear2 hok.1.wf2 _ hok.2.1.tpi.lg_pos hok.2.1.tpi.lg_le31 hok.2.1.tpi.limit_lt hok.2.1.tpi.near_le
      tgen := genOK_clear2 hok.1.wf2 _ hok.2.1.tgen
      base_app := ⟨rfl, rfl⟩
      base_lam := ⟨rfl, rfl⟩
      base_pi := ⟨rfl, rfl⟩
      base_gen := ⟨rfl, rfl⟩
      kept := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      keep := ⟨rfl, rfl⟩ }
  room :=
    { count_app := by
        show (0 : Nat) = enterCount st 2 keyApp
        rw [enterCount_two hok.1.wf2]
      count_lam := by
        show (0 : Nat) = enterCount st 2 keyLam
        rw [enterCount_two hok.1.wf2]
      count_pi := by
        show (0 : Nat) = enterCount st 2 keyPi
        rw [enterCount_two hok.1.wf2]
      count_gen := by
        show (0 : Nat) = genEnterCount st 2
        rw [genEnterCount_two hok.1.wf2]
      limit_app := rfl
      limit_lam := rfl
      limit_pi := rfl
      limit_gen := rfl }
  tiled := Tiles2.refl 2
  below := by
    intro q e hq hlt
    exact absurd hq (by rw [nodes_lt_two hok.1.wf2 q hlt]; simp)
  arena :=
    { len := rfl
      high := by intro j _; rfl
      low := by intro j _; exact Or.inl rfl
      hdr := by intro q v hv; rfl
      w1 := by intro q v hv _; rfl
      w3 := by intro q v hv _; rfl
      chunk := by intro q v hv _ j _; rfl
      decl := by intro q nm hv; rfl
      big := by intro q n hv _; rfl
      hdrHi := by intro q v hv _; rfl
      kids := by intro q v hv _; exact ⟨rfl, rfl⟩
      nodes := fun q =>
        { cache2 := fun n hv _ _ => absurd (hv.symm.trans (node?_cutTo_two hok.1.wf2 q)) (by simp)
          cache2lo := fun l hv _ => absurd (hv.symm.trans (node?_cutTo_two hok.1.wf2 q)) (by simp)
          cache3 := fun nm us hv _ => absurd (hv.symm.trans (node?_cutTo_two hok.1.wf2 q)) (by simp) } }
  arena_ok :=
    { len := by
        show img.us.length = st.cap
        exact hok.1.arena.len
      unit0 := hok.1.arena.unit0
      unit1 := hok.1.arena.unit1
      node := by
        intro h ent hent
        have hn : (cutTo st 2).node? h = none := node?_cutTo_two hok.1.wf2 h
        rw [ConLecheX86.Model.Store.node?, hent] at hn
        exact absurd hn (by simp)
      fvr := by
        intro h ent hent
        have hn : (cutTo st 2).node? h = none := node?_cutTo_two hok.1.wf2 h
        rw [ConLecheX86.Model.Store.node?, hent] at hn
        exact absurd hn (by simp) }
  payload :=
    { fixW2 := by
        intro h v hv _
        rw [node?_cutTo_two hok.1.wf2 h] at hv
        exact absurd hv (by simp)
      key2 := by
        intro h v hv _
        rw [node?_cutTo_two hok.1.wf2 h] at hv
        exact absurd hv (by simp)
      bigLink2 := by
        intro h n hv _
        rw [node?_cutTo_two hok.1.wf2 h] at hv
        exact absurd hv (by simp)
      natBit2 := by
        intro h v hv
        rw [node?_cutTo_two hok.1.wf2 h] at hv
        exact absurd hv (by simp) }
  arena_at := fun ent hent => hok.1.arena.node 2 ent hent
  top := rfl
  limit := rfl

/-- A hot table's slots as 64-bit words: what a call of `cap_zero_seen` is handed. -/
theorem slots_words (t : HotImg) (hlen : t.slots.length = t.n) (hlg : 1 ≤ t.lg) :
    ConLecheX86.Prove.Store.pointsToWords32 t.base t.slots = (t.base ↦₆₄* join32 t.slots) := by
  have heven : t.slots.length % 2 = 0 := by
    rw [hlen]
    obtain ⟨j, hj⟩ : ∃ j, t.lg = j + 1 := ⟨t.lg - 1, by lia⟩
    simp only [HotImg.n, hj, Nat.pow_succ]
    lia
  rw [store32_eq_heap32, hot_cells_as_words t.base t.slots heven]

/-- The same slots once zeroed. -/
theorem slots_cleared (t : HotImg) (hlg : 1 ≤ t.lg) :
    ConLecheX86.Prove.Store.pointsToWords32 (clearHot t).base (clearHot t).slots = (t.base ↦₆₄* List.replicate (t.n / 2) 0#64) := by
  obtain ⟨j, hj⟩ : ∃ j, t.lg = j + 1 := ⟨t.lg - 1, by lia⟩
  have hn : t.n = 2 * 2 ^ j := by simp only [HotImg.n, hj, Nat.pow_succ]; lia
  have hhalf : 2 * (t.n / 2) = t.n := by lia
  show ConLecheX86.Prove.Store.pointsToWords32 t.base (List.replicate t.n 0#32) = _
  rw [show List.replicate t.n (0#32) = List.replicate (2 * (t.n / 2)) (0#32) by rw [hhalf],
    store32_eq_heap32, ← zero_words_as_cells t.base (t.n / 2)]

/-- A cleared table: the room left is the limit. -/
theorem clearHot_room (t : HotImg) : (clearHot t).limit - (clearHot t).count = t.limit := rfl

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code2 k)
    (hzw : ZeroSide.zwC.Meets 0 (Kraken.Labels.label! "cap_zero_seen"))
    (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargs, hacc, hal16, hstk16⟩ := hpre
  have hargsC : capRehashC2.args x s := hargs
  obtain ⟨hok, hcut, htiled, hz, hpsb, hpt, hsb64, hP2, hlimA, hlimL, hlimP, hlimG⟩ := hargs
  obtain ⟨hA, hG⟩ := hacc
  obtain ⟨hwS, hwB, hwA, hwL, hwP, hwV⟩ := hA
  have hwG : WrOK x.g.base (8 * x.g.n) := hG
  have h14 : s.regs.r14 = t.regs.r14 := hsaved.2.2.2.2.1
  have h15 : s.regs.r15 = t.regs.r15 := hsaved.2.2.2.2.2
  have hP32 : x.P ≤ 2 ^ 32 :=
    Nat.le_trans hpt (by rw [hok.1.top]; exact Nat.le_trans hok.1.wf2.top_le hok.1.wf2.cap_le)
  have hlenA : x.img.tapp.slots.length = x.img.tapp.n := hok.2.1.tapp.len
  have hlenL : x.img.tlam.slots.length = x.img.tlam.n := hok.2.1.tlam.len
  have hlenP : x.img.tpi.slots.length = x.img.tpi.n := hok.2.1.tpi.len
  rw [capRehashC2_pre, frame16]
  simp only [StoreCellsAt2, GenCells, TierCells]
  rw [slots_words x.img.tapp hlenA (by have := hz.lg_app; lia),
    slots_words x.img.tlam hlenL (by have := hz.lg_lam; lia),
    slots_words x.img.tpi hlenP (by have := hz.lg_pi; lia), ← h14, ← h15]
  xrun hk
  xcallHe hzw with (⟨x.img.tapp.base, join32 x.img.tapp.slots⟩ : ZeroSide.ZwArgs) (frame := F0)
  case hd => lia
  case hmem =>
    rw [ZeroSide.zwC_pre]
    simp only [Reg64s.get64, memRegion_zero]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    exact zwArgs_hot x.img.tapp _ hlenA hz.lg_app (Nat.le_trans hok.2.1.tapp.lg_le31 (by decide)) hz.al_app hz.wrap_app rfl rfl
  case hacc => exact zwAcc_hot x.img.tapp _ hlenA hz.lg_app hwA
  case hstk => exact stackAt_call hstk16
  case hend => intro _ _ _ hends _; exact hends.elim
  case hret =>
    intro s1 _hres1
    simp only [memRegion_zero]
    xrun hk
    xcallHe hzw with (⟨x.img.tlam.base, join32 x.img.tlam.slots⟩ : ZeroSide.ZwArgs) (frame := F1)
    case hd => lia
    case hmem =>
      rw [ZeroSide.zwC_pre]
      simp only [Reg64s.get64, memRegion_zero]
      xnormt
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs =>
      exact zwArgs_hot x.img.tlam _ hlenL hz.lg_lam (Nat.le_trans hok.2.1.tlam.lg_le31 (by decide)) hz.al_lam hz.wrap_lam rfl rfl
    case hacc => exact zwAcc_hot x.img.tlam _ hlenL hz.lg_lam hwL
    case hstk => exact stackAt_call hstk16
    case hend => intro _ _ _ hends _; exact hends.elim
    case hret =>
      intro s2 _hres2
      simp only [memRegion_zero]
      xrun hk
      xcallHe hzw with (⟨x.img.tpi.base, join32 x.img.tpi.slots⟩ : ZeroSide.ZwArgs) (frame := F2)
      case hd => lia
      case hmem =>
        rw [ZeroSide.zwC_pre]
        simp only [Reg64s.get64, memRegion_zero]
        xnormt
        xent
      case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => rfl
      case hargs =>
        exact zwArgs_hot x.img.tpi _ hlenP hz.lg_pi (Nat.le_trans hok.2.1.tpi.lg_le31 (by decide)) hz.al_pi hz.wrap_pi rfl rfl
      case hacc => exact zwAcc_hot x.img.tpi _ hlenP hz.lg_pi hwP
      case hstk => exact stackAt_call hstk16
      case hend => intro _ _ _ hends _; exact hends.elim
      case hret =>
        intro s3 _hres3
        simp only [memRegion_zero]
        xrun hk
        xcallHe hzw with (⟨x.g.base, x.g.slots⟩ : ZeroSide.ZwArgs) (frame := F3)
        case hd => lia
        case hmem =>
          rw [ZeroSide.zwC_pre]
          simp only [Reg64s.get64, memRegion_zero]
          xnormt
          xent
        case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        case hdf => rfl
        case hargs =>
          exact zwArgs_gen x.g _ hok.2.1.tgen.len hz.lg_gen (Nat.le_trans hok.2.1.tgen.lg_le31 (by decide)) hz.al_gen hz.wrap_gen rfl rfl
        case hacc => exact zwAcc_gen x.g _ hok.2.1.tgen.len hwG
        case hstk => exact stackAt_call hstk16
        case hend => intro _ _ _ hends _; exact hends.elim
        case hret =>
          intro s4 _hres4
          simp only [memRegion_zero, O_PROMO_TOP, O_SCR_BASE]
          xrun hk
          xcut (Cut2.test (clearImg2 x.img) (clearGen x.g) 2)
          case pre =>
            refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hargsC⟩, ?_, ?_, ?_, hP2, htiled⟩,
              scanInv2_two x.sb hok⟩
            · show s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 8#64
              rw [hsp]
            · exact hsaved
            · rfl
            · exact hkept
            · exact ⟨⟨hwS, hwB, hwA, hwL, hwP, hwV⟩, hG⟩
            · show RdOK (s.regs.rsp.toBitVec - 8#64 + 8#64) 8
              have e : s.regs.rsp.toBitVec - 8#64 + 8#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
              have e2 : s.regs.rsp.toBitVec - (s.regs.rsp.toBitVec - BitVec.ofNat 64 16)
                  = BitVec.ofNat 64 16 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
              rw [e]
              refine hstk16.1.within ?_
              rw [e2, BitVec.toNat_ofNat]
              lia
            · show (2#64 : BitVec 64).toNat = 2
              rfl
            · show (BitVec.ofNat 64 x.P).toNat = x.P
              rw [BitVec.toNat_ofNat]
              exact Nat.mod_eq_of_lt (by lia)
            · show (BitVec.ofNat 64 x.sb).toNat = x.sb
              rw [BitVec.toNat_ofNat]
              exact Nat.mod_eq_of_lt hsb64
          case mem =>
            obtain ⟨cA, hcA1, hcA⟩ := two_pow_sixteen hz.lg_app
            obtain ⟨cL, hcL1, hcL⟩ := two_pow_sixteen hz.lg_lam
            obtain ⟨cP, hcP1, hcP⟩ := two_pow_sixteen hz.lg_pi
            have ljA : (join32 x.img.tapp.slots).length = x.img.tapp.n / 2 := by
              rw [length_join32 _ (by rw [hlenA, show x.img.tapp.n = 16 * cA from hcA]; lia), hlenA]
            have ljL : (join32 x.img.tlam.slots).length = x.img.tlam.n / 2 := by
              rw [length_join32 _ (by rw [hlenL, show x.img.tlam.n = 16 * cL from hcL]; lia), hlenL]
            have ljP : (join32 x.img.tpi.slots).length = x.img.tpi.n / 2 := by
              rw [length_join32 _ (by rw [hlenP, show x.img.tpi.n = 16 * cP from hcP]; lia), hlenP]
            simp only [zwC_post_eq] at hm
            rw [ljA, ljL, ljP, hok.2.1.tgen.len] at hm
            refine SepProp.Satisfies.mono ?_ hm
            simp only [cutCells2, StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, TierCells, clearImg2, O_PROMO_TOP, O_SCR_BASE]
            rw [slots_cleared x.img.tapp (by have := hz.lg_app; lia),
              slots_cleared x.img.tlam (by have := hz.lg_lam; lia),
              slots_cleared x.img.tpi (by have := hz.lg_pi; lia), genCells_cleared]
            rw [show s.regs.rsp.toBitVec - 8#64 + 8#64 = s.regs.rsp.toBitVec from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
              show s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
              frame16, clearHot_room, clearHot_room, clearHot_room, show (clearHot x.img.tapp).n = x.img.tapp.n from rfl,
              show (clearHot x.img.tapp).limit = x.img.tapp.limit from rfl, show (clearHot x.img.tapp).near = x.img.tapp.near from rfl,
              show (clearHot x.img.tapp).base = x.img.tapp.base from rfl, show (clearHot x.img.tlam).near = x.img.tlam.near from rfl,
              show (clearHot x.img.tlam).base = x.img.tlam.base from rfl, show (clearHot x.img.tlam).limit = x.img.tlam.limit from rfl,
              show (clearHot x.img.tpi).near = x.img.tpi.near from rfl, show (clearHot x.img.tpi).base = x.img.tpi.base from rfl,
              show (clearHot x.img.tpi).limit = x.img.tpi.limit from rfl,
              show (clearHot x.img.tlam).n = x.img.tlam.n from rfl,
              show (clearHot x.img.tpi).n = x.img.tpi.n from rfl]
            xnormt
            xent
          case meas =>
            exact step_lt_entry hP32

end ConLecheX86.F2.Flush.Rehash
