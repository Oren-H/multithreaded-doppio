import ConLecheX86.F2.FlushCone.Cap16.PromoteLeafHelp
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoMakers
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16.GoLeafArms.Proj109
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.GoLeafArms

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.GoCuts ConLecheX86.F2.Prove.Cap16.GoTable
open_if_ns ConLecheX86.F2.Prove.Cap16

/-! ## Small facts -/

/-- The node at the head of arm 11 is a projection. -/
theorem shape_proj {nd : Node} (h : tagOf nd = 11) : ∃ sn i e, nd = .e (.proj sn i e) := by
  cases nd with
  | e v => cases v <;> simp_all [tagOf]
  | l v => cases v <;> simp_all [tagOf]
  | ls us => simp_all [tagOf]
  | n v => cases v <;> simp_all [tagOf]
  | s x => simp_all [tagOf]
  | bs x => simp_all [tagOf]

/-- Both children of a projection node decode (the node decodes, `WF.decodes_of_node`). -/
theorem kid_proj {st : Store} (hwf : st.WF) {h sn e : Handle} {i : Nat}
    (hn : st.node? h = some (.e (.proj sn i e))) :
    (st.decodeN sn).isSome = true ∧ (st.decodeE e).isSome = true := by
  have hold : st.decodeE h =
      opt2 (fun n x => ConLeche.Expr.proj n i x) (st.decodeN sn) (st.decodeE e) :=
    ConLecheX86.Link.decodeE_view_lt (ConLecheX86.Link.viewE_of_node hn) (hwf.kids_lt hn)
  have hd : (st.decodeE h).isSome = true := hwf.decodes_of_node hn
  rw [hold] at hd
  obtain ⟨⟨nn, hnn⟩, ⟨ee, hee⟩⟩ := GoLeaf.opt2_some hd
  exact ⟨by rw [hnn]; rfl, by rw [hee]; rfl⟩

/-- A 32-bit unit zero-extended: the value `movl c(%r15,%rbx,4)` loads from a unit holding a handle. -/
theorem ofNat32_64 {p : Nat} (hp : p < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 p) = BitVec.ofNat 64 p := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

/-- A points-to cell of 8 bytes, given up as a region. -/
theorem pts_region {P Q : SepProp} {a v : BitVec 64} (h : P ⊢ (a ↦₆₄ v) ∗ Q) : P ⊢ memRegion a 8 ∗ Q :=
  Entails.trans h (sepConj_mono_left (pointsTo64_memRegion a v))

theorem sub8_8 (r : BitVec 64) : r - 8#64 - 8#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem sub16_8' (r : BitVec 64) : r - 16#64 - 8#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem sub16_8 (r : BitVec 64) : r - 16#64 - 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

/-- **A kid below the scratch base**. -/
theorem low_kid' {src st : Store} {sb c : Handle} (hwf : st.WF2) (hwfS : src.WF)
    (hsag : SrcAgree src st sb) (hlo : c < sb) (hnc : (src.node? c).isSome = true) :
    Promoted src st st sb c c := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hnc
  exact Promoted.of_low hwf hlo (GoLeaf.lt_top_of_node hwf.toWF (SrcBelow.node?_below hsag hlo hv))
    (SrcBelow.agree_low hwfS hsag hlo hnc)

/-- **The second kid's cells are the arm's.** The ghost values of the second call differ from `x` in the
makers' store, its image and the tables' image only; the cells read `x.img.limit`, which a call keeps. -/
theorem cells_with {V : Tables2} (x : GoArgs V) (st1 : Store) (img1 : StoreImg2) (vi1 : V.Img) {sus1 : List (BitVec 32)}
    (h : img1.limit = x.img.limit) (B S : BitVec 64) (img : StoreImg2) (vi : V.Img) (r : BitVec 64) :
    ({ x with st := st1, img := img1, vi := vi1, sus := sus1 } : GoArgs V).cells B S img vi r =
      ({ x with sus := sus1 } : GoArgs V).cells B S img vi r := by
  simp only [GoArgs.cells, h]

variable [XHost]

/-- The stack area at any lower pointer given by its number. -/
theorem stackArea_at {lo r r' : BitVec 64} {d : Nat} (h : StackArea lo r) (hd : lo.toNat + d ≤ r.toNat)
    (he : r'.toNat + d = r.toNat) : StackArea lo r' := by
  have e : r' = r - BitVec.ofNat 64 d := by
    apply BitVec.eq_of_toNat_eq; have := r.isLt; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e]; exact h.below hd

set_option maxHeartbeats 4000000 in
theorem r_proj {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n nw : Nat) (L : LoopCuts V) (hmk : Makers V)
    (hkid : (kidBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_kid"))
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V (n + 1) nw L x R ra t).Region ((goBelow V (n + 1)).Outcome 0 x R ra t) (.arm 11) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrd, hlim⟩, hbx, harm⟩ := hpre
  have harm' : ∃ nd, x.src.node? t.regs.rdi.toBitVec.toNat = some nd ∧ tagOf nd = 11 ∧ Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat nd := harm
  obtain ⟨nd, hnd, htag, hwh⟩ := harm'
  obtain ⟨sn, i, e, rfl⟩ := shape_proj htag
  obtain ⟨⟨hok, hvok, hwf, hsb32, hlr, hsok, hsag, hlimsb, hdi32, hsb, htop, -, hfit, hpads, hma0⟩, hlt⟩ := id hargs
  obtain ⟨hsa, hva, harea, hsca⟩ := id hacc
  have hwfS2 : x.src.WF2 := hsok.1
  have hwfS : x.src.WF := hwfS2.toWF
  have hll : x.img.us.length = x.img.limit := len_limit hok
  have hcs : ConLecheX86.Prove.F7.cStackSlack = 331776 := rfl
  have hfit1 := hfit.1
  have hlen : (x.img.us ++ x.sus).length = x.src.cap := Moved.joined_len hsok hma0
  have htc := hwfS2.top_le
  have h8v : (8 : BitVec 64).toNat = 8 := rfl
  have hbx32 : s.regs.rbx.toBitVec.toNat < 2 ^ 32 := by rw [hbx]; exact hdi32
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hs8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec := hsp.symm
  have h16 : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hs16N : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 16 := by
    rw [h16]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hstk0 : StackAt 0 (s.regs.rsp.toBitVec - 8) := by
    rw [h16]
    exact (harea.below (n := 16) (by lia)).guard (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have harea16 : StackArea x.lo (s.regs.rsp.toBitVec - 8) := by rw [h16]; exact harea.below (by lia)
  have hSAs : StackArea x.lo s.regs.rsp.toBitVec := by rw [hsp]; exact harea.below (n := 8) (by lia)
  obtain ⟨hsr2, hsw2⟩ := hSAs.guard (slack := 16) (by lia)
  have hs8N' : (s.regs.rsp.toBitVec - 8).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, h8v]; lia
  have hs16N' : (s.regs.rsp.toBitVec - 8 - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia
  have hfw : u64At (x.img.us ++ x.sus) (t.regs.rdi.toBitVec.toNat + 2) = pack sn e :=
    (Moved.fields_of_src hsok hnd hwh hll (Nat.le_trans hlimsb hsb)).1
  have hfw3 : u64At (x.img.us ++ x.sus) (t.regs.rdi.toBitVec.toNat + 6) = BitVec.ofNat 64 i :=
    (Moved.fields_of_src hsok hnd hwh hll (Nat.le_trans hlimsb hsb)).2
  have hi64 : i < 2 ^ 64 := by
    have := fits_of_node hwfS hnd
    simpa [Node.fits] using this
  have hsnl : sn < t.regs.rdi.toBitVec.toNat := hwfS.kids_lt hnd sn (by simp [Node.kids])
  have hel : e < t.regs.rdi.toBitVec.toNat := hwfS.kids_lt hnd e (by simp [Node.kids])
  have hsn32 : sn < 2 ^ 32 := Nat.lt_trans hsnl hdi32
  have he32 : e < 2 ^ 32 := Nat.lt_trans hel hdi32
  have hsntop : sn < x.src.top := Nat.lt_trans hsnl htop
  have hetop : e < x.src.top := Nat.lt_trans hel htop
  have hsnn : sn < n := Nat.lt_of_lt_of_le hsnl (Nat.lt_succ_iff.mp hlt)
  have hen : e < n := Nat.lt_of_lt_of_le hel (Nat.lt_succ_iff.mp hlt)
  have hsp8 : t.regs.rdi.toBitVec.toNat + 8 ≤ x.src.top := (span_of_node2 hwfS2 hnd).2
  obtain ⟨hsnv, hev⟩ : (x.img.us ++ x.sus).getD (t.regs.rdi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 sn ∧
      (x.img.us ++ x.sus).getD (t.regs.rdi.toBitVec.toNat + 2 + 1) 0#32 = BitVec.ofNat 32 e :=
    u64At_pack hfw hsn32 he32
  have hsnv' : (x.img.us ++ x.sus).getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 sn := by
    rw [hbx]; exact hsnv
  have hev' : (x.img.us ++ x.sus).getD (s.regs.rbx.toBitVec.toNat + 3) 0#32 = BitVec.ofNat 32 e := by
    rw [hbx]; exact hev
  have hfw3' : u64At (x.img.us ++ x.sus) (s.regs.rbx.toBitVec.toNat + 6) = BitVec.ofNat 64 i := by
    rw [hbx]; exact hfw3
  have hw8 : s.regs.rbx.toBitVec.toNat + 8 ≤ (x.img.us ++ x.sus).length := by rw [hlen, hbx]; lia
  have hge2 : x.img.us.length ≤ s.regs.rbx.toBitVec.toNat + 2 := by rw [hll, hbx]; lia
  have hB : RdOK s.regs.r15.toBitVec (4 * (x.img.us ++ x.sus).length) := by
    rw [h15]; exact joinAcc hok hsa hsca
  obtain ⟨hdsn, hde⟩ := kid_proj hwfS hnd
  have hnsn : (x.src.node? sn).isSome = true :=
    node_isSome (ConLecheX86.Link.isSome_nodes_of_decodeN hdsn)
  have hne : (x.src.node? e).isSome = true :=
    node_isSome (ConLecheX86.Link.isSome_nodes_of_decodeE hde)
  have hsnN : (BitVec.ofNat 64 sn).toNat = sn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hsn32 (by decide))]
  have heN : (BitVec.ofNat 64 e).toNat = e := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans he32 (by decide))]
  simp only [BodyMem]
  rw [cells_join x _ _ _ _ _ hll]
  simp only [StoreRest, GoEntry.StoreRest]
  rw [hs8, area_split h8, ← h14, ← h15]
  xrun hk
  rw [hsnv', ofNat32_64 hsn32]
  xcallHe hkid with x (frame := F1)
  case hd => first | decide | lia
  case hmem =>
    rw [← arena_join hll]
    simp only [kidBelow, kidC, goC, GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => exact hdf
  case hargs =>
    simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hok, hvok, hwf, hsb32, hlr, hsok, hsag, hlimsb, ?_, fun _ => ?_, ?_, hpads, hma0⟩, ?_⟩
    · rw [hsnN]; exact hsn32
    · rw [hsnN]; exact ⟨hsntop, hnsn⟩
    · exact ⟨hfit1, by simp only [needKid]; lia⟩
    · rw [hsnN]; exact hsnn
  case hacc =>
    show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∧ V.acc s.regs.r14.toBitVec x.vi ∧
      StackArea x.lo (s.regs.rsp.toBitVec - 8) ∧ ScratchAcc s.regs.r15.toBitVec x.img.limit x.sus
    rw [h15, h14]
    exact ⟨hsa, hva, harea16, hsca⟩
  case hstk => exact hstk0
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
      drop_to (by xent) hm'⟩))
  case hret =>
    intro s1 _
    simp only [kidBelow, kidC]
    refine Moved.wpS_open4 (fun st1 img1 vi1 sus1 hφ => ?_)
    obtain ⟨hpw, hok1, hvok1, hva1, hgr1, hlr1, hsok1, hsag1, hdecl1, hnw1, hcz1, hpz1, hma1, hke1⟩ := hφ
    change PromotedW x.src x.st st1 x.sb (BitVec.ofNat 64 sn).toNat s1.regs.rax.toBitVec.toNat at hpw
    rw [hsnN] at hpw
    have hL1 : img1.limit = x.img.limit := Moved.kid_limit hok hok1 hpw
    have hke1' : Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat x.sus sus1 := Moved.keep_kid hwfS2 hke1 hsnN (by assumption) (by rw [hnd]; rfl) (by assumption)
    have hsl1 : sus1.length = x.sus.length := hma1.len.trans hma0.len.symm
    change V.acc s.regs.r14.toBitVec vi1 at hva1
    change NwZero x.st st1 img1 at hnw1
    change ConLecheX86.F2.Flush.Promote.CacheZero2 st1 img1.us x.st.top at hcz1
    have hk1 : Promoted x.src x.st st1 x.sb sn s1.regs.rax.toBitVec.toNat :=
      GoLeaf.PromotedW.lift hpw (fun hlo => low_kid' hwf hwfS hsag hlo hnsn)
    have hwf1 : st1.WF2 := hk1.wf
    have hlimeq : img1.limit = x.img.limit := limit_ext hok hok1 hk1.ext
    have hlim1 : img1.limit ≤ x.sb := by rw [hlimeq]; exact hlimsb
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
      StoreAcc2.of_grow (by rw [h15, h14]; exact hsa) hgr1
    have hlen1 : img1.us.length = x.img.us.length := hgr1.len
    have hll1 : img1.us.length = x.img.limit := hlen1.trans hll
    have hjl1 : (img1.us ++ sus1).length = (x.img.us ++ x.sus).length := by
      rw [List.length_append, List.length_append, hlen1, hsl1]
    have hB1 : RdOK s.regs.r15.toBitVec (4 * (img1.us ++ sus1).length) := by rw [hjl1]; exact hB
    have hw8b : s.regs.rbx.toBitVec.toNat + 8 ≤ (img1.us ++ sus1).length := by rw [hjl1]; exact hw8
    have hev1 : (img1.us ++ sus1).getD (s.regs.rbx.toBitVec.toNat + 3) 0#32 = BitVec.ofNat 32 e :=
      (Moved.getD_keep hll hlen1 hke1' (Nat.le_trans hlimsb hsb) (by rw [hbx]; exact Nat.le_add_right _ _)).trans hev'
    rw [cells_join ({ x with sus := sus1 } : GoArgs V) _ _ img1 vi1 _ hll1]
    simp only [StoreRest, GoEntry.StoreRest, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    rw [area_split (lo := x.lo) (r := s.regs.rsp.toBitVec - 8) (by lia),
      area_split (lo := x.lo) (r := s.regs.rsp.toBitVec - 8 - 8#64) (by lia)]
    xrun hk
    rw [hev1, ofNat32_64 he32]
    xcallHe hkid with ({ x with st := st1, img := img1, vi := vi1, sus := sus1 } : GoArgs V) (frame := F2)
    case hd => first | decide | lia
    case hmem =>
      rw [← arena_join (len_limit hok1)]
      simp only [kidBelow, kidC, goC, GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      (try rw [sub16_8])
      xent
    case hal =>
      xnormt
      (try simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v])
      lia
    case hdf => first | exact hdf | rfl | (xnormt; first | exact hdf | rfl)
    case hargs =>
      simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hok1, hvok1, hwf1, hsb32, hlr1, hsok1, hsag1, hlim1, ?_, fun _ => ?_, ?_, hpz1, by rw [hL1]; exact hma1⟩, ?_⟩
      · rw [heN]; exact he32
      · rw [heN]; exact ⟨hetop, hne⟩
      · refine ⟨hfit1, ?_⟩
        simp only [needKid, Nat.add_zero, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia
      · rw [heN]; exact hen
    case hacc =>
      have hsc1 : ScratchAcc s.regs.r15.toBitVec img1.limit sus1 := by unfold ScratchAcc; rw [hlimeq, h15, hsl1]; exact hsca
      simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hsa1, hva1, stackArea_at hSAs (d := 24) (by lia)
        (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia), hsc1⟩
    case hstk =>
      (try simp only [Reg64s.get64])
      exact (stackArea_at hSAs (d := 24) (by lia)
        (by (try simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]); lia)).guard (slack := 0)
        (by (try simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]); lia)
    case hend =>
      intro ra' a' s'' hends hm'
      have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
        ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      refine Runs.done (Or.inl (Or.inr ⟨hg, ?_⟩))
      repeat (replace hm' := any_absorb hm')
      exact hm'
    case hret =>
      intro s2 _
      simp only [kidBelow, kidC]
      refine Moved.wpS_open4 (fun st2 img2 vi2 sus2 hφ2 => ?_)
      obtain ⟨hpw2, hok2, hvok2, hva2, hgr2, hlr2, hsok2, hsag2, hdecl2, hnw2, hcz2, hpz2, hma2, hke2⟩ := hφ2
      change PromotedW x.src st1 st2 x.sb (BitVec.ofNat 64 e).toNat s2.regs.rax.toBitVec.toNat at hpw2
      rw [heN] at hpw2
      have hL2 : img2.limit = x.img.limit := (Moved.kid_limit hok1 hok2 hpw2).trans hL1
      have hma2 : Moved.Marks x.src st2 img1.limit x.sb x.old sus2 := hma2
      rw [hL1] at hma2
      change Moved.KeepFrom img1.limit _ sus1 sus2 at hke2
      rw [hL1] at hke2
      have hke2' : Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat x.sus sus2 := hke1'.trans (Moved.keep_kid hwfS2 hke2 heN (by assumption) (by rw [hnd]; rfl) (by assumption))
      have hsl2 : sus2.length = x.sus.length := hma2.len.trans hma0.len.symm
      change V.acc s.regs.r14.toBitVec vi2 at hva2
      change Grow2 img1 img2 at hgr2
      change LitResOK st2 x.lr at hlr2
      change ScratchOK x.src img2.us x.old at hsok2
      change SrcAgree x.src st2 x.sb at hsag2
      change st2.decl = st1.decl at hdecl2
      change NwZero st1 st2 img2 at hnw2
      change ConLecheX86.F2.Flush.Promote.CacheZero2 st2 img2.us st1.top at hcz2
      have hk2 : Promoted x.src st1 st2 x.sb e s2.regs.rax.toBitVec.toNat :=
        GoLeaf.PromotedW.lift hpw2 (fun hlo => low_kid' hwf1 hwfS hsag1 hlo hne)
      have hlimeq2 : img2.limit = x.img.limit := (limit_ext hok1 hok2 hk2.ext).trans hlimeq
      have hlim2 : img2.limit ≤ x.sb := by rw [hlimeq2]; exact hlimsb
      have hdecl2' : st2.decl = x.st.decl := hdecl2.trans hdecl1
      have hnw2' : NwZero x.st st2 img2 := nwZero_trans hwf1.toWF hok1 hgr2 hk2.ext hnw1 hnw2
      have hcz2' : ConLecheX86.F2.Flush.Promote.CacheZero2 st2 img2.us x.st.top :=
        cz_trans hwf1.toWF hok1 hgr2 hk2.wf.toWF hk2.keeps hcz1 hcz2
      have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img2 := StoreAcc2.of_grow hsa1 hgr2
      have hlen2 : img2.us.length = x.img.us.length := hgr2.len.trans hlen1
      have hll2 : img2.us.length = x.img.limit := hlen2.trans hll
      have hjl2 : (img2.us ++ sus2).length = (x.img.us ++ x.sus).length := by
        rw [List.length_append, List.length_append, hlen2, hsl2]
      have hB2 : RdOK s.regs.r15.toBitVec (4 * (img2.us ++ sus2).length) := by rw [hjl2]; exact hB
      have hw8c : s.regs.rbx.toBitVec.toNat + 8 ≤ (img2.us ++ sus2).length := by rw [hjl2]; exact hw8
      have hw3' : u64At (img2.us ++ sus2) (s.regs.rbx.toBitVec.toNat + 6) = BitVec.ofNat 64 i :=
        (Moved.u64_keep hll hlen2 hke2' (Nat.le_trans hlimsb hsb) (by rw [hbx]; exact Nat.le_add_right _ _)).trans hfw3'
      obtain ⟨nn, hnn⟩ := GoLeaf.some_of_isSome hdsn
      have hnn2 : (st2.decodeN s1.regs.rax.toBitVec.toNat).isSome = true := by
        rw [GoLeaf.pdecodeN_ext hk1 hk2.ext hnn]; rfl
      have hee2 : (st2.decodeE s2.regs.rax.toBitVec.toNat).isSome = true := by
        rw [hk2.agree.1]; exact hde
      first
        | rw [cells_with x st1 img1 vi1 hlimeq]
        | simp only [cells_with x st1 img1 vi1 hlimeq]
      rw [cells_join ({ x with sus := sus2 } : GoArgs V) _ _ img2 vi2 _ hll2]
      simp only [StoreRest, GoEntry.StoreRest, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      xrun hk
      rw [hw3']
      xcallHe hmk.proj with (⟨st2, img2, vi2⟩ : MkArgs2 V) (frame := F3)
      case hd => first | decide | lia
      case hmem =>
        rw [← arena_join hll2]
        simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, StoreCells2, callEntry, MachineData.noMem,
          Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero, SepProp.emp_sepConj]
        refine pts_region (v := s1.regs.rax.toBitVec) ?_
        xent
      case hal =>
        first
          | (show s.regs.rsp.toBitVec.toNat % 16 = 0; lia)
          | (xnormt
             (try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v])
             lia)
      case hdf => first | rfl | exact hdf | (xnormt; first | rfl | exact hdf)
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        refine ⟨hok2, hvok2, hmk.decl _ _ _ hvok2, ?_, ?_⟩
        · first | exact hnn2 | (xnormt; exact hnn2)
        · first | exact hee2 | (xnormt; exact hee2)
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        exact ⟨hsa2, hva2, trivial⟩
      case hstk =>
        first
          | exact hstk0
          | exact (stackArea_at hSAs (d := 8) (by lia)
              (by (try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]); lia)).guard
              (slack := 0) (by (try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]); lia)
      case hend =>
        intro ra' a' s' hends hm'
        obtain ⟨hga, -, h14', h15', hdf', hk'⟩ := hends
        have hg : ConLecheX86.Prove.Exit.GiveUpAt t a' s' :=
          ⟨by rw [hga]; exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
            ConLecheX86.Prove.Exit.kept_trans hkept hk'⟩
        exact Runs.done (Or.inl (Or.inr ⟨hg, drop_to (by xent) hm'⟩))
      case hret =>
        intro s3 _
        simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2]
        refine wpS_open3 (fun st3 img3 vi3 hφ => ?_)
        obtain ⟨hmk3, hok3, hvok3, hva3, hgr3, hfr3, hpk3⟩ := hφ
        change st2.mkProj2 s1.regs.rax.toBitVec.toNat (BitVec.ofNat 64 i).toNat
          s2.regs.rax.toBitVec.toNat = some (s3.regs.rax.toBitVec.toNat, st3) at hmk3
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64] at hmk3
        change V.acc s.regs.r14.toBitVec vi3 at hva3
        rw [h14] at hva3
        have hP : Promoted x.src x.st st3 x.sb t.regs.rdi.toBitVec.toNat s3.regs.rax.toBitVec.toNat :=
          GoLeaf.arm_proj hwfS hnd hsb hk1 hk2 hmk3
        have hlr3 : LitResOK st3 x.lr := litRes_intern (v := .e (.proj _ i _)) hmk3 hlr2
        have hrax : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := promoted_lt32 hP
        simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero, SepProp.emp_sepConj]
        xrun hk
        xcut GoCut.out
        · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hrd, hlim⟩, ?_, ?_⟩
          all_goals first
            | assumption | rfl | exact hkept | (xnormt; first | assumption | rfl | exact hkept) | lia
        · refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
            (goDone_intro ⟨hP, hok3, hvok3, hva3, grow_trans' (grow_trans' hgr1 hgr2) hgr3, hlr3,
              (done4 (v' := .e (.proj _ i _)) hmk3 hok2.wf hok2 hgr3
                (fun _ => hfr3 2 (List.mem_singleton.mpr rfl)) hsok2 hsag2 hlim2 hdecl2' hnw2' hcz2'
                (fun ⟨_, _, hv⟩ => by cases hv) hpz2 hpk3 hma2 hke2')⟩)))) ?_
          have hm2 := Satisfies.mono (pts_region (a := s.regs.rsp.toBitVec - 16#64)
            (v := s1.regs.rax.toBitVec) (by xent)) hm
          simp only [GoArgs.cells, StoreCells2]
          rw [← h14, ← h15, ← hsp, area_split (lo := x.lo) (r := s.regs.rsp.toBitVec) h8,
            area_split (lo := x.lo) (r := s.regs.rsp.toBitVec - 8#64)
              (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
            sub8_8, area_split (lo := x.lo) (r := s.regs.rsp.toBitVec - 16#64)
              (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia), sub16_8']
          xsep hm2
        all_goals first | decide | lia | (simp only [GoCut.meas]; lia)

end ConLecheX86.F2.Prove.Cap16.GoLeafArms.Proj109
