import ConLecheX86.F2.Prove.Store.MkLetCuts2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkLet
open_if_ns ConLecheX86.Prove.Store.MkLet ConLecheX86.Prove.Store ConLecheX86.Prove

open ConLecheX86.F2.Prove.Store.BehindLet (placeL)

variable [XHost]

omit [XHost] in
/-- `movzbl` of a unit's low byte. -/
theorem tag32 (u : BitVec 32) : (BitVec.setWidth 32 (BitVec.setWidth 8 u)).toNat = u.toNat % 256 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; omega

omit [XHost] in
/-- `testl $1, %ecx`: the low bit. -/
theorem odd_bit {r : BitVec 64} : BitVec.setWidth 32 r &&& 1#32 = 0#32 ↔ r.toNat % 2 = 0 := by
  have h : (BitVec.setWidth 32 r &&& 1#32).toNat = r.toNat % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth]
    show r.toNat % 2 ^ 32 &&& 1 = _
    rw [Nat.and_one_is_mod]; omega
  constructor
  · intro h0; rw [h0] at h; simpa using h.symm
  · intro h0; apply BitVec.eq_of_toNat_eq; rw [h, h0]; rfl

omit [XHost] in
/-- A node of three units, by its tag. -/
theorem units_small {n : Node} (h : n.small = true) : n.units = 3 := by unfold Node.units; rw [h]; rfl

omit [XHost] in
/-- A let has eight units. -/
theorem units_let {n : Node} (h : n.isLet = true) : n.units = 8 := by
  unfold Node.isLet at h
  split at h
  · rfl
  · cases h

omit [XHost] in
/-- The tag of a let. -/
theorem tag_let {n : Node} (h : n.isLet = true) : tagOf n = 8 := by
  unfold Node.isLet at h
  split at h
  · rfl
  · cases h

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (mkLetC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨⟨hok, hg, hp⟩, hdt, hdv, hdb, hdi, hsi, hdx⟩, hacc, hrs⟩ := hpre
  obtain ⟨⟨hS, hB, hA, hL, hP⟩, hG⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [mkLetC_pre]
  simp only [StoreCells2, GenCells]
  rw [← h14, ← h15]
  obtain ⟨htw, ht32⟩ := kid_bound hok (ConLecheX86.Link.isSome_nodes_of_decodeE hdt)
  obtain ⟨hvw, hv32⟩ := kid_bound hok (ConLecheX86.Link.isSome_nodes_of_decodeE hdv)
  obtain ⟨hbw, hb32⟩ := kid_bound hok (ConLecheX86.Link.isSome_nodes_of_decodeE hdb)
  obtain ⟨hk1, -⟩ := let_keys hdi hsi hdx ht32 hv32 hb32
  obtain ⟨n, hy⟩ := young_live hdt hdv hdb
  have hyl : x.y < x.img.us.length := by unfold Args.y; omega
  have hy32 : x.y < 2 ^ 32 := by unfold Args.y; omega
  xstep 9
  have hM := max3_reg hdi hsi hdx ht32 hv32 hb32
  generalize BitVec.setWidth 64 (if (if (BitVec.setWidth 32 s.regs.rdi.toBitVec).ult (BitVec.setWidth 32 s.regs.rsi.toBitVec) = true
      then BitVec.setWidth 32 s.regs.rsi.toBitVec else BitVec.setWidth 32 s.regs.rdi.toBitVec).ult
        (BitVec.setWidth 32 s.regs.rdx.toBitVec) = true then BitVec.setWidth 32 s.regs.rdx.toBitVec
      else if (BitVec.setWidth 32 s.regs.rdi.toBitVec).ult (BitVec.setWidth 32 s.regs.rsi.toBitVec) = true
        then BitVec.setWidth 32 s.regs.rsi.toBitVec else BitVec.setWidth 32 s.regs.rdi.toBitVec) = M at hM ⊢
  have hM' : M.toNat = x.y := hM
  have hMl : M.toNat < x.img.us.length := by rw [hM']; exact hyl
  generalize s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec = K at hk1 ⊢
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hy
  have htag := hok.arena.tag_byte hent
  rw [hev, ← hM] at htag
  have hspan := (hok.wf2.span _ _ hent).2
  rw [hev] at hspan
  have htl := hok.wf2.top_le
  have hcl := hok.wf2.cap_le
  have hlen := hok.arena.len
  have htop := hok.top
  simp only [Handle] at hspan
  have hspan' : x.y + n.units ≤ x.st.top := hspan
  have hM3 : (M + 3#64).toNat = x.y + 3 := by rw [BitVec.toNat_add, hM']; simp only [BitVec.toNat_ofNat]; omega
  have hM8 : (M + 8#64).toNat = x.y + 8 := by rw [BitVec.toNat_add, hM']; simp only [BitVec.toNat_ofNat]; omega
  have hkeep : ∀ s' : MachineData, s'.regs.rsp = s.regs.rsp → s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp →
      s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
      s'.df = false → Kept t s' → s'.regs.rdi = s.regs.rdi → s'.regs.rsi = s.regs.rsi → s'.regs.rdx = s.regs.rdx →
      s'.regs.r8.toBitVec = K → KeepRegs x t s' := by
    intro s' e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
    refine ⟨e1.trans hsp, ⟨e2.trans hbx, e3.trans hbp, e4.trans h12, e5.trans h13, e6.trans h14, e7.trans h15⟩, e8, e9,
      by rw [e10]; exact hdi, by rw [e11]; exact hsi, by rw [e12]; exact hdx, e13.trans hk1, ?_, by rw [e1]; exact hrs⟩
    show StoreAcc2 s'.regs.r15.toBitVec s'.regs.r14.toBitVec x.img ∧ GenAcc x.g
    rw [e6, e7]; exact ⟨⟨hS, hB, hA, hL, hP⟩, hG⟩
  have hsm : ¬ (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD M.toNat 0#32)) - 5#32) = true → n.small = true := by
    intro h
    rw [Behind.tag_range] at h
    exact Behind.small_of_tag (by rw [← htag]; simpa using h)
  xrun hk
  ·
    have h8 : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD M.toNat 0#32)) == 8#32) = false := by assumption
    have h5 : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD M.toNat 0#32)) - 5#32) = true := by assumption
    have hno : ¬ (n.small = true ∨ n.isLet = true) := by
      rintro (h | h)
      · have h1 := Behind.tag_of_small h
        rw [← htag] at h1
        rw [Behind.tag_range] at h5
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h5
        exact h5 h1
      · have h1 : tagOf n = 8 := tag_let h
        rw [h1] at htag
        have : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD M.toNat 0#32)) = 8#32 := by
          apply BitVec.eq_of_toNat_eq; rw [tag32]; exact htag
        rw [this] at h8; simp at h8
    xcut .tab
    · exact ⟨hkeep _ rfl rfl rfl rfl rfl rfl rfl hdf hkept rfl rfl rfl rfl, BehindLet.miss_kind hy hno⟩
    · rw [h14, h15] at hm
      simp only [StoreCells2, GenCells]
      xsep hm
  ·
    have h5 : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD M.toNat 0#32)) - 5#32) = false := by assumption
    have hs := hsm (by rw [h5]; simp)
    have he : BitVec.setWidth 32 (M + 3#64) &&& 1#32 = 0#32 := by assumption
    rw [odd_bit, hM3] at he
    have hu := units_small hs
    xcut (.chk n)
    · refine ⟨hkeep _ rfl rfl rfl rfl rfl rfl rfl hdf hkept rfl rfl rfl rfl, ⟨hy, Or.inl hs⟩, ?_, ?_⟩
      · show (M + 3#64).toNat = _
        rw [hM3]; unfold placeL; rw [hu]; omega
      · rw [hu]; omega
    · rw [h14, h15] at hm
      simp only [StoreCells2, GenCells]
      xsep hm
  ·
    have h5 : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD M.toNat 0#32)) - 5#32) = false := by assumption
    have hs := hsm (by rw [h5]; simp)
    have hu := units_small hs
    have ht : M + 3#64 = BitVec.ofNat 64 x.img.top := by assumption
    have ht' : x.y + 3 = x.st.top := by
      have := congrArg BitVec.toNat ht
      rw [hM3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      omega
    xcut (.new n)
    · refine ⟨hkeep _ rfl rfl rfl rfl rfl rfl rfl hdf hkept rfl rfl rfl rfl, ⟨hy, Or.inl hs⟩, ?_⟩
      unfold placeL; rw [hu]; omega
    · rw [h14, h15] at hm
      simp only [StoreCells2, GenCells]
      xsep hm
  ·
    have h5 : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD M.toNat 0#32)) - 5#32) = false := by assumption
    have hs := hsm (by rw [h5]; simp)
    have hu := units_small hs
    have ho : (BitVec.setWidth 32 (M + 3#64) &&& 1#32 == 0#32) = false := by assumption
    have ho' : (x.y + 3) % 2 = 1 := by
      have : ¬ (M + 3#64).toNat % 2 = 0 := fun h => by rw [odd_bit.mpr h] at ho; simp at ho
      rw [hM3] at this; omega
    have hne : (M + 3#64 == BitVec.ofNat 64 x.img.top) = false := by assumption
    have hlt : x.y + 3 < x.st.top := by
      rw [hu] at hspan'
      refine Nat.lt_of_le_of_ne hspan' fun h => ?_
      have : M + 3#64 = BitVec.ofNat 64 x.img.top := BitVec.eq_of_toNat_eq (by
        rw [hM3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
      rw [this] at hne; simp at hne
    have hi : (M + 3#64).toNat < x.img.us.length := by rw [hM3]; omega
    xrun hk
    ·
      have hz : (x.img.us.getD (M + 3#64).toNat 0#32 == 0#32) = false := by assumption
      rw [hM3] at hz
      xcut .tab
      · refine ⟨hkeep _ rfl rfl rfl rfl rfl rfl rfl hdf hkept rfl rfl rfl rfl,
          BehindLet.miss_odd hok.wf2 hok.behind hy (Or.inl hs) (by rw [hu]; exact ho') (by rw [hu]; exact hlt) ?_⟩
        rw [hu]
        intro h
        have h' : x.img.us.getD (x.y + 3) 0#32 = 0#32 := h
        rw [h'] at hz; simp at hz
      · rw [h14, h15] at hm
        simp only [StoreCells2, GenCells]
        xsep hm
    ·
      have hz : x.img.us.getD (M + 3#64).toNat 0#32 = 0#32 := by assumption
      rw [hM3] at hz
      xcut (.chk n)
      · refine ⟨hkeep _ rfl rfl rfl rfl rfl rfl rfl hdf hkept rfl rfl rfl rfl, ⟨hy, Or.inl hs⟩, ?_, ?_⟩
        · show (M + 4#64).toNat = _
          rw [BitVec.toNat_add, hM']; unfold placeL; rw [hu]; simp only [BitVec.toNat_ofNat]; omega
        · intro _; rw [hu]; exact hz
      · rw [h14, h15] at hm
        simp only [StoreCells2, GenCells]
        xsep hm
  ·
    have h8 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD M.toNat 0#32)) = 8#32 := by assumption
    have h8' : tagOf n = 8 := by
      have h := congrArg BitVec.toNat h8
      rw [tag32] at h
      exact htag.symm.trans h
    obtain ⟨a, b, c, hn⟩ := BehindLet.let_of_tag h8'
    have hl : n.isLet = true := by rw [hn]; rfl
    have hu := units_let hl
    have hev2 : x.y % 2 = 0 := hok.wf2.parity _ ent hent (by rw [hev, hn]; rfl)
    xcut (.chk n)
    · refine ⟨hkeep _ rfl rfl rfl rfl rfl rfl rfl hdf hkept rfl rfl rfl rfl, ⟨hy, Or.inr hl⟩, ?_, ?_⟩
      · show (M + 8#64).toNat = _
        rw [hM8]; unfold placeL; rw [hu]; omega
      · rw [hu]; omega
    · rw [h14, h15] at hm
      simp only [StoreCells2, GenCells]
      xsep hm

attribute [local irreducible] ConLecheX86.Prove.Store.u64At in
set_option maxHeartbeats 8000000 in
theorem r_chk {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (n : Node) (hok : StoreImgOK2 x.st x.img) (hg : GenOKx x.st x.g)
    (hp : PayloadOK2 x.st x.img.us)
    (ht32 : x.ty < 2 ^ 32) (hv32 : x.v < 2 ^ 32) (hb32 : x.b < 2 ^ 32) :
    (cuts x R ra t).Region (mkLetC.Outcome 0 x R ra t) (.chk n) := by
  xenter hk
  obtain ⟨hkr, hyo, hcx, hodd⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hacc, hrs⟩ := id hkr
  obtain ⟨⟨hS, hB, hA, hL, hP⟩, hG⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hy, hki⟩ := id hyo
  simp only [StoreCells2, GenCells]
  rw [← h14, ← h15]
  have htop := hok.top
  have htl := hok.wf2.top_le
  have hcl := hok.wf2.cap_le
  have hlen := hok.arena.len
  have hT : (BitVec.ofNat 64 x.img.top).toNat = x.st.top := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact htop
  have hdx3 : s.regs.rdx.toBitVec = genW3 x.node := (let_keys hdi hsi hdx ht32 hv32 hb32).2
  xstep 3
  ·
    have hge : s.regs.rcx.toBitVec.ult (BitVec.ofNat 64 x.img.top) = false := by assumption
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hT, hcx] at hge
    xrun hk
    xcut (.new n)
    · exact ⟨hkr, hyo, Nat.le_of_not_lt hge⟩
    · rw [h14, h15] at hm
      simp only [StoreCells2, GenCells]
      xsep hm
  · have hlt : s.regs.rcx.toBitVec.ult (BitVec.ofNat 64 x.img.top) = true := by assumption
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, hT, hcx] at hlt
    have hi : s.regs.rcx.toBitVec.toNat < x.img.us.length := by rw [hcx]; omega
    have htagN : (BitVec.setWidth 8 (x.img.us.getD s.regs.rcx.toBitVec.toNat 0#32) == 8#8) = false → x.NotBehind := by
      intro h8
      rw [hcx] at h8
      refine BehindLet.miss_words hok.arena hp hy (Or.inl fun h => ?_)
      have h' : BitVec.setWidth 8 (x.img.us.getD (placeL x.y n) 0#32) = 8#8 := (tag8_iff (n := 8) (by decide)).mpr h
      rw [h'] at h8; simp at h8
    have h8rd : BitVec.setWidth 8 (x.img.us.getD s.regs.rcx.toBitVec.toNat 0#32) = 8#8 →
        s.regs.rcx.toBitVec.toNat + 8 ≤ x.img.us.length := by
      intro h8
      rw [hcx] at h8 ⊢
      obtain ⟨a, b, c, hw⟩ := BehindLet.let_at hok.arena hok.behind hy hki hlt hodd ((tag8_iff (n := 8) (by decide)).mp h8)
      obtain ⟨ew, hew, hwv⟩ := node?_eq_some hw
      have h1 := (hok.wf2.span _ _ hew).2
      rw [hwv] at h1
      have h2 : (Node.e (.letE a b c)).units = 8 := rfl
      rw [h2] at h1
      simp only [Handle] at h1
      have h3 : placeL x.y n + 8 ≤ x.st.top := h1
      omega
    xrun hk
    ·
      have h8 : (BitVec.setWidth 8 (x.img.us.getD s.regs.rcx.toBitVec.toNat 0#32) == 8#8) = false := by assumption
      xcut .tab
      · exact ⟨hkr, htagN h8⟩
      · rw [h14, h15] at hm
        simp only [StoreCells2, GenCells]
        xsep hm
    ·
      have h8 : BitVec.setWidth 8 (x.img.us.getD s.regs.rcx.toBitVec.toNat 0#32) = 8#8 := by assumption
      have hrd := h8rd h8
      have htg : (x.img.us.getD (placeL x.y n) 0#32).toNat % 256 = 8 := by rw [← hcx]; exact (tag8_iff (n := 8) (by decide)).mp h8
      xrun hk
      ·
        have hw1 : (u64At x.img.us (s.regs.rcx.toBitVec.toNat + 2) == s.regs.r8.toBitVec) = false := by assumption
        rw [hcx, hr8] at hw1
        have hne : u64At x.img.us (placeL x.y n + 2) ≠ genW1 x.node := fun h => by rw [h] at hw1; simp at hw1
        xcut .tab
        · exact ⟨hkr, BehindLet.miss_words hok.arena hp hy (Or.inr (Or.inl hne))⟩
        · rw [h14, h15] at hm
          simp only [StoreCells2, GenCells]
          xsep hm
      ·
        have hw3 : (u64At x.img.us (s.regs.rcx.toBitVec.toNat + 6) == s.regs.rdx.toBitVec) = false := by assumption
        rw [hcx, hdx3] at hw3
        have hne : u64At x.img.us (placeL x.y n + 6) ≠ genW3 x.node := fun h => by rw [h] at hw3; simp at hw3
        xcut .tab
        · exact ⟨hkr, BehindLet.miss_words hok.arena hp hy (Or.inr (Or.inr hne))⟩
        · rw [h14, h15] at hm
          simp only [StoreCells2, GenCells]
          xsep hm
      ·
        have hw1 : u64At x.img.us (s.regs.rcx.toBitVec.toNat + 2) = s.regs.r8.toBitVec := by assumption
        have hw3 : u64At x.img.us (s.regs.rcx.toBitVec.toNat + 6) = s.regs.rdx.toBitVec := by assumption
        rw [hcx, hr8] at hw1
        rw [hcx, hdx3] at hw3
        have hv := BehindLet.hit hok.wf2 hok.arena hp hok.behind hy hki ⟨ht32, hv32, hb32⟩ hlt hodd htg hw1 hw3
        have hval : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = placeL x.y n := by
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hcx]; omega
        have hlt' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat < x.img.top := by rw [hval]; omega
        xend
        refine mk_ret x.st x.img x.g (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
          ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ⟨?_, hok, hg, hp, Grow2.refl _, rfl, rfl, ?_, ?_⟩ ?_
        · show x.st.intern2 x.node = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat, x.st)
          rw [hval]; exact intern2_hit hok.wf hv
        · intro w _ hle
          exact absurd hle (Nat.not_le.mpr hlt')
        · intro hgt
          exact absurd hgt (Nat.lt_asymm hlt')
        · show m ⊨ _
          simp only [StoreCells2, GenCells]
          rw [hsp, h14, h15] at hm
          xsep hm

end ConLecheX86.F2.Prove.Store.MkLet
