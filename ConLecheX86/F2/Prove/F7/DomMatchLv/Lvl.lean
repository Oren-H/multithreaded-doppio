import ConLecheX86.F2.Prove.F7.DomMatchLv.LvlBase

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F5c (LPLists u32Of ULoc)
open ConLecheX86.Hand.Prove.F7.DomMatch.Go (GoA GoCells goC any_of sete_eq bin_b_of_z bin_b_of_nz bin_split32)
open ConLecheX86.F2.Prove.Lvl.Subst (lnode kid_lt kidHdr and512 tag8 tagNe8 rd32 rd32u eq32 look_found look_none)

namespace ConLecheX86.F2.Prove.F7.DomMatchLv

open Code

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem rl_go {k : Nat} (hk : XInfixAt codeL k) (n : Nat) (x : LvA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (lcuts n x R ra t).Region ((lvlBelow n).Outcome 0 x R ra t) .go := by
  xenter hk
  have hAt := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, ⟨⟨hrB, hrS, hrA, hsa⟩, hLa⟩, hstk, hmod, hp⟩ := hpre
  simp only [LMem, lvlBelow, lvlC, GoCells, MachineData.noMem]
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  rw [← h14, ← h15]
  xstep 2
  xstep 1
  · xend
    exact lvl_exh (n := n) h14 h15 hdf hkept (any_of (by xent) hm)
  · have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
      exact h
    xrun hk
    xcut .top
    · exact ⟨hAt, hg⟩
    · simp only [LMem, lvlBelow, lvlC, GoCells, MachineData.noMem]
      rw [memRegion_zero, ← h14, ← h15]
      xsep hm
    · show (s.regs.rdi.toBitVec.toNat + 2) * 2 ^ 64 < (s.regs.rdi.toBitVec.toNat + 3) * 2 ^ 64
      omega

omit [XHost] in
/-- The header of a live level for the tests; its unit for the reads. -/
theorem hdr_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {r : BitVec 64} {v : NodeL} (hv : st.viewL? r.toNat = some v) :
    r.toNat + 6 ≤ img.us.length ∧ r.toNat < 2 ^ 32 ∧ BitVec.setWidth 8 (img.us.getD r.toNat 0#32) = BitVec.ofNat 8 (tagOf (.l v)) ∧
      (img.us.getD r.toNat 0#32 &&& 512#32 = if st.hasLP r.toNat then 512#32 else 0#32) ∧ FieldsOK2 img.us r.toNat (.l v) := by
  obtain ⟨h1, h2, h3⟩ := lnode hok.wf2 hok.arena hv
  have hn : (st.nodes[r.toNat]?).isSome = true := by
    obtain ⟨ent, hent, -⟩ := node?_eq_some (node?_of_viewL hv)
    rw [hent]; rfl
  refine ⟨h1, (kid_lt hok hn).2, tag8 rfl h2, ?_, h3⟩
  have h4 := kidHdr hok hn
  rw [ConLecheX86.Prove.Store.toNat_hdrAtU] at h4
  rw [and512, show (img.us.getD r.toNat 0#32).toNat.testBit 9 = st.hasLP r.toNat from h4]

omit [XHost] in
/-- A live level's handle fits 32 bits. -/
theorem lv32 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hd : (st.decodeL h).isSome) : h < 2 ^ 32 := by
  obtain ⟨v, hv, -⟩ := lv_view hok.wf hd
  obtain ⟨ent, hent, -⟩ := node?_eq_some (node?_of_viewL hv)
  exact (kid_lt hok (by rw [hent]; rfl)).2

/-- The facts at a state with other arguments in the same frame. -/
theorem LAt.tail {n : Nat} {x : LvA} {t s s' : MachineData} (h : LAt n x t s) (hrsp : s'.regs.rsp = s.regs.rsp) (hbx : s'.regs.rbx = s.regs.rbx)
    (hbp : s'.regs.rbp = s.regs.rbp) (h12 : s'.regs.r12 = s.regs.r12) (h13 : s'.regs.r13 = s.regs.r13) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df) (hdx : s'.regs.rdx = s.regs.rdx) (h9 : s'.regs.r9 = s.regs.r9) (h10 : s'.regs.r10 = s.regs.r10)
    (h11 : s'.regs.r11 = s.regs.r11) (hu : (x.st.decodeL s'.regs.rdi.toBitVec.toNat).isSome) (hv : (x.st.decodeL s'.regs.rsi.toBitVec.toNat).isSome)
    (hn : s'.regs.rdi.toBitVec.toNat < n) (hm : lvlModel x s = lvlModel x s') : LAt n x t s' := by
  obtain ⟨hsp, ⟨s_bx, s_bp, s12, s13, s14, s15⟩, hdf0, -, hal, ⟨⟨hok, hlim, ⟨m, hm1, hkl, hul, hL, hks, hvs, hbx0, hr12⟩, -, -⟩, -⟩, ⟨⟨hrB, hrS, hrA, hsa⟩, hLa⟩, hstk, hmod,
    e1, e2, e3, e4⟩ := h
  refine ⟨by rw [hrsp]; exact hsp, ⟨hbx.trans s_bx, hbp.trans s_bp, h12.trans s12, h13.trans s13, h14.trans s14, h15.trans s15⟩, by rw [hdf]; exact hdf0, Kept.intro,
    by rw [hrsp]; exact hal, ⟨⟨hok, hlim, ⟨m, hm1, hkl, hul, hL, hks, hvs, by rw [hbx, h15]; exact hbx0, by rw [h12, h15]; exact hr12⟩, hu, hv⟩, hn⟩,
    ⟨⟨by rw [h15]; exact hrB, by rw [h14]; exact hrS, hrA, by rw [hrsp]; exact hsa⟩, hLa⟩, by rw [hrsp]; exact hstk, hmod.trans hm, hdx.trans e1, h9.trans e2, h10.trans e3,
    h11.trans e4⟩

set_option maxHeartbeats 16000000 in
theorem rl_top {k : Nat} (hk : XInfixAt codeL k) (n : Nat) (hrec : (lvlBelow n).Meets 0 (Kraken.Labels.label! "lvl_match")) (x : LvA) (R : SepProp) (ra : Int64)
    (t : MachineData) : (lcuts (n + 1) x R ra t).Region ((lvlBelow (n + 1)).Outcome 0 x R ra t) .top := by
  xenter hk
  obtain ⟨hAt, hg⟩ := hpre
  have hAt' := hAt
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨hok, hlim, ⟨m, hm1, hkl, hul, hL, ⟨q, hks, hq⟩, ⟨q', hvs⟩, hbx, hr12⟩, hdu, hdv⟩, hn⟩, ⟨⟨hrB, hrS, hrA, hsa⟩, hLa⟩, hstk, hmod,
    hrdx, hr9, hr10, hr11⟩ := hAt'
  obtain ⟨a, hva, hka⟩ := lv_view hok.wf hdu
  obtain ⟨b, hvb, hkb⟩ := lv_view hok.wf hdv
  obtain ⟨hlu, h32u, htu, hbu, hfu⟩ := hdr_facts hok hva
  obtain ⟨hlv, h32v, htv, hbv, hfv⟩ := hdr_facts hok hvb
  have hret : ∀ {st : MachineData}, st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 → st.df = false → Kraken.X64.SysV.SavedRegs t st → st.regs.rdx = t.regs.rdx →
      st.regs.r9 = t.regs.r9 → st.regs.r10 = t.regs.r10 → st.regs.r11 = t.regs.r11 → st.regs.rax.toBitVec.toNat = (lvlModel x s).toNat →
      st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((GoCells x.toGoA t ∗ x.L.cells) ∗ R) → (lvlBelow (n + 1)).Outcome 0 x R ra t ⟨st, ra⟩ :=
    fun a b c d e f g h i => lvl_ret a b c Kept.intro d e f g (by rw [hmod]; exact h) i
  simp only [LMem, lvlBelow, lvlC, GoCells, MachineData.noMem]
  have hsv := hsaved
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  rw [← h14, ← h15]
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by have := hstk.1; simpa using this
  have hju : s.regs.rdi.toBitVec.toNat < x.img.us.length := by omega
  have hjv : s.regs.rsi.toBitVec.toNat < x.img.us.length := by omega
  have hlp1 : (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 512#32 == 0#32) = false → x.st.hasLP s.regs.rdi.toBitVec.toNat = true := by
    intro h; rw [hbu] at h; cases h' : x.st.hasLP s.regs.rdi.toBitVec.toNat
    · rw [h'] at h; exact absurd h (by decide)
    · rfl
  have htag20 : (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 20#8) = false → tagOf (.l a) ≠ 20 := by
    intro h h'; rw [htu, h'] at h; exact absurd h (by decide)
  xrun hk stops ["lvl_match__param", "lvl_match__bin", "lvl_match__top"]
  ·
    rename_i h20
    have ha20 : tagOf (.l a) = 20 := by
      rw [htu] at h20; cases a <;> simp only [tagOf] at h20 ⊢ <;> first | rfl | exact absurd h20 (by decide)
    obtain ⟨nm, rfl⟩ : ∃ nm, a = .param nm := by cases a <;> simp [tagOf] at ha20 <;> exact ⟨_, rfl⟩
    have hnm : nm < 2 ^ 32 := Nat.lt_trans (show nm < s.regs.rdi.toBitVec.toNat from hka) h32u
    have hnv := unit_val (u64At_pack (hfu : u64At _ _ = pack nm 0) hnm (by decide)).1 hnm
    have hlp : x.st.hasLP s.regs.rdi.toBitVec.toNat = true := by
      obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hdu
      obtain ⟨N, rfl⟩ : ∃ N, U = .param N := by
        rw [Store.decodeL.eq_def, hva] at hU; simp only at hU
        obtain ⟨N, -, rfl⟩ := Option.map_eq_some_iff.1 hU; exact ⟨N, rfl⟩
      rw [hasLP_specL hok.wf hU]; rfl
    xcut (.param nm)
    · exact ⟨LAt.tail hAt rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hdu hdv hn rfl, hlp, hva, hnm⟩
    · simp only [LMem, lvlBelow, lvlC, GoCells, MachineData.noMem]
      rw [memRegion_zero, ← h14, ← h15]
      xsep hm
    · show 2 ^ 64 + 1 < (s.regs.rdi.toBitVec.toNat + 2) * 2 ^ 64
      omega
  ·
    have h17 := ‹(BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 17#8) = false›
    have h20 := ‹(BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 20#8) = false›
    have hte := ‹BitVec.setWidth 8 (x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32) = _›
    have hlp := hlp1 ‹_›
    have hab : tagOf (.l b) = tagOf (.l a) := by
      rw [htv, htu] at hte; revert hte; cases a <;> cases b <;> simp [tagOf]
    obtain ⟨a1, a2, b1, b2, hor⟩ : ∃ a1 a2 b1 b2, (a = .max a1 a2 ∧ b = .max b1 b2) ∨ (a = .imax a1 a2 ∧ b = .imax b1 b2) := by
      cases a with
      | zero => rw [show x.st.hasLP s.regs.rdi.toBitVec.toNat = false from hka] at hlp; cases hlp
      | succ => exfalso; rw [htu] at h17; exact absurd h17 (by simp [tagOf])
      | param => exact absurd rfl (htag20 h20)
      | max a1 a2 => obtain ⟨b1, b2, rfl⟩ : ∃ b1 b2, b = .max b1 b2 := by cases b <;> simp [tagOf] at hab <;> exact ⟨_, _, rfl⟩
                     exact ⟨a1, a2, b1, b2, .inl ⟨rfl, rfl⟩⟩
      | imax a1 a2 => obtain ⟨b1, b2, rfl⟩ : ∃ b1 b2, b = .imax b1 b2 := by cases b <;> simp [tagOf] at hab <;> exact ⟨_, _, rfl⟩
                      exact ⟨a1, a2, b1, b2, .inr ⟨rfl, rfl⟩⟩
    xcut (.bin a1 a2 b1 b2)
    · refine ⟨LAt.tail hAt rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hdu hdv hn rfl, hg, hlp, ?_⟩
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨hva, hvb⟩
      · exact .inr ⟨hva, hvb⟩
    · simp only [LMem, lvlBelow, lvlC, GoCells, MachineData.noMem]
      rw [memRegion_zero, ← h14, ← h15]
      xsep hm
    · show (s.regs.rdi.toBitVec.toNat + 2) * 2 ^ 64 - 1 < (s.regs.rdi.toBitVec.toNat + 2) * 2 ^ 64
      omega
  ·
    have h17 := ‹BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 17#8›
    have hte := ‹BitVec.setWidth 8 (x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32) = _›
    have hlp := hlp1 ‹_›
    have ha17 : tagOf (.l a) = 17 := by
      rw [htu] at h17; cases a <;> simp only [tagOf] at h17 ⊢ <;> first | rfl | exact absurd h17 (by decide)
    have hb17 : tagOf (.l b) = 17 := by
      rw [htv, htu, ha17] at hte; cases b <;> simp only [tagOf] at hte ⊢ <;> first | rfl | exact absurd hte (by decide)
    obtain ⟨u', rfl⟩ : ∃ u', a = .succ u' := by cases a <;> simp [tagOf] at ha17 <;> exact ⟨_, rfl⟩
    obtain ⟨v', rfl⟩ : ∃ v', b = .succ v' := by cases b <;> simp [tagOf] at hb17 <;> exact ⟨_, rfl⟩
    obtain ⟨hlt, hdk⟩ : u' < s.regs.rdi.toBitVec.toNat ∧ (x.st.decodeL u').isSome := hka
    have hdk' : (x.st.decodeL v').isSome := hkb.2
    have hu' := unit_val (u64At_pack (hfu : u64At _ _ = pack u' 0) (lv32 hok hdk) (by decide)).1 (lv32 hok hdk)
    have hv' := unit_val (u64At_pack (hfv : u64At _ _ = pack v' 0) (lv32 hok hdk') (by decide)).1 (lv32 hok hdk')
    xcut .top
    · refine ⟨LAt.tail hAt rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp only; rw [hu']; exact hdk) (by dsimp only; rw [hv']; exact hdk')
        (by dsimp only; rw [hu']; exact Nat.lt_trans hlt hn) ?_, hg⟩
      simp only [lvlModel]; rw [hu', hv']; exact lm_succ hlp hva hvb hlt
    · simp only [LMem, lvlBelow, lvlC, GoCells, MachineData.noMem]
      rw [memRegion_zero, ← h14, ← h15]
      xsep hm
    · show ((BitVec.setWidth 64 _).toNat + 2) * 2 ^ 64 < (s.regs.rdi.toBitVec.toNat + 2) * 2 ^ 64
      rw [hu']; exact Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hlt 2) (by decide)
  ·
    have h9' := ‹x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 512#32 = 0#32›
    have hlp : x.st.hasLP s.regs.rdi.toBitVec.toNat = false := by
      rw [hbu] at h9'; cases h' : x.st.hasLP s.regs.rdi.toBitVec.toNat
      · rfl
      · rw [h'] at h9'; exact absurd h9' (by decide)
    xend
    refine hret (by rw [hsp]) hdf hsv hrdx hr9 hr10 hr11 ?_ ?_
    · rw [sete_eq h32u h32v]; simp only [lvlModel]; rw [lm_noLP hlp]
    · simp only [GoCells]; rw [hsp, h14, h15] at hm; xsep hm
  ·
    have h20 := ‹(BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 20#8) = false›
    have h9' := ‹(x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 512#32 == 0#32) = false›
    have hte := ‹(BitVec.setWidth 8 (x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32) == _) = false›
    xend
    refine hret (by rw [hsp]) hdf hsv hrdx hr9 hr10 hr11 ?_ ?_
    · simp only [lvlModel]
      rw [lm_ntag (hlp1 h9') hva hvb (fun h => by rw [htu, htv, h] at hte; simp at hte) (htag20 h20)]; rfl
    · simp only [GoCells]; rw [hsp, h14, h15] at hm; xsep hm

end ConLecheX86.F2.Prove.F7.DomMatchLv
