import ConLecheX86.F2.Prove.F7.DomMatchLv.Lvl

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

omit [XHost] in
/-- The cell before the names. -/
theorem cnt_off {r xb : BitVec 64} {q m len : Nat} (h : r = xb + BitVec.ofNat 64 (4 * (q + 1))) (h1 : q + 1 + m ≤ 2 * len) (h2 : xb.toNat + 8 * len ≤ 2 ^ 64) :
    (r - 4#64 - xb).toNat = 4 * q := by
  have e : r - 4#64 - xb = BitVec.ofNat 64 (4 * q) := by
    subst h; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat]; lia

omit [XHost] in
/-- The name `i`. -/
theorem nm_off {r xb c : BitVec 64} {q i len : Nat} (h : r = xb + BitVec.ofNat 64 (4 * (q + 1))) (hc : c.toNat = i) (h1 : q + 1 + i < 2 * len)
    (h2 : xb.toNat + 8 * len ≤ 2 ^ 64) : (r + c * 4#64 - xb).toNat = 4 * (q + 1 + i) := by
  have hc' : c = BitVec.ofNat 64 i := by rw [← hc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e : r + c * 4#64 - xb = BitVec.ofNat 64 (4 * (q + 1 + i)) := by
    rw [h, hc']; clear h hc hc'; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat]; lia

omit [XHost] in
/-- The level `i`. -/
theorem lv_off {r B c : BitVec 64} {q i len : Nat} (h : r = B + BitVec.ofNat 64 (4 * q)) (hc : c.toNat = i) (h1 : q + i < len)
    (h2 : 4 * len ≤ 2 ^ 64) : (r + c * 4#64 - B).toNat = 4 * (q + i) := by
  have hc' : c = BitVec.ofNat 64 i := by rw [← hc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e : r + c * 4#64 - B = BitVec.ofNat 64 (4 * (q + i)) := by
    rw [h, hc']; clear h hc hc'; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat]; lia

set_option maxHeartbeats 16000000 in
/-- The search begins: the names' number from the cell before them. -/
theorem rl_param {k : Nat} (hk : XInfixAt codeL k) (n : Nat) (x : LvA) (R : SepProp) (ra : Int64) (t : MachineData) (nm : Nat) :
    (lcuts n x R ra t).Region ((lvlBelow n).Outcome 0 x R ra t) (.param nm) := by
  xenter hk
  obtain ⟨hAt, hlp, hva, hnm⟩ := hpre
  have hAt' := hAt
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨hok, hlim, ⟨m, hm1, hkl, hul, hL, ⟨q, hks, hq⟩, ⟨q', hvs⟩, hbx, hr12⟩, hdu, hdv⟩, hn⟩, ⟨⟨hrB, hrS, hrA, hsa⟩, hLa⟩, hstk, hmod,
    hrdx, hr9, hr10, hr11⟩ := hAt'
  obtain ⟨hlu, h32u, -, -, hfu⟩ := hdr_facts hok hva
  have hnv := unit_val (u64At_pack (hfu : u64At _ _ = pack nm 0) hnm (by decide)).1 hnm
  obtain ⟨-, hKH, -, -, hE64⟩ := hL
  rw [hks] at hKH
  obtain ⟨hqm, -⟩ : q + 1 + m ≤ 2 * x.L.xws.length ∧ _ := hKH
  have hbxN : s.regs.rbx.toBitVec = x.L.xb + BitVec.ofNat 64 (4 * (q + 1)) := by rw [hbx, hks]; rfl
  have hoff := cnt_off hbxN hqm hE64
  have hbxV : s.regs.rbx.toBitVec.toNat = x.L.xb.toNat + 4 * (q + 1) := by
    rw [hbxN, BitVec.toNat_add, BitVec.toNat_ofNat]; clear hfu hnv hlu; lia
  have hrE : RdOK x.L.xb (8 * x.L.xws.length) := hLa.1
  have hr4 : RdOK (s.regs.rbx.toBitVec - 4#64) 4 := by
    refine hrE.within ?_
    rw [hoff]; clear hfu hnv hlu; lia
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  simp only [LMem, lvlBelow, lvlC, GoCells, LPLists.cells, MachineData.noMem]
  rw [← h14, ← h15]
  have hAt0 := @id (LAt n x t s) hAt
  have hdv0 := hdv
  have hn0 := hn
  clear hAt hmod hlim hn hsa hstk hrA hrS hal hdv hLa hbx hr12
  xrun hk
  have h8v : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.L.xws.getD ((s.regs.rbx.toBitVec - 4#64 - x.L.xb).toNat / 8) 0#64 >>>
      (8 * ((s.regs.rbx.toBitVec - 4#64 - x.L.xb).toNat % 8))))).toNat = x.L.ksL.length := by
    rw [rd32 hoff, hq, hkl]
    have h1 : m < 2 ^ 32 := hq ▸ ConLecheX86.F2.Prove.Lvl.Subst.u32Of_lt _ _
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt h1]; exact Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide))
  xcut (.look nm 0)
  · refine ⟨LAt.tail hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hdu hdv0 hn0 rfl, hlp, hva, hnm, hnv, trivial, ?_, by rw [hkl]; lia, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    exact h8v
  · simp only [LMem, lvlBelow, lvlC, GoCells, LPLists.cells, MachineData.noMem]
    rw [memRegion_zero, ← h14, ← h15]
    xsep hm

set_option maxHeartbeats 16000000 in
/-- The search for the name: `i` names passed. -/
theorem rl_look {k : Nat} (hk : XInfixAt codeL k) (n : Nat) (x : LvA) (R : SepProp) (ra : Int64) (t : MachineData) (nm i : Nat) :
    (lcuts n x R ra t).Region ((lvlBelow n).Outcome 0 x R ra t) (.look nm i) := by
  xenter hk
  obtain ⟨hAt, hlp, hva, hnm, hax, hcx, h8, hi, hne⟩ := hpre
  have hAt0 := hAt
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨hok, hlim, ⟨m, hm1, hkl, hul, hL, ⟨q, hks, hq⟩, ⟨q', hvs⟩, hbx, hr12⟩, hdu, hdv⟩, hn⟩, ⟨⟨hrB, hrS, hrA, hsa⟩, hLa⟩, hstk, hmod,
    hrdx, hr9, hr10, hr11⟩ := hAt
  obtain ⟨b, hvb, -⟩ := lv_view hok.wf hdv
  have h32u := (hdr_facts hok hva).2.1
  have h32v := (hdr_facts hok hvb).2.1
  obtain ⟨-, hKH, hVH, hdec, hE64⟩ := hL
  rw [hks] at hKH hbx
  rw [hvs] at hVH hr12
  obtain ⟨hqm, hkv⟩ : q + 1 + m ≤ 2 * x.L.xws.length ∧ ∀ i, i < m → u32Of x.L.xws (q + 1 + i) = x.L.ksL.getD i 0 := hKH
  obtain ⟨hqv, hvv⟩ : q' + m ≤ x.img.top ∧ ∀ i, i < m → (x.img.us.getD (q' + i) 0).toNat = x.L.vsL.getD i 0 := hVH
  have htop : x.img.top ≤ x.img.us.length := by
    have h1 := hok.wf2.top_le; have h2 := hok.arena.len; have h3 := hok.top; lia
  have hcap : x.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  rw [hkl] at h8 hi
  have hbxN : s.regs.rbx.toBitVec = x.L.xb + BitVec.ofNat 64 (4 * (q + 1)) := hbx
  have hrvN : s.regs.r12.toBitVec = s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * q') := hr12
  have hoffK := nm_off (i := i) (len := x.L.xws.length) hbxN hcx (by lia) hE64
  have hoffV := lv_off (i := i) (len := x.img.us.length) hrvN hcx (by lia) (by lia)
  have hbxV : s.regs.rbx.toBitVec.toNat = x.L.xb.toNat + 4 * (q + 1) := by
    rw [hbxN, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hr12V : s.regs.r12.toBitVec.toNat = (s.regs.r15.toBitVec.toNat + 4 * q') % 2 ^ 64 := by
    rw [hrvN, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hrE : RdOK x.L.xb (8 * x.L.xws.length) := hLa.1
  have hkname : x.L.ksL.getD i 0 < 2 ^ 32 := by rw [← hkv i hi]; exact ConLecheX86.F2.Prove.Lvl.Subst.u32Of_lt _ _
  have hlname : x.L.vsL.getD i 0 < 2 ^ 32 := by rw [← hvv i hi]; exact BitVec.isLt _
  have hKv := rd32 (W := x.L.xws) hoffK
  rw [hkv i hi] at hKv
  have hVv := rd32u (us := x.img.us) hoffV (hvv i hi)
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by have := hstk.1; simpa using this
  have hret : ∀ {st : MachineData}, st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 → st.df = false → Kraken.X64.SysV.SavedRegs t st → st.regs.rdx = t.regs.rdx →
      st.regs.r9 = t.regs.r9 → st.regs.r10 = t.regs.r10 → st.regs.r11 = t.regs.r11 → st.regs.rax.toBitVec.toNat = (lvlModel x s).toNat →
      st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((GoCells x.toGoA t ∗ x.L.cells) ∗ R) → (lvlBelow n).Outcome 0 x R ra t ⟨st, ra⟩ :=
    fun a b c d e f g h i => lvl_ret a b c Kept.intro d e f g (by rw [hmod]; exact h) i
  have hsv := hsaved
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  simp only [LMem, lvlBelow, lvlC, GoCells, LPLists.cells, hks, hvs, ULoc.cells, sepConj_emp, MachineData.noMem]
  rw [← h14, ← h15]
  have hmodel := lm_param (ks := x.L.ksL) (us := x.L.vsL) (v := s.regs.rsi.toBitVec.toNat) hlp hva
  clear hlim hn hsa hrA hrS hal hLa hbx hr12 hbxN hrvN hdec hstk hmod hq
  xstep 2
  xstep 1
  ·
    have hb := ‹BitVec.setWidth 32 s.regs.rax.toBitVec = _›
    rw [hKv] at hb
    have hkeq := (eq32 hax hnm hkname).1 hb
    clear hb hKv hoffK hbxV
    xrun hk
    xend
    refine hret (by rw [hsp]) hdf hsv hrdx hr9 hr10 hr11 ?_ ?_
    · have hw : (BitVec.ofNat 64 (x.L.vsL.getD i 0)).toNat = x.L.vsL.getD i 0 := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hlname (by decide))
      dsimp only
      rw [hVv, show BitVec.ofNat 32 (x.L.vsL.getD i 0) = BitVec.setWidth 32 (BitVec.ofNat 64 (x.L.vsL.getD i 0)) by simp,
        sete_eq (by rw [hw]; exact hlname) h32v, hw]
      simp only [lvlModel]
      rw [hmodel, look_found _ _ i (by lia) (by lia) hne hkeq.symm]; rfl
    · simp only [GoCells, LPLists.cells, hks, hvs, ULoc.cells, sepConj_emp]; rw [hsp, h14, h15] at hm; xsep hm
  ·
    have hb := ‹(BitVec.setWidth 32 s.regs.rax.toBitVec == _) = false›
    rw [hKv] at hb
    have hkne : x.L.ksL.getD i 0 ≠ nm := fun h => by
      rw [(eq32 hax hnm hkname).2 h.symm] at hb; simp at hb
    clear hb hKv hoffK hoffV hVv hbxV hr12V
    have hcx1 : (s.regs.rcx.toBitVec + 1#64).toNat = i + 1 := by rw [BitVec.toNat_add, hcx, BitVec.toNat_ofNat]; lia
    xrun hk stops ["lvl_match__look"]
    ·
      have hlt : i + 1 < m := by
        have h := ‹(s.regs.rcx.toBitVec + 1#64).ult s.regs.r8.toBitVec = true›
        rw [BitVec.ult_eq_decide, decide_eq_true_eq, hcx1, h8] at h; exact h
      xcut (.look nm (i + 1))
      · exact ⟨LAt.tail hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hdu hdv hAt0.2.2.2.2.2.1.2 rfl, hlp, hva, hnm, hax, hcx1, by rw [hkl]; exact h8, by rw [hkl]; exact hlt,
          fun j hj => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
            · exact hne j h
            · exact hkne⟩
      · simp only [LMem, lvlBelow, lvlC, GoCells, LPLists.cells, hks, hvs, ULoc.cells, sepConj_emp, MachineData.noMem]
        rw [memRegion_zero, ← h14, ← h15]
        xsep hm
      · lia
    ·
      have hge : m ≤ i + 1 := by
        have h := ‹(s.regs.rcx.toBitVec + 1#64).ult s.regs.r8.toBitVec = false›
        rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hcx1, h8] at h; lia
      xend
      refine hret (by rw [hsp]) hdf hsv hrdx hr9 hr10 hr11 ?_ ?_
      · rw [sete_eq h32u h32v]
        simp only [lvlModel]
        rw [hmodel, look_none _ _ (fun j hj => by
          rcases Nat.lt_or_ge j i with h | h
          · exact hne j h
          · obtain rfl : j = i := by lia
            exact hkne)]; rfl
      · simp only [GoCells, LPLists.cells, hks, hvs, ULoc.cells, sepConj_emp]; rw [hsp, h14, h15] at hm; xsep hm

end ConLecheX86.F2.Prove.F7.DomMatchLv
