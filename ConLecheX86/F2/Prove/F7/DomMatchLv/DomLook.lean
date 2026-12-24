import ConLecheX86.F2.Prove.F7.DomMatchLv.DomTop
import ConLecheX86.F2.Prove.F7.DomMatchLv.LvlLook

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F5c (LPLists u32Of ULoc)
open ConLecheX86.Hand.Prove.F7.DomMatch.Go (GoA GoCells goC goNeed goModel any_of)
open ConLecheX86.F2.Prove.Lvl.Subst (rd32 rd32u eq32 look_found look_none)

namespace ConLecheX86.F2.Prove.F7.DomMatchLv

open Code

variable [XHost]

omit [XHost] in
/-- The unit at an address of the arena. -/
theorem unit_off {r B : BitVec 64} {q len : Nat} (h : r = B + BitVec.ofNat 64 (4 * q)) (h1 : q < len) (h2 : 4 * len ≤ 2 ^ 64) : (r - B).toNat = 4 * q := by
  have e : r - B = BitVec.ofNat 64 (4 * q) := by subst h; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat]; lia

omit [XHost] in
/-- One unit on. -/
theorem unit_next {r B : BitVec 64} {q : Nat} (h : r = B + BitVec.ofNat 64 (4 * q)) :
    r + 4#64 = B + BitVec.ofNat 64 (4 * (q + 1)) := by subst h; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

set_option maxHeartbeats 4000000 in
/-- The next pair of levels, or the end of the lists. -/
theorem rd_next {k : Nat} (hk : XInfixAt codeM k) (n : Nat) (x : LvA) (R : SepProp) (ra : Int64) (t : MachineData) (u v : Nat) (A B : List Handle) :
    (dcuts n x R ra t).Region ((dmBelow n).Outcome 0 x R ra t) (.next u v A B) := by
  obtain ⟨O, hO⟩ : ∃ O, O = (dmBelow n).Outcome 0 x R ra t := ⟨_, rfl⟩
  rw [← hO]
  xenter hk
  obtain ⟨⟨hF, hg, hAB, h33, h9, la, lb, hdi, hsi, hLA, hLB⟩, hmod⟩ := hpre
  have hF0 := hF
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hok, hlim, hLs, ⟨⟨hrB, hrS, hrA, hsa⟩, hLa⟩, hstk, h10, h11⟩ := hF
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by have := hstk.1; simpa using this
  have hcap : x.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  have hsv := hsaved
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  simp only [List.length_cons] at hAB h33 h9
  simp only [DMem, dmBelow, dmLvC, GoCells, MachineData.noMem]
  rw [← h14, ← h15]
  xrun hk
  ·
    have hnz : s.regs.r9.toBitVec ≠ 1#64 := fun h => by have h' := ‹(s.regs.r9.toBitVec == 1#64) = false›; rw [h] at h'; exact absurd h' (by decide)
    have h9' : (s.regs.r9.toBitVec - 1#64).toNat = A.length := by rw [BitVec.toNat_sub, h9, BitVec.toNat_ofNat]; lia
    obtain _ | ⟨a, A'⟩ := A
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [h9]; rfl)) hnz
    obtain _ | ⟨b, B'⟩ := B
    · simp at hAB
    xcut (.lvl a b A' B')
    · exact ⟨⟨hF0.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hg, by simpa using hAB, by simp only [List.length_cons] at h33 ⊢; lia, h9', la + 1, lb + 1,
        unit_next hdi, unit_next hsi, hLA.tail, hLB.tail⟩, hmod⟩
    · refine dm_mem h14 h15 ?_
      simp only [DCells]
      exact hm
    · simp only [List.length_cons]; lia
  ·
    have hz := ‹s.regs.r9.toBitVec = 1#64›
    rw [hz] at h9
    obtain rfl : A = [] := List.length_eq_zero_iff.1 (by have : (1#64 : BitVec 64).toNat = 1 := rfl; lia)
    obtain rfl : B = [] := List.length_eq_zero_iff.1 (by simpa using hAB.symm)
    xend
    rw [hO]
    refine dm_ret (by rw [hsp]) hdf hsv Kept.intro h10 h11 (by rw [hmod]; rfl) (dm_mem_ret hsp h14 h15 ?_)
    simp only [DCells]
    exact hm

set_option maxHeartbeats 4000000 in
/-- The search for the name of a level: `i` names passed. -/
theorem rd_look {k : Nat} (hk : XInfixAt codeM k) (n : Nat) (x : LvA) (R : SepProp) (ra : Int64) (t : MachineData) (u v nm i : Nat) (A B : List Handle) :
    (dcuts n x R ra t).Region ((dmBelow n).Outcome 0 x R ra t) (.look u v nm i A B) := by
  obtain ⟨O, hO⟩ : ∃ O, O = (dmBelow n).Outcome 0 x R ra t := ⟨_, rfl⟩
  rw [← hO]
  xenter hk
  obtain ⟨hL, hmod, hlp, hva, hnm, hcx, hax, h8, hi, hne⟩ := hpre
  have hL0 := hL
  obtain ⟨hF, hg, hAB, h33, h9, la, lb, hdi, hsi, hLA, hLB⟩ := hL
  have hF0 := hF
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hok, hlim, ⟨m, hm1, hkl, hul, ⟨-, hKH, hVH, hdec, hE64⟩, ⟨q, hks, hq⟩, ⟨q', hvs⟩, hbx, hr12⟩, ⟨⟨hrB, hrS, hrA, hsa⟩, hLa⟩, hstk, h10, h11⟩ := hF
  rw [hks] at hKH hbx
  rw [hvs] at hVH hr12
  obtain ⟨hqm, hkv⟩ : q + 1 + m ≤ 2 * x.L.xws.length ∧ ∀ i, i < m → u32Of x.L.xws (q + 1 + i) = x.L.ksL.getD i 0 := hKH
  obtain ⟨hqv, hvv⟩ : q' + m ≤ x.img.top ∧ ∀ i, i < m → (x.img.us.getD (q' + i) 0).toNat = x.L.vsL.getD i 0 := hVH
  have htop : x.img.top ≤ x.img.us.length := by
    have h1 := hok.wf2.top_le; have h2 := hok.arena.len; have h3 := hok.top; lia
  have hcap : x.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  have hm32 : m < 2 ^ 32 := hq ▸ ConLecheX86.F2.Prove.Lvl.Subst.u32Of_lt _ _
  rw [hkl] at hi
  have hbxN : s.regs.rbx.toBitVec = x.L.xb + BitVec.ofNat 64 (4 * (q + 1)) := hbx
  have hrvN : s.regs.r12.toBitVec = s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * q') := hr12
  obtain ⟨hlaT, hua, -⟩ := hLA.head
  obtain ⟨hlbT, hvb, -⟩ := hLB.head
  have h32u : u < 2 ^ 32 := hua ▸ BitVec.isLt _
  have h32v : v < 2 ^ 32 := hvb ▸ BitVec.isLt _
  have hoffU := unit_off hdi hlaT (by lia)
  have hoffK := nm_off (i := i) (len := x.L.xws.length) hbxN h8 (by lia) hE64
  have hoffC := cnt_off hbxN hqm hE64
  have hoffV := lv_off (i := i) (len := x.img.us.length) hrvN h8 (by lia) (by lia)
  have hbxV : s.regs.rbx.toBitVec.toNat = x.L.xb.toNat + 4 * (q + 1) := by
    rw [hbxN, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hr12V : s.regs.r12.toBitVec.toNat = (s.regs.r15.toBitVec.toNat + 4 * q') % 2 ^ 64 := by
    rw [hrvN, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hdiV : s.regs.rdi.toBitVec.toNat = (s.regs.r15.toBitVec.toNat + 4 * la) % 2 ^ 64 := by
    rw [hdi, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hrE : RdOK x.L.xb (8 * x.L.xws.length) := hLa.1
  have hr4 : RdOK (s.regs.rbx.toBitVec - 4#64) 4 := hrE.within (by rw [hoffC]; lia)
  have hkname : x.L.ksL.getD i 0 < 2 ^ 32 := by rw [← hkv i hi]; exact ConLecheX86.F2.Prove.Lvl.Subst.u32Of_lt _ _
  have hlname : x.L.vsL.getD i 0 < 2 ^ 32 := by rw [← hvv i hi]; exact BitVec.isLt _
  have hKv := rd32 (W := x.L.xws) hoffK
  rw [hkv i hi] at hKv
  have hCv := rd32 (W := x.L.xws) hoffC
  rw [hq] at hCv
  have hVv := rd32u (us := x.img.us) hoffV (hvv i hi)
  have hUv : x.img.us.getD ((s.regs.rdi.toBitVec - s.regs.r15.toBitVec).toNat / 4) 0#32 = BitVec.ofNat 32 u :=
    rd32u (us := x.img.us) (L := [u]) (i := 0) hoffU hua
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by have := hstk.1; simpa using this
  have hsv := hsaved
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  have hmodel := lm_param (ks := x.L.ksL) (us := x.L.vsL) (v := v) hlp hva
  have hret0 : ∀ {st : MachineData}, st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 → st.df = false → Kraken.X64.SysV.SavedRegs t st →
      st.regs.r10 = t.regs.r10 → st.regs.r11 = t.regs.r11 → st.regs.rax.toBitVec.toNat = 0 → lvlMatch x.st x.L.ksL x.L.vsL u v = false → st.dmem ⊨ DCells x R ra t s →
      O ⟨st, ra⟩ := by
    intro st a b c d e f g i
    rw [hO]
    exact dm_ret a b c Kept.intro d e (by rw [hmod, lvlsMatch, g, Bool.false_and]; exact f) (dm_mem_ret hsp h14 h15 i)
  have hnext : ∀ {s' : MachineData}, s'.regs.rsp = s.regs.rsp → s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = s.df → s'.regs.r10 = s.regs.r10 → s'.regs.r11 = s.regs.r11 → s'.regs.rdi = s.regs.rdi →
      s'.regs.rsi = s.regs.rsi → s'.regs.r9 = s.regs.r9 → LoopAt x t s' (u :: A) (v :: B) := by
    intro s' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    exact ⟨hF0.same a1 a2 a3 a4 a5 a6 a7 a8 a9 a10, by rw [a1]; exact hg, hAB, h33, by rw [a13]; exact h9, la, lb, by rw [a11, a7]; exact hdi, by rw [a12, a7]; exact hsi, hLA, hLB⟩
  have hrK : RdOK (s.regs.rbx.toBitVec + s.regs.r8.toBitVec * 4#64) 4 := hrE.within (by rw [hoffK]; lia)
  have hrU : RdOK s.regs.rdi.toBitVec 4 := hrB.within (by rw [hoffU]; lia)
  have hrV : RdOK (s.regs.r12.toBitVec + s.regs.r8.toBitVec * 4#64) 4 := hrB.within (by rw [hoffV]; lia)
  simp only [DMem, dmBelow, dmLvC, GoCells, LPLists.cells, hks, hvs, ULoc.cells, sepConj_emp, MachineData.noMem]
  rw [← h14, ← h15]
  have F := fun (_ : Unit) => (⟨hKv, hCv, hVv, hUv⟩ : _ ∧ _ ∧ _ ∧ _)
  have M := fun (_ : Unit) => (⟨hmod, hmodel, hlp, hva⟩ : _ ∧ _ ∧ _ ∧ _)
  have K := fun (_ : Unit) => (⟨hks, hvs⟩ : _ ∧ _)
  have P := fun (_ : Unit) => (⟨hoffC, hoffV, hoffU, hlaT, hqv, htop, hcap⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  clear hlim hsa hrA hrS hal hLa hbx hr12 hbxN hrvN hdec hstk hF0 hL0 hKv hCv hVv hUv hdi hsi hkv hvv hq hks hvs hmod hmodel hlp hva hua hvb
  clear hoffC hoffV hoffU hlaT hqv htop hcap hr12V hdiV hbxV hLA hLB hlbT hAB h33 h9 hrE hok
  xstep 2
  xstep 1
  ·
    have hb := ‹BitVec.setWidth 32 s.regs.rax.toBitVec = _›
    rw [(F ()).1] at hb
    have hkeq := (eq32 hax hnm hkname).1 hb
    have hlook : lvlMatch x.st x.L.ksL x.L.vsL u v = (x.L.vsL.getD i 0 == v) := by
      rw [(M ()).2.1, look_found _ _ i (by lia) (by lia) hne hkeq.symm]; rfl
    clear hb hoffK
    obtain ⟨-, hoffV, -, -, hqv, htop, hcap⟩ := P ()
    xrun hk stops ["dom_match_lv__next"]
    ·
      have hb := ‹_ = BitVec.setWidth 32 s.regs.rcx.toBitVec›
      rw [(F ()).2.2.1] at hb
      have hv := (eq32 hcx h32v hlname).1 hb.symm
      xcut (.next u v A B)
      · refine ⟨hnext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_⟩
        rw [(M ()).1, lvlsMatch, hlook, ← hv, beq_self_eq_true, Bool.true_and]
      · refine dm_mem h14 h15 ?_
        simp only [DCells, LPLists.cells, (K ()).1, (K ()).2, ULoc.cells, sepConj_emp]
        exact hm
      · lia
    ·
      have hb := ‹(_ == BitVec.setWidth 32 s.regs.rcx.toBitVec) = false›
      rw [(F ()).2.2.1] at hb
      xend
      refine hret0 (by rw [hsp]) hdf hsv h10 h11 rfl ?_ ?_
      · rw [hlook, beq_eq_false_iff_ne]
        intro h
        rw [(eq32 hcx h32v hlname).2 h.symm] at hb; simp at hb
      · simp only [DCells, LPLists.cells, (K ()).1, (K ()).2, ULoc.cells, sepConj_emp]
        exact hm
  ·
    have hb := ‹(BitVec.setWidth 32 s.regs.rax.toBitVec == _) = false›
    rw [(F ()).1] at hb
    have hkne : x.L.ksL.getD i 0 ≠ nm := fun h => by
      rw [(eq32 hax hnm hkname).2 h.symm] at hb; simp at hb
    clear hb hoffK
    have h81 : (s.regs.r8.toBitVec + 1#64).toNat = i + 1 := by rw [BitVec.toNat_add, h8, BitVec.toNat_ofNat]; lia
    obtain ⟨hoffC, -, -, -, -, -, -⟩ := P ()
    xstep 2
    xstep 1
    ·
      have hlt : i + 1 < m := by
        have h := ‹(BitVec.setWidth 32 (s.regs.r8.toBitVec + 1#64)).ult _ = true›
        rw [(F ()).2.1, BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_setWidth, BitVec.toNat_ofNat, h81] at h; lia
      xcut (.look u v nm (i + 1) A B)
      · exact ⟨hnext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, (M ()).1, (M ()).2.2.1, (M ()).2.2.2, hnm, hcx, hax, h81, by rw [hkl]; exact hlt, fun j hj => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
          · exact hne j h
          · exact hkne⟩
      · refine dm_mem h14 h15 ?_
        simp only [DCells, LPLists.cells, (K ()).1, (K ()).2, ULoc.cells, sepConj_emp]
        exact hm
      · lia
    · have hge : m ≤ i + 1 := by
        have h := ‹(BitVec.setWidth 32 (s.regs.r8.toBitVec + 1#64)).ult _ = false›
        rw [(F ()).2.1, BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_setWidth, BitVec.toNat_ofNat, h81] at h; lia
      have hlook : lvlMatch x.st x.L.ksL x.L.vsL u v = (u == v) := by
        rw [(M ()).2.1, look_none _ _ (fun j hj => by
          rcases Nat.lt_or_ge j i with h | h
          · exact hne j h
          · obtain rfl : j = i := by lia
            exact hkne)]; rfl
      clear hoffC
      obtain ⟨-, -, hoffU, hlaT, -, -, hcap⟩ := P ()
      xrun hk stops ["dom_match_lv__next"]
      ·
        have hb := ‹_ = BitVec.setWidth 32 s.regs.rcx.toBitVec›
        rw [(F ()).2.2.2] at hb
        have hv := (eq32 hcx h32v h32u).1 hb.symm
        xcut (.next u v A B)
        · refine ⟨hnext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_⟩
          rw [(M ()).1, lvlsMatch, hlook, hv, beq_self_eq_true, Bool.true_and]
        · refine dm_mem h14 h15 ?_
          simp only [DCells, LPLists.cells, (K ()).1, (K ()).2, ULoc.cells, sepConj_emp]
          exact hm
        · lia
      · have hb := ‹(_ == BitVec.setWidth 32 s.regs.rcx.toBitVec) = false›
        rw [(F ()).2.2.2] at hb
        xend
        refine hret0 (by rw [hsp]) hdf hsv h10 h11 rfl ?_ ?_
        · rw [hlook, beq_eq_false_iff_ne]
          intro h
          rw [(eq32 hcx h32v h32u).2 h.symm] at hb; simp at hb
        · simp only [DCells, LPLists.cells, (K ()).1, (K ()).2, ULoc.cells, sepConj_emp]
          exact hm

end ConLecheX86.F2.Prove.F7.DomMatchLv
