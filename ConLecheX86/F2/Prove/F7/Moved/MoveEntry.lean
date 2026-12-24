import ConLecheX86.F2.Prove.F7.Moved.MoveEnds
import ConLecheX86.F2.Prove.Ctx.CtxOpenCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (LiveE KSig KnotWords)
open ConLecheX86.F2.Prove.Ctx (AtC rdC rd_in cwd)
open ConLecheX86.F2.Prove.F7.Infer.Body.App (live_facts)

namespace ConLecheX86.F2.Prove.F7.Moved
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

variable [XHost] {W : KView} {hs : W.Stk} (hc : W.CtxR hs) {k : Nat} (hk : XInfixAt moveCode k) (nm : Nat) (y : KArgs (KView.withEnv W) MA) (R : SepProp) (ra : Int64) (t : MachineData)

/-- The room of the three pushes at the top of the stack's area. -/
theorem push_room {lo T : BitVec 64} (h : lo.toNat + 32 ≤ T.toNat) : memRegion lo (T.toNat - lo.toNat) =
    memRegion (T - 8#64) 8 ∗ (memRegion (T - 16#64) 8 ∗ (memRegion (T - 24#64) 8 ∗ memRegion lo ((T - 24#64).toNat - lo.toNat))) := by
  have hT := T.isLt
  have e8 : (T - 8#64).toNat = T.toNat - 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : (T - 16#64).toNat = T.toNat - 16 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : (T - 24#64).toNat = T.toNat - 24 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [memRegion_split_below (lo := lo) (r := T) (n := 8) (by lia), show T - BitVec.ofNat 64 8 = T - 8#64 from rfl, ← e8,
    memRegion_split_below (lo := lo) (r := T - 8#64) (n := 8) (by lia), show T - 8#64 - BitVec.ofNat 64 8 = T - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), e8, show T.toNat - 8 - 8 = T.toNat - 16 by lia, ← e16,
    memRegion_split_below (lo := lo) (r := T - 16#64) (n := 8) (by lia), show T - 16#64 - BitVec.ofNat 64 8 = T - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), e16, show T.toNat - 16 - 8 = T.toNat - 24 by lia, ← e24]

/-- The number in the node beside a bound. -/
theorem num_low {w : BitVec 32} {i j c : Nat} (hc : c < 2 ^ 32) (hw : w = BitVec.ofNat 32 i) (hi : i < 2 ^ 32) (h : w.ult (BitVec.ofNat 32 c) = true) (hj : i = j) : j < c := by
  rw [hw, BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hc] at h
  rw [← hj]; exact h

theorem num_high {w : BitVec 32} {i c : Nat} (hc : c < 2 ^ 32) (hw : w = BitVec.ofNat 32 i) (hi : i < 2 ^ 32) (h : w.ult (BitVec.ofNat 32 c) = false) : c ≤ i := by
  rw [hw, BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hc] at h
  exact Nat.not_lt.1 h

/-- A variable's number fits a unit. -/
theorem num_fits {st : Store} (hwf : st.WF2) {v i T : Nat} (hv : st.viewE? v = some (.fvar i T)) : i < 2 ^ 32 := by
  obtain ⟨ent, hent, hn1⟩ := ConLecheX86.Prove.F11.entry_of_viewE hv
  have h := hwf.fits v ent hent
  rw [hn1] at h
  simpa [Node.fits] using h

theorem stands_no {σ : RState} {p : Nat} (h : ∀ v i T, σ.opened[p]? = some v → σ.store.viewE? v = some (.fvar i T) → i < mqName) : σ.mqStands p = false := by
  unfold RState.mqStands Store.mqStandsAt
  cases hv : σ.opened[p]? with
  | none => rfl
  | some v =>
    show σ.store.mqHigh v = false
    unfold Store.mqHigh
    split
    · rename_i i T hx
      exact decide_eq_false (Nat.not_le.2 (h v i T hv hx))
    · rfl

theorem stands_yes {σ : RState} {p : Nat} {v i T : Nat} (h : σ.opened[p]? = some v) (hv : σ.store.viewE? v = some (.fvar i T)) (hi : mqName ≤ i) : σ.mqStands p = true := by
  unfold RState.mqStands Store.mqStandsAt
  rw [h]
  show σ.store.mqHigh v = true
  unfold Store.mqHigh
  rw [hv]; exact decide_eq_true hi

include hk

set_option maxHeartbeats 1000000 in
theorem r_entry (hnm : 32 ≤ nm) : (moveCuts hc y R ra t nm).Region (Out nm y R ra t) .entry := by
  xenter hk
  obtain ⟨hr, he, hdi, hsi, hdx⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨ha, hb, hd, hla, hlb⟩, hrep, -⟩, ⟨hacc, -⟩, -⟩ := id he
  have hS : s.regs.r14.toBitVec = y.S := by rw [hr.saved.2.2.2.2.1]; exact h14
  have hBB : s.regs.r15.toBitVec = y.B := by rw [hr.saved.2.2.2.2.2]; exact h15
  have hw : WrOK s.regs.r14.toBitVec 4096 := by rw [hS]; exact hacc.1.1
  have hB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [hBB]; exact hacc.1.2.1
  have hkept := hrep.2.2.2.2
  have hT := hc.tab hkept
  have hW : RdOK (s.regs.r14.toBitVec + 277872640#64) (4 * 262144) := by rw [hS, ← hT.len]; exact hc.acc hacc.2.2.2.2
  simp only [TopM, cellsM]
  rw [← hS, ← hBB]
  obtain ⟨X, hX⟩ : ∃ X, BitVec.setWidth 64 y.σ.hm.w.mqPlace = X := ⟨_, rfl⟩
  have hXn : X.toNat = y.σ.hm.w.mqPlace.toNat := by
    rw [← hX, BitVec.toNat_setWidth]; have := y.σ.hm.w.mqPlace.isLt; lia
  have hnone : y.σ.mqStands y.σ.hm.w.mqPlace.toNat = false → Plain y (-1) y.σ.hm.w.mqGate y.σ.hm.w.mqCred := fun h => move_none h
  have hlen := hT.le
  have htop := hT.top
  have hwf := hrep.1.wf
  xrun hk
  ·
    rename_i h1
    rw [hX, BitVec.ult_eq_decide, decide_eq_false_iff_not, hXn, htop] at h1
    xcut (.none)
    case pre => exact ⟨⟨hr.rsp, hr.saved, hr.df, ⟨hr.kept.1, hr.kept.2.1, hr.kept.2.2.1, hr.kept.2.2.2⟩⟩, he, hnone (stands_no fun v i T hv => by rw [List.getElem?_eq_none (by lia)] at hv; exact nomatch hv)⟩
    case mem => simp only [TopM, cellsM]; rw [← hS, ← hBB]; xsep hm
  rename_i h1 _ _
  rw [hX, BitVec.ult_eq_decide, decide_eq_true_eq, hXn, htop] at h1
  obtain ⟨v, hv⟩ : ∃ v, y.σ.opened[y.σ.hm.w.mqPlace.toNat]? = some v := ⟨_, List.getElem?_eq_getElem h1⟩
  have hnode := hT.node _ v hv
  unfold cwd at hnode
  have a0 : AtC s.regs.r14.toBitVec _ _ := AtC.word (k := 0) (c := 277872640) hXn (by lia) (by decide) (by lia)
  have r0 : RdOK _ 4 := hW.within a0.within
  have b0 : 4 * y.σ.hm.w.mqPlace.toNat + 0 < (hc.ws y.x.kept).length := by rw [hT.len]; lia
  rw [hX]
  refine rd_in (rdC rfl a0 (by xent) b0) fun hr0 => ?_
  rw [show s.regs.r14.toBitVec + X <<< 4 + BitVec.ofNat 64 277872640 = s.regs.r14.toBitVec + X <<< 4 + 277872640#64 from rfl] at hr0 r0
  xrun hk
  ·
    rename_i h2
    have hv0 : v = 0 := by rw [← hnode, Nat.add_zero, h2]; rfl
    xcut (.none)
    case pre =>
      refine ⟨⟨hr.rsp, hr.saved, hr.df, ⟨hr.kept.1, hr.kept.2.1, hr.kept.2.2.1, hr.kept.2.2.2⟩⟩, he, hnone (stands_no fun v' i T hv' hT' => ?_)⟩
      rw [hv] at hv'; cases hv'
      rw [hv0] at hT'
      exact absurd (ConLecheX86.Link.viewE_pos hwf hT') (Nat.lt_irrefl 0)
    case mem => simp only [TopM, cellsM]; rw [← hS, ← hBB]; xsep hm
  rename_i h2
  have hv0 : v ≠ 0 := fun h0 => by
    rw [h0, Nat.add_zero] at hnode
    rw [BitVec.eq_of_toNat_eq (y := 0#32) hnode] at h2
    exact nomatch h2
  obtain ⟨T, hview⟩ := hT.name _ v hv hv0
  have hsn : v + 6 ≤ y.x.img.us.length := (ConLecheX86.F2.Prove.F11.viewE_span hrep.1.wf2 hrep.1.arena hview).2
  have hfld := ConLecheX86.F2.Roots.ViewE.fields_of_view2 hrep.1.arena hview
  obtain ⟨-, -, hlen32, -, hv32⟩ := live_facts hrep.1 (show LiveE y.σ.store v from Option.isSome_iff_exists.2 ⟨_, hview⟩)
  obtain ⟨V, hV⟩ : ∃ V, BitVec.setWidth 64 ((hc.ws y.x.kept).getD (4 * y.σ.hm.w.mqPlace.toNat) 0#32) = V := ⟨_, rfl⟩
  have hVn : V.toNat = v := by rw [← hV, ← hnode, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))
  rw [hV]
  have hsV : V.toNat + 6 ≤ y.x.img.us.length := by rw [hVn]; exact hsn
  rw [← hVn] at hfld
  generalize Flags.logic _ _ = fl0
  have hi32 := num_fits hrep.1.wf2 hview
  obtain ⟨hT1, hT2⟩ := kids hwf hview
  obtain ⟨hui, -⟩ := unpack hfld hi32 (hT2.lt32 hwf)
  have hdxn : s.regs.rdx.toBitVec.toNat = y.a.d := by rw [hdx]; exact hd
  have hshut : X.ult s.regs.rdx.toBitVec = true → y.σ.mqStands y.σ.hm.w.mqPlace.toNat = true → (y.σ.store.top < y.σ.hm.w.mqGate.toNat ∨ y.σ.store.cap < y.σ.store.top + mqRoom ∨
      y.σ.store.lbr y.a.a ≠ 0 ∨ y.σ.store.lbr y.a.b ≠ 0 ∨ 2 ^ 29 < y.a.d) → Plain y y.σ.hm.w.mqPlace y.σ.hm.w.mqGate (cred y.σ) := fun h hs hg => by
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, hXn, hdxn] at h
    exact move_shut hs (Nat.not_le.2 h) hg
  have htop64 : (BitVec.ofNat 64 y.x.img.top).toNat = y.σ.store.top := by
    rw [hrep.1.top, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hrep.1.wf2.top_le (Nat.le_trans (Nat.le_of_eq hrep.1.arena.len.symm) hlen32)) (by decide))
  have htopg : (BitVec.ofNat 64 y.x.img.top).ult y.σ.hm.w.mqGate = true → y.σ.store.top < y.σ.hm.w.mqGate.toNat := fun h => by
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, htop64] at h; exact h
  have hdeep : (536870912#64).ult s.regs.rdx.toBitVec = true → 2 ^ 29 < y.a.d := fun h => by
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, hdxn] at h; exact h
  have hdin : s.regs.rdi.toBitVec.toNat = y.a.a := by rw [hdi]; exact ha
  have hsin : s.regs.rsi.toBitVec.toNat = y.a.b := by rw [hsi]; exact hb
  xrun hk
  ·
    rename_i h3
    xcut (.none)
    case pre =>
      refine ⟨⟨hr.rsp, hr.saved, hr.df, ⟨hr.kept.1, hr.kept.2.1, hr.kept.2.2.1, hr.kept.2.2.2⟩⟩, he, hnone (stands_no fun v' i T' hv' hT' => ?_)⟩
      rw [hv] at hv'; cases hv'
      rw [hview] at hT'
      exact num_low (c := 2147483647) (by decide) hui hi32 h3 (NodeE.fvar.inj (Option.some.inj hT')).1
    case mem => simp only [TopM, cellsM]; rw [← hS, ← hBB]; xsep hm
  ·
    rename_i h3 h4
    have h5 : y.a.d ≤ y.σ.hm.w.mqPlace.toNat := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hXn, hdxn] at h4
      exact Nat.not_lt.1 h4
    have h6 := stands_yes (σ := y.σ) hv hview (num_high (c := 2147483647) (by decide) hui hi32 h3)
    xcut (.no y.σ.hm.w.mqPlace y.σ.hm.w.mqGate y.σ.hm.w.mqCred)
    case pre => exact ⟨⟨hr.rsp, hr.saved, hr.df, ⟨hr.kept.1, hr.kept.2.1, hr.kept.2.2.1, hr.kept.2.2.2⟩⟩, he, move_deep h6 h5⟩
    case mem => simp only [TopM, cellsM]; rw [← hS, ← hBB]; xsep hm
  ·
    rename_i h3 h4 h5
    have h6 := stands_yes (σ := y.σ) hv hview (num_high (c := 2147483647) (by decide) hui hi32 h3)
    xcut (.no y.σ.hm.w.mqPlace y.σ.hm.w.mqGate (cred y.σ))
    case pre => exact ⟨⟨hr.rsp, hr.saved, hr.df, ⟨hr.kept.1, hr.kept.2.1, hr.kept.2.2.1, hr.kept.2.2.2⟩⟩, he, hshut h4 h6 (.inl (htopg h5))⟩
    case mem => simp only [TopM, cellsM]; rw [← hS, ← hBB]; xsep hm
  ·
    rename_i h3 h4 h5 h7
    have h6 := stands_yes (σ := y.σ) hv hview (num_high (c := 2147483647) (by decide) hui hi32 h3)
    xcut (.no y.σ.hm.w.mqPlace y.σ.hm.w.mqGate (cred y.σ))
    case pre => exact ⟨⟨hr.rsp, hr.saved, hr.df, ⟨hr.kept.1, hr.kept.2.1, hr.kept.2.2.1, hr.kept.2.2.2⟩⟩, he, hshut h4 h6 (.inr (.inr (.inr (.inr (hdeep h7)))))⟩
    case mem => simp only [TopM, cellsM]; rw [← hS, ← hBB]; xsep hm
  rename_i h3 h4 h5 h7
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.1 hla
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.1 hlb
  obtain ⟨-, hdi3, -, -, -⟩ := live_facts hrep.1 hla
  obtain ⟨-, hsi3, -, -, -⟩ := live_facts hrep.1 hlb
  rw [← hdin] at hdi3
  rw [← hsin] at hsi3
  have hlbr : BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)) ||| BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32 >>> 16)) = 0#32 →
      y.σ.store.lbr y.a.a = 0 ∧ y.σ.store.lbr y.a.b = 0 := fun h => by
    obtain ⟨h8, h9⟩ := BitVec.or_eq_zero_iff.1 h
    rw [hdin] at h8; rw [hsin] at h9
    exact ⟨ConLecheX86.F2.Prove.F7.Infer.Body.App.lbr_zero hrep.1 hva h8, ConLecheX86.F2.Prove.F7.Infer.Body.App.lbr_zero hrep.1 hvb h9⟩
  have hlbr' : y.σ.store.lbr y.a.a = 0 → y.σ.store.lbr y.a.b = 0 → BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)) ||| BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32 >>> 16)) = 0#32 := fun h8 h9 => by
    rw [hdin, hsin]
    exact BitVec.or_eq_zero_iff.2 ⟨BitVec.eq_of_toNat_eq ((ConLecheX86.F2.Prove.F7.Infer.Body.App.rng_lbr hrep.1 hva).trans h8), BitVec.eq_of_toNat_eq ((ConLecheX86.F2.Prove.F7.Infer.Body.App.rng_lbr hrep.1 hvb).trans h9)⟩
  xstep 4
  ·
    rename_i h8
    have h6 := stands_yes (σ := y.σ) hv hview (num_high (c := 2147483647) (by decide) hui hi32 h3)
    xcut (.no y.σ.hm.w.mqPlace y.σ.hm.w.mqGate (cred y.σ))
    case pre =>
      refine ⟨⟨hr.rsp, hr.saved, hr.df, ⟨hr.kept.1, hr.kept.2.1, hr.kept.2.2.1, hr.kept.2.2.2⟩⟩, he, hshut h4 h6 (.inr (.inr ?_))⟩
      by_cases h9 : y.σ.store.lbr y.a.a = 0
      · refine .inr (.inl fun h10 => ?_)
        rw [hlbr' h9 h10] at h8; exact nomatch h8
      · exact .inl h9
    case mem => simp only [TopM, cellsM]; rw [← hS, ← hBB]; xsep hm
  rename_i h8
  obtain ⟨hla0, hlb0⟩ := hlbr h8
  generalize Flags.logic _ _ = fl1
  have hroom : ∀ {q : Bool}, BitVec.ult (BitVec.ofNat 64 y.x.img.limit - BitVec.ofNat 64 y.x.img.top) 1048576#64 = q → q = decide (y.σ.store.cap < y.σ.store.top + mqRoom) := fun {q} h => by
    have h9 := hrep.1.wf2.top_le
    have h10 : y.σ.store.cap ≤ 2 ^ 32 := by rw [← hrep.1.arena.len]; exact hlen32
    have h11 : (BitVec.ofNat 64 y.x.img.limit).toNat = y.σ.store.cap := by rw [hrep.1.limit, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h10 (by decide))
    rw [← h, BitVec.ult_eq_decide, BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [h11, htop64]; exact h9)), h11, htop64, show (1048576#64).toNat = mqRoom from rfl]
    exact decide_eq_decide.2 (by lia)
  xstep 4
  ·
    rename_i h9
    have h6 := stands_yes (σ := y.σ) hv hview (num_high (c := 2147483647) (by decide) hui hi32 h3)
    xcut (.no y.σ.hm.w.mqPlace y.σ.hm.w.mqGate (cred y.σ))
    case pre => exact ⟨⟨hr.rsp, hr.saved, hr.df, ⟨hr.kept.1, hr.kept.2.1, hr.kept.2.2.1, hr.kept.2.2.2⟩⟩, he, hshut h4 h6 (.inr (.inl (of_decide_eq_true (hroom h9).symm)))⟩
    case mem => simp only [TopM, cellsM]; rw [← hS, ← hBB]; xsep hm
  rename_i h9
  have h6 := stands_yes (σ := y.σ) hv hview (num_high (c := 2147483647) (by decide) hui hi32 h3)
  obtain ⟨hpw, hlow⟩ := try_rd nm y t he hnm
  rw [← hr.rsp] at hpw hlow
  rw [← hr.rsp, push_room hlow]
  have hrn := s.regs.rsp.toBitVec.isLt
  have w8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hpw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have w16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hpw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have w24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := hpw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hgate : ¬ (y.σ.store.top < y.σ.hm.w.mqGate.toNat ∨ y.σ.store.cap < y.σ.store.top + mqRoom ∨ y.σ.store.lbr y.a.a ≠ 0 ∨ y.σ.store.lbr y.a.b ≠ 0 ∨ 2 ^ 29 < y.a.d) := by
    rintro (h | h | h | h | h)
    · rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, htop64] at h5; exact h5 h
    · exact of_decide_eq_false (hroom h9).symm h
    · exact h hla0
    · exact h hlb0
    · rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hdxn] at h7; exact h7 h
  have hdeep' : ¬ y.a.d ≤ y.σ.hm.w.mqPlace.toNat := by
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, hXn, hdxn] at h4; exact Nat.not_le.2 h4
  have hR : ∀ {q : MachineData}, q.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64 → q.regs.rbx.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) →
      q.regs.rbp.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) → q.regs.r13 = s.regs.r13 → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → q.df = s.df → TryR y t q :=
    fun {q} e1 e2 e3 e4 e5 e6 e7 => ⟨by rw [e1, hr.rsp], by rw [e2]; exact ConLecheX86.Prove.F7.zx32 hdin (hla.lt32 hwf), by rw [e3]; exact ConLecheX86.Prove.F7.zx32 hsin (hlb.lt32 hwf),
      e4.trans hr.saved.2.2.2.1, e5.trans hr.saved.2.2.2.2.1, e6.trans hr.saved.2.2.2.2.2, e7.trans hr.df, ⟨hr.kept.1, hr.kept.2.1, hr.kept.2.2.1, hr.kept.2.2.2⟩⟩
  xrun hk
  ·
    rename_i h10
    have h11 : (cred y.σ).toNat ≤ 2048 := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not] at h10; exact Nat.not_lt.1 h10
    xcut (.look (cred y.σ).toNat)
    case pre => exact ⟨hR rfl rfl rfl rfl rfl rfl rfl, he, ⟨h6, hdeep', hgate, (Nat.min_eq_left h11).symm⟩, rfl, hdin⟩
    case mem => simp only [TryM, cellsM, SavedM]; rw [← hS, ← hBB, ← hr.rsp, ← hr.saved.1, ← hr.saved.2.1, ← hr.saved.2.2.1]; xsep hm
  ·
    rename_i h10
    have h11 : 2048 ≤ (cred y.σ).toNat := by
      rw [BitVec.ult_eq_decide, decide_eq_true_eq] at h10; exact Nat.le_of_lt h10
    xcut (.look 2048)
    case pre => exact ⟨hR rfl rfl rfl rfl rfl rfl rfl, he, ⟨h6, hdeep', hgate, (Nat.min_eq_right h11).symm⟩, trivial, hdin⟩
    case mem => simp only [TryM, cellsM, SavedM]; rw [← hS, ← hBB, ← hr.rsp, ← hr.saved.1, ← hr.saved.2.1, ← hr.saved.2.2.1]; xsep hm

end ConLecheX86.F2.Prove.F7.Moved
