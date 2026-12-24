import ConLecheX86.F2.Prove.F7.DomMatchLv.DomTop

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F5c (LPLists u32Of ULoc)
open ConLecheX86.Hand.Prove.F7.DomMatch.Go (GoA GoCells goC goNeed goModel any_of fits_app)
open ConLecheX86.F2.Prove.F5.HLB (view_of_decodeE kids_of_decodeE)

namespace ConLecheX86.F2.Prove.F7.DomMatchLv

open Code

variable [XHost]

omit [XHost] in
/-- The level of a sort. -/
theorem sort_kid {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h u : Handle} (hv : st.viewE? h = some (.sort u)) :
    (st.decodeL u).isSome ∧ (BitVec.setWidth 64 (img.us.getD (h + 2) 0#32)).toNat = u := by
  have hs := decodeE_isSome_of_view hok.wf hv
  rw [decodeE_of_view hok.wf hv] at hs
  simp only [Option.isSome_map] at hs
  exact ⟨hs, unit_val (u64At_pack ((hdrE hok hv).2.2.2.2 : u64At _ _ = pack u 0) (lv32 hok hs) (by decide)).1 (lv32 hok hs)⟩

set_option maxHeartbeats 4000000 in
/-- A sort: the levels by `lvl_match`. -/
theorem rd_sort {k : Nat} (hk : XInfixAt codeM k) (hlv : lvlC.Meets 0 (Kraken.Labels.label! "lvl_match")) (n : Nat) (x : LvA) (R : SepProp) (ra : Int64) (t : MachineData)
    (u v : Nat) : (dcuts n x R ra t).Region ((dmBelow n).Outcome 0 x R ra t) (.sort u v) := by
  obtain ⟨O, hO⟩ : ∃ O, O = (dmBelow n).Outcome 0 x R ra t := ⟨_, rfl⟩
  rw [← hO]
  xenter hk
  obtain ⟨hAt, ⟨hg, hlp⟩, hv, hvt⟩ := hpre
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, hok, hlim, hLs, ⟨⟨hrB, hrS, hrA, hsa⟩, hLa⟩, hstk, h10, h11⟩, hneed, hn, hmod, hft⟩ := hAt
  have hl1 := (hdrE hok hv).1
  have hl2 := (hdrE hok hvt).1
  obtain ⟨hdu, hu⟩ := sort_kid hok hv
  obtain ⟨hdv, hv'⟩ := sort_kid hok hvt
  have hj : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by omega
  have hjt : s.regs.rsi.toBitVec.toNat + 2 < x.img.us.length := by omega
  have hsv := hsaved
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  simp only [DMem, dmBelow, dmLvC, GoCells, MachineData.noMem]
  rw [← h14, ← h15]
  have hcap : x.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  xrun hk
  refine ConLecheX86.Prove.Env.InstallCv.exit_tail hlv (x := x) (R := R) (ra := ra) (by decide) ?_ hal hdf
    ⟨hok, hlim, hLs, by dsimp only; rw [hu]; exact hdu, by dsimp only; rw [hv']; exact hdv⟩ ⟨⟨hrB, hrS, hrA, hsa⟩, hLa⟩ hstk ?_
  · intro m hm
    simp only [lvlC, GoCells, MachineData.noMem]
    rw [memRegion_zero, hsp]
    rw [hsp] at hm
    xsep hm
  · intro m st _ h
    rw [hO]
    refine Or.inl (dm_tail h hsp hsv Kept.intro (fun _ _ h => h) ?_ (fun _ h => h) ?_)
    · intro m' hm'
      simp only [lvlC, GoCells, MachineData.noMem] at hm' ⊢
      rw [h14, h15, hsp] at hm'
      exact hm'
    · rintro ⟨r1, r2, r3, r4, r5⟩
      refine ⟨?_, r4.trans h10, r5.trans h11⟩
      rw [hmod]
      simp only [dmModel, dmM]
      rw [dl_sort hlp hv hvt]
      dsimp only at r1
      rw [hu, hv'] at r1
      exact r1

omit [XHost] in
/-- The parts of an application. -/
theorem app_kids {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h f a : Handle} (hv : st.viewE? h = some (.app f a)) :
    f < h ∧ a < h ∧ (st.decodeE f).isSome ∧ (st.decodeE a).isSome ∧ (BitVec.setWidth 64 (img.us.getD (h + 1) 0#32)).toNat = f ∧
      (BitVec.setWidth 64 (img.us.getD (h + 2) 0#32)).toNat = a := by
  obtain ⟨h1, h2, h3, h4⟩ := kids_of_decodeE (decodeE_isSome_of_view hok.wf hv) hv
  have hF : _ ∧ _ := (hdrE hok hv).2.2.2.2
  exact ⟨h1, h2, h3, h4, unit_val hF.1 (kid_facts2 hok h3).2.2, unit_val hF.2 (kid_facts2 hok h4).2.2⟩

set_option maxHeartbeats 4000000 in
/-- The function of an application, by a jump. -/
theorem rd_f {k : Nat} (hk : XInfixAt codeM k) (n : Nat) (x : LvA) (R : SepProp) (ra : Int64) (t : MachineData) (f a f' a' : Nat) :
    (dcuts n x R ra t).Region ((dmBelow n).Outcome 0 x R ra t) (.f f a f' a') := by
  obtain ⟨O, hO⟩ : ∃ O, O = (dmBelow n).Outcome 0 x R ra t := ⟨_, rfl⟩
  rw [← hO]
  xenter hk
  obtain ⟨hAt, ⟨hg, hlp⟩, ⟨hv, hvt⟩, hmdl⟩ := hpre
  have hAt0 := hAt
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, hok, hlim, hLs, ⟨⟨hrB, hrS, hrA, hsa⟩, hLa⟩, hstk, h10, h11⟩, hneed, hn, hmod, hft⟩ := hAt
  have hl1 := (hdrE hok hv).1
  have hl2 := (hdrE hok hvt).1
  obtain ⟨hf, -, hdf1, -, ef, -⟩ := app_kids hok hv
  obtain ⟨-, -, hdf1', -, ef', -⟩ := app_kids hok hvt
  have hj : s.regs.rdi.toBitVec.toNat + 1 < x.img.us.length := by omega
  have hjt : s.regs.rsi.toBitVec.toNat + 1 < x.img.us.length := by omega
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  simp only [DMem, dmBelow, dmLvC, GoCells, MachineData.noMem]
  rw [← h14, ← h15]
  have hcap : x.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  xrun hk
  xcut .top
  · refine ⟨DAt.tail hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp only; rw [ef]; exact hdf1) (by dsimp only; rw [ef']; exact hdf1') hneed.2.2.2.2.2.1
      (by dsimp only; rw [ef]; exact Nat.lt_trans hf hn) ?_ (by dsimp only; rw [ef]; exact (fits_app hok.wf hneed.2.2.2.1 hv hft).1), hg⟩
    rw [hmdl]; simp only [dmModel]; rw [ef, ef']
  · refine dm_mem h14 h15 ?_
    simp only [DCells]
    exact hm
  · show ((BitVec.setWidth 64 _).toNat + 2) * 2 ^ 80 < (s.regs.rdi.toBitVec.toNat + 1) * 2 ^ 80 + 7
    rw [ef]
    have h1 : (f + 2) * 2 ^ 80 ≤ (s.regs.rdi.toBitVec.toNat + 1) * 2 ^ 80 := Nat.mul_le_mul_right _ (Nat.succ_le_succ hf)
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_add_of_pos_right (by decide))

set_option maxHeartbeats 4000000 in
/-- An argument that is known: compared by handle. -/
theorem rd_cut {k : Nat} (hk : XInfixAt codeM k) (n : Nat) (x : LvA) (R : SepProp) (ra : Int64) (t : MachineData) (f a f' a' : Nat) :
    (dcuts n x R ra t).Region ((dmBelow n).Outcome 0 x R ra t) (.cut f a f' a') := by
  obtain ⟨O, hO⟩ : ∃ O, O = (dmBelow n).Outcome 0 x R ra t := ⟨_, rfl⟩
  rw [← hO]
  xenter hk
  obtain ⟨hAt, ⟨hg, hlp⟩, ⟨hv, hvt⟩, hc32, h8, hmdl⟩ := hpre
  have hAt0 := hAt
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, hok, hlim, hLs, ⟨⟨hrB, hrS, hrA, hsa⟩, hLa⟩, hstk, h10, h11⟩, hneed, hn, hmod, hft⟩ := hAt
  obtain ⟨-, -, -, hda', -, -⟩ := app_kids hok hvt
  have ha32 : s.regs.r8.toBitVec.toNat < 2 ^ 32 := by rw [h8]; exact (kid_facts2 hok hda').2.2
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by have := hstk.1; simpa using this
  have hsv := hsaved
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  simp only [DMem, dmBelow, dmLvC, GoCells, MachineData.noMem]
  rw [← h14, ← h15]
  have hcmp : ∀ (a b : BitVec 64), a.toNat < 2 ^ 32 → b.toNat < 2 ^ 32 → (BitVec.setWidth 32 a = BitVec.setWidth 32 b ↔ a.toNat = b.toNat) := by
    intro a b ha hb
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_setWidth] at this; omega
    · intro h; exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth, h])
  xrun hk
  ·
    have he := (hcmp _ _ hc32 ha32).1 ‹BitVec.setWidth 32 s.regs.rcx.toBitVec = BitVec.setWidth 32 s.regs.r8.toBitVec›
    xcut (.f f a f' a')
    · refine ⟨DAt.same hAt0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hg, hlp⟩, ⟨hv, hvt⟩, ?_⟩
      rw [he, h8, beq_self_eq_true, Bool.true_and] at hmdl
      exact hmdl
    · refine dm_mem h14 h15 ?_
      simp only [DCells]
      exact hm
    · show (s.regs.rdi.toBitVec.toNat + 1) * 2 ^ 80 + 7 < (s.regs.rdi.toBitVec.toNat + 1) * 2 ^ 80 + 8
      exact Nat.lt_succ_self _
  ·
    have hb := ‹(BitVec.setWidth 32 s.regs.rcx.toBitVec == BitVec.setWidth 32 s.regs.r8.toBitVec) = false›
    have hne : s.regs.rcx.toBitVec.toNat ≠ a' := fun h => (beq_eq_false_iff_ne.1 hb) ((hcmp _ _ hc32 ha32).2 (h.trans h8.symm))
    xend
    rw [hO]
    refine dm_ret (by rw [hsp]) hdf hsv Kept.intro h10 h11 ?_ (dm_mem_ret hsp h14 h15 ?_)
    · rw [hmod, hmdl, beq_eq_false_iff_ne.2 hne]; rfl
    · simp only [DCells]
      exact hm

end ConLecheX86.F2.Prove.F7.DomMatchLv
