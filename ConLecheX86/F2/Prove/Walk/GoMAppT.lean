import ConLecheX86.F2.Prove.Walk.GoMBase
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.GoMCuts
import ConLecheX86.F2.Prove.Walk.GoMemoLemmas
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.Walk.LbrApp
import ConLecheX86.F2.Prove.Walk.GoMApp
import ConLecheX86.F2.Prove.Store.Behind
import ConLecheX86.F2.Prove.Store.MkApp2Tags
import ConLecheX86.F2.Prove.Walk.GoMOut
import ConLecheX86.Hand.F2.HdrMask5

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoM

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

/-- **The end of a visit that writes its slot itself**: the frame popped, the slot of the visit holds the key, the generation and the result. -/
theorem put_end {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hargs : (goMC V dm true dd).args x t.noMem) (hdd : dd < 2 ^ 64) (h24 : 24 ≤ dd) (c : St V) {r : Nat} (res : BitVec 32)
    (hres : res.toNat = r) (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hax : st.regs.rax.toBitVec.toNat = r)
    (hrun : Run x t.noMem r c.st) (hc : StOK x t.regs.r14.toBitVec c)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        memRegion (t.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 (dd - 24)) (dd - 24)) ∗
      (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec (St.put x t c res) ∗ R))) :
    Post V dm dd x R ra t ⟨st, ra⟩ := by
  refine go_ret (v := ra.toBitVec) hdd (St.put x t c res) hrsp hdf hsaved hkept ?_ ?_ ?_
  · show Run x t st.regs.rax.toBitVec.toNat c.st
    rw [hax]; exact hrun
  · exact StOK.put (t := t.noMem) hc hargs hrun hres
  · exact Satisfies.mono (sepConj_mono_right (sepConj_mono_left (fold3 h24 hdd))) hm

open ConLecheX86.F2.Prove.Store (Behind.behind_none Behind.behind_read Behind.behind_hit Behind.behind_miss Behind.max_reg Behind.unit_back Behind.tag_five)

set_option maxHeartbeats 16000000 in
theorem r_appA {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2}
    {dm dd : Nat} (cal : CalleesM V dm)
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (c : St V) (f' a' : Nat)
    :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.appA c f' a') := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hbx, hax, hcont, hf', ha', hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, hr13x, -⟩ :=
    id hargs
  simp only at hdi32 hdec hsi1 hcut hrsp hsa hva hwW
  have hlo13 : BitVec.setWidth 32 s.regs.r13.toBitVec = x.gen := by
    rw [h13, show t.regs.r13.toBitVec = BitVec.setWidth 64 x.gen from hr13x rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have := x.gen.isLt
    omega
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; omega
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hf2, hfw, hf32⟩ := MkApp.kid_facts2 hc.ok hf'
  obtain ⟨ha2, haw, ha32⟩ := MkApp.kid_facts2 hc.ok ha'
  have hsa' := hsa.of_grow hc.grow
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa'.state
  have hB : WrOK s.regs.r15.toBitVec (4 * c.img.us.length) := by rw [h15]; exact hsa'.arena
  have hws : c.img.us.length ≤ 2 ^ 32 := hc.ok.arena.len ▸ hc.ok.wf2.cap_le
  have hpow : c.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hc.ok.tapp.lg_le
  have hrd : RdOK s.regs.rsp.toBitVec 32 := by
    have := StackOK.rd hstk hdd (j := 24) (n := 32) (by omega) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hsp]] at this
  have e24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hsp.symm
  have e16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; bv_omega
  have e8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; bv_omega
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; bv_omega
  have hsls := slotOf_lt (keyOf x t)
  have hAw : aWords = 2097152 := rfl
  have hKs : kSlots = 65536 := rfl
  have hJ : 2 * slotOf (keyOf x t) + 1 < c.ws.length := by
    rw [hc.wlen]; simp only [aWords, kWords, kSlots] at hsls ⊢; omega
  have hW : 16 * slotOf (keyOf x t) + 16 < 2 ^ 64 := by simp only [kSlots] at hsls; omega
  obtain ⟨Y, hY, hYe⟩ : ∃ Y : BitVec 64, Y.toNat = 16 * slotOf (keyOf x t) ∧ slotAddr x t = x.wbase + Y :=
    ⟨BitVec.ofNat 64 (16 * slotOf (keyOf x t)), by rw [BitVec.toNat_ofNat]; omega, rfl⟩
  have ho0 : (x.wbase + Y - x.wbase).toNat = 16 * slotOf (keyOf x t) := by bv_omega
  have ho8 : (x.wbase + Y + 8#64 - x.wbase).toNat = 16 * slotOf (keyOf x t) + 8 := by bv_omega
  have ho12 : (x.wbase + Y + 12#64 - x.wbase).toNat = 16 * slotOf (keyOf x t) + 12 := by bv_omega
  have i0 : Y.toNat / 8 = 2 * slotOf (keyOf x t) := by omega
  have i8 : (Y.toNat + 8) / 8 = 2 * slotOf (keyOf x t) + 1 := by omega
  have i12 : (Y.toNat + 12) / 8 = 2 * slotOf (keyOf x t) + 1 := by omega
  have r8 : (Y.toNat + 8) % 8 = 0 := by omega
  have r12 : (Y.toNat + 12) % 8 = 4 := by omega
  simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [e24, e16, e8, e0, ← h14, ← h15, hYe]
  xstep 6
  have hM := Behind.max_reg hax hbx hf32 ha32
  have hkey : s.regs.rax.toBitVec <<< 32 + s.regs.rbx.toBitVec = pack f' a' := ConLecheX86.F2.Prove.Walk.GoM.key_lea hbx hax hf32 ha32
  have hAs : (s.regs.rax.toBitVec <<< 32 >>> 32).toNat = a' := by
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, hax, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  generalize BitVec.setWidth 64 (if (BitVec.setWidth 32 s.regs.rax.toBitVec).ult (BitVec.setWidth 32 s.regs.rbx.toBitVec) = true
    then BitVec.setWidth 32 s.regs.rbx.toBitVec else BitVec.setWidth 32 s.regs.rax.toBitVec) = M at hM ⊢
  generalize s.regs.rax.toBitVec <<< 32 + s.regs.rbx.toBitVec = K at hkey ⊢
  generalize s.regs.rax.toBitVec <<< 32 = A0 at hAs ⊢
  have hM3 : (M + 3#64).toNat = max f' a' + 3 := by rw [BitVec.toNat_add, hM]; simp only [BitVec.toNat_ofNat]; omega
  have htopn : c.img.top < 2 ^ 64 := by have h1 := hc.ok.top; have h2 := hc.ok.wf2.top_le; have h3 := hc.ok.wf2.cap_le; omega
  xstep 3
  ·
    have hMt : M + 3#64 = BitVec.ofNat 64 c.img.top := by assumption
    have htop : max f' a' + 3 = c.img.top := by
      have h := congrArg BitVec.toNat hMt
      rwa [hM3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htopn] at h
    rw [hMt]
    simp only [MkApp.n_mk]
    xrun hk
    ·
      xend
      exact go_exh h14 h15 hdf (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩) (by
        rw [← sepConj_assoc] at hm; exact hm)
    ·
      have hroom : (BitVec.ofNat 64 (c.img.limit - 3)).ult (BitVec.ofNat 64 c.img.top) = false := by assumption
      have htop3 : c.img.top + 3 ≤ c.img.us.length := by
        have hlimw : c.img.limit = c.img.us.length := hc.ok.limit.trans hc.ok.arena.len.symm
        have hl := hc.ok.wf2.top_le
        have hcp := hc.ok.wf2.cap_le
        have h2 := hc.ok.wf2.top_two
        have ht := hc.ok.top
        have hli := hc.ok.limit
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hroom
        omega
      xrun hk
      xend
      have htopN : (BitVec.ofNat 64 c.img.top).toNat = c.img.top := by rw [BitVec.toNat_ofNat]; omega
      have hroom' : c.st.top + 3 ≤ c.st.cap := by rw [← hc.ok.top, ← hc.ok.arena.len]; exact htop3
      obtain ⟨st', hmk, hok'⟩ := hc.ok.new_app hf' ha' htop hroom' (MkApp.hdrApp5_ok hc.ok.arena hf' ha') (MkApp.hdrApp5_fvr _ _ _)
      have hgr := Grow2.new c.img f' a' (MkApp.hdrApp5 (c.img.us.getD f' 0) (c.img.us.getD a' 0))
      obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.mp hf'
      obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.mp ha'
      have hspec := mkApp2_spec hc.ok.wf hef hea hmk
      have hc1 := hc.maker hok' (cal.keep.app hmk hc.ok hok' hgr hc.vok) hc.vacc hgr hspec.2.1
      refine put_end (t := t) hargs hdd (by omega) _ (BitVec.setWidth 32 (BitVec.ofNat 64 c.img.top))
        (by rw [BitVec.toNat_setWidth, htopN, hc.ok.top]; exact Nat.mod_eq_of_lt (by rw [← hc.ok.top]; omega))
        (by show s.regs.rsp.toBitVec + 32#64 = _; rw [e0]; bv_omega) hdf ⟨rfl, hbp, h12, h13, h14, h15⟩
        (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩)
        (by show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 c.img.top))).toNat = _
            rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, htopN, hc.ok.top, Nat.mod_eq_of_lt (by rw [← hc.ok.top]; omega : c.st.top < 2 ^ 32)]
            exact Nat.mod_eq_of_lt (by rw [← hc.ok.top]; omega)) (hcont _ _ hmk) hc1 ?_
      rw [i0, i8, i12, r8, r12, hlo13, hkey, pack_loU, pack_hiU hf32, hbx, hAs, htopN, MkApp.hdr3_fold, ofNat_add_ofNat,
        ← e0, ← e16, ← e8, ← e24, h14, h15, ← hYe] at hm
      simp only [cellsAt, St.put, wPut, newImg2, HotImg.n, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
      xsep hm
  · have hne : max f' a' + 3 ≠ c.img.top := by
      intro h
      have h0 : (M + 3#64 == BitVec.ofNat 64 c.img.top) = false := by assumption
      have h1 : M + 3#64 = BitVec.ofNat 64 c.img.top := BitVec.eq_of_toNat_eq (by
        rw [hM3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htopn, h])
      rw [h1] at h0; simp at h0
    have hrdb := Behind.behind_read hc.ok hf' ha' hne
    have hb64 : (M + 3#64).toNat + 1 + 1 < c.img.us.length := by rw [hM3]; omega
    have hb0 : (M + 3#64).toNat < c.img.us.length := by omega
    have hMl : M.toNat < c.img.us.length := by rw [hM]; omega
    xstep 2
    ·
      have hz : u64At c.img.us (BitVec.toNat (M + 3#64) + 1) = K := by assumption
      obtain ⟨h1, h2⟩ := app_hit_units hkey hf32 ha32 hz
      have hiM := Behind.unit_back hM (by omega : max f' a' < 2 ^ 32)
      rw [hM3] at h1 h2
      xrun hk
      ·
        have hn5 : (BitVec.setWidth 8 (c.img.us.getD (BitVec.toNat ((M + 3#64) * 4#64 - 12#64) / 4) 0#32) == 5#8) = false := by assumption
        rw [hiM] at hn5
        simp only [beq_eq_false_iff_ne, ne_eq] at hn5
        have hn5' : ¬ (c.img.us.getD (max f' a') 0#32).toNat % 256 = 5 := fun h => hn5 (Behind.tag_five.mpr h)
        have hr6 : (1#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (c.img.us.getD (BitVec.toNat ((M + 3#64) * 4#64 - 12#64) / 4) 0#32)) - 6#32) = true := by assumption
        rw [MkApp.tag_range6, hiM] at hr6
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hr6
        xcut (.appT c f' a')
        · exact ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hkey, Behind.behind_miss hc.ok hf' ha' (fun h => by
            have h7 : 5 ≤ (c.img.us.getD (max f' a') 0#32).toNat % 256 ∧ (c.img.us.getD (max f' a') 0#32).toNat % 256 ≤ 7 := h.1
            omega), hcont, hf', ha', hc⟩
        · rw [← e0, ← e16, ← e8, ← e24, h14, h15, ← hYe] at hm
          simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
          xsep hm
      ·
        have hr : (BitVec.setWidth 8 (c.img.us.getD (BitVec.toNat (M + 3#64)) 0#32) == 5#8) = false := by assumption
        rw [hM3] at hr
        simp only [beq_eq_false_iff_ne, ne_eq] at hr
        xcut (.appT c f' a')
        · exact ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hkey, Behind.behind_miss hc.ok hf' ha' (fun h => hr (Behind.tag_five.mpr h.2.1)), hcont, hf', ha', hc⟩
        · rw [← e0, ← e16, ← e8, ← e24, h14, h15, ← hYe] at hm
          simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
          xsep hm
      ·
        have hr5 : BitVec.setWidth 8 (c.img.us.getD (BitVec.toNat (M + 3#64)) 0#32) = 5#8 := by assumption
        rw [hM3] at hr5
        have hr6 : (1#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (c.img.us.getD (BitVec.toNat ((M + 3#64) * 4#64 - 12#64) / 4) 0#32)) - 6#32) = false := by assumption
        rw [MkApp.tag_range6, hiM] at hr6
        simp only [Bool.not_eq_false', decide_eq_true_eq] at hr6
        have hmk := Behind.behind_hit hc.ok hf' ha' hne
          (show 5 ≤ (c.img.us.getD (max f' a') 0#32).toNat % 256 ∧ (c.img.us.getD (max f' a') 0#32).toNat % 256 ≤ 7 by omega) (Behind.tag_five.mp hr5) h1 h2
        xend
        refine put_end (t := t) hargs hdd (by omega) c (BitVec.setWidth 32 (M + 3#64))
          (by rw [BitVec.toNat_setWidth, hM3]; exact Nat.mod_eq_of_lt (by omega))
          (by show s.regs.rsp.toBitVec + 32#64 = _; rw [e0]; bv_omega) hdf ⟨rfl, hbp, h12, h13, h14, h15⟩
          (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩)
          (by show (BitVec.setWidth 64 (BitVec.setWidth 32 (M + 3#64))).toNat = _
              simp only [BitVec.toNat_setWidth, hM3]; omega) (hcont _ _ hmk) hc ?_
        rw [i0, i8, i12, r8, r12, hlo13, ← e0, ← e16, ← e8, ← e24, h14, h15, ← hYe] at hm
        simp only [cellsAt, St.put, wPut, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
        xsep hm
      ·
        have hr : (BitVec.setWidth 8 (c.img.us.getD (BitVec.toNat (M + 3#64)) 0#32) == 5#8) = false := by assumption
        rw [hM3] at hr
        simp only [beq_eq_false_iff_ne, ne_eq] at hr
        xcut (.appT c f' a')
        · exact ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hkey, Behind.behind_miss hc.ok hf' ha' (fun h => hr (Behind.tag_five.mpr h.2.1)), hcont, hf', ha', hc⟩
        · rw [← e0, ← e16, ← e8, ← e24, h14, h15, ← hYe] at hm
          simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
          xsep hm
      ·
        have hr5 : BitVec.setWidth 8 (c.img.us.getD (BitVec.toNat (M + 3#64)) 0#32) = 5#8 := by assumption
        rw [hM3] at hr5
        have hy5 : BitVec.setWidth 8 (c.img.us.getD (BitVec.toNat ((M + 3#64) * 4#64 - 12#64) / 4) 0#32) = 5#8 := by assumption
        rw [hiM] at hy5
        have hy5' := Behind.tag_five.mp hy5
        have hmk := Behind.behind_hit hc.ok hf' ha' hne
          (show 5 ≤ (c.img.us.getD (max f' a') 0#32).toNat % 256 ∧ (c.img.us.getD (max f' a') 0#32).toNat % 256 ≤ 7 by omega) (Behind.tag_five.mp hr5) h1 h2
        xend
        refine put_end (t := t) hargs hdd (by omega) c (BitVec.setWidth 32 (M + 3#64))
          (by rw [BitVec.toNat_setWidth, hM3]; exact Nat.mod_eq_of_lt (by omega))
          (by show s.regs.rsp.toBitVec + 32#64 = _; rw [e0]; bv_omega) hdf ⟨rfl, hbp, h12, h13, h14, h15⟩
          (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩)
          (by show (BitVec.setWidth 64 (BitVec.setWidth 32 (M + 3#64))).toNat = _
              simp only [BitVec.toNat_setWidth, hM3]; omega) (hcont _ _ hmk) hc ?_
        rw [i0, i8, i12, r8, r12, hlo13, ← e0, ← e16, ← e8, ← e24, h14, h15, ← hYe] at hm
        simp only [cellsAt, St.put, wPut, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
        xsep hm
    ·
      have hz : (u64At c.img.us (BitVec.toNat (M + 3#64) + 1) == K) = false := by assumption
      have hna := app_notApp hkey hf32 hz
      xrun hk
      xcut (.appT c f' a')
      · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hkey, Behind.behind_miss hc.ok hf' ha' (fun h => hna ?_),
          hcont, hf', ha', hc⟩
        rw [hM3]; exact h.2.2
      · rw [← e0, ← e16, ← e8, ← e24, h14, h15, ← hYe] at hm
        simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
        xsep hm

set_option maxHeartbeats 8000000 in
theorem r_appT {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2}
    {dm dd : Nat} (cal : CalleesM V dm) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (c : St V) (f' a' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.appT c f' a') := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hkey, hnb, hcont, hf', ha', hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only at hdi32 hdec hsi1 hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; omega
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.mp hf'
  obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.mp ha'
  have hf32 : f' < 2 ^ 32 := handle_lt32 hc.ok.wf hef
  have ha32 : a' < 2 ^ 32 := handle_lt32 hc.ok.wf hea
  obtain ⟨hf2, hfw, -⟩ := MkApp.kid_facts2 hc.ok hf'
  obtain ⟨ha2, haw, -⟩ := MkApp.kid_facts2 hc.ok ha'
  have hsa' := hsa.of_grow hc.grow
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa'.state
  have hB : WrOK s.regs.r15.toBitVec (4 * c.img.us.length) := by rw [h15]; exact hsa'.arena
  have hT := hsa'.tapp
  have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec c.img := by rw [h14, h15]; exact hsa'
  have hsl3 := MkApp.slot_facts2 hc.ok (by omega)
  have hws : c.img.us.length ≤ 2 ^ 32 := hc.ok.arena.len ▸ hc.ok.wf2.cap_le
  have hlen : c.img.tapp.slots.length = c.img.tapp.n := hc.ok.tapp.len
  have hpow : c.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hc.ok.tapp.lg_le
  simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp]
  xrun hk
  have hhome : c.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey c.img.tapp (pack f' a')) < c.img.tapp.n :=
    HotImg.home_lt _ _ hc.ok.tapp.lg_pos hc.ok.tapp.lg_le
  have hdx : (BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * s.regs.r9.toBitVec) *
      (BitVec.ofNat 64 c.img.tapp.limit).unsigned) >>> 64)).toNat = c.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey c.img.tapp (pack f' a')) := by
    rw [hkey]; exact ConLecheX86.Hand.Prove.Store.HomeRange.home_rdx_limit c.img.tapp _ (Nat.le_of_lt hc.ok.tapp.limit_lt) hc.ok.tapp.lg_le
  generalize BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * s.regs.r9.toBitVec) *
      (BitVec.ofNat 64 c.img.tapp.limit).unsigned) >>> 64) = D at hdx ⊢
  have hidx : (D * 4#64).toNat / 4 = c.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey c.img.tapp (pack f' a')) := by
    rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]
    omega
  have hv3 : (c.img.tapp.slots.getD ((D * 4#64).toNat / 4) 0#32).toNat + 3 ≤ c.img.us.length := by
    rw [hidx]; exact hsl3 _ hhome
  have hb4 : (D * 4#64).toNat / 4 < c.img.tapp.slots.length := by rw [hidx, hlen]; exact hhome
  have hslot : c.img.tapp.slot (c.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey c.img.tapp (pack f' a'))) =
      (BitVec.setWidth 64 (c.img.tapp.slots.getD ((D * 4#64).toNat / 4) 0#32)).toNat := by
    rw [MkApp.zext_toNat, hidx]; rfl
  generalize hv : c.img.tapp.slots.getD ((D * 4#64).toNat / 4) 0#32 = v at hv3 hslot
  have hs0 : c.img.tapp.walk (c.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey c.img.tapp (pack f' a'))) 0 = c.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey c.img.tapp (pack f' a')) := by
    simp only [HotImg.walk, Nat.add_zero]; exact Nat.mod_eq_of_lt hhome
  xstep 1
  rw [hv]
  have hb64 : (BitVec.setWidth 64 v).toNat + 1 + 1 < c.img.us.length := by rw [MkApp.zext_toNat]; omega
  have hb64' : (BitVec.setWidth 64 v).toNat + 2 < c.img.us.length := by rw [MkApp.zext_toNat]; omega
  xstep 2
  ·
    rename_i hz
    obtain ⟨h1, h2⟩ := app_hit_units hkey hf32 ha32 hz
    clear hz
    rw [← hslot] at h1 h2
    have hmk := GoP.home_hit hc.ok hhome hf32 ha32 hf2 h1 h2
    rw [hslot] at hmk
    xcut (.out c (BitVec.setWidth 64 v).toNat)
    · exact ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, rfl, hcont _ _ hmk, hc⟩
    · rw [hsp, h14, h15] at hm
      simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    rename_i hne
    have hna : MkApp.NotApp c.img.us (c.img.tapp.slot (c.img.tapp.walk (c.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey c.img.tapp (pack f' a'))) 0)) f' a' := by
      rw [hs0, hslot]; exact app_notApp hkey hf32 hne
    clear hne
    xrun hk
    refine swk_call3 (st := c.st) (img := c.img) (f := f') (a := a') (d := 0)
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec ∗
        V.cells s.regs.r14.toBitVec c.vi ∗ WalkCellsM s.regs.r14.toBitVec x.toGoArgs x.gen c.ws x.c48 ∗ R)
      cal.appSwk (by xtgt) (by omega) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; bv_omega
    · refine ⟨hc.ok, hf', ha', hkey, rfl, ?_, ?_, ?_, fun _ => hna,
        fun e he => absurd he (Nat.not_lt_zero e), hnb⟩
      · show D.toNat = c.img.tapp.walk (c.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey c.img.tapp (pack f' a'))) 0
        rw [hdx, hs0]
      · show 0 < c.img.tapp.n
        omega
      · show (BitVec.setWidth 64 v).toNat = c.img.tapp.slot (c.img.tapp.walk (c.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey c.img.tapp (pack f' a'))) 0)
        rw [hs0, hslot]
    · exact hsa2
    · exact (stack_kid hstk (j := 32) (by omega) hdd (by rw [hsp]; bv_omega)).mono (by omega) (by omega)
    · intro ra' a2 s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
    · intro s2 st' img' hrun hok' hgr
      have hspec := mkApp2_spec hc.ok.wf hef hea hrun
      have hc1 : StOK x t.regs.r14.toBitVec ⟨st', img', c.vi, c.gen, c.ws⟩ :=
        hc.maker hok' (cal.keep.app hrun hc.ok hok' hgr hc.vok) hc.vacc hgr hspec.2.1
      xrun hk
      xcut (.out ⟨st', img', c.vi, c.gen, c.ws⟩ s2.regs.rax.toBitVec.toNat)
      · exact ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, hkept⟩, hg, rfl, hcont _ _ hrun, hc1⟩
      · rw [hsp, h14, h15] at hm
        simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
        xsep hm

end ConLecheX86.F2.Prove.Walk.GoM
