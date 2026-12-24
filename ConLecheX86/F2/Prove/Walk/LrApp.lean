import ConLecheX86.F2.Prove.Walk.LrMake
import ConLecheX86.F2.Prove.Store.Behind
import ConLecheX86.F2.Prove.Walk.LrEnds
import ConLecheX86.F2.Prove.Store.MkApp2Tags
import ConLecheX86.F2.Prove.Store.MkApp2New

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.GoM (frame3 swk_call3 stack_kid any_absorb app_hit_units app_notApp)

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide}

/-- A made application decodes. -/
theorem app_dec {st st' : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {f a : Nat} {r : Handle}
    (hf : (st.decodeE f).isSome) (ha : (st.decodeE a).isSome) (h : st.mkApp2 f a = some (r, st')) : (st'.decodeE r).isSome := by
  obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.mp hf
  obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.mp ha
  rw [(mkApp2_spec hok.wf hef hea h).2.2]; rfl

variable [XHost]

open ConLecheX86.F2.Prove.Store (Behind.behind_none Behind.behind_read Behind.behind_hit Behind.behind_miss Behind.max_reg Behind.unit_back Behind.tag_range Behind.tag_five)

set_option maxHeartbeats 16000000 in
/-- **Behind the argument**: the node is made at the arena's top, found behind its younger child, or asked of the table. -/
theorem r_kwa {k : Nat} (hk : XInfixAt LrCode.code_inst_lr_go k) {dm dd : Nat} (cal : CalleesL V Λ dm) (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) (κ : Kd) (st : Store) (c : LSt V Λ) (a' : Nat) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) (.kw .a κ st c a') := by
  xenter hk
  obtain ⟨hin, hax, hdone, hA⟩ := hpre
  obtain ⟨hP, hdi32, hdecT, -, hsi1, hcut, -, hlim, hrsp⟩ := id G.args
  obtain ⟨hsa, hva, hwW, hrA, hwT, hla⟩ := id G.acc
  have hdd := G.dd64
  have hal := G.al
  have hstk := G.stk
  simp only [MachineData.noMem] at hdi32 hdecT hsi1 hcut hrsp hsa hva hla
  obtain ⟨hsp0, hbx0, hbp, h12, h13, h14, h15, hdf, hg⟩ := id hin
  have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 := hsp0
  have hc := hA.ok
  have hκd : κ.d = dOf t := by obtain ⟨_, _, _, _, h, _⟩ := hdone; exact h
  have hcont : ∀ r3 st3, c.st.mkApp2 κ.rb.toNat a' = some (r3, st3) → st3.WF2 → Ext c.st st3 → GoDone x t r3 st3 :=
    fun _ _ h1 h2 h3 => app_done hdecT hdone hA h1 h2 h3
  have hf' : (c.st.decodeE κ.rb.toNat).isSome := by
    obtain ⟨_, _, _, h, _, _, _, h3⟩ := hdone
    rw [h]; exact ConLecheX86.Link.isSome_decodeE_ext hA.ext h3
  have ha' : (c.st.decodeE a').isSome := hA.dec
  obtain ⟨f', hf'e⟩ : ∃ f', f' = κ.rb.toNat := ⟨_, rfl⟩
  rw [← hf'e] at hcont hf'
  have hbx : s.regs.rbx.toBitVec.toNat = f' := by rw [hbx0, hf'e]
  have hbxN : κ.rb = BitVec.ofNat 64 f' := by rw [hf'e]; simp
  have hdd48 : 48 + dm ≤ dd := by have := hrsp.2; omega
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hf2, hfw, hf32⟩ := MkApp.kid_facts2 hc.ok hf'
  obtain ⟨ha2, haw, ha32⟩ := MkApp.kid_facts2 hc.ok ha'
  have hsa' := hsa.of_grow hc.grow
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa'.state
  have hB : RdOK s.regs.r15.toBitVec (4 * c.img.us.length) := by rw [h15]; exact hsa'.arena
  have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec c.img := by rw [h14, h15]; exact hsa'
  have hws : c.img.us.length ≤ 2 ^ 32 := hc.ok.arena.len ▸ hc.ok.wf2.cap_le
  rw [show frameL x t ra dd κ Site.a.depth = frameL x t ra dd ⟨0, 0, .bvar 0, 0, 0, 0⟩ 24 from rfl]
  simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells]
  rw [← h14, ← h15]
  xstep 6
  have hM := Behind.max_reg hax hbx hf32 ha32
  have hkey : s.regs.rax.toBitVec <<< 32 + s.regs.rbx.toBitVec = pack f' a' := ConLecheX86.F2.Prove.Walk.GoM.key_lea hbx hax hf32 ha32
  generalize BitVec.setWidth 64 (if (BitVec.setWidth 32 s.regs.rax.toBitVec).ult (BitVec.setWidth 32 s.regs.rbx.toBitVec) = true
    then BitVec.setWidth 32 s.regs.rbx.toBitVec else BitVec.setWidth 32 s.regs.rax.toBitVec) = M at hM ⊢
  have hAs : (s.regs.rax.toBitVec <<< 32 >>> 32).toNat = a' := by
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, hax, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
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
    try simp only [MkApp.n_mk]
    xrun hk
    ·
      xend
      exact lr_exh ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf
        (Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) (by rw [← sepConj_assoc] at hm; exact hm))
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
      have hTW : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 c.img.top * 4#64) (4 * (c.img.us.length - c.img.top)) := by
        rw [h15]; exact hsa'.wr.unit (by rw [BitVec.toNat_ofNat]; omega) hc.ok.floor (by omega) hws
      xrun hk
      have htopN : (BitVec.ofNat 64 c.img.top).toNat = c.img.top := by rw [BitVec.toNat_ofNat]; omega
      have hroom' : c.st.top + 3 ≤ c.st.cap := by rw [← hc.ok.top, ← hc.ok.arena.len]; exact htop3
      obtain ⟨st', hmk, hok'⟩ := hc.ok.new_app hf' ha' htop hroom' (MkApp.hdrApp5_ok hc.ok.arena hf' ha') (MkApp.hdrApp5_fvr _ _ _)
      have hgr := Grow2.new c.img f' a' (MkApp.hdrApp5 (c.img.us.getD f' 0) (c.img.us.getD a' 0))
      obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.mp hf'
      obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.mp ha'
      have hspec := mkApp2_spec hc.ok.wf hef hea hmk
      have hc1 : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec ⟨st', newImg2 c.img f' a' (MkApp.hdrApp5 (c.img.us.getD f' 0) (c.img.us.getD a' 0)), c.vi, c.ws, c.li⟩ :=
        hc.step hok' (cal.keep.app hmk hc.ok hok' hgr hc.vok) hc.vacc hgr hspec.2.1
      have hdn := hcont _ _ hmk hok'.wf2 hspec.2.1
      refine wpS_conseq (M' := Satisfies (frameL x t ra dd ⟨0, 0, .bvar 0, 0, 0, 0⟩ 24 ∗ (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec
        ⟨st', newImg2 c.img f' a' (MkApp.hdrApp5 (c.img.us.getD f' 0) (c.img.us.getD a' 0)), c.vi, c.ws, c.li⟩ ∗ R))) (fun m hm => ?_)
        (out_tail G (R := R) (ra := ra) _ c.st.top ?_)
      · rw [hkey, pack_loU, pack_hiU hf32, hbx, hAs, htopN, MkApp.hdr3_fold, ofNat_add_ofNat, h14, h15] at hm
        simp only [newImg2, HotImg.n, lrCells, StoreCells2, HotCellsApp2, HotCells, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells] at hm ⊢
        xsep hm
      · refine ⟨⟨hsp, rfl, by rw [← hκd]; exact hbp, h12, by rw [← hκd]; exact h13, h14, h15, hdf, hg⟩, ?_, hdn.1, hdn.2, by rw [hspec.2.2]; rfl, hc1⟩
        show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 c.img.top))).toNat = _
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, htopN, hc.ok.top, Nat.mod_eq_of_lt (by rw [← hc.ok.top]; omega : c.st.top < 2 ^ 32)]
        exact Nat.mod_eq_of_lt (by rw [← hc.ok.top]; omega)
  · have hne : max f' a' + 3 ≠ c.img.top := by
      intro h
      have h0 : (M + 3#64 == BitVec.ofNat 64 c.img.top) = false := by assumption
      have h1 : M + 3#64 = BitVec.ofNat 64 c.img.top := BitVec.eq_of_toNat_eq (by
        rw [hM3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htopn, h])
      rw [h1] at h0; simp at h0
    have hrd := Behind.behind_read hc.ok hf' ha' hne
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
        xcut (.ntab c f' a')
        · exact ⟨⟨hsp, by rw [hbx0, hbxN], by rw [hbp, hκd], h12, by rw [h13, hκd], h14, h15, hdf, hg⟩, hkey, Behind.behind_miss hc.ok hf' ha' (fun h => by
            have h7 : 5 ≤ (c.img.us.getD (max f' a') 0#32).toNat % 256 ∧ (c.img.us.getD (max f' a') 0#32).toNat % 256 ≤ 7 := h.1
            omega),
            hcont, hf', ha', hc⟩
        · rw [h14, h15] at hm
          simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells] at hm ⊢
          xsep hm
      ·
        have hr : (BitVec.setWidth 8 (c.img.us.getD (BitVec.toNat (M + 3#64)) 0#32) == 5#8) = false := by assumption
        rw [hM3] at hr
        simp only [beq_eq_false_iff_ne, ne_eq] at hr
        xcut (.ntab c f' a')
        · exact ⟨⟨hsp, by rw [hbx0, hbxN], by rw [hbp, hκd], h12, by rw [h13, hκd], h14, h15, hdf, hg⟩, hkey, Behind.behind_miss hc.ok hf' ha' (fun h => hr (Behind.tag_five.mpr h.2.1)),
            hcont, hf', ha', hc⟩
        · rw [h14, h15] at hm
          simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells] at hm ⊢
          xsep hm
      ·
        have hr5 : BitVec.setWidth 8 (c.img.us.getD (BitVec.toNat (M + 3#64)) 0#32) = 5#8 := by assumption
        rw [hM3] at hr5
        have hr6 : (1#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (c.img.us.getD (BitVec.toNat ((M + 3#64) * 4#64 - 12#64) / 4) 0#32)) - 6#32) = false := by assumption
        rw [MkApp.tag_range6, hiM] at hr6
        simp only [Bool.not_eq_false', decide_eq_true_eq] at hr6
        have hmk := Behind.behind_hit hc.ok hf' ha' hne
          (show 5 ≤ (c.img.us.getD (max f' a') 0#32).toNat % 256 ∧ (c.img.us.getD (max f' a') 0#32).toNat % 256 ≤ 7 by omega) (Behind.tag_five.mp hr5) h1 h2
        refine wpS_conseq (M' := Satisfies (frameL x t ra dd ⟨0, 0, .bvar 0, 0, 0, 0⟩ 24 ∗ (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R)))
          (fun m hm => ?_) (out_tail G (R := R) (ra := ra) c (max f' a' + 3) ?_)
        · rw [h14, h15] at hm
          simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells] at hm ⊢
          xsep hm
        · refine ⟨⟨hsp, rfl, by rw [← hκd]; exact hbp, h12, by rw [← hκd]; exact h13, h14, h15, hdf, hg⟩, ?_, (hcont _ _ hmk hc.ok.wf2 (Ext.refl _)).1,
            (hcont _ _ hmk hc.ok.wf2 (Ext.refl _)).2, app_dec hc.ok hf' ha' hmk, hc⟩
          show (BitVec.setWidth 64 (BitVec.setWidth 32 (M + 3#64))).toNat = _
          simp only [BitVec.toNat_setWidth, hM3]; omega
      ·
        have hr : (BitVec.setWidth 8 (c.img.us.getD (BitVec.toNat (M + 3#64)) 0#32) == 5#8) = false := by assumption
        rw [hM3] at hr
        simp only [beq_eq_false_iff_ne, ne_eq] at hr
        xcut (.ntab c f' a')
        · exact ⟨⟨hsp, by rw [hbx0, hbxN], by rw [hbp, hκd], h12, by rw [h13, hκd], h14, h15, hdf, hg⟩, hkey, Behind.behind_miss hc.ok hf' ha' (fun h => hr (Behind.tag_five.mpr h.2.1)),
            hcont, hf', ha', hc⟩
        · rw [h14, h15] at hm
          simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells] at hm ⊢
          xsep hm
      ·
        have hr5 : BitVec.setWidth 8 (c.img.us.getD (BitVec.toNat (M + 3#64)) 0#32) = 5#8 := by assumption
        rw [hM3] at hr5
        have hy5 : BitVec.setWidth 8 (c.img.us.getD (BitVec.toNat ((M + 3#64) * 4#64 - 12#64) / 4) 0#32) = 5#8 := by assumption
        rw [hiM] at hy5
        have hy5' := Behind.tag_five.mp hy5
        have hmk := Behind.behind_hit hc.ok hf' ha' hne
          (show 5 ≤ (c.img.us.getD (max f' a') 0#32).toNat % 256 ∧ (c.img.us.getD (max f' a') 0#32).toNat % 256 ≤ 7 by omega) (Behind.tag_five.mp hr5) h1 h2
        refine wpS_conseq (M' := Satisfies (frameL x t ra dd ⟨0, 0, .bvar 0, 0, 0, 0⟩ 24 ∗ (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R)))
          (fun m hm => ?_) (out_tail G (R := R) (ra := ra) c (max f' a' + 3) ?_)
        · rw [h14, h15] at hm
          simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells] at hm ⊢
          xsep hm
        · refine ⟨⟨hsp, rfl, by rw [← hκd]; exact hbp, h12, by rw [← hκd]; exact h13, h14, h15, hdf, hg⟩, ?_, (hcont _ _ hmk hc.ok.wf2 (Ext.refl _)).1,
            (hcont _ _ hmk hc.ok.wf2 (Ext.refl _)).2, app_dec hc.ok hf' ha' hmk, hc⟩
          show (BitVec.setWidth 64 (BitVec.setWidth 32 (M + 3#64))).toNat = _
          simp only [BitVec.toNat_setWidth, hM3]; omega
    ·
      have hz : (u64At c.img.us (BitVec.toNat (M + 3#64) + 1) == K) = false := by assumption
      have hna := app_notApp hkey hf32 hz
      xrun hk
      xcut (.ntab c f' a')
      · refine ⟨⟨hsp, by rw [hbx0, hbxN], by rw [hbp, hκd], h12, by rw [h13, hκd], h14, h15, hdf, hg⟩, hkey, Behind.behind_miss hc.ok hf' ha' (fun h => hna ?_),
          hcont, hf', ha', hc⟩
        rw [hM3]; exact h.2.2
      · rw [h14, h15] at hm
        simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, GoN.WalkCellsM, GoN.WalkCells, GoN.StateCells] at hm ⊢
        xsep hm

end ConLecheX86.F2.Prove.Walk.Lr
