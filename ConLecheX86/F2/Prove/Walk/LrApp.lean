import ConLecheX86.F2.Prove.Walk.LrMake
import ConLecheX86.F2.Prove.Walk.LrNewCall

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
  obtain ⟨hsa, hva, hwW, hrA, hla⟩ := id G.acc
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
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; omega
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hf2, hfw, hf32⟩ := MkApp.kid_facts2 hc.ok hf'
  obtain ⟨ha2, haw, ha32⟩ := MkApp.kid_facts2 hc.ok ha'
  have hsa' := hsa.of_grow hc.grow
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa'.state
  have hB : WrOK s.regs.r15.toBitVec (4 * c.img.us.length) := by rw [h15]; exact hsa'.arena
  have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec c.img := by rw [h14, h15]; exact hsa'
  have hws : c.img.us.length ≤ 2 ^ 32 := hc.ok.arena.len ▸ hc.ok.wf2.cap_le
  simp only [frameL, Site.depth, ite_true, frame3, lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [hκd, ← h14, ← h15, ← hsp]
  xstep 6
  have hM := Behind.max_reg hax hbx hf32 ha32
  have hkey : s.regs.rax.toBitVec <<< 32 + s.regs.rbx.toBitVec = pack f' a' := ConLecheX86.F2.Prove.Walk.GoM.key_lea hbx hax hf32 ha32
  generalize BitVec.setWidth 64 (if (BitVec.setWidth 32 s.regs.rax.toBitVec).ult (BitVec.setWidth 32 s.regs.rbx.toBitVec) = true
    then BitVec.setWidth 32 s.regs.rbx.toBitVec else BitVec.setWidth 32 s.regs.rax.toBitVec) = M at hM ⊢
  generalize s.regs.rax.toBitVec <<< 32 + s.regs.rbx.toBitVec = K at hkey ⊢
  have hM3 : (M + 3#64).toNat = max f' a' + 3 := by rw [BitVec.toNat_add, hM]; simp only [BitVec.toNat_ofNat]; omega
  have htopn : c.img.top < 2 ^ 64 := by have h1 := hc.ok.top; have h2 := hc.ok.wf2.top_le; have h3 := hc.ok.wf2.cap_le; omega
  xstep 3
  ·
    have htop : max f' a' + 3 = c.img.top := by
      have h := congrArg BitVec.toNat (by assumption : M + 3#64 = BitVec.ofNat 64 c.img.top)
      rwa [hM3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htopn] at h
    xrun hk
    refine new_call3 (st := c.st) (img := c.img) (f := f') (a := a')
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyL x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotL x t ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec ∗
        V.cells s.regs.r14.toBitVec c.vi ∗ WalkCellsM s.regs.r14.toBitVec x.toGoArgs c.gen c.ws (cw x (dOf t)) ∗
        Λ.cells s.regs.r15.toBitVec s.regs.r14.toBitVec c.li ∗ R)
      cal.appNew (by xtgt) (by omega) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; bv_omega
    · exact ⟨hc.ok, hf', ha', hkey, htop⟩
    · exact hsa2
    · exact (stack_kid hstk (j := 32) (by omega) hdd (by rw [hsp]; bv_omega)).mono (by omega) (by omega)
    · intro ra' a2 s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (lr_exh ConLecheX86.Prove.Exit.GiveUp.exhausted (h2.trans h14) (h3.trans h15) h4
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm')))))))))
    · intro s2 st' img' hrun hok' hgr
      obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.mp hf'
      obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.mp ha'
      have hspec := mkApp2_spec hc.ok.wf hef hea hrun
      have hc1 : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec ⟨st', img', c.vi, c.gen, c.ws, c.li⟩ :=
        hc.step hok' (cal.keep.app hrun hc.ok hok' hgr hc.vok) hc.vacc hgr hspec.2.1
      have hdn := hcont _ _ hrun hok'.wf2 hspec.2.1
      xrun hk
      xcut (.out ⟨st', img', c.vi, c.gen, c.ws, c.li⟩ s2.regs.rax.toBitVec.toNat)
      · exact ⟨⟨hsp, rfl, by rw [hbp, hκd], h12, h13, h14, h15, rfl, hg⟩, rfl, hdn.1, hdn.2, by rw [hspec.2.2]; rfl, hc1⟩
      · rw [hsp, h14, h15] at hm
        simp only [frameL, Site.depth, ite_true, frame3, lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
        xsep hm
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
        have hr : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (c.img.us.getD
          (BitVec.toNat ((M + 3#64) * 4#64 - 12#64) / 4) 0#32)) - 5#32) = true := by assumption
        rw [Behind.tag_range, hiM] at hr
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hr
        xcut (.ntab c f' a')
        · exact ⟨⟨hsp, by rw [hbx0, hbxN], by rw [hbp, hκd], h12, h13, h14, h15, hdf, hg⟩, hkey, Behind.behind_miss hc.ok hf' ha' (fun h => hr h.1),
            hcont, hf', ha', hc⟩
        · rw [hsp, h14, h15] at hm
          simp only [frameL, Site.depth, ite_true, frame3, lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
          xsep hm
      ·
        have hr : (BitVec.setWidth 8 (c.img.us.getD (BitVec.toNat (M + 3#64)) 0#32) == 5#8) = false := by assumption
        rw [hM3] at hr
        simp only [beq_eq_false_iff_ne, ne_eq] at hr
        xcut (.ntab c f' a')
        · exact ⟨⟨hsp, by rw [hbx0, hbxN], by rw [hbp, hκd], h12, h13, h14, h15, hdf, hg⟩, hkey, Behind.behind_miss hc.ok hf' ha'
            (fun h => hr (Behind.tag_five.mpr h.2.1)), hcont, hf', ha', hc⟩
        · rw [hsp, h14, h15] at hm
          simp only [frameL, Site.depth, ite_true, frame3, lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
          xsep hm
      ·
        have hr : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (c.img.us.getD
          (BitVec.toNat ((M + 3#64) * 4#64 - 12#64) / 4) 0#32)) - 5#32) = false := by assumption
        have hr5 : BitVec.setWidth 8 (c.img.us.getD (BitVec.toNat (M + 3#64)) 0#32) = 5#8 := by assumption
        rw [Behind.tag_range, hiM] at hr
        rw [hM3] at hr5
        simp only [Bool.not_eq_false', decide_eq_true_eq] at hr
        have hmk := Behind.behind_hit hc.ok hf' ha' hne hr (Behind.tag_five.mp hr5) h1 h2
        have hax3 : (BitVec.setWidth 64 (BitVec.setWidth 32 (M + 3#64))).toNat = max f' a' + 3 := by
          simp only [BitVec.toNat_setWidth, hM3]; omega
        xcut (.out c (max f' a' + 3))
        · exact ⟨⟨hsp, rfl, by rw [hbp, hκd], h12, h13, h14, h15, hdf, hg⟩, hax3, (hcont _ _ hmk hc.ok.wf2 (Ext.refl _)).1,
            (hcont _ _ hmk hc.ok.wf2 (Ext.refl _)).2, (ConLecheX86.F2.Prove.Walk.Lr.app_dec hc.ok hf' ha' hmk), hc⟩
        · rw [hsp, h14, h15] at hm
          simp only [frameL, Site.depth, ite_true, frame3, lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          xsep hm
    ·
      have hz : (u64At c.img.us (BitVec.toNat (M + 3#64) + 1) == K) = false := by assumption
      have hna := app_notApp hkey hf32 hz
      xrun hk
      xcut (.ntab c f' a')
      · refine ⟨⟨hsp, by rw [hbx0, hbxN], by rw [hbp, hκd], h12, h13, h14, h15, hdf, hg⟩, hkey, Behind.behind_miss hc.ok hf' ha' (fun h => hna ?_),
          hcont, hf', ha', hc⟩
        rw [hM3]; exact h.2.2
      · rw [hsp, h14, h15] at hm
        simp only [frameL, Site.depth, ite_true, frame3, lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
        xsep hm

set_option maxHeartbeats 16000000 in
/-- **The table of applications**: the home slot, else the maker's entry behind it. -/
theorem r_ntab {k : Nat} (hk : XInfixAt LrCode.code_inst_lr_go k) {dm dd : Nat} (cal : CalleesL V Λ dm) (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) (c : LSt V Λ) (f' a' : Nat) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) (.ntab c f' a') := by
  xenter hk
  obtain ⟨hin, hkey, hnb, hcont0, hf', ha', hc⟩ := hpre
  obtain ⟨hP, hdi32, hdecT, -, hsi1, hcut, -, hlim, hrsp⟩ := id G.args
  obtain ⟨hsa, hva, hwW, hrA, hla⟩ := id G.acc
  have hdd := G.dd64
  have hal := G.al
  have hstk := G.stk
  simp only [MachineData.noMem] at hdi32 hdecT hsi1 hcut hrsp hsa hva hla
  obtain ⟨hsp0, hbx0, hbp, h12, h13, h14, h15, hdf, hg⟩ := id hin
  have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 := hsp0
  have hcont : ∀ r3 st3, c.st.mkApp2 f' a' = some (r3, st3) → st3.WF2 → Ext c.st st3 → GoDone x t r3 st3 := hcont0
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
  simp only [frameL, Site.depth, ite_true, frame3, lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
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
    · exact ⟨⟨hsp, rfl, hbp, h12, h13, h14, h15, hdf, hg⟩, rfl, (hcont _ _ hmk hc.ok.wf2 (Ext.refl _)).1,
        (hcont _ _ hmk hc.ok.wf2 (Ext.refl _)).2, (ConLecheX86.F2.Prove.Walk.Lr.app_dec hc.ok hf' ha' hmk), hc⟩
    · rw [hsp, h14, h15] at hm
      simp only [frameL, Site.depth, ite_true, frame3, lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    rename_i hne
    have hna : MkApp.NotApp c.img.us (c.img.tapp.slot (c.img.tapp.walk (c.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey c.img.tapp (pack f' a'))) 0)) f' a' := by
      rw [hs0, hslot]; exact app_notApp hkey hf32 hne
    clear hne
    xrun hk
    refine swk_call3 (st := c.st) (img := c.img) (f := f') (a := a') (d := 0)
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyL x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotL x t ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec ∗
        V.cells s.regs.r14.toBitVec c.vi ∗ WalkCellsM s.regs.r14.toBitVec x.toGoArgs c.gen c.ws (cw x (dOf t)) ∗
        Λ.cells s.regs.r15.toBitVec s.regs.r14.toBitVec c.li ∗ R)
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
      exact Runs.done (Or.inl (lr_exh ConLecheX86.Prove.Exit.GiveUp.exhausted (h2.trans h14) (h3.trans h15) h4
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm')))))))))
    · intro s2 st' img' hrun hok' hgr
      have hspec := mkApp2_spec hc.ok.wf hef hea hrun
      have hc1 : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec ⟨st', img', c.vi, c.gen, c.ws, c.li⟩ :=
        hc.step hok' (cal.keep.app hrun hc.ok hok' hgr hc.vok) hc.vacc hgr hspec.2.1
      have hdn := hcont _ _ hrun hok'.wf2 hspec.2.1
      xrun hk
      xcut (.out ⟨st', img', c.vi, c.gen, c.ws, c.li⟩ s2.regs.rax.toBitVec.toNat)
      · exact ⟨⟨hsp, rfl, hbp, h12, h13, h14, h15, rfl, hg⟩, rfl, hdn.1, hdn.2, by rw [hspec.2.2]; rfl, hc1⟩
      · rw [hsp, h14, h15] at hm
        simp only [frameL, Site.depth, ite_true, frame3, lrCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
        xsep hm

end ConLecheX86.F2.Prove.Walk.Lr
