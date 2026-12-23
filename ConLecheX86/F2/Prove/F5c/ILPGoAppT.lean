import ConLecheX86.F2.Prove.F5c.ILPGoApp
import ConLecheX86.F2.Prove.Store.Behind

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)
open ConLecheX86.Prove.F5c (LPLists ULoc kILP WalkCells StackCells StackFit LvOK)
open ConLecheX86.Prove.F5c.ILPGo (Frame7 bufAt IsBin any_frame any_absorb stackCells_split)

namespace ConLecheX86.F2.Prove.F5c.ILPGo.App

open ConLecheX86.F2.Prove.F5c ConLecheX86.F2.Prove.F5c.ILPGo

variable [XHost]

omit [XHost] in
/-- The key by `shlq $32` and `leaq (%rax,%r13)`. -/
theorem key_lea {x y : BitVec 64} {f a : Nat} (hx : x.toNat = f) (hy : y.toNat = a) (hf : f < 2 ^ 32)
    (ha : a < 2 ^ 32) : y <<< 32 + x = pack f a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, hx, hy, pack_toNat hf ha, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : a * 2 ^ 32 < 2 ^ 64)]
  omega

set_option maxHeartbeats 4000000 in
/-- **A call of `st_mk_app_new`** (`mkAppNewC2`: `app c1 c2` made at the arena's top, right behind its younger child) from a
state framed 24 bytes below the entry, with the ghost state `ls`, `Mem3` at it and the registers `NewRegs`: what the
continuation gets and what a give-up is are as at `swk_call3`. -/
theorem new_call3 {V : Tables2} {N n : Nat} {x : LPArgs V} {R : SepProp} {ra : Int64} {t s : MachineData}
    {ls : LS V} {c1 c2 : Nat}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {P : SepProp} {e : Int64}
    (hc : ConLecheX86.F2.Prove.Store.MkApp.mkAppNewC2.Meets 0 e)
    (hkeep : ∀ {st st' : Store} {img img' : StoreImg2} {vi : V.Img} {f a h : Handle},
      Store.mkApp2 st f a = some (h, st') → StoreImgOK2 st img → StoreImgOK2 st' img' → Grow2 img img' →
      V.ok st img vi → V.ok st' img' vi)
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    (hF : Frame V N x t 24 s) (hls : LS.OK x t.regs.r14.toBitVec ls)
    (hargs : ConLecheX86.F2.Prove.Store.MkApp.NewRegs ⟨ls.st, ls.img, c1, c2⟩ s)
    (hP : P ⊢ Mem3 x R ra t ls)
    (hret : ∀ (s' : MachineData) (r : Nat) (st' : Store) (img' : StoreImg2),
        (afterCall s s').regs.rax.toBitVec.toNat = r → Store.mkApp2 ls.st c1 c2 = some (r, st') → r < 2 ^ 32 →
        LS.OK x t.regs.r14.toBitVec ⟨st', img', ls.vi, ls.ws⟩ →
        wpS rest Q (fun e' s'' => Runs e' s'' ((cuts V N x R ra t).Tgt ((goCb V N).Outcome 0 x R ra t) n))
          (afterCall s s') (SepProp.Satisfies (Mem3 x R ra t ⟨st', img', ls.vi, ls.ws⟩))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun e' s'' => Runs e' s'' ((cuts V N x R ra t).Tgt ((goCb V N).Outcome 0 x R ra t) n)) s
      (SepProp.Satisfies P) := by
  obtain ⟨hsp, -, -, -, h14, h15, hdf, hkept, ⟨-, ⟨⟨hpx, -, -, -, -, -, -, -, hfit⟩, -⟩,
    ⟨hsacc, -, -, -, harea⟩, hal⟩, hlim⟩ := hF
  have hd1 : (ls.st.decodeE c1).isSome := hargs.2.1
  have hd2 : (ls.st.decodeE c2).isSome := hargs.2.2.1
  have hkids : ls.st.KidsOK (.e (.app c1 c2)) := ⟨hd1, hd2⟩
  have hslack : x.lo.toNat + cStackSlack ≤ x.lim.toNat := hfit.1
  have hcs : cStackSlack = 1048576 := rfl
  have htl := t.regs.rsp.toBitVec.isLt
  have hs24 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hsp, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hs8 : (s.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 32 := by
    rw [BitVec.toNat_sub, hs24]; simp only [BitVec.toNat_ofNat]; omega
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 32) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
  have hsplit : StackCells x.lo s.regs.rsp.toBitVec =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ StackCells x.lo (s.regs.rsp.toBitVec - 8#64) :=
    stackCells_split (by omega)
  have hm3 : ∀ ls' : LS V, Mem3 x R ra t ls' = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      Pushed3 x t ∗ StackCells x.lo (t.regs.rsp.toBitVec - 24#64) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec ls'.img ∗ V.cells t.regs.r14.toBitVec ls'.vi ∗
        x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗ WalkCells t.regs.r14.toBitVec x.gen x.wbase ls'.ws) ∗ R) :=
    fun _ => rfl
  refine wpS_callR' htgt hc (x := ⟨ls.st, ls.img, c1, c2⟩)
    (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed3 x t ∗
      StackCells x.lo (s.regs.rsp.toBitVec - 8#64) ∗
      ((V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
        WalkCells t.regs.r14.toBitVec x.gen x.wbase ls.ws) ∗ R)) (D := 8) (by omega) (by decide)
    ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine entails_trans hP ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img ∗
      ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed3 x t ∗
      StackCells x.lo (s.regs.rsp.toBitVec - 8#64) ∗
      ((V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
        WalkCells t.regs.r14.toBitVec x.gen x.wbase ls.ws) ∗ R)))
    rw [hm3, ← hsp, hsplit, h15, h14]
    xent
  · show s.regs.rsp.toBitVec.toNat % 16 = 0
    omega
  · exact hargs
  ·
    intro s' _
    refine wpS_open fun st' => wpS_open fun img' => wpS_pure ?_
    rintro ⟨hrun, hok', hg⟩
    have hi : ls.st.intern2 (.e (.app c1 c2)) = some ((afterCall s s').regs.rax.toBitVec.toNat, st') := hrun
    have hvok' := hkeep hrun hls.img hok' hg hls.vok
    have hOK := LS.OK.ofMk hls hkids hi hok' hvok' hls.vacc hg (by
      intro w hw; exact absurd hw (List.not_mem_nil))
    have hsp2 := ConLecheX86.Link.intern2_spec hls.img.wf hkids hi
    have hdr : (st'.decodeE (afterCall s s').regs.rax.toBitVec.toNat).isSome :=
      ConLecheX86.Prove.Walk.decodeE_isSome_view hsp2.1
        (ConLecheX86.Prove.Walk.viewE_of_nodeE hsp2.2.2.1)
    have h32 := (ConLecheX86.Prove.Store.kid_facts2 hok' hdr).2.2
    refine wpS_ent ?_ (hret s' _ st' img' rfl hrun h32 hOK)
    show memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' ∗
      ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed3 x t ∗
      StackCells x.lo (s.regs.rsp.toBitVec - 8#64) ∗
      ((V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
        WalkCells t.regs.r14.toBitVec x.gen x.wbase ls.ws) ∗ R))) ⊢ _
    rw [hm3, ← hsp, hsplit, h15, h14]
    xent
  ·
    rintro ra' a' s' ⟨ha, -, h14', h15', hdf', hkept'⟩ hm'
    exact Runs.done (Or.inl (go_exh (by rw [ha]; exact GiveUp.exhausted) (h14'.trans h14) (h15'.trans h15) hdf'
      (kept_trans hkept hkept') (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
  · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img
    rw [h15, h14]; exact hsacc.of_grow hls.step.1
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact harea'.guard (slack := 0) (by have := harea'.1; omega)

end ConLecheX86.F2.Prove.F5c.ILPGo.App

namespace ConLecheX86.F2.Prove.F5c.ILPGo

open ConLecheX86.F2.Prove.F5c ConLecheX86.F2.Prove.F5c.ILPGo.App
open ConLecheX86.F2.Prove.Store (Behind.behind_none Behind.behind_read Behind.behind_hit Behind.behind_miss Behind.max_reg Behind.unit_back Behind.tag_range Behind.tag_five)

variable [XHost]

set_option maxHeartbeats 8000000 in
/-- **The region of `app_a`**: the place right behind the younger child (see the head of this file). -/
theorem r_appA {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5c.ILPCode.code k) (H : Hyps V dm N)
    (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (f a f' : Nat) (s1 : ILPS) (ls : LS V) :
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.appA f a f' s1 ls) := by
  xenter hk
  obtain ⟨hF, h13, hmiss, hv, hfh, hah, h1, hf'32, hg1, ⟨h2, ha'32, hls, hda'⟩, hext⟩ := hpre
  have hF0 := hF
  obtain ⟨hsp, -, -, -, h14, h15, hdf, -, ⟨-, -, ⟨hsacc, -, -, -, -⟩, -⟩, -⟩ := hF
  have hd1 : (ls.st.decodeE f').isSome := isSome_ext hext hg1.2.2
  obtain ⟨a', hax⟩ : ∃ a', s.regs.rax.toBitVec.toNat = a' := ⟨_, rfl⟩
  rw [hax] at h2 ha'32 hda'
  have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img := by
    rw [h15, h14]; exact hsacc.of_grow hls.step.1
  obtain ⟨hS, hB, hT, -, -⟩ := id hsa2
  have hws : ls.img.us.length ≤ 2 ^ 32 := hls.img.arena.len ▸ hls.img.wf2.cap_le
  simp only [Mem3, LSCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  xstep 6
  have hM := Behind.max_reg hax h13 hf'32 ha'32
  have hkey : s.regs.rax.toBitVec <<< 32 + s.regs.r13.toBitVec = pack f' a' := key_lea h13 hax hf'32 ha'32
  generalize BitVec.setWidth 64 (if (BitVec.setWidth 32 s.regs.rax.toBitVec).ult (BitVec.setWidth 32 s.regs.r13.toBitVec) = true
    then BitVec.setWidth 32 s.regs.r13.toBitVec else BitVec.setWidth 32 s.regs.rax.toBitVec) = M at hM ⊢
  generalize s.regs.rax.toBitVec <<< 32 + s.regs.r13.toBitVec = K at hkey ⊢
  have hM3 : (M + 3#64).toNat = max f' a' + 3 := by rw [BitVec.toNat_add, hM]; simp only [BitVec.toNat_ofNat]; omega
  have htopn : ls.img.top < 2 ^ 64 := by
    have h1 := hls.img.top; have h2 := hls.img.wf2.top_le; have h3 := hls.img.wf2.cap_le; omega
  xstep 3
  ·
    have htop : max f' a' + 3 = ls.img.top := by
      have h := congrArg BitVec.toNat (by assumption : M + 3#64 = BitVec.ofNat 64 ls.img.top)
      rwa [hM3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htopn] at h
    xrun hk
    refine App.new_call3 (c1 := f') (c2 := a') H.callees.new H.callees.keep.app
      X86WP.tgt_label (frame_mv hF0 rfl rfl rfl rfl rfl rfl hdf rfl rfl rfl rfl) hls ?_ ?_ ?_
    · exact ⟨hls.img, hd1, hda', hkey, htop⟩
    · rw [h14, h15]
      simp only [Mem3, LSCells, StoreCells2, HotCellsApp2, HotCells]
      xent
    · intro s' r st' img' hr hrun h32 hOK
      xrun hk
      xcut (.out r ⟨st', img', ls.vi, ls.ws⟩)
      · exact ⟨frame_mv hF0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
          go_app_run hmiss hv hfh hah h1 h2 (internF2_of (s := LS.ms x ls) hrun), hr, h32, hOK⟩
      · exact hm
  · have hne : max f' a' + 3 ≠ ls.img.top := by
      intro h
      have h0 : (M + 3#64 == BitVec.ofNat 64 ls.img.top) = false := by assumption
      have h1 : M + 3#64 = BitVec.ofNat 64 ls.img.top := BitVec.eq_of_toNat_eq (by
        rw [hM3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htopn, h])
      rw [h1] at h0; simp at h0
    have hrd := Behind.behind_read hls.img hd1 hda' hne
    have hb64 : (M + 3#64).toNat + 1 + 1 < ls.img.us.length := by rw [hM3]; omega
    have hb0 : (M + 3#64).toNat < ls.img.us.length := by omega
    have hMl : M.toNat < ls.img.us.length := by rw [hM]; omega
    have hTab : ∀ s' : MachineData, Frame V N x t 24 s' → s'.regs.r9.toBitVec = pack f' a' →
        ls.st.node? (max f' a' + 3) ≠ some (.e (.app f' a')) →
        ((cuts V N x R ra t).pre (.appT f a f' a' s1 ls)) s' := fun s' g1 g2 g3 =>
      ⟨g1, g2, g3, hmiss, hv, hfh, hah, h1, hf'32, hg1, ⟨h2, ha'32, hls, hda'⟩, hext⟩
    xstep 2
    ·
      have hz : u64At ls.img.us (BitVec.toNat (M + 3#64) + 1) = K := by assumption
      obtain ⟨hu1, hu2⟩ := (ConLecheX86.Hand.Prove.Walk.Key64.u64At_key_iff (a := a') hf'32).1 (hz.trans hkey)
      have hiM := Behind.unit_back hM (by omega : max f' a' < 2 ^ 32)
      rw [hM3] at hu1 hu2
      xrun hk
      ·
        have hr : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (ls.img.us.getD
          (BitVec.toNat ((M + 3#64) * 4#64 - 12#64) / 4) 0#32)) - 5#32) = true := by assumption
        rw [Behind.tag_range, hiM] at hr
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hr
        xcut (.appT f a f' a' s1 ls)
        · exact hTab _ (frame_mv hF0 rfl rfl rfl rfl rfl rfl hdf rfl rfl rfl rfl) hkey
            (Behind.behind_miss hls.img hd1 hda' (fun h => hr h.1))
        · rw [h14, h15] at hm
          simp only [Mem3, LSCells, StoreCells2, HotCellsApp2, HotCells]
          xsep hm
      ·
        have hr : (BitVec.setWidth 8 (ls.img.us.getD (BitVec.toNat (M + 3#64)) 0#32) == 5#8) = false := by assumption
        rw [hM3] at hr
        simp only [beq_eq_false_iff_ne, ne_eq] at hr
        xcut (.appT f a f' a' s1 ls)
        · exact hTab _ (frame_mv hF0 rfl rfl rfl rfl rfl rfl hdf rfl rfl rfl rfl) hkey
            (Behind.behind_miss hls.img hd1 hda' (fun h => hr (Behind.tag_five.mpr h.2.1)))
        · rw [h14, h15] at hm
          simp only [Mem3, LSCells, StoreCells2, HotCellsApp2, HotCells]
          xsep hm
      ·
        have hr : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (ls.img.us.getD
          (BitVec.toNat ((M + 3#64) * 4#64 - 12#64) / 4) 0#32)) - 5#32) = false := by assumption
        have hr5 : BitVec.setWidth 8 (ls.img.us.getD (BitVec.toNat (M + 3#64)) 0#32) = 5#8 := by assumption
        rw [Behind.tag_range, hiM] at hr
        rw [hM3] at hr5
        simp only [Bool.not_eq_false', decide_eq_true_eq] at hr
        have hmk := Behind.behind_hit hls.img hd1 hda' hne hr (Behind.tag_five.mp hr5) hu1 hu2
        have hax3 : (BitVec.setWidth 64 (BitVec.setWidth 32 (M + 3#64))).toNat = max f' a' + 3 := by
          simp only [BitVec.toNat_setWidth, hM3]; omega
        xcut (.out (max f' a' + 3) ls)
        · exact ⟨frame_mv hF0 rfl rfl rfl rfl rfl rfl hdf rfl rfl rfl rfl,
            go_app_run hmiss hv hfh hah h1 h2 (internF2_of (s := LS.ms x ls) hmk), hax3, by omega, hls⟩
        · rw [h14, h15] at hm
          simp only [Mem3, LSCells, StoreCells2, HotCellsApp2, HotCells]
          xsep hm
    ·
      have hz : (u64At ls.img.us (BitVec.toNat (M + 3#64) + 1) == K) = false := by assumption
      have hna := ConLecheX86.Hand.Prove.Walk.Key64.notApp_of_ne64 hkey hf'32 hz
      xrun hk
      xcut (.appT f a f' a' s1 ls)
      · refine hTab _ (frame_mv hF0 rfl rfl rfl rfl rfl rfl hdf rfl rfl rfl rfl) hkey
          (Behind.behind_miss hls.img hd1 hda' (fun h => hna ?_))
        rw [hM3]; exact h.2.2
      · rw [h14, h15] at hm
        simp only [Mem3, LSCells, StoreCells2, HotCellsApp2, HotCells]
        xsep hm

set_option maxHeartbeats 8000000 in
/-- **The region of `ntab`**: T_APP's home slot of the range key (the high half of `(HC * key) * limit`,
`HomeRange.home_rdx_limit`) probed inline by ONE 64-bit compare of the slot's units h+1, h+2 with the key
(`Key64.u64At_key_iff`). A hit is the node `app f' a'` itself (`MkApp.hit_facts`); a miss enters `st_mk_app_swk` at probe 0
(`swk_call3`: no earlier probes, the slot reached is not `app f' a'` by the failed compare, and nothing stands behind the
younger child). -/
theorem r_appT {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5c.ILPCode.code k) (H : Hyps V dm N)
    (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (f a f' a' : Nat) (s1 : ILPS) (ls : LS V) :
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.appT f a f' a' s1 ls) := by
  xenter hk
  obtain ⟨hF, hkey, hnb, hmiss, hv, hfh, hah, h1, hf'32, hg1, ⟨h2, ha'32, hls, hda'⟩, hext⟩ := hpre
  have hF0 := hF
  obtain ⟨hsp, -, -, -, h14, h15, hdf, -, ⟨-, -, ⟨hsacc, -, -, -, -⟩, -⟩, -⟩ := hF
  have hd1 : (ls.st.decodeE f').isSome := isSome_ext hext hg1.2.2
  have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img := by
    rw [h15, h14]; exact hsacc.of_grow hls.step.1
  obtain ⟨hS, hB, hT, -, -⟩ := id hsa2
  obtain ⟨hf2, hfw, -⟩ := ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hls.img hd1
  have hsl3 := ConLecheX86.F2.Prove.Store.MkApp.slot_facts2 hls.img (by omega)
  have hlen : ls.img.tapp.slots.length = ls.img.tapp.n := hls.img.tapp.len
  have hpow : ls.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hls.img.tapp.lg_le
  simp only [Mem3, LSCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  xrun hk
  have hhome : ls.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey ls.img.tapp (pack f' a')) < ls.img.tapp.n :=
    HotImg.home_lt _ _ hls.img.tapp.lg_pos hls.img.tapp.lg_le
  have hdx : (BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * s.regs.r9.toBitVec) *
      (BitVec.ofNat 64 ls.img.tapp.limit).unsigned) >>> 64)).toNat = ls.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey ls.img.tapp (pack f' a')) := by
    rw [hkey]; exact ConLecheX86.Hand.Prove.Store.HomeRange.home_rdx_limit ls.img.tapp _ (Nat.le_of_lt hls.img.tapp.limit_lt) hls.img.tapp.lg_le
  generalize BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * s.regs.r9.toBitVec) *
      (BitVec.ofNat 64 ls.img.tapp.limit).unsigned) >>> 64) = D at hdx ⊢
  have hidx : (D * 4#64).toNat / 4 = ls.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey ls.img.tapp (pack f' a')) := by
    rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]
    omega
  have hv3 : (ls.img.tapp.slots.getD ((D * 4#64).toNat / 4) 0#32).toNat + 3 ≤ ls.img.us.length := by
    rw [hidx]; exact hsl3 _ hhome
  have hb4 : (D * 4#64).toNat / 4 < ls.img.tapp.slots.length := by rw [hidx, hlen]; exact hhome
  have hslot : ls.img.tapp.slot (ls.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey ls.img.tapp (pack f' a'))) =
      (BitVec.setWidth 64 (ls.img.tapp.slots.getD ((D * 4#64).toNat / 4) 0#32)).toNat := by
    rw [ConLecheX86.F2.Prove.Store.MkApp.zext_toNat, hidx]; rfl
  generalize hvv : ls.img.tapp.slots.getD ((D * 4#64).toNat / 4) 0#32 = v at hv3 hslot
  have hs0 : ls.img.tapp.walk (ls.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey ls.img.tapp (pack f' a'))) 0 =
      ls.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey ls.img.tapp (pack f' a')) := by
    simp only [HotImg.walk, Nat.add_zero]; exact Nat.mod_eq_of_lt hhome
  xstep 1
  rw [hvv]
  have hb64 : (BitVec.setWidth 64 v).toNat + 1 + 1 < ls.img.us.length := by
    rw [ConLecheX86.F2.Prove.Store.MkApp.zext_toNat]; omega
  have hb64' : (BitVec.setWidth 64 v).toNat + 2 < ls.img.us.length := by
    rw [ConLecheX86.F2.Prove.Store.MkApp.zext_toNat]; omega
  xstep 2
  ·
    rename_i hz
    obtain ⟨hu1, hu2⟩ :=
      (ConLecheX86.Hand.Prove.Walk.Key64.u64At_key_iff (a := a') hf'32).1 (hz.trans hkey)
    clear hz
    rw [← hslot] at hu1 hu2
    have hmk := ConLecheX86.F2.Prove.Store.MkApp.hit_facts
      (x := ⟨ls.st, ls.img, f', a'⟩) hls.img hhome hf2 hf'32 ha'32 hu1 hu2
    rw [hslot] at hmk
    xcut (.out (BitVec.setWidth 64 v).toNat ls)
    · exact ⟨frame_mv hF0 rfl rfl rfl rfl rfl rfl hdf rfl rfl rfl rfl,
        go_app_run hmiss hv hfh hah h1 h2 (internF2_of (s := LS.ms x ls) hmk), rfl,
        by rw [ConLecheX86.F2.Prove.Store.MkApp.zext_toNat]; exact v.isLt, hls⟩
    · rw [h14, h15] at hm
      simp only [Mem3, LSCells, StoreCells2, HotCellsApp2, HotCells]
      xsep hm
  ·
    rename_i hne
    have hna : ConLecheX86.F2.Prove.Store.MkApp.NotApp ls.img.us
        (ls.img.tapp.slot (ls.img.tapp.walk (ls.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey ls.img.tapp (pack f' a'))) 0)) f'
        a' := by
      rw [hs0, hslot]; exact ConLecheX86.Hand.Prove.Walk.Key64.notApp_of_ne64 hkey hf'32 hne
    clear hne
    xrun hk
    refine App.swk_call3 (c1 := f') (c2 := a') (d := 0) H.callees.swk H.callees.keep.app
      X86WP.tgt_label (frame_mv hF0 rfl rfl rfl rfl rfl rfl hdf rfl rfl rfl rfl) hls ?_ ?_ ?_
    · refine ⟨hls.img, hd1, hda', hkey, rfl, ?_, ?_, ?_, fun _ => hna,
        fun e he => absurd he (Nat.not_lt_zero e), hnb⟩
      · show D.toNat = ls.img.tapp.walk (ls.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey ls.img.tapp (pack f' a'))) 0
        rw [hdx, hs0]
      · show 0 < ls.img.tapp.n
        omega
      · show (BitVec.setWidth 64 v).toNat =
          ls.img.tapp.slot (ls.img.tapp.walk (ls.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey ls.img.tapp (pack f' a'))) 0)
        rw [hs0, hslot]
    · rw [h14, h15]
      simp only [Mem3, LSCells, StoreCells2, HotCellsApp2, HotCells]
      xent
    · intro s' r st' img' hr hrun h32 hOK
      xrun hk
      xcut (.out r ⟨st', img', ls.vi, ls.ws⟩)
      · exact ⟨frame_mv hF0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
          go_app_run hmiss hv hfh hah h1 h2 (internF2_of (s := LS.ms x ls) hrun), hr, h32, hOK⟩
      · exact hm

end ConLecheX86.F2.Prove.F5c.ILPGo
