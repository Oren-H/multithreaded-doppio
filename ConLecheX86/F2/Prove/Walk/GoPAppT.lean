import ConLecheX86.F2.Prove.Walk.GoPApp
import ConLecheX86.F2.Prove.Store.Behind

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.Walk.GoP

namespace ConLecheX86.F2.Prove.Walk.GoP
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open ConLecheX86.F2.Prove.Walk.GoCode

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_app_t {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat} (cal : CalleesM V dm)
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm false dd).args x t.noMem) (hacc : (goMC V dm false dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) (f a f' w : Nat)
    (y : Mid V) :
    (cuts V dm dd x R ra t).Region ((goMC V dm false dd).Outcome dd x R ra t) (.app_t f a f' w y) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hkey, hnb, hge, hv, hy, ⟨st1, hrun1, hrun2⟩, hf32', hax32,
    hdf''⟩ := hpre
  dsimp only [goMC] at hargs hacc
  obtain ⟨hok, hvok, hAD, hkn, -, -, htop, -, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  have hdd' := hrsp hge
  obtain ⟨hf, ha, ef, ea, hdf', hda', -⟩ := app_kids hok.wf hv hdec
  simp only [Handle] at hf ha
  have hE1 := enter_spec' (by rw [args_size]; exact Nat.le_refl _) hkn hbpL hok.wf hAD hdf' hrun1
  obtain ⟨-, -, -, ea', hea'⟩ := enter_spec' (by rw [args_size]; exact Nat.le_refl _) hkn hbpL hE1.1 hE1.2.2.1
    (decodeE_ext hE1.2.1 hda') hrun2
  have hsay := StoreAcc2.of_grow hsa hy.grow
  rw [← h14, ← h15] at hsay
  have hy0 := hy
  rw [← h14] at hy
  have hS := hsay.state
  have hB := hsay.arena
  have hT := hsay.tapp
  have hsp' : s.regs.rsp.toBitVec.toNat + 8 = t.regs.rsp.toBitVec.toNat := by rw [hsp]; bv_omega
  obtain ⟨hf2, hfw, -⟩ := ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hy.ok hdf''
  have hsl := ConLecheX86.F2.Prove.Store.MkApp.slot_facts2 hy.ok (by omega)
  have hws : y.img.us.length ≤ 2 ^ 32 := hy.ok.arena.len ▸ hy.ok.wf2.cap_le
  have hlen : y.img.tapp.slots.length = y.img.tapp.n := hy.ok.tapp.len
  have hpow : y.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hy.ok.tapp.lg_le
  have hrd : RdOK s.regs.rsp.toBitVec 16 := by
    have := StackOK.rd hstk hdd (j := 8) (n := 16) (by omega) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec by rw [hsp]; bv_omega] at this
  obtain ⟨ef'', hef''⟩ := Option.isSome_iff_exists.1 hdf''
  have h8 : 8 ≤ dd := by omega
  simp only [AppMem, MidCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  xrun hk
  have hhome : y.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey y.img.tapp (pack f' w)) < y.img.tapp.n :=
    HotImg.home_lt _ _ hy.ok.tapp.lg_pos hy.ok.tapp.lg_le
  have hdx : (BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * s.regs.r9.toBitVec) *
      (BitVec.ofNat 64 y.img.tapp.limit).unsigned) >>> 64)).toNat = y.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey y.img.tapp (pack f' w)) := by
    rw [hkey]; exact ConLecheX86.Hand.Prove.Store.HomeRange.home_rdx_limit y.img.tapp _ (Nat.le_of_lt hy.ok.tapp.limit_lt) hy.ok.tapp.lg_le
  have hidx : ((BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * s.regs.r9.toBitVec) *
      (BitVec.ofNat 64 y.img.tapp.limit).unsigned) >>> 64)) * 4#64).toNat / 4 = y.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey y.img.tapp (pack f' w)) := by
    rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]
    omega
  have hv3 : (y.img.tapp.slots.getD (((BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * s.regs.r9.toBitVec) *
      (BitVec.ofNat 64 y.img.tapp.limit).unsigned) >>> 64)) * 4#64).toNat / 4) 0#32).toNat + 3 ≤ y.img.us.length := by
    rw [hidx]; exact hsl _ hhome
  have h2' : (BitVec.setWidth 64 (y.img.tapp.slots.getD (((BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * s.regs.r9.toBitVec) *
      (BitVec.ofNat 64 y.img.tapp.limit).unsigned) >>> 64)) * 4#64).toNat / 4) 0#32)).toNat + 3 ≤
      y.img.us.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
      have := (y.img.tapp.slots.getD (((BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * s.regs.r9.toBitVec) *
      (BitVec.ofNat 64 y.img.tapp.limit).unsigned) >>> 64)) * 4#64).toNat / 4) 0#32).isLt; omega)]
    exact hv3
  have hb4 : ((BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * s.regs.r9.toBitVec) *
      (BitVec.ofNat 64 y.img.tapp.limit).unsigned) >>> 64)) * 4#64).toNat / 4 < y.img.tapp.slots.length := by rw [hidx, hlen]; exact hhome
  have hslot : y.img.tapp.slot (y.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey y.img.tapp (pack f' w))) =
      (BitVec.setWidth 64 (y.img.tapp.slots.getD (((BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * s.regs.r9.toBitVec) *
      (BitVec.ofNat 64 y.img.tapp.limit).unsigned) >>> 64)) * 4#64).toNat / 4) 0#32)).toNat := by
    rw [ConLecheX86.F2.Prove.Store.MkApp.zext_toNat, hidx]; rfl
  generalize hvs : y.img.tapp.slots.getD (((BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * s.regs.r9.toBitVec) *
      (BitVec.ofNat 64 y.img.tapp.limit).unsigned) >>> 64)) * 4#64).toNat / 4) 0#32 = v at hv3 hslot
  xrun hk
  have hw1 : (BitVec.setWidth 64 v).toNat + 1 + 1 < y.img.us.length := by
    rw [ConLecheX86.F2.Prove.Store.MkApp.zext_toNat]; omega
  rw [hvs]
  xstep 2
  ·
    rename_i hne
    have hNA : ConLecheX86.F2.Prove.Store.MkApp.NotApp y.img.us (BitVec.setWidth 64 v).toNat f'
        w := app_notApp_of_u64 hkey hf32' hax32 hne
    clear hne
    xrun hk
    refine exit_runs (fun m hm => ?_)
    refine Contract.Meets.use (cal.appSwk.mono_room (Nat.zero_le dd) hdd)
      (x := (⟨⟨y.st, y.img, f', w⟩, 0⟩ : ConLecheX86.F2.Prove.Store.MkApp.SwkArgs))
      (R := (V.cells s.regs.r14.toBitVec y.vi ∗ WalkCellsM s.regs.r14.toBitVec x.toGoArgs y.gen y.ws y.c48) ∗ R)
      (ra := ra) ?_ ?_ ?_ ?_ ?_
    · refine ConLecheX86.Prove.Kept.Tail.call_of_heap ?_ hdf (by omega) ?_
      · show (s.regs.rsp.toBitVec + 8#64).toNat % 16 = 8
        rw [← hsp]; exact hal
      · show m ⊨ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗
          memRegion (s.regs.rsp.toBitVec + 8#64 - BitVec.ofNat 64 dd) dd ∗ _
        have hm' := app_fold2 h8 hdd _ _ _ hm
        simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppSwkC2, ConLecheX86.F2.Prove.Store.MkApp.mkAppC2,
          StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, MachineData.noMem]
        xsep hm'
    · refine ⟨hy.ok, hdf'', by rw [hea']; rfl, hkey, rfl, ?_, Nat.two_pow_pos _, ?_, ?_,
        fun e he => absurd he (Nat.not_lt_zero e), hnb⟩
      · show (BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * s.regs.r9.toBitVec) *
        (BitVec.ofNat 64 y.img.tapp.limit).unsigned) >>> 64)).toNat = y.img.tapp.walk (y.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey y.img.tapp (pack f' w))) 0
        rw [hdx]; simp only [HotImg.walk, Nat.add_zero]; exact (Nat.mod_eq_of_lt hhome).symm
      · show (BitVec.setWidth 64 v).toNat = y.img.tapp.slot (y.img.tapp.walk (y.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey y.img.tapp (pack f' w))) 0)
        simp only [HotImg.walk, Nat.add_zero]; rw [Nat.mod_eq_of_lt hhome]; exact hslot.symm
      · intro _
        simp only [ConLecheX86.F2.Prove.Store.MkApp.Args.slotAt, HotImg.walk, Nat.add_zero]
        rw [Nat.mod_eq_of_lt hhome, hslot]; exact hNA
    · exact hsay
    · show StackAt dd (s.regs.rsp.toBitVec + 8#64)
      rw [← hsp]; exact hstk
    · intro st hst
      refine Eventually.done _ (Or.inl (ConLecheX86.Prove.Kept.Tail.outcome_tail hst ?_ ⟨rfl, hbp, h12, h13, h14, h15⟩
        (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩) ?_ (fun _ _ => trivial) ?_))
      · apply UInt64.toBitVec_inj.mp
        exact hsp.symm
      · intro s'
        exact app_swk_post cal.keep (t := t.noMem) hy0 hef'' hea'
          (fun r st' hmk => go_app_run hv hf ha hrun1 hrun2 hmk) (congrArg UInt64.toBitVec h15)
          (congrArg UInt64.toBitVec h14)
      · intro a' s' he
        obtain ⟨he1, -, he14, he15, hedf, hek⟩ := he
        exact ⟨he1, he14.trans h14, he15.trans h15, hedf, Kept.trans' (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩) hek⟩

  ·
    rename_i hq
    rw [hkey] at hq
    obtain ⟨h1, h2⟩ := pack_units hq hf32' hax32
    clear hq
    rw [← hslot] at h1 h2
    have h2' : y.img.us.getD (y.img.tapp.slot (y.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey y.img.tapp (pack f' w))) + 2) 0 =
        BitVec.ofNat 32 w := h2
    have hmk := home_hit hy.ok hhome hf32' hax32 hf2 h1 h2'
    have hr := go_app_run hv hf ha hrun1 hrun2 hmk
    rw [hslot] at hr
    xrun hk
    xend
    refine ret_app (c := t.regs.rbx.toBitVec) hdd h8 y hsp
      (by show s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]; bv_omega) hdf
      ⟨rfl, hbp, h12, h13, h14, h15⟩ (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩) hr hy0 ?_
    show m ⊨ _
    simp only [MidCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
    rw [← h14, ← h15]
    xsep hm

set_option maxHeartbeats 4000000 in
theorem r_app_et {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat} (cal : CalleesM V dm)
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm false dd).args x t.noMem) (hacc : (goMC V dm false dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) (f a w : Nat) :
    (cuts V dm dd x R ra t).Region ((goMC V dm false dd).Outcome dd x R ra t) (.app_et f a w) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept⟩, hv, hkey, hnb, hw32, hrunf, hruna⟩ := hpre
  dsimp only [goMC] at hargs hacc
  have hy0 := MidOK.init (dm := dm) (dd := dd) hargs hacc
  obtain ⟨hok, hvok, hAD, hkn, -, -, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hf, ha, ef, ea, hdf', hda', -⟩ := app_kids hok.wf hv hdec
  simp only [Handle] at hf ha
  have hf32 : f < 2 ^ 32 := by
    have : t.regs.rdi.toBitVec.toNat < 2 ^ 32 := hdi32
    omega
  obtain ⟨-, -, -, ew, hew⟩ := enter_spec' (by rw [args_size]; exact Nat.le_refl _) hkn hbpL hok.wf hAD hda' hruna
  have hspB : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hsay := hsa
  rw [← h14, ← h15] at hsay
  have hS := hsay.state
  have hB := hsay.arena
  have hT := hsay.tapp
  have hstk' : StackAt dd s.regs.rsp.toBitVec := by rw [hspB]; exact hstk
  have ⟨hsr, hsw⟩ := hstk'
  have hdfs : (x.st.decodeE f).isSome := by rw [hdf']; rfl
  obtain ⟨hf2, hfw, -⟩ := ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hok hdfs
  have hsl := ConLecheX86.F2.Prove.Store.MkApp.slot_facts2 hok (by omega)
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hlen : x.img.tapp.slots.length = x.img.tapp.n := hok.tapp.len
  have hpow : x.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  simp only [EntryMem, goMC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15]
  xrun hk
  have hhome : x.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey x.img.tapp (pack f w)) <
      x.img.tapp.n :=
    HotImg.home_lt _ _ hok.tapp.lg_pos hok.tapp.lg_le
  have hdx : (BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * s.regs.r9.toBitVec) *
      (BitVec.ofNat 64 x.img.tapp.limit).unsigned) >>> 64)).toNat =
      x.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey x.img.tapp (pack f w)) := by
    rw [hkey]
    exact ConLecheX86.Hand.Prove.Store.HomeRange.home_rdx_limit x.img.tapp _ (Nat.le_of_lt hok.tapp.limit_lt)
      hok.tapp.lg_le
  have hidx : ((BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * s.regs.r9.toBitVec) *
      (BitVec.ofNat 64 x.img.tapp.limit).unsigned) >>> 64)) * 4#64).toNat / 4 =
      x.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey x.img.tapp (pack f w)) := by
    rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]
    omega
  have hv3 : (x.img.tapp.slots.getD (((BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * s.regs.r9.toBitVec) *
      (BitVec.ofNat 64 x.img.tapp.limit).unsigned) >>> 64)) * 4#64).toNat / 4) 0#32).toNat + 3 ≤
      x.img.us.length := by
    rw [hidx]; exact hsl _ hhome
  have h2' : (BitVec.setWidth 64 (x.img.tapp.slots.getD (((BitVec.ofInt 64 ((BitVec.unsigned
      (11400714819323198485#64 * s.regs.r9.toBitVec) * (BitVec.ofNat 64 x.img.tapp.limit).unsigned) >>> 64)) * 4#64).toNat / 4)
      0#32)).toNat + 3 ≤ x.img.us.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
      have := (x.img.tapp.slots.getD (((BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * s.regs.r9.toBitVec) *
      (BitVec.ofNat 64 x.img.tapp.limit).unsigned) >>> 64)) * 4#64).toNat / 4) 0#32).isLt; omega)]
    exact hv3
  have hb4 : ((BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * s.regs.r9.toBitVec) *
      (BitVec.ofNat 64 x.img.tapp.limit).unsigned) >>> 64)) * 4#64).toNat / 4 < x.img.tapp.slots.length := by
    rw [hidx, hlen]; exact hhome
  have hslot : x.img.tapp.slot (x.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey x.img.tapp
      (pack f w))) =
      (BitVec.setWidth 64 (x.img.tapp.slots.getD (((BitVec.ofInt 64 ((BitVec.unsigned
      (11400714819323198485#64 * s.regs.r9.toBitVec) * (BitVec.ofNat 64 x.img.tapp.limit).unsigned) >>> 64)) * 4#64).toNat / 4)
      0#32)).toNat := by
    rw [ConLecheX86.F2.Prove.Store.MkApp.zext_toNat, hidx]; rfl
  generalize hvs : x.img.tapp.slots.getD (((BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * s.regs.r9.toBitVec) *
      (BitVec.ofNat 64 x.img.tapp.limit).unsigned) >>> 64)) * 4#64).toNat / 4) 0#32 = v at hv3 hslot
  xrun hk
  have hw1 : (BitVec.setWidth 64 v).toNat + 1 + 1 < x.img.us.length := by
    rw [ConLecheX86.F2.Prove.Store.MkApp.zext_toNat]; omega
  rw [hvs]
  xstep 2
  ·
    rename_i hne
    have hNA : ConLecheX86.F2.Prove.Store.MkApp.NotApp x.img.us (BitVec.setWidth 64 v).toNat f w :=
      app_notApp_of_u64 hkey hf32 hw32 hne
    clear hne
    xrun hk
    refine exit_runs (fun m hm => ?_)
    refine Contract.Meets.use (cal.appSwk.mono_room (Nat.zero_le dd) hdd)
      (x := (⟨⟨x.st, x.img, f, w⟩, 0⟩ : ConLecheX86.F2.Prove.Store.MkApp.SwkArgs))
      (R := (V.cells s.regs.r14.toBitVec x.vi ∗ WalkCellsM s.regs.r14.toBitVec x.toGoArgs x.gen x.ws x.c48) ∗ R)
      (ra := ra) ?_ ?_ ?_ ?_ ?_
    · refine ConLecheX86.Prove.Kept.Tail.call_of_heap ?_ hdf (by omega) ?_
      · show s.regs.rsp.toBitVec.toNat % 16 = 8
        rw [hspB]; exact hal
      · show m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
          memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ _
        simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppSwkC2, ConLecheX86.F2.Prove.Store.MkApp.mkAppC2,
          StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, MachineData.noMem]
        xsep hm
    · refine ⟨hok, hdfs, by rw [hew]; rfl, hkey, rfl, ?_, Nat.two_pow_pos _, ?_, ?_,
        fun e he => absurd he (Nat.not_lt_zero e), hnb⟩
      · show (BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * s.regs.r9.toBitVec) *
          (BitVec.ofNat 64 x.img.tapp.limit).unsigned) >>> 64)).toNat =
          x.img.tapp.walk (x.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey x.img.tapp
            (pack f w))) 0
        rw [hdx]; simp only [HotImg.walk, Nat.add_zero]; exact (Nat.mod_eq_of_lt hhome).symm
      · show (BitVec.setWidth 64 v).toNat = x.img.tapp.slot (x.img.tapp.walk (x.img.tapp.home
          (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey x.img.tapp (pack f w))) 0)
        simp only [HotImg.walk, Nat.add_zero]; rw [Nat.mod_eq_of_lt hhome]; exact hslot.symm
      · intro _
        simp only [ConLecheX86.F2.Prove.Store.MkApp.Args.slotAt, HotImg.walk, Nat.add_zero]
        rw [Nat.mod_eq_of_lt hhome, hslot]; exact hNA
    · exact hsay
    · show StackAt dd s.regs.rsp.toBitVec
      exact hstk'
    · intro st hst
      refine Eventually.done _ (Or.inl (ConLecheX86.Prove.Kept.Tail.outcome_tail hst ?_
        ⟨hbx, hbp, h12, h13, h14, h15⟩ (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩) ?_ (fun _ _ => trivial) ?_))
      · first
        | exact hsp
        | (apply UInt64.toBitVec_inj.mp; rw [hsp])
      · intro s'
        exact app_swk_post cal.keep (t := t.noMem) hy0 hdf' hew
          (fun r st' hmk => go_app_run hv hf ha hrunf hruna hmk) (congrArg UInt64.toBitVec h15)
          (congrArg UInt64.toBitVec h14)
      · intro a' s' he
        obtain ⟨he1, -, he14, he15, hedf, hek⟩ := he
        exact ⟨he1, he14.trans h14, he15.trans h15, hedf, Kept.trans' (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩) hek⟩
  ·
    rename_i hq
    rw [hkey] at hq
    obtain ⟨h1, h2⟩ := pack_units hq hf32 hw32
    clear hq
    rw [← hslot] at h1 h2
    have h2' : x.img.us.getD (x.img.tapp.slot (x.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey
        x.img.tapp (pack f w))) + 2) 0 = BitVec.ofNat 32 w := h2
    have hmk := home_hit hok hhome hf32 hw32 hf2 h1 h2'
    have hr := go_app_run hv hf ha hrunf hruna hmk
    rw [hslot] at hr
    xrun hk
    xend
    refine ret_out hdd (Mid.of x) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hspB]) hdf
      ⟨hbx, hbp, h12, h13, h14, h15⟩
      (by first | exact hkept | exact Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩) hr hy0 ?_
    show m ⊨ _
    simp only [MidCells, Mid.of, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
    rw [← hspB, ← h14, ← h15]
    xsep hm

end ConLecheX86.F2.Prove.Walk.GoP
