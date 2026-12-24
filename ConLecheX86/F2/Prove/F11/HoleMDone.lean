import ConLecheX86.F2.Prove.F11.HoleMDs
import ConLecheX86.F2.Prove.F5.MkAppNC2
import ConLecheX86.Prove.F11.HoleMDone

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.Rfv.HoleM

open ConLecheX86.Prove.F11 (WalkCells HsRO)
open ConLecheX86.Prove.F11.Rfv (HoleRO HolesRO FvRO rfvKind optH)
open ConLecheX86.Prove.F11.Rfv.HoleM (bufSz Recs Mine Junk holeAt HoleOK P3 szAt sat_drop sw64 ld_lo lo32_toNat
  getD_map_toNat getD_mem' stk_sub stack_top wpS_openE3 wpS_pure3 and_m16 noro_w32s lends_w32 wpS_openE3L
  wpS_pure3L sat_rel)
open ConLecheX86.Prove.F11.Replace (FvMapOK)
open ConLecheX86.F2.Prove.F5.MkAppN (Args cellAt mkAppNC)
open ConLecheX86.F2.Prove.F11.Replace

/-! ## No read-only cell in the store's cells -/

theorem noro_units (a : BitVec 64) : ∀ l : List (BitVec 32), SepProp.NoRO (X86WP.Heap.pointsToWords32 a l)
  | [] => by rw [X86WP.Heap.pointsToWords32_nil]; exact SepProp.NoRO.emp
  | v :: l => by
    rw [X86WP.Heap.pointsToWords32_cons]
    exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (noro_units _ l)

theorem noro_store (B S : BitVec 64) (img : StoreImg2) : SepProp.NoRO (StoreCells2 B S img) := by
  unfold StoreCells2 HotCellsLam2 HotCellsPi2 HotCellsApp2
  repeat (first | exact SepProp.NoRO.pointsTo64 _ _ | exact SepProp.NoRO.pointsTo32 _ _ | exact noro_w32s _ _ | exact noro_units _ _ | refine SepProp.NoRO.sepConj ?_ ?_)

variable [XHost]

/-- The caller's own buffer. -/
def OwnB {V : Tables2} (x : Args V) (t : MachineData) : SepProp := X86WP.Heap.pointsToWords32 (cellAt t) x.cs

/-- What the caller passes beside the buffer. -/
def QB {V : Tables2} (x : Args V) (t : MachineData) : SepProp :=
  StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi

/-- What the caller keeps of `mk_app_n`'s post (the read-only cells dropped). -/
def QB' {V : Tables2} (x : Args V) (t s : MachineData) : SepProp :=
  ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
    ⌜mkAppNWF2 x.st t.regs.rdi.toBitVec.toNat (x.cs.map (·.toNat)) = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧
      ConLecheX86.F2.Prove.F7.StoreStep2 x.st st' x.img img' ∧ x.st.Ext st' ∧
      ConLecheX86.Prove.F7.LiveE st' s.regs.rax.toBitVec.toNat ∧ vi' = x.vi⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi')

/-- **`mk_app_n` with the buffer lent**. -/
theorem appN_lend {V : Tables2} {dm : Nat} (hc : RfvCallees V dm) (hnoro : ∀ S vi, SepProp.NoRO (V.cells S vi)) :
    (lendC (mkAppNC V) OwnB QB QB').Meets dm (Kraken.Labels.label! "mk_app_n") := by
  refine meets_lend hc.appN OwnB (fun x t => cellAt t ↦₃₂ᵣ* x.cs) QB QB' (fun x t => lends_w32 _ _) ?_ ?_ ?_
  · intro x t
    simp only [mkAppNC, QB]
    xent
  · intro x t s h hh
    obtain ⟨st', img', vi', hh⟩ := hh
    simp only [QB', sepExists_sepConj]
    refine ⟨st', img', vi', ?_⟩
    dsimp only at hh ⊢
    rw [sepConj_assoc]
    have e : (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
        (cellAt t ↦₃₂ᵣ* x.cs)) ⊢ (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
          V.cells t.regs.r14.toBitVec vi') ∗ anyHeap := by
      rw [← sepConj_assoc]; exact sepConj_mono_right (entails_anyHeap _)
    exact sepConj_mono_right e h hh
  · intro x t s
    exact .sepExists fun _ => .sepExists fun _ => .sepExists fun _ =>
      .sepConj (.pure _) (.sepConj (noro_store _ _ _) (hnoro _ _))

omit [XHost] in
/-- A distance below an address, taken in four steps. -/
theorem below4 {r : BitVec 64} {m a b c : Nat} (h : m = a + 8 + b + c) :
    r - BitVec.ofNat 64 m = r - BitVec.ofNat 64 a - 8#64 - BitVec.ofNat 64 b - BitVec.ofNat 64 c := by
  subst h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

set_option maxHeartbeats 4000000 in
theorem r_dsdone {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvCode.code k) (V : Tables2) (dm dd : Nat) (hc : RfvCallees V dm)
    (hnoro : ∀ S vi, SepProp.NoRO (V.cells S vi))
    (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (ctx : NestCtx) (prog : List NestHole) (N : Nat)
    (mw cw : List (BitVec 64)) (nvs pvs : List (BitVec 32)) (he : EF V dm dd x t) (hF : x.F = .holeImg ctx prog N)
    (m' : Nat) (hw : List (BitVec 64)) (dvs : List (BitVec 32)) (ys : List Handle) (ls : LS V) :
    (cuts V dd x R ra t ctx prog mw cw nvs pvs).Region ((holeC V dm dd).Outcome dd x R ra t)
      (.dsdone m' hw dvs ys ls) := by
  xenter hk
  obtain ⟨hsp, ⟨hbx, h14, h15, hdf, hkept, hge⟩, hbp, hds⟩ := hpre
  obtain ⟨⟨hl4, hcn, hlvw, hnds, hrd, hdv, hdrd, hsmall⟩, hlt, hhi, hinv, hroom', hjle, hylen, hrun, hok, hys32⟩ :=
    hds
  obtain ⟨⟨hok0, hvok0, hfok, hlev, h12lt, hlen0, hwb, hmemo0, hst0, hlim48, hroom⟩, hdi32, -⟩ := he.args
  obtain ⟨hsa, hva, hrlim, hwgen, hrwb, hwA⟩ := he.acc
  dsimp only [MachineData.noMem] at hlev h12lt hroom hdi32 hsa hva hrlim hwgen hrwb
  have hdd := hroom hge
  have hd64 := he.dd64
  have hal := he.al
  have hfok' : FvMapOK x.st (.holeImg ctx prog N) := hF ▸ hfok
  have hlev' : t.regs.r12.toBitVec.toNat ≤ N := by rw [hF] at hlev; exact hlev
  have hplt : m' < prog.length := by have := hfok'.1; lia
  have hszd : szAt prog m' = (4 * (prog.getD m' default).key.ds.length + 15) / 16 * 16 := rfl
  have hroom2 : szAt prog m' + 24 + x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := hroom'
  have hszl : 4 * (prog.getD m' default).key.ds.length ≤ szAt prog m' := by lia
  have hsz64 : szAt prog m' < 2 ^ 64 := by lia
  have hspn : s.regs.rsp.toBitVec.toNat + 24 + szAt prog m' = t.regs.rsp.toBitVec.toNat := by
    have e1 : (BitVec.ofNat 64 (szAt prog m')).toNat = szAt prog m' := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz64]
    have e2 : (t.regs.rsp.toBitVec - 24#64).toNat = t.regs.rsp.toBitVec.toNat - 24 := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
    rw [hsp, BitVec.toNat_sub, e1, e2]; lia
  have hhl := hfok'.2.2.2.2 _ (getD_mem' hplt)
  rw [List.take_of_length_le (Nat.le_refl _)] at hrun
  obtain ⟨hwfl, -, hysd⟩ := rfvList_grows hok0.wf2 (ConLecheX86.Prove.F11.Replace.FvMapOK.atLevel hfok' (by lia)) hhl.2.2 hrun
  rw [← hbp] at hrd
  rw [← h14] at hrlim hwgen hrwb
  simp only [MemD, P3, RC, RCells, WalkCells]
  rw [← hsp, ← hbp, ← hbx, ← h14, ← h15]
  have hcn' : (BitVec.setWidth 64 (BitVec.setWidth 32 (hw.getD 0 0#64 >>> 0))).toNat =
      (prog.getD m' default).key.cname := by rw [ld_lo, ← hcn, lo32_toNat]
  have hlv' : (BitVec.setWidth 64 (BitVec.setWidth 32 (hw.getD 0 0#64 >>> 32))).toNat =
      (prog.getD m' default).key.lvls := by rw [sw64, ← hlvw]
  have hstk1 : StackAt dm (s.regs.rsp.toBitVec - 8) := by
    have hst := stk_sub he.stk (n := 32 + szAt prog m') (D := dm) (by lia) (by lia)
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 (32 + szAt prog m') by
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact hst
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hsa1 := StoreAcc2.of_grow hsa hok.grow
  have hva1 := hok.vacc
  rw [← h14, ← h15] at hsa1
  rw [← h14] at hva1
  obtain ⟨nn, hnN⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.isSome_decodeN_ext hok.ext hhl.1)
  obtain ⟨lus, hlN⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.isSome_decodeLs_ext hok.ext hhl.2.1)
  have hrd32 : RdOK s.regs.rsp.toBitVec (4 * (List.map (BitVec.ofNat 32) ys).length) := by
    have h0 := (stack_top he.stk (n := 24 + szAt prog m') (by lia)).1
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (24 + szAt prog m') = s.regs.rsp.toBitVec by
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h0
    have := h0.sub 0 (4 * (List.map (BitVec.ofNat 32) ys).length) (by rw [List.length_map]; lia)
    rwa [show s.regs.rsp.toBitVec + BitVec.ofNat 64 0 = s.regs.rsp.toBitVec from BitVec.add_zero _] at this
  have E0 := fun (_ : Unit) => (⟨⟨hF, hsp, hbx, h14, h15, hdf, hge, hbp, hlt⟩, ⟨hhi, hinv, hroom', hjle, hylen, hrun,
      hcn, hlvw, hnds⟩, ⟨hdv, h12lt, hlen0, hwb, hlim48, hroom, hdi32, hdd, hd64⟩, ⟨hal, hlev', hplt, hszd, hsz64,
      hcn', hlv', hnN, hlN⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
  clear hF hsp hbx h14 h15 hdf hge hbp hlt hhi hinv hroom' hjle hylen hrun hcn hlvw hnds hdv h12lt hlen0 hwb hlim48
    hroom hdi32 hdd hd64 hal hlev' hplt hszd hsz64 hcn' hlv' hnN hlN
  xrun hk
  all_goals obtain ⟨⟨hF, hsp, hbx, h14, h15, hdf, hge, hbp, hlt⟩, ⟨hhi, hinv, hroom', hjle, hylen, hrun, hcn, hlvw,
              hnds⟩, ⟨hdv, h12lt, hlen0, hwb, hlim48, hroom, hdi32, hdd, hd64⟩, ⟨hal, hlev', hplt, hszd, hsz64, hcn',
              hlv', hnN, hlN⟩⟩ := E0 ()
  xcallHe hc.const with (⟨ls.st, ls.img, ls.vi⟩ : MkArgs2 V) (frame := F)
  case hd => lia
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkConstVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal0
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Store.mkConstVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hok.img, hok.vok, hc.decl _ _ _ hok.vok, ?_, ?_⟩
    · rw [hcn', hnN]; rfl
    · rw [hlv', hlN]; rfl
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Store.mkConstVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hsa1, hva1, trivial⟩
  case hstk => exact hstk1
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨hex, -, h14', h15', hdf', hk'⟩ := hends
    exact Runs.done (Or.inl (Or.inr ⟨⟨hex ▸ GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
      kept_trans hkept hk'⟩, Satisfies.mono (by xaf) hm'⟩))
  case hret =>
    intro s' _
    simp only [ConLecheX86.F2.Prove.Store.mkConstVC, mkVC2]
    refine wpS_openE3 fun st1 => wpS_openE3 fun img1 => wpS_openE3 fun vi1 => wpS_pure3 fun hφ => ?_
    obtain ⟨hmk1, hok1, hvok1, hva1', hg1, -⟩ := hφ
    simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hmk1 hva1'
    rw [hcn', hlv'] at hmk1
    obtain ⟨hwf1, hx1, hd1⟩ := ConLecheX86.Link.mkConst2_spec_WF2 hwfl hnN hlN hmk1
    have h1lt : s'.regs.rax.toBitVec.toNat < 2 ^ 32 := (kid_facts2 hok1 (by rw [hd1]; rfl)).2.2
    have hz1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat =
        s'.regs.rax.toBitVec.toNat := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt (by lia)]
    have hcsm : (List.map (BitVec.ofNat 32) ys).map (·.toNat) = ys := by
      rw [List.map_map]
      conv => rhs; rw [← List.map_id ys]
      apply List.map_congr_left
      intro y hy
      simp only [Function.comp, BitVec.toNat_ofNat, id]
      exact Nat.mod_eq_of_lt (hys32 y hy)
    xrun hk
    xcallHe (appN_lend hc hnoro) with (⟨st1, img1, vi1, ys.map (BitVec.ofNat 32)⟩ : Args V) (frame := F2)
    case hd => lia
    case hmem =>
      simp only [lendC, OwnB, QB, cellAt, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [show s.regs.rsp.toBitVec + 0#64 * 4#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xent
    case hal => exact hal0
    case hdf => rfl
    case hargs =>
      simp only [lendC, mkAppNC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hok1, hvok1, by rw [hz1, hd1]; rfl, ?_, ?_⟩
      · intro c hcm
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hcm
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hys32 y hy)]
        exact ConLecheX86.Link.isSome_decodeE_ext hx1 (hysd y hy)
      · rw [List.length_map, hylen, hnds]; rfl
    case hacc =>
      simp only [lendC, mkAppNC, cellAt, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [show s.regs.rsp.toBitVec + 0#64 * 4#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact ⟨StoreAcc2.of_grow hsa1 hg1, hva1', hrd32⟩
    case hstk => exact hstk1
    case hend =>
      intro ra' a' s2 hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans hends h14 h15 hkept, Satisfies.mono (by xaf) hm'⟩))
    case hret =>
      intro s2 _
      simp only [lendC, QB']
      refine wpS_openE3L fun st2 => wpS_openE3L fun img2 => wpS_openE3L fun vi2 => wpS_pure3L fun hφ => ?_
      obtain ⟨hmk2, hok2, hvok2, hva2, hg2⟩ := hφ
      simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hmk2 hva2
      rw [hz1, hcsm] at hmk2
      obtain ⟨hwf2, hx2, -⟩ := mkAppNW_grows hwf1 (by rw [hd1]; rfl)
        (fun c hcm => ConLecheX86.Link.isSome_decodeE_ext hx1 (hysd c hcm)) hmk2
      xrun hk
      have hx4 : (hw.getD 2 0#64 * 4#64 + 15#64).toNat = 4 * (prog.getD m' default).key.ds.length + 15 := by
        rw [BitVec.toNat_add, BitVec.toNat_mul, hnds]; simp only [BitVec.toNat_ofNat]; lia
      have hsz : (hw.getD 2 0#64 * 4#64 + 15#64 &&& 18446744073709551600#64).toNat = szAt prog m' := by
        rw [and_m16 _ _ (by decide), hx4]; rfl
      have hszb : (hw.getD 2 0#64 * 4#64 + 15#64 &&& 18446744073709551600#64) =
          BitVec.ofNat 64 (szAt prog m') := by
        apply BitVec.eq_of_toNat_eq; rw [hsz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz64]
      have hva1t : V.acc t.regs.r14.toBitVec vi1 := by rw [← h14]; exact hva1'
      have hva2t : V.acc t.regs.r14.toBitVec vi2 := by rw [← h14]; exact hva2
      have hD : dm + 32 + szAt prog m' ≤ dd := by lia
      xcut (.out (some s2.regs.rax.toBitVec.toNat) ⟨st2, img2, vi2, ls.ws⟩)
      · refine ⟨?_, ⟨hbx, h14, h15, rfl, hkept, hge⟩, rfl, ?_, ?_⟩
        · show (hw.getD 2 0#64 * 4#64 + 15#64 &&& 18446744073709551600#64) + s.regs.rsp.toBitVec =
            t.regs.rsp.toBitVec - 24#64
          rw [hszb, hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · rw [hinv]; exact frame_model hhi hrun hmk1 hmk2
        · exact (hok.after_mk hx1 hok1 hvok1 hva1t hg1).after_mk hx2 hok2 hvok2 hva2t hg2.1.1
      · simp only [OwnB, ConLecheX86.F2.Prove.F5.MkAppN.cellAt, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm
        rw [show s.regs.rsp.toBitVec + 0#64 * 4#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
        simp only [MemO, P3, RC, RCells, WalkCells]
        rw [show t.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 (dd - 24) = s.regs.rsp.toBitVec - 8#64 -
          BitVec.ofNat 64 dm - BitVec.ofNat 64 (dd - 32 - szAt prog m' - dm) by rw [hsp]; exact below4 (by lia)]
        rw [show dd - 24 = (dd - 32 - szAt prog m' - dm) + dm + 8 + szAt prog m' by lia]
        rw [← hbx, ← h14, ← h15]
        refine sat_rel (J := (s.regs.rbp.toBitVec ↦₆₄ᵣ* hw) ∗ (hw.getD 1 0#64 ↦₃₂ᵣ* dvs) ∗
            Junk s.regs.rbx.toBitVec prog mw cw nvs pvs m')
          (F := (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img2 ∗ V.cells s.regs.r14.toBitVec vi2) ∗
            (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ P3 t ∗
            ((WalkCells s.regs.r14.toBitVec x.lim x.gen x.wbase ls.ws ∗ FvRO s.regs.rbx.toBitVec x.F) ∗
              ((s.regs.rbp.toBitVec ↦₆₄ᵣ* hw) ∗ (hw.getD 1 0#64 ↦₃₂ᵣ* dvs) ∗
                Junk s.regs.rbx.toBitVec prog mw cw nvs pvs m')) ∗ R)
          s.regs.rsp.toBitVec (ys.map (BitVec.ofNat 32)) (szAt prog m') dm
          (dd - 32 - szAt prog m' - dm) (by rw [List.length_map, hylen]; exact hszl) (by lia) ?_ ?_ hm
        · rw [List.length_map, hylen]; simp only [P3, WalkCells]; xent
        · simp only [P3, WalkCells]; xent

end ConLecheX86.F2.Prove.F11.Rfv.HoleM
