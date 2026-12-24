import ConLecheX86.F2.Prove.F11.HoleMFrame
import ConLecheX86.Prove.F11.HoleMOut
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.F2.Store.Facts2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.Rfv.HoleM

open ConLecheX86.Prove.F11 (HsRO)
open ConLecheX86.Prove.F11.Rfv (HoleRO HolesRO FvRO rfvKind optH)
open ConLecheX86.Prove.F11.Rfv.HoleM (bufSz Recs Mine Junk holeAt HoleOK P3 szAt sat_drop sw64 getD_map_toNat
  getD_mem' stk_sub stack_top wpS_openE3 wpS_pure3)
open ConLecheX86.Prove.F11.Replace (FvMapOK)
open ConLecheX86.F2.Prove.F11.Replace

theorem rfvList_snoc {f : FvMap} : ∀ (xs : List Handle) (y : Handle) (st : Store) (rs : List Handle) (s1 : Store)
    (r : Handle) (s2 : Store), rfvList f xs st = some (rs, s1) → rfv f y s1 = some (r, s2) →
    rfvList f (xs ++ [y]) st = some (rs ++ [r], s2)
  | [], y, st, rs, s1, r, s2, h1, h2 => by
    rw [rfvList_nil] at h1
    simp only [Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rw [List.nil_append, RfvAux.rfvList_cons_b, h2]
    simp only [Option.bind_some, rfvList_nil, Option.map_some, List.nil_append]
  | x :: xs, y, st, rs, s1, r, s2, h1, h2 => by
    rw [RfvAux.rfvList_cons_b] at h1
    rcases e : rfv f x st with _ | ⟨a, sa⟩
    · rw [e] at h1; cases h1
    · rw [e] at h1
      simp only [Option.bind_some] at h1
      rcases e2 : rfvList f xs sa with _ | ⟨q, sq⟩
      · rw [e2] at h1; cases h1
      · rw [e2] at h1
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        rw [List.cons_append, RfvAux.rfvList_cons_b, e]
        simp only [Option.bind_some]
        rw [rfvList_snoc xs y sa q sq r s2 e2 h2]
        rfl

theorem ds_back {t : MachineData} {p f : BitVec 64} {cs : List (BitVec 32)} {dd sz n : Nat} {J R : SepProp} (hsz : 32 + sz ≤ dd) (h24 : 24 ≤ dd) (hd : dd < 2 ^ 64) (hcs : 4 * cs.length ≤ sz) (hn : cs.length = n)
    (hp : p = t.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 sz) :
    memRegion (p - 8) 8 ∗ (memRegion (p - 8 - BitVec.ofNat 64 (dd - 32 - sz)) (dd - 32 - sz) ∗
      ((t.regs.rsp.toBitVec ↦₆₄ f) ∗ P3 t ∗ (X86WP.Heap.pointsToWords32 p cs ∗ memRegion (p + BitVec.ofNat 64 (4 * n)) (sz - 4 * n)) ∗ (J ∗ R))) ⊢
      (t.regs.rsp.toBitVec ↦₆₄ f) ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (J ∗ R)) := by
  subst hn
  have e1 : memRegion p sz = memRegion p (4 * cs.length) ∗ memRegion (p + BitVec.ofNat 64 (4 * cs.length)) (sz - 4 * cs.length) := by
    have := memRegion_split p (4 * cs.length) (sz - 4 * cs.length) (by lia)
    rwa [show 4 * cs.length + (sz - 4 * cs.length) = sz by lia] at this
  have e2 : memRegion (t.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 (dd - 24)) (dd - 24) = memRegion p sz ∗ (memRegion (p - 8) 8 ∗ memRegion (p - 8 - BitVec.ofNat 64 (dd - 32 - sz)) (dd - 32 - sz)) := by
    rw [region_top_split (r := t.regs.rsp.toBitVec - 24#64) (n := sz) (by lia) (by lia), ← hp, region_top_split (r := p) (n := 8) (by lia) (by lia), show dd - 24 - sz - 8 = dd - 32 - sz by lia]
    rfl
  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (ConLecheX86.Prove.F11.Rfv.HoleM.P3_region t h24 hd)))
  rw [e2, e1]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left (ConLecheX86.Prove.F11.Rfv.HoleM.words32_region p cs (by lia)))))))) ?_
  exact Entails.of_eq (by ac_rfl)

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_ds {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvCode.code k) (V : Tables2) (dm dd : Nat) (hb : RBelow V dm dd)
    (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (ctx : NestCtx) (prog : List NestHole) (N : Nat)
    (mw cw : List (BitVec 64)) (nvs pvs : List (BitVec 32)) (he : EF V dm dd x t) (hF : x.F = .holeImg ctx prog N)
    (m' : Nat) (hw : List (BitVec 64)) (dvs : List (BitVec 32)) (j : Nat) (ys : List Handle) (ls : LS V) :
    (cuts V dd x R ra t ctx prog mw cw nvs pvs).Region (HoleOut V dm dd x R ra t)
      (.ds m' hw dvs j ys ls) := by
  xenter hk
  obtain ⟨hsp, ⟨hbx, h14, h15, hdf, hkept, hge⟩, hbp, h12, h13, hds⟩ := hpre
  obtain ⟨⟨hl4, hcn, hlvw, hnds, hrd, hdv, hdrd, hsmall⟩, hlt, hhi, hinv, hroom', hjle, hylen, hrun, hok, hys32⟩ :=
    hds
  obtain ⟨⟨hok0, hvok0, hfok, hlev, h12lt, hmemo0, hlim48, hroom⟩, hdi32, -⟩ := he.args
  obtain ⟨hsa, hva, hwA⟩ := he.acc
  have hrlim : RdOK (t.noMem.regs.r14.toBitVec + 56#64) 8 := RdOK.of_wr (hsa.state.sub 56 8 (by lia))
  dsimp only [MachineData.noMem] at hlev h12lt hroom hdi32 hsa hva hrlim
  have hdd := hroom hge
  have hd64 := he.dd64
  have hfok' : FvMapOK x.st (.holeImg ctx prog N) := hF ▸ hfok
  have hlev' : t.regs.r12.toBitVec.toNat ≤ N := by rw [hF] at hlev; exact hlev
  have hplt : m' < prog.length := by have := hfok'.1; lia
  have hdvl : dvs.length = (prog.getD m' default).key.ds.length := by rw [← hdv, List.length_map]
  have hrd0 := hrd
  rw [← hbp] at hrd
  rw [← h14] at hrlim
  simp only [MemD, P3, RC, RCells, NWalk]
  rw [← hsp, ← hbp, ← hbx, ← h14, ← h15]
  have hszd : szAt prog m' = (4 * (prog.getD m' default).key.ds.length + 15) / 16 * 16 := rfl
  have hroom2 : szAt prog m' + 24 + x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := hroom'
  xrun hk
  ·
    have h1 : s.regs.r13.toBitVec.ult (hw.getD 2 0#64) = false := by assumption
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h1
    rw [h13, hnds] at h1
    have hjn : j = (prog.getD m' default).key.ds.length := by lia
    subst hjn
    xcut (.dsdone m' hw dvs ys ls)
    · exact ⟨hsp, ⟨hbx, h14, h15, hdf, hkept, hge⟩, hbp,
        ⟨⟨hl4, hcn, hlvw, hnds, hbp ▸ hrd, hdv, hdrd, hsmall⟩, hlt, hhi, hinv, hroom', hjle, hylen, hrun, hok, hys32⟩⟩
    · simp only [MemD, P3, RC, RCells, NWalk]
      rw [← hsp, ← hbp, ← hbx, ← h14, ← h15]
      exact hm
    · show 1 < 2 + ((prog.getD m' default).key.ds.length - (prog.getD m' default).key.ds.length)
      lia
  ·
    have h1 : s.regs.r13.toBitVec.ult (hw.getD 2 0#64) = true := by assumption
    simp only [BitVec.ult, decide_eq_true_eq] at h1
    rw [h13, hnds] at h1
    have hb32 : s.regs.r13.toBitVec.toNat < dvs.length := by rw [h13, hdvl]; exact h1
    have hrdv : RdOK (hw.getD 1 0#64 + s.regs.r13.toBitVec * 4#64) 4 := by
      rw [WordList.ix4_addr0]; exact hdrd.sub _ 4 (by lia)
    have hszl : 4 * (prog.getD m' default).key.ds.length ≤ szAt prog m' := by lia
    have hsz16 : szAt prog m' % 16 = 0 := by lia
    have hal := he.al
    have hsz64 : szAt prog m' < 2 ^ 64 := by lia
    have hspn : s.regs.rsp.toBitVec.toNat + 24 + szAt prog m' = t.regs.rsp.toBitVec.toNat := by
      have e1 : (BitVec.ofNat 64 (szAt prog m')).toNat = szAt prog m' := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz64]
      have e2 : (t.regs.rsp.toBitVec - 24#64).toNat = t.regs.rsp.toBitVec.toNat - 24 := by
        rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
      rw [hsp, BitVec.toNat_sub, e1, e2]; lia
    have hdd' : dd - 32 - szAt prog m' < dd := by lia
    have hgo := (hb (dd - 32 - szAt prog m') hdd').1
    xrun hk
    refine ConLecheX86.F2.Prove.Walk.Whole.wpS_callHeW (by xtgt) hgo (x := RA.sub x ls) (F := ?F) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
    case F =>
      exact (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ P3 t ∗ (X86WP.Heap.pointsToWords32 s.regs.rsp.toBitVec (ys.map (BitVec.ofNat 32)) ∗
        memRegion (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * j)) (szAt prog m' - 4 * j)) ∗
        (((s.regs.rbp.toBitVec ↦₆₄ᵣ* hw) ∗ ((hw.getD 1 0#64) ↦₃₂ᵣ* dvs) ∗ Junk s.regs.rbx.toBitVec prog mw cw nvs pvs m') ∗ R)
    case hd => lia
    case hmem =>
      simp only [goC, RCells, NWalk, RA.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, P3]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => exact hdf
    case hargs =>
      simp only [goC, REntry, RA.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      have e3 : (s.regs.rsp.toBitVec - (8 : BitVec 64)).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      refine ⟨⟨hok.img, hok.vok, ConLecheX86.Prove.F11.Replace.FvMapOK.mono hok.ext hfok, ?_, by lia, by rw [show ls.nst.num = x.nst.num from hok.memo.num]; exact hok.memo, hlim48, ?_⟩, ?_, ?_⟩
      · rw [hF]; show s.regs.r12.toBitVec.toNat ≤ N; lia
      · intro _; rw [e3]; lia
      · rw [sw64]; exact (dvs.getD _ 0#32).isLt
      · rw [sw64, h13, ← getD_map_toNat dvs j (by lia), hdv]
        exact ConLecheX86.Link.isSome_decodeE_ext hok.ext
          ((hfok'.2.2.2.2 _ (getD_mem' hplt)).2.2 _ (getD_mem' (by lia)))
    case hacc =>
      simp only [goC, RAcc, RA.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      have hsa' := StoreAcc2.of_grow hsa hok.grow
      have hva' := hok.vacc
      rw [← h14, ← h15] at hsa'
      rw [← h14] at hva'
      exact ⟨hsa', hva', by rw [h14]; exact hwA⟩
    case hstk =>
      have hst := stk_sub he.stk (n := 32 + szAt prog m') (D := dd - 32 - szAt prog m') (by lia) (by lia)
      show StackAt _ (s.regs.rsp.toBitVec - 8#64)
      rw [show s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 (32 + szAt prog m') by
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact hst
    case hend =>
      intro ra' a' s2 hends hm'
      exact Runs.done (Or.inl (Or.inl (Or.inr ⟨GiveUpAt.trans hends h14 h15 hkept, Satisfies.mono (by xaf) hm'⟩)))
    case hway =>
      intro m1 ra' st' h
      refine Runs.done (Or.inl (Or.inr (RBack.drop (RBack.up h rfl rfl hok.memo.num hok.mark hok.grow h14 h15 hbx hkept (fun st1 hl => ?_)
        (ds_back (by lia) (by lia) hd64 (by rw [List.length_map, hylen]; lia) (by rw [List.length_map, hylen]) hsp)))))
      have hdj : (dvs.getD s.regs.r13.toBitVec.toNat 0#32).toNat = (prog.getD m' default).key.ds.getD j default := by
        rw [h13, ← getD_map_toNat dvs j (by lia), hdv]
      have hds : (prog.getD m' default).key.ds = (prog.getD m' default).key.ds.take j ++ (prog.getD m' default).key.ds.getD j default :: (prog.getD m' default).key.ds.drop (j + 1) := by
        have hgj : (prog.getD m' default).key.ds.getD j default = (prog.getD m' default).key.ds[j] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
        rw [hgj, List.getElem_cons_drop, List.take_append_drop]
      have hl2 : Left (rfv (.holeImg ctx prog m') ((prog.getD m' default).key.ds.getD j default)) ls.st st1 := by
        refine hl.congr fun st0 _ => ?_
        show rfv (.holeImg ctx prog m') _ st0 = rfv (ConLecheX86.Prove.F11.Replace.FvMap.atLevel x.F s.regs.r12.toBitVec.toNat) (BitVec.setWidth 64 (dvs.getD s.regs.r13.toBitVec.toNat 0#32)).toNat st0
        rw [hF, h12, sw64, hdj]; rfl
      have hl3 := left_list (post := (prog.getD m' default).key.ds.drop (j + 1)) hok0.wf2 (ConLecheX86.Prove.F11.Replace.FvMapOK.atLevel hfok' (by lia)) hrun hl2
      rw [← hds] at hl3
      refine (left_hole hhi hl3).congr fun st0 _ => ?_
      show fvAt (ConLecheX86.Prove.F11.Replace.FvMap.atLevel x.F t.regs.r12.toBitVec.toNat) t.regs.rdi.toBitVec.toNat st0 = _
      rw [hF]
      exact fvAt_hole.trans (holeS_down hhi _ hlt st0)
    case hret =>
      intro s2 _
      simp only [goC]
      refine wpS_openE3 fun st1 => wpS_openE3 fun img1 => wpS_openE3 fun vi1 => wpS_openE3 fun ws1 =>
        wpS_pure3 fun hφ => ?_
      obtain ⟨hrf, ha⟩ := hφ
      simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64, RA.sub] at hrf ha
      have hdj : (dvs.getD j 0#32).toNat = (prog.getD m' default).key.ds.getD j default := by
        rw [← getD_map_toNat dvs j (by lia), hdv]
      rw [hF, sw64, h13, hdj, h12] at hrf
      have hrf' : rfv (.holeImg ctx prog m') ((prog.getD m' default).key.ds.getD j default) ls.st =
          some (s2.regs.rax.toBitVec.toNat, st1) := hrf
      have hdec : (ls.st.decodeE ((prog.getD m' default).key.ds.getD j default)).isSome :=
        ConLecheX86.Link.isSome_decodeE_ext hok.ext ((hfok'.2.2.2.2 _ (getD_mem' hplt)).2.2 _ (getD_mem' (by lia)))
      have hfl : FvMapOK ls.st (.holeImg ctx prog m') :=
        ConLecheX86.Prove.F11.Replace.FvMapOK.atLevel (ConLecheX86.Prove.F11.Replace.FvMapOK.mono hok.ext hfok') (by lia)
      obtain ⟨hwf1, hx1, hd1⟩ := rfv_grows hok.img.wf2 hfl hdec hrf'
      have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := (kid_facts2 ha.1 hd1).2.2
      have ha' : RAfter t.regs.r14.toBitVec (RA.sub x ls) st1 img1 vi1 ws1 := by rw [← h14]; exact ha
      have ea : s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * j) = s.regs.rsp.toBitVec + s.regs.r13.toBitVec * 4#64 := by
        rw [WordList.ix4_addr0, h13]
      have h4 : 0 + 4 ≤ szAt prog m' - 4 * j := by lia
      have hn64 : szAt prog m' - 4 * j < 2 ^ 64 := by lia
      simp only [RCells, NWalk, RA.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, P3]
      rw [ea, show szAt prog m' - 4 * j = 4 + (szAt prog m' - 4 * j - 4) by lia,
        memRegion_split _ 4 _ (by lia)]
      have hwr : WrOK (s.regs.rsp.toBitVec + s.regs.r13.toBitVec * 4#64) 4 := by
        have h0 := (stack_top he.stk (n := 24 + szAt prog m') (by lia)).2
        rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (24 + szAt prog m') = s.regs.rsp.toBitVec by
          rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h0
        rw [← ea]; exact h0.sub _ 4 (by lia)
      xrun hk
      have hjl : j < (prog.getD m' default).key.ds.length := h1
      have hgj : (prog.getD m' default).key.ds.getD j default = (prog.getD m' default).key.ds[j] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
      rw [hgj] at hrf'
      xcut (.ds m' hw dvs (j + 1) (ys ++ [s2.regs.rax.toBitVec.toNat]) ⟨st1, img1, vi1, ws1⟩)
      · refine ⟨hsp, ⟨hbx, h14, h15, rfl, hkept, hge⟩, hbp, h12, ?_,
          ⟨⟨hl4, hcn, hlvw, hnds, hrd0, hdv, hdrd, hsmall⟩, hlt, hhi, hinv, hroom', by lia,
            by simp [hylen], ?_, LS.OK.after_go hok hx1 ha', ?_⟩⟩
        · show (s.regs.r13.toBitVec + 1#64).toNat = j + 1
          rw [BitVec.toNat_add, h13]; simp only [BitVec.toNat_ofNat]; lia
        · rw [List.take_succ, List.getElem?_eq_getElem hjl, Option.toList_some]
          exact rfvList_snoc _ _ _ _ _ _ _ hrun hrf'
        · intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · exact hys32 y hy
          · rw [List.mem_singleton] at hy; rw [hy]; exact hr32
      · simp only [MemD, P3, RC, RCells, NWalk, List.map_append, List.map_cons, List.map_nil]
        rw [WordList.words32_append, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil,
          sepConj_emp, List.length_map, hylen]
        rw [← hsp, ← hbp, ← hbx, ← h14, ← h15, ea,
          show s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * (j + 1)) =
            s.regs.rsp.toBitVec + s.regs.r13.toBitVec * 4#64 + 4#64 by
            rw [← ea, BitVec.add_assoc]; congr 1; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show szAt prog m' - 4 * (j + 1) = szAt prog m' - 4 * j - 4 by lia,
          BitVec.ofNat_toNat]
        exact Satisfies.mono (by xent) hm
      · show 2 + ((prog.getD m' default).key.ds.length - (j + 1)) <
          2 + ((prog.getD m' default).key.ds.length - j)
        lia

end ConLecheX86.F2.Prove.F11.Rfv.HoleM
