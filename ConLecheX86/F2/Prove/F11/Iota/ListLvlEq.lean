import ConLecheX86.F2.Prove.F11.Iota.ListLvlEqCuts
import ConLecheX86.Prove.F11.Iota.ListEqModel
import ConLecheX86.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.ListEqForms
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Iota.ListLvlEq
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.ListLvlEq
open_if_ns ConLecheX86.Prove.F11.Iota.ListLvlEq
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

/-! ## The entry's register facts (each its own lemma) -/

variable [XHost] (T : TierI)

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.Iota.ListLvlEq.code k) (x : IArgs T LL) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts2 T x R ra t).Region ((listLvlEqCA T 0).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, ⟨⟨hdi, hsi, hdx, hcx, hsa, hsb, hla, hlb⟩, hb8, hw8⟩, hrep,
    hφt, hlim, hneed, hroom⟩, -⟩, ⟨hacc, hracc, hxacc, harea⟩⟩ := hpre
  have h48 : x.lo.toNat + 48 ≤ s.regs.rsp.toBitVec.toNat := hneed
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by omega)
  rw [ConLecheX86.Prove.F11.Iota.ListLvlEq.split40 (show x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat by omega)]
  xrun hk
  all_goals
    rename_i heq hlt _
    xcut (Cut.loop 0 x.σ x.x x.φ)
    case pre =>
      refine ⟨?_, ConLecheX86.Prove.F11.Iota.ListLvlEq.rsp40_al hal (by omega), hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept, h14, h15, hlim,
        by rw [← hsp]; exact h48, hφt, hacc, hracc, hxacc, by rw [← hsp]; exact harea, hroom, hsa, hsb, hb8, hw8,
        hla, hlb, hdi, hdx, ?_, rfl, Nat.zero_le _, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, rfl⟩
      · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 + 40#64
        rw [ConLecheX86.Prove.F11.Iota.ListLvlEq.sub40_add40, hsp]
      · first
          | exact ConLecheX86.Prove.F11.Iota.ListLvlEq.min_of_ule hsi hcx hlt
          | exact ConLecheX86.Prove.F11.Iota.ListLvlEq.min_of_ult hsi hcx hlt
    case mem =>
      rw [hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1] at hm
      simp only [LoopMem]
      rw [ConLecheX86.Prove.F11.Iota.ListLvlEq.sub40_add40, ConLecheX86.Prove.F11.Iota.ListLvlEq.sub40_add32, ConLecheX86.Prove.F11.Iota.ListLvlEq.sub40_add24, ConLecheX86.Prove.F11.Iota.ListLvlEq.sub40_add16, ConLecheX86.Prove.F11.Iota.ListLvlEq.sub40_add8]
      first
        | rw [ConLecheX86.Prove.F11.Iota.ListLvlEq.flag_of_eq hsi hcx heq]
        | rw [ConLecheX86.Prove.F11.Iota.ListLvlEq.flag_of_eq' hsi hcx heq]
        | rw [ConLecheX86.Prove.F11.Iota.ListLvlEq.flag_of_ne hsi hcx heq]
      xsep hm
    case meas => exact ConLecheX86.Prove.F11.Iota.ListLvlEq.meas_lt _

/-- The ghost of the call of `ib_lvl_eq` at the pair `(a, b)`. -/
abbrev ghost (x : IArgs T LL) (xc : KImg T.V) (σc : RState) (φc : Nat) (a b : Handle) :
    KArgs T.V ConLecheX86.Prove.F11.Iota.LE :=
  ⟨x.S, x.B, x.fe, xc, σc, φc, false, x.lo, x.lim, ⟨a, b, coreWalkFuel⟩⟩

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.Iota.ListLvlEq.code k)
    (hlv : (@lvlEqC _ T.V T.I fuelTop).Meets 0 (Kraken.Labels.label! "ib_lvl_eq")) (x : IArgs T LL) (R : SepProp)
    (ra : Int64) (t : MachineData) (i : Nat) (σc : RState) (xc : KImg T.V) (φc : Nat) :
    (cuts2 T x R ra t).Region ((listLvlEqCA T 0).Outcome 0 x R ra t) (.loop i σc xc φc) := by
  xenter hk
  obtain ⟨hsp, hal, h14', h15', hdf, hkept, hS, hB, hlim, hge, hφt, hacc, hracc, hxacc, harea, hroom,
    hsa, hsb, hb8, hw8, hla, hlb, hbx, hbp, hmin, hi, him, hrep, hgeo, hext, hφ, hext_pk, hM⟩ := hpre
  have hs40 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := ConLecheX86.Prove.F11.Iota.ListLvlEq.rsp_sub40 hsp (by omega)
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by omega)
  rw [hsp, ConLecheX86.Prove.F11.Iota.ListLvlEq.add40_sub40] at hsr hsw
  simp only [LoopMem]
  xstep 2
  xstep 1
  ·
    rename_i hg
    have hle := ConLecheX86.Prove.F11.Iota.ListLvlEq.ult_false hi hg
    have hie : i = min x.a.as.length x.a.bs.length := by omega
    xrun hk
    xend
    exact ll_ret T s.regs.rsp.toBitVec (decide (x.a.as.length = x.a.bs.length)) σc xc φc hsp rfl
      (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14', h15'⟩ hkept (by omega)
      (hM.trans (ListEq.lvl_end hie σc)) (ConLecheX86.Prove.F11.Iota.ListLvlEq.flag_toNat x.a) hrep hgeo hacc hext hφ hext_pk hroom (by xsep hm)
  ·
    rename_i hg
    have hlt := ConLecheX86.Prove.F11.Iota.ListLvlEq.ult_true hi hg
    have ha : i < x.a.as.length := by omega
    have hb : i < x.a.bs.length := by omega
    have hoffA := seg_off hsa hw8 ha hbx hi
    have hoffB := seg_off hsb hw8 hb hbp hi
    have halA := seg_al hsa hb8 ha
    have halB := seg_al hsb hb8 hb
    have hinA := seg_in hsa ha
    have hinB := seg_in hsb hb
    obtain ⟨hbaA, hal4A, hendA⟩ := hsa.1 (List.ne_nil_of_length_pos (by omega))
    obtain ⟨hbaB, hal4B, hendB⟩ := hsb.1 (List.ne_nil_of_length_pos (by omega))
    have hrdA : RdOK (s.regs.rbx.toBitVec + s.regs.r13.toBitVec * 4#64) 4 :=
      RdOK.within hxacc (by rw [hoffA]; omega)
    have hrdB : RdOK (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64) 4 :=
      RdOK.within hxacc (by rw [hoffB]; omega)
    have hacc' : KAcc T.V x.S x.B xc := hacc.of_geom hgeo
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 48) (by omega)
      rwa [ConLecheX86.Prove.F11.Iota.ListLvlEq.rsp_48 hsp] at this
    xrun hk
    xcallK hlv with (ghost T x xc σc φc x.a.as[i] x.a.bs[i]) (frame := F1)
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, FuelCell, TowerCell, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, emp_sepConj]
      xent
    case h14 => exact hS
    case h15 => exact hB
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hacc => exact hacc'
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' h14' h15' hkept ?_))
      repeat (first | exact hm' | replace hm' := any_absorb hm')
    case hregs =>
      simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hoffA, hoffB]
      exact ⟨seg_val hsa hb8 ha, seg_val hsb hb8 hb, hla _ (List.getElem_mem ha), hlb _ (List.getElem_mem hb),
        Nat.lt_of_lt_of_le (seg_lt hsa ha) (show 2 ^ 32 ≤ 3 * 4000000000 by decide)⟩
    case hneed =>
      show _ ≤ _
      simp only [sigLE]
      omega
    case hret =>
      intro s1 r σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, FuelCell, TowerCell, emp_sepConj]
      have hG1 : KGeom T.V x.x x1 := hgeo.trans hgeo1
      have hX1 : x.σ.store.Ext σ1.store := hext.trans hext1
      have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
      have hΦ1 : φ1 ≤ x.φ := Nat.le_trans hφ1 hφ
      have hrax : s1.regs.rax.toBitVec.toNat = r.toNat := hres1
      xrun hk
      ·
        rename_i hz
        have hv : r = true := resB_true hrax hz
        subst hv
        have h13' := ConLecheX86.Prove.F11.Iota.ListLvlEq.succ_toNat hi (by omega : i < s.regs.r12.toBitVec.toNat)
        xcut (Cut.loop (i + 1) σ1 x1 φ1)
        case pre =>
          exact ⟨hsp, hal, h14', h15', rfl, hkept, hS, hB, hlim, hge, hφt, hacc, hracc, hxacc, harea, hroom,
            hsa, hsb, hb8, hw8, fun h hh => LiveE.ext hext1 (hla h hh), fun h hh => LiveE.ext hext1 (hlb h hh),
            hbx, hbp, hmin, h13', by omega, hrep1, hG1, hX1, hΦ1, hX1_pk,
            hM.trans (by rw [ListEq.lvl_step ha hb]; exact cont_true hm1)⟩
        case mem =>
          simp only [LoopMem, KnotWords, LimitCell, FuelCell, TowerCell]
          xsep hm
        case meas => omega
      ·
        rename_i hz
        have hv : r = false := resB_false hrax hz
        subst hv
        xend
        exact ll_ret T s.regs.rsp.toBitVec false σ1 x1 φ1 hsp rfl (by first | rfl | exact hdf)
          ⟨rfl, rfl, rfl, rfl, h14', h15'⟩ hkept (by omega)
          (hM.trans (by rw [ListEq.lvl_step ha hb]; exact cont_false hm1)) hrax hrep1 hG1 hacc hX1 hΦ1 hX1_pk hroom
          (by simp only [KnotWords, LimitCell, FuelCell, TowerCell]; xsep hm)

theorem ll_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.Iota.ListLvlEq.code k)
    (hlv : (@lvlEqC _ T.V T.I fuelTop).Meets 0 (Kraken.Labels.label! "ib_lvl_eq")) :
    (listLvlEqCA T 0).Meets 0 (Kraken.Labels.label! "ib_list_lvl_eq") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  refine (cuts2 T x R ra t).runs_label
    (fun | .entry => r_entry T hk x R ra t | .loop i σc xc φc => r_loop T hk hlv x R ra t i σc xc φc)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ ?_
  simp only [cuts2]
  simp only [listLvlEqCA, ibKW, ibWC, ibC, sigLLA, memRegion_zero, emp_sepConj] at hmem
  xsep hmem

omit [XHost] in
theorem code_eq_text : ConLecheX86.Prove.F11.Iota.IotaPartsRel.code ++ ConLecheX86.Prove.F11.Iota.ListLvlEq.code ++
    ConLecheX86.Prove.F11.Iota.ListAnnEq.code =
    ConLecheX86.Text.F2.fn.ib_iota_parts_rel := by rfl

theorem ib_list_lvl_eq_meetsA {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_iota_parts_rel k)
    (hlv : (@lvlEqC _ T.V T.I fuelTop).Meets 0 (Kraken.Labels.label! "ib_lvl_eq")) :
    (listLvlEqCA T 0).Meets 0 (Kraken.Labels.label! "ib_list_lvl_eq") :=
  ll_meets_code T (XInfixAt.append_right (XInfixAt.append_left (code_eq_text ▸ hk))) hlv

end ConLecheX86.F2.Prove.F11.Iota.ListLvlEq

namespace ConLecheX86.F2.Prove.F11.Iota

end ConLecheX86.F2.Prove.F11.Iota
