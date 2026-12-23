import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F1.PaLMax
import ConLecheX86.F2.Prove.F1.PaLParam
import ConLecheX86.F2.Prove.F1.PaLSucc
import ConLecheX86.F2.Prove.F1.PaLam
import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

section
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.Twin

namespace ConLecheX86.F2.Prove.F1.PaLMax
open_if_ns ConLecheX86.Prove.F1.PaLMax
variable [XHost]
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.Apply (IdCells IdImg wpS_open2 any_absorb)

abbrev paLMaxCT (V : Tables2) : Contract (Args V LevelRec) := applyCT V levelEntryF2 ConLecheX86.Prove.F1.PaLMax.regs

theorem r_entryT {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkLMaxVC V).Meets dg (Kraken.Labels.label! "st_mk_lmax"))
    (x : Args V LevelRec) {u v : Nat} (hx : x.r = .max u v) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dg x R ra t).Region ((paLMaxCT V).Outcome (dg + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hvok, hdi, hrg⟩, ⟨hsa, hva, hia⟩, hstk⟩ := hpre
  have hrR : RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk (by omega)
  have hS := hsa.state
  have hNm := hia.1
  have hLv := hia.2.1
  have hEx := hia.2.2
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [hx] at hrg
  simp only [regs] at hrg
  obtain ⟨hsi, hdx⟩ := hrg
  simp only [paLMaxC, paLMaxCT, applyC, applyCT, IdCells]
  rw [← h14, ← h15]
  have hlen := hok.lv.len
  have hle := hok.lv.le
  have hcap := hok.cap
  have hsz := hok.lv.size
  xrun hk
  rotate_left 4
  rename_i hne hcp hur hvr
  have hur' : s.regs.rsi.toBitVec.toNat < x.ids.nl := by
    have := hok.lv.le; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hur; omega
  have hvr' : s.regs.rdx.toBitVec.toNat < x.ids.nl := by
    have := hok.lv.le; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hvr; omega
  have hu : u < x.p.levels.size := by omega
  have hv : v < x.p.levels.size := by omega
  xrun hk
  have hcell := hok.lv.cell_at hok.cap hsi hu
  have hcellv := hok.lv.cell_at hok.cap hdx hv
  rw [ConLecheX86.Prove.F1.PaBVar.grant_pad_call _ _ hdg] at *
  xcallHe hmk with (⟨x.p.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkLMaxVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    have e1 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
    rw [e1]
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
  case hdf => exact hdf
  case hacc => exact ⟨hsa, hva, trivial⟩
  case hstk =>
    show StackAt dg (s.regs.rsp.toBitVec - 8#64 - 8)
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by bv_omega]
    exact ConLecheX86.Prove.F1.Apply.StackAt.call16 hstk (by omega)
  case hargs =>
    refine ⟨hok.st, hvok, ?_, ?_⟩
    · simp only [callEntry, Reg64s.get64, Reg64s.set64]
      rw [hcell]
      exact hok.lvDec _ (Array.getElem_mem hu)
    · simp only [callEntry, Reg64s.get64, Reg64s.set64]
      rw [hcellv]
      exact hok.lvDec _ (Array.getElem_mem hv)
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.Twin.out_end' (Or.inr (Or.inr hends.1)) (hends.2.2.1.trans h14)
      (hends.2.2.2.1.trans h15) hends.2.2.2.2.1 (ConLecheX86.Prove.F1.Apply.Kept.trans' hkept hends.2.2.2.2.2)
      (any_absorb (any_absorb (any_absorb hm')))))
  case hret =>
    intro s' _
    refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun st' img' vi' hφ => ?_)
    obtain ⟨hmk, hok', hvok', hva', hgr, -⟩ := hφ
    have hnc : x.ids.nl < x.ids.cap := by
      rw [hne] at hcp
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hcp
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcp
      exact hcp
    xrun hk
    xend
    simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hmk
    rw [hcell, hcellv] at hmk
    have hie : x.i = x.p.levels.size := by
      rw [← hdi, hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsz]
    obtain ⟨lu, hlu⟩ := Option.isSome_iff_exists.1 (hok.lvDec _ (Array.getElem_mem hu))
    obtain ⟨lv, hlv⟩ := Option.isSome_iff_exists.1 (hok.lvDec _ (Array.getElem_mem hv))
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkLMax2_spec hok.st.wf hlu hlv hmk
    have hdec' : (st'.decodeL s'.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
    have h32 := ConLecheX86.F2.Prove.F1.Apply.lt32_of_decodeL hok' hdec'
    have hw : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = s'.regs.rax.toBitVec.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32]
    refine ConLecheX86.F2.Prove.Twin.out_ret' (by omega) { x.p with st := st', levels := x.p.levels.push s'.regs.rax.toBitVec.toNat } img'
      vi'
      { x.ids with lv := ⟨x.ids.lv.base, x.ids.lv.cells.set x.ids.nl (BitVec.setWidth 32 s'.regs.rax.toBitVec)⟩,
                   nl := x.ids.nl + 1 }
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ⟨?_, ConLecheX86.F2.Prove.F1.Apply.ImgOK.pushL hok hX hok' hdec' hnc hw, hvok', hgr,
        by rw [← h14, ← h15]; exact StoreAcc2.of_grow hsa hgr, by rw [← h14]; exact hva', hia, ⟨rfl, rfl, rfl, rfl⟩⟩ ?_
    · rw [hx]
      exact ConLecheX86.F2.Prove.F1.Apply.levelEntry_max hie (by omega) hu hv hmk
    · show m ⊨ _
      have i4 : (BitVec.ofNat 64 x.ids.nl * 4#64).toNat / 4 = x.ids.nl := by
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have i1 : BitVec.ofNat 64 x.ids.nl + 1#64 = BitVec.ofNat 64 (x.ids.nl + 1) := by
        rw [BitVec.ofNat_add]
      rw [i4, i1] at hm
      rw [← hsp, ← h14, ← h15, ConLecheX86.Prove.F1.PaBVar.grant_pad_call _ _ hdg]
      simp only [IdCells]
      refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
      xsep hm
  all_goals
    xend
    exact ConLecheX86.F2.Prove.Twin.out_end' (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      h14 h15 hdf hkept (ConLecheX86.Prove.F1.Apply.drop3 hm)

/-- **`pa_lmax` meets its contract** on every host that holds its code, at every placement `k`, when the code at
`st_mk_lmax` meets st_mk_lmax's contract over `V` with any reservation `dg`. -/
theorem paLMax_meets_codeT {k : Nat} (hk : XInfixAt code k) (V : Tables2) {dg : Nat}
    (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkLMaxVC V).Meets dg (Kraken.Labels.label! "st_mk_lmax")) :
    (paLMaxCT V).Meets (dg + 16) (Kraken.Labels.label! "pa_lmax") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨hok, hvok, hdi, hrg⟩ := hargs
  obtain ⟨u, v, hx⟩ := regs_max hrg
  exact (cuts V dg x R ra t).runs_label (fun | .entry => r_entryT hk V dg hdg hmk x hx R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal,
      ⟨hok, hvok, hdi, by rw [hx] at hrg ⊢; exact hrg⟩, hacc, hstk⟩ hmem

theorem pa_lmax_meetsT {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_lmax k) (V : Tables2)
    {dg : Nat} (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkLMaxVC V).Meets dg (Kraken.Labels.label! "st_mk_lmax")) :
    (paLMaxCT V).Meets (dg + 16) (Kraken.Labels.label! "pa_lmax") :=
  paLMax_meets_codeT (code_eq_text ▸ hk) V hdg hmk

end ConLecheX86.F2.Prove.F1.PaLMax

end

section
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Apply (IdCells IdAcc wpS_open2 drop3 any_absorb any_frame sat_open2 StackAt.call16 Kept.trans')
open ConLecheX86.F2.Prove.Twin

namespace ConLecheX86.F2.Prove.F1.PaLParam
open_if_ns ConLecheX86.Prove.F1.PaLParam
variable [XHost]

abbrev paLParamCT (V : Tables2) : Contract (Args V LevelRec) := applyCT V levelEntryF2 ConLecheX86.Prove.F1.PaLParam.regs

theorem r_entryT {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkLParamVC V).Meets dg (Kraken.Labels.label! "st_mk_lparam"))
    (x : Args V LevelRec) {n : Nat} (hx : x.r = .param n) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dg x R ra t).Region ((paLParamCT V).Outcome (dg + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hvok, hdi, hrg⟩, ⟨hsa, hva, hia⟩, hstk⟩ := hpre
  have hrR : RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk (by omega)
  have hS := hsa.state
  have hNm := hia.1
  have hLv := hia.2.1
  have hEx := hia.2.2
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [hx] at hrg
  simp only [regs] at hrg
  simp only [paLParamC, paLParamCT, applyC, applyCT, IdCells]
  rw [← h14, ← h15]
  have hlen := hok.lv.len
  have hle := hok.lv.le
  have hcap := hok.cap
  have hsz := hok.lv.size
  xrun hk
  rotate_left 3
  rename_i hne hcp hur
  have hur' : s.regs.rsi.toBitVec.toNat < x.ids.nn := by
    have := hok.nm.le; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hur; omega
  have hnsz := hok.nm.size
  have hnle := hok.nm.le
  have hnlen := hok.nm.len
  have hu : n < x.p.names.size := by omega
  xrun hk
  have hcell := hok.nm.cell_at hok.cap hrg hu
  rw [ConLecheX86.Prove.F1.PaBVar.grant_pad_call _ _ hdg] at *
  xcallHe hmk with (⟨x.p.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkLParamVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    have e1 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
    rw [e1]
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
  case hdf => exact hdf
  case hacc => exact ⟨hsa, hva, trivial⟩
  case hstk =>
    show StackAt dg (s.regs.rsp.toBitVec - 8#64 - 8)
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by bv_omega]
    exact StackAt.call16 hstk (by omega)
  case hargs =>
    refine ⟨hok.st, hvok, ?_⟩
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    rw [hcell]
    exact hok.nmDec _ (Array.getElem_mem hu)
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.Twin.out_end' (Or.inr (Or.inr hends.1)) (hends.2.2.1.trans h14)
      (hends.2.2.2.1.trans h15) hends.2.2.2.2.1 (Kept.trans' hkept hends.2.2.2.2.2)
      (any_absorb (any_absorb (any_absorb hm')))))
  case hret =>
    intro s' _
    refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun st' img' vi' hφ => ?_)
    obtain ⟨hmk, hok', hvok', hva', hgr, -⟩ := hφ
    have hnc : x.ids.nl < x.ids.cap := by
      rw [hne] at hcp
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hcp
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcp
      exact hcp
    xrun hk
    xend
    simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hmk
    rw [hcell] at hmk
    have hie : x.i = x.p.levels.size := by
      rw [← hdi, hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsz]
    obtain ⟨nn, hnn⟩ := Option.isSome_iff_exists.1 (hok.nmDec _ (Array.getElem_mem hu))
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkLParam2_spec hok.st.wf hnn hmk
    have hdec' : (st'.decodeL s'.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
    have h32 := lt32_of_decodeL hok' hdec'
    have hv : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = s'.regs.rax.toBitVec.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32]
    refine ConLecheX86.F2.Prove.Twin.out_ret' (by omega) { x.p with st := st', levels := x.p.levels.push s'.regs.rax.toBitVec.toNat } img'
      vi'
      { x.ids with lv := ⟨x.ids.lv.base, x.ids.lv.cells.set x.ids.nl (BitVec.setWidth 32 s'.regs.rax.toBitVec)⟩,
                   nl := x.ids.nl + 1 }
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ⟨?_, ImgOK.pushL hok hX hok' hdec' hnc hv, hvok', hgr,
        by rw [← h14, ← h15]; exact StoreAcc2.of_grow hsa hgr, by rw [← h14]; exact hva', hia, ⟨rfl, rfl, rfl, rfl⟩⟩ ?_
    · rw [hx]
      exact levelEntryF2_param hie (by omega) hu hmk
    · show m ⊨ _
      have i4 : (BitVec.ofNat 64 x.ids.nl * 4#64).toNat / 4 = x.ids.nl := by
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have i1 : BitVec.ofNat 64 x.ids.nl + 1#64 = BitVec.ofNat 64 (x.ids.nl + 1) := by
        rw [BitVec.ofNat_add]
      rw [i4, i1] at hm
      rw [← hsp, ← h14, ← h15, ConLecheX86.Prove.F1.PaBVar.grant_pad_call _ _ hdg]
      simp only [IdCells]
      refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
      xsep hm
  all_goals
    xend
    exact ConLecheX86.F2.Prove.Twin.out_end' (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      h14 h15 hdf hkept (drop3 hm)

theorem paLParam_meets_codeT {k : Nat} (hk : XInfixAt code k) (V : Tables2) {dg : Nat}
    (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkLParamVC V).Meets dg (Kraken.Labels.label! "st_mk_lparam")) :
    (paLParamCT V).Meets (dg + 16) (Kraken.Labels.label! "pa_lparam") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨hok, hvok, hdi, hrg⟩ := hargs
  obtain ⟨n, hx⟩ := regs_param hrg
  exact (cuts V dg x R ra t).runs_label (fun | .entry => r_entryT hk V dg hdg hmk x hx R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal,
      ⟨hok, hvok, hdi, by rw [hx] at hrg ⊢; exact hrg⟩, hacc, hstk⟩ hmem

theorem pa_lparam_meetsT {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_lparam k) (V : Tables2)
    {dg : Nat} (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkLParamVC V).Meets dg (Kraken.Labels.label! "st_mk_lparam")) :
    (paLParamCT V).Meets (dg + 16) (Kraken.Labels.label! "pa_lparam") :=
  paLParam_meets_codeT (code_eq_text ▸ hk) V hdg hmk

end ConLecheX86.F2.Prove.F1.PaLParam

end

section
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Apply (IdCells IdAcc wpS_open2 drop3 any_absorb any_frame sat_open2 StackAt.call16 Kept.trans')
open ConLecheX86.F2.Prove.Twin

namespace ConLecheX86.F2.Prove.F1.PaLSucc
open_if_ns ConLecheX86.Prove.F1.PaLSucc
variable [XHost]

abbrev paLSuccCT (V : Tables2) : Contract (Args V LevelRec) := applyCT V levelEntryF2 ConLecheX86.Prove.F1.PaLSucc.regs

theorem r_entryT {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets dg (Kraken.Labels.label! "st_mk_lsucc"))
    (x : Args V LevelRec) {u : Nat} (hx : x.r = .succ u) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dg x R ra t).Region ((paLSuccCT V).Outcome (dg + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hvok, hdi, hrg⟩, ⟨hsa, hva, hia⟩, hstk⟩ := hpre
  have hrR : RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk (by omega)
  have hS := hsa.state
  have hNm := hia.1
  have hLv := hia.2.1
  have hEx := hia.2.2
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [hx] at hrg
  simp only [regs] at hrg
  simp only [paLSuccC, paLSuccCT, applyC, applyCT, IdCells]
  rw [← h14, ← h15]
  have hlen := hok.lv.len
  have hle := hok.lv.le
  have hcap := hok.cap
  have hsz := hok.lv.size
  xrun hk
  rotate_left 3
  rename_i hne hcp hur
  have hur' : s.regs.rsi.toBitVec.toNat < x.ids.nl := by
    have := hok.lv.le; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hur; omega
  have hu : u < x.p.levels.size := by omega
  xrun hk
  have hcell := hok.lv.cell_at hok.cap hrg hu
  rw [ConLecheX86.Prove.F1.PaBVar.grant_pad_call _ _ hdg] at *
  xcallHe hmk with (⟨x.p.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkLSuccVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    have e1 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
    rw [e1]
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
  case hdf => exact hdf
  case hacc => exact ⟨hsa, hva, trivial⟩
  case hstk =>
    show StackAt dg (s.regs.rsp.toBitVec - 8#64 - 8)
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by bv_omega]
    exact StackAt.call16 hstk (by omega)
  case hargs =>
    refine ⟨hok.st, hvok, ?_⟩
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    rw [hcell]
    exact hok.lvDec _ (Array.getElem_mem hu)
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.Twin.out_end' (Or.inr (Or.inr hends.1)) (hends.2.2.1.trans h14)
      (hends.2.2.2.1.trans h15) hends.2.2.2.2.1 (Kept.trans' hkept hends.2.2.2.2.2)
      (any_absorb (any_absorb (any_absorb hm')))))
  case hret =>
    intro s' _
    refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun st' img' vi' hφ => ?_)
    obtain ⟨hmk, hok', hvok', hva', hgr, -⟩ := hφ
    have hnc : x.ids.nl < x.ids.cap := by
      rw [hne] at hcp
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hcp
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcp
      exact hcp
    xrun hk
    xend
    simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hmk
    rw [hcell] at hmk
    have hie : x.i = x.p.levels.size := by
      rw [← hdi, hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsz]
    obtain ⟨lu, hlu⟩ := Option.isSome_iff_exists.1 (hok.lvDec _ (Array.getElem_mem hu))
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkLSucc2_spec hok.st.wf hlu hmk
    have hdec' : (st'.decodeL s'.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
    have h32 := lt32_of_decodeL hok' hdec'
    have hv : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = s'.regs.rax.toBitVec.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32]
    refine ConLecheX86.F2.Prove.Twin.out_ret' (by omega) { x.p with st := st', levels := x.p.levels.push s'.regs.rax.toBitVec.toNat } img'
      vi'
      { x.ids with lv := ⟨x.ids.lv.base, x.ids.lv.cells.set x.ids.nl (BitVec.setWidth 32 s'.regs.rax.toBitVec)⟩,
                   nl := x.ids.nl + 1 }
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ⟨?_, ImgOK.pushL hok hX hok' hdec' hnc hv, hvok', hgr,
        by rw [← h14, ← h15]; exact StoreAcc2.of_grow hsa hgr, by rw [← h14]; exact hva', hia, ⟨rfl, rfl, rfl, rfl⟩⟩ ?_
    · rw [hx]
      exact levelEntryF2_succ hie (by omega) hu hmk
    · show m ⊨ _
      have i4 : (BitVec.ofNat 64 x.ids.nl * 4#64).toNat / 4 = x.ids.nl := by
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have i1 : BitVec.ofNat 64 x.ids.nl + 1#64 = BitVec.ofNat 64 (x.ids.nl + 1) := by
        rw [BitVec.ofNat_add]
      rw [i4, i1] at hm
      rw [← hsp, ← h14, ← h15, ConLecheX86.Prove.F1.PaBVar.grant_pad_call _ _ hdg]
      simp only [IdCells]
      refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
      xsep hm
  all_goals
    xend
    exact ConLecheX86.F2.Prove.Twin.out_end' (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      h14 h15 hdf hkept (drop3 hm)

theorem paLSucc_meets_codeT {k : Nat} (hk : XInfixAt code k) (V : Tables2) {dg : Nat}
    (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets dg (Kraken.Labels.label! "st_mk_lsucc")) :
    (paLSuccCT V).Meets (dg + 16) (Kraken.Labels.label! "pa_lsucc") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨hok, hvok, hdi, hrg⟩ := hargs
  obtain ⟨u, hx⟩ := regs_succ hrg
  exact (cuts V dg x R ra t).runs_label (fun | .entry => r_entryT hk V dg hdg hmk x hx R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal,
      ⟨hok, hvok, hdi, by rw [hx] at hrg ⊢; exact hrg⟩, hacc, hstk⟩ hmem

theorem pa_lsucc_meetsT {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_lsucc k) (V : Tables2)
    {dg : Nat} (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets dg (Kraken.Labels.label! "st_mk_lsucc")) :
    (paLSuccCT V).Meets (dg + 16) (Kraken.Labels.label! "pa_lsucc") :=
  paLSucc_meets_codeT (code_eq_text ▸ hk) V hdg hmk

end ConLecheX86.F2.Prove.F1.PaLSucc

end

section
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Apply (IdCells IdAcc wpS_open2 drop3 any_absorb StackAt.call16 Kept.trans')
open ConLecheX86.F2.Prove.Twin

namespace ConLecheX86.F2.Prove.F1.PaLam
open_if_ns ConLecheX86.Prove.F1.PaLam
variable [XHost]

abbrev paLamCT (V : Tables2) : Contract (Args V ExprRec) := applyCT V exprEntryF2 ConLecheX86.Prove.F1.PaLam.regs

theorem r_entryT {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F1.PaLam.code k) (V : Tables2) (hV : TablesKeep2 V)
    (dg : Nat) (hdg : dg + 16 < 2 ^ 64)
    (hmk : ConLecheX86.F2.Prove.Store.mkLamC.Meets dg (Kraken.Labels.label! "st_mk_lam"))
    (x : Args V ExprRec) {n : Nat} {bi : BinderInfoRec} {f a : Nat} (hx : x.r = .lam n bi f a) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts V dg x R ra t).Region ((paLamCT V).Outcome (dg + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hvok, hdi, hrg⟩, ⟨hsa, hva, hia⟩, hstk⟩ := hpre
  have hrR : RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk (by omega)
  have hS := hsa.state
  have hNm := hia.1
  have hLv := hia.2.1
  have hEx := hia.2.2
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [hx] at hrg
  obtain ⟨hsi, hdx⟩ := hrg
  simp only [paLamC, paLamCT, applyC, applyCT, IdCells]
  rw [← h14, ← h15]
  have hlen := hok.ex.len
  have hle := hok.ex.le
  have hcap := hok.cap
  have hsz := hok.ex.size
  xrun hk
  rotate_left 4
  rename_i hne hcp hfn har
  have hfn' : s.regs.rcx.toBitVec.toNat < x.ids.ne := by
    have := hok.ex.le; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hfn; omega
  have har' : s.regs.r8.toBitVec.toNat < x.ids.ne := by
    have := hok.ex.le; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at har; omega
  xrun hk
  have hf : f < x.p.exprs.size := by omega
  have ha : a < x.p.exprs.size := by omega
  rw [grant_pad_call _ _ hdg] at *
  xcallHe hmk with (⟨x.p.st, x.img, x.p.exprs[f], x.p.exprs[a]⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC, callEntry,
      MachineData.noMem, Reg64s.get64, Reg64s.set64]
    have e1 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
    rw [e1]
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
  case hdf => exact hdf
  case hacc => exact hsa
  case hstk =>
    show StackAt dg (s.regs.rsp.toBitVec - 8#64 - 8)
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by bv_omega]
    exact StackAt.call16 hstk (by omega)
  case hargs =>
    have i1 : (s.regs.rcx.toBitVec * 4#64).toNat / 4 = f := by
      rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega
    have i2 : (s.regs.r8.toBitVec * 4#64).toNat / 4 = a := by
      rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega
    refine ⟨hok.st, hok.exDec _ (Array.getElem_mem hf), hok.exDec _ (Array.getElem_mem ha), ?_, ?_⟩
    · show (BitVec.setWidth 64 (x.ids.ex.cells.getD ((s.regs.rcx.toBitVec * 4#64).toNat / 4) 0#32)).toNat =
        x.p.exprs[f]
      rw [i1, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (x.ids.ex.cells.getD f 0#32).isLt; omega)]
      exact hok.ex.cell f hf
    · show (BitVec.setWidth 64 (x.ids.ex.cells.getD ((s.regs.r8.toBitVec * 4#64).toNat / 4) 0#32)).toNat =
        x.p.exprs[a]
      rw [i2, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (x.ids.ex.cells.getD a 0#32).isLt; omega)]
      exact hok.ex.cell a ha
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.Twin.out_end' (Or.inr (Or.inr hends.1)) (hends.2.2.1.trans h14)
      (hends.2.2.2.1.trans h15) hends.2.2.2.2.1 (Kept.trans' hkept hends.2.2.2.2.2)
      (any_absorb (any_absorb (any_absorb hm')))))
  case hret =>
    intro s' _
    refine wpS_open2 (fun st' img' hφ => ?_)
    obtain ⟨hmk, hok', hgr⟩ := hφ
    have hnc : x.ids.ne < x.ids.cap := by
      rw [hne] at hcp
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hcp
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcp
      exact hcp
    xrun hk
    xend
    simp only [afterCall] at hmk
    have hie : x.i = x.p.exprs.size := by
      rw [← hdi, hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsz]
    obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 (hok.exDec _ (Array.getElem_mem hf))
    obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 (hok.exDec _ (Array.getElem_mem ha))
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkLam2_spec hok.st.wf hef hea hmk
    have hdec' : (st'.decodeE s'.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
    have h32 := (ConLecheX86.Prove.Store.kid_facts2 hok' hdec').2.2
    have hv : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = s'.regs.rax.toBitVec.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32]
    refine ConLecheX86.F2.Prove.Twin.out_ret' (by omega) { x.p with st := st', exprs := x.p.exprs.push s'.regs.rax.toBitVec.toNat } img' x.vi
      { x.ids with ex := ⟨x.ids.ex.base, x.ids.ex.cells.set x.ids.ne (BitVec.setWidth 32 s'.regs.rax.toBitVec)⟩,
                   ne := x.ids.ne + 1 }
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ⟨?_, ImgOK.pushE hok hX hok' hdec' hnc hv, hV.lam hmk hok.st hok' hgr hvok, hgr,
        by rw [← h14, ← h15]; exact StoreAcc2.of_grow hsa hgr, by rw [← h14]; exact hva, hia, ⟨rfl, rfl, rfl, rfl⟩⟩ ?_
    · rw [hx]
      exact exprEntryF2_lam hie (by omega) hf ha hmk
    · show m ⊨ _
      have i4 : (BitVec.ofNat 64 x.ids.ne * 4#64).toNat / 4 = x.ids.ne := by
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have i1 : BitVec.ofNat 64 x.ids.ne + 1#64 = BitVec.ofNat 64 (x.ids.ne + 1) := by
        rw [BitVec.ofNat_add]
      rw [i4, i1] at hm
      rw [← hsp, ← h14, ← h15, grant_pad_call _ _ hdg]
      simp only [IdCells]
      refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
      xsep hm
  all_goals
    xend
    exact ConLecheX86.F2.Prove.Twin.out_end' (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      h14 h15 hdf hkept (drop3 hm)

theorem paLam_meets_codeT {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F1.PaLam.code k) (V : Tables2)
    (hV : TablesKeep2 V) {dg : Nat} (hdg : dg + 16 < 2 ^ 64)
    (hmk : ConLecheX86.F2.Prove.Store.mkLamC.Meets dg (Kraken.Labels.label! "st_mk_lam")) :
    (paLamCT V).Meets (dg + 16) (Kraken.Labels.label! "pa_lam") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨hok, hvok, hdi, hrg⟩ := hargs
  obtain ⟨n, bi, f, a, hx⟩ := ConLecheX86.Prove.F1.PaLam.regs_app hrg
  exact (cuts V dg x R ra t).runs_label (fun | .entry => r_entryT hk V hV dg hdg hmk x hx R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal,
      ⟨hok, hvok, hdi, by rw [hx] at hrg ⊢; exact hrg⟩, hacc, hstk⟩ hmem

theorem pa_lam_meetsT {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_lam k) (V : Tables2)
    (hV : TablesKeep2 V) {dg : Nat} (hdg : dg + 16 < 2 ^ 64)
    (hmk : ConLecheX86.F2.Prove.Store.mkLamC.Meets dg (Kraken.Labels.label! "st_mk_lam")) :
    (paLamCT V).Meets (dg + 16) (Kraken.Labels.label! "pa_lam") :=
  paLam_meets_codeT (code_eq_text ▸ hk) V hV hdg hmk

end ConLecheX86.F2.Prove.F1.PaLam

end
