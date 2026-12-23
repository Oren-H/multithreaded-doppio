import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F1.PaApp
import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.F2.Prove.F1.PaBVar
import ConLecheX86.F2.Prove.F1.PaLIMax
import ConLecheX86.F2.Prove.F1.PaConst
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply

namespace ConLecheX86.F2.Prove.F1.PaApp
open_if_ns ConLecheX86.Prove.F1.PaApp

variable [XHost]

abbrev paAppCT (V : Tables2) : Contract (Args V ExprRec) :=
  ConLecheX86.F2.Prove.Twin.applyCT V exprEntryF2 ConLecheX86.Prove.F1.PaApp.regs

open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.Apply (IdCells wpS_open2 any_absorb)

/-- `r_entry` at the twin - the region that returns: one component added to the pure block. -/
theorem r_entryT {k : Nat} (hk : XInfixAt code k) (V : Tables2) (hV : TablesKeep2 V) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64) (hmk : MkApp.mkAppC2.Meets dg (Kraken.Labels.label! "st_mk_app"))
    (x : Args V ExprRec) {f a : Nat} (hx : x.r = .app f a) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dg x R ra t).Region ((paAppCT V).Outcome (dg + 16) x R ra t) .entry := by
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
  simp only [paAppC, paAppCT, applyC, ConLecheX86.F2.Prove.Twin.applyCT, IdCells]
  rw [← h14, ← h15]
  have hlen := hok.ex.len
  have hle := hok.ex.le
  have hcap := hok.cap
  have hsz := hok.ex.size
  xrun hk
  rotate_left 4
  rename_i hne hcp hfn har
  have hfn' : s.regs.rsi.toBitVec.toNat < x.ids.ne := by
    have := hok.ex.le; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hfn; omega
  have har' : s.regs.rdx.toBitVec.toNat < x.ids.ne := by
    have := hok.ex.le; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at har; omega
  xrun hk
  have hf : f < x.p.exprs.size := by omega
  have ha : a < x.p.exprs.size := by omega
  rw [grant_pad_call _ _ hdg] at *
  xcallHe hmk with (⟨x.p.st, x.img, x.p.exprs[f], x.p.exprs[a]⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F)
  case hd => omega
  case hmem =>
    simp only [MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    have e1 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
    rw [e1]
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
  case hdf => exact hdf
  case hacc => exact hsa
  case hstk =>
    show StackAt dg (s.regs.rsp.toBitVec - 8#64 - 8)
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by bv_omega]
    exact ConLecheX86.Prove.F1.Apply.StackAt.call16 hstk (by omega)
  case hargs =>
    have i1 : (s.regs.rsi.toBitVec * 4#64).toNat / 4 = f := by
      rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega
    have i2 : (s.regs.rdx.toBitVec * 4#64).toNat / 4 = a := by
      rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega
    refine ⟨hok.st, hok.exDec _ (Array.getElem_mem hf), hok.exDec _ (Array.getElem_mem ha), ?_, ?_⟩
    · show (BitVec.setWidth 64 (x.ids.ex.cells.getD ((s.regs.rsi.toBitVec * 4#64).toNat / 4) 0#32)).toNat =
        x.p.exprs[f]
      rw [i1, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (x.ids.ex.cells.getD f 0#32).isLt; omega)]
      exact hok.ex.cell f hf
    · show (BitVec.setWidth 64 (x.ids.ex.cells.getD ((s.regs.rdx.toBitVec * 4#64).toNat / 4) 0#32)).toNat =
        x.p.exprs[a]
      rw [i2, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (x.ids.ex.cells.getD a 0#32).isLt; omega)]
      exact hok.ex.cell a ha
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.Twin.out_end' (Or.inr (Or.inr hends.1)) (hends.2.2.1.trans h14)
      (hends.2.2.2.1.trans h15) hends.2.2.2.2.1 (ConLecheX86.Prove.F1.Apply.Kept.trans' hkept hends.2.2.2.2.2)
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
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkApp2_spec hok.st.wf hef hea hmk
    have hdec' : (st'.decodeE s'.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
    have h32 := (MkApp.kid_facts2 hok' hdec').2.2
    have hv : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = s'.regs.rax.toBitVec.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32]
    refine ConLecheX86.F2.Prove.Twin.out_ret' (by omega)
      { x.p with st := st', exprs := x.p.exprs.push s'.regs.rax.toBitVec.toNat } img' x.vi
      { x.ids with ex := ⟨x.ids.ex.base, x.ids.ex.cells.set x.ids.ne (BitVec.setWidth 32 s'.regs.rax.toBitVec)⟩,
                   ne := x.ids.ne + 1 }
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ⟨?_, ConLecheX86.F2.Prove.F1.Apply.ImgOK.pushE hok hX hok' hdec' hnc hv, hV.app hmk hok.st hok' hgr hvok, hgr,
        by rw [← h14, ← h15]; exact StoreAcc2.of_grow hsa hgr, by rw [← h14]; exact hva, hia, ⟨rfl, rfl, rfl, rfl⟩⟩ ?_
    · rw [hx]
      exact ConLecheX86.F2.Prove.F1.Apply.exprEntryF2_app hie (by omega) hf ha hmk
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
    exact ConLecheX86.F2.Prove.Twin.out_end'
      (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      h14 h15 hdf hkept (ConLecheX86.Prove.F1.Apply.drop3 hm)

/-- `paApp_meets_code` at the twin. -/
theorem paApp_meets_codeT {k : Nat} (hk : XInfixAt code k) (V : Tables2) (hV : TablesKeep2 V) {dg : Nat}
    (hdg : dg + 16 < 2 ^ 64) (hmk : MkApp.mkAppC2.Meets dg (Kraken.Labels.label! "st_mk_app")) :
    (paAppCT V).Meets (dg + 16) (Kraken.Labels.label! "pa_app") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨hok, hvok, hdi, hrg⟩ := hargs
  obtain ⟨f, a, hx⟩ := regs_app hrg
  exact (cuts V dg x R ra t).runs_label (fun | .entry => r_entryT hk V hV dg hdg hmk x hx R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, ⟨hok, hvok, hdi, by rw [hx] at hrg ⊢; exact hrg⟩, hacc, hstk⟩ hmem

theorem pa_app_meetsT {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_app k) (V : Tables2)
    (hV : TablesKeep2 V) {dg : Nat} (hdg : dg + 16 < 2 ^ 64)
    (hmk : MkApp.mkAppC2.Meets dg (Kraken.Labels.label! "st_mk_app")) :
    (paAppCT V).Meets (dg + 16) (Kraken.Labels.label! "pa_app") :=
  paApp_meets_codeT (code_eq_text ▸ hk) V hV hdg hmk

end ConLecheX86.F2.Prove.F1.PaApp

namespace ConLecheX86.F2.Prove.F1.PaBVar
open_if_ns ConLecheX86.Prove.F1.PaBVar

variable [XHost]

abbrev paBVarCT (V : Tables2) : Contract (Args V ExprRec) :=
  ConLecheX86.F2.Prove.Twin.applyCT V exprEntryF2 ConLecheX86.Prove.F1.PaBVar.regs

open ConLecheX86.Prove.F1.Apply (IdCells IdAcc wpS_open2 drop3 any_absorb any_frame sat_open2 StackAt.call16 Kept.trans')

/-- `r_entry` at the twin - the region that returns: one component added to the pure block. -/
theorem r_entryT {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets dg (Kraken.Labels.label! "st_mk_bvar"))
    (x : Args V ExprRec) {kb : Nat} (hx : x.r = .bvar kb) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dg x R ra t).Region ((paBVarCT V).Outcome (dg + 16) x R ra t) .entry := by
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
  simp only [paBVarC, paBVarCT, applyC, ConLecheX86.F2.Prove.Twin.applyCT, IdCells]
  rw [← h14, ← h15]
  have hlen := hok.ex.len
  have hle := hok.ex.le
  have hcap := hok.cap
  have hsz := hok.ex.size
  xrun hk
  rotate_left 2
  rename_i hne hcp
  rw [grant_pad_call _ _ hdg] at *
  xcallHe hmk with (⟨x.p.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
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
  case hargs => exact ⟨hok.st, hvok, trivial⟩
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.Twin.out_end' (Or.inr (Or.inr hends.1)) (hends.2.2.1.trans h14)
      (hends.2.2.2.1.trans h15) hends.2.2.2.2.1 (Kept.trans' hkept hends.2.2.2.2.2)
      (any_absorb (any_absorb (any_absorb hm')))))
  case hret =>
    intro s' _
    refine wpS_open3 (fun st' img' vi' hφ => ?_)
    obtain ⟨hmk, hok', hvok', hva', hgr, -⟩ := hφ
    have hnc : x.ids.ne < x.ids.cap := by
      rw [hne] at hcp
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hcp
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcp
      exact hcp
    xrun hk
    xend
    simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hmk
    rw [hrg] at hmk
    have hie : x.i = x.p.exprs.size := by
      rw [← hdi, hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsz]
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkBVar2_spec hok.st.wf hmk
    have hdec' : (st'.decodeE s'.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
    have h32 := (ConLecheX86.Prove.Store.kid_facts2 hok' hdec').2.2
    have hv : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = s'.regs.rax.toBitVec.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32]
    refine ConLecheX86.F2.Prove.Twin.out_ret' (by omega) { x.p with st := st', exprs := x.p.exprs.push s'.regs.rax.toBitVec.toNat } img' vi'
      { x.ids with ex := ⟨x.ids.ex.base, x.ids.ex.cells.set x.ids.ne (BitVec.setWidth 32 s'.regs.rax.toBitVec)⟩,
                   ne := x.ids.ne + 1 }
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ⟨?_, ImgOK.pushE hok hX hok' hdec' hnc hv, hvok', hgr,
        by rw [← h14, ← h15]; exact StoreAcc2.of_grow hsa hgr, by rw [← h14]; exact hva', hia, ⟨rfl, rfl, rfl, rfl⟩⟩ ?_
    · rw [hx]
      exact exprEntryF2_bvar hie (by omega) hmk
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

/-- `paBVar_meets_code` at the twin. -/
theorem paBVar_meets_codeT {k : Nat} (hk : XInfixAt code k) (V : Tables2) {dg : Nat}
    (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets dg (Kraken.Labels.label! "st_mk_bvar")) :
    (paBVarCT V).Meets (dg + 16) (Kraken.Labels.label! "pa_bvar") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨hok, hvok, hdi, hrg⟩ := hargs
  obtain ⟨kb, hx⟩ := regs_bvar hrg
  exact (cuts V dg x R ra t).runs_label (fun | .entry => r_entryT hk V dg hdg hmk x hx R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, ⟨hok, hvok, hdi, by rw [hx] at hrg ⊢; exact hrg⟩, hacc, hstk⟩ hmem

theorem pa_bvar_meetsT {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pa_bvar k) (V : Tables2)
    {dg : Nat} (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets dg (Kraken.Labels.label! "st_mk_bvar")) :
    (paBVarCT V).Meets (dg + 16) (Kraken.Labels.label! "pa_bvar") :=
  paBVar_meets_codeT (code_eq_text ▸ hk) V hdg hmk

end ConLecheX86.F2.Prove.F1.PaBVar

namespace ConLecheX86.F2.Prove.F1.PaLIMax
open_if_ns ConLecheX86.Prove.F1.PaLIMax

variable [XHost]

abbrev paLIMaxCT (V : Tables2) : Contract (Args V LevelRec) :=
  ConLecheX86.F2.Prove.Twin.applyCT V levelEntryF2 ConLecheX86.Prove.F1.PaLIMax.regs

open ConLecheX86.Prove.F1.Apply (IdCells IdAcc wpS_open2 drop3 any_absorb any_frame sat_open2 StackAt.call16 Kept.trans')

/-- `r_entry` at the twin - the region that returns: one component added to the pure block. -/
theorem r_entryT {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkLIMaxVC V).Meets dg (Kraken.Labels.label! "st_mk_limax"))
    (x : Args V LevelRec) {u v : Nat} (hx : x.r = .imax u v) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dg x R ra t).Region ((paLIMaxCT V).Outcome (dg + 16) x R ra t) .entry := by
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
  simp only [paLIMaxC, paLIMaxCT, applyC, ConLecheX86.F2.Prove.Twin.applyCT, IdCells]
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
    simp only [ConLecheX86.F2.Prove.Store.mkLIMaxVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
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
    rw [hcell, hcellv] at hmk
    have hie : x.i = x.p.levels.size := by
      rw [← hdi, hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsz]
    obtain ⟨lu, hlu⟩ := Option.isSome_iff_exists.1 (hok.lvDec _ (Array.getElem_mem hu))
    obtain ⟨lv, hlv⟩ := Option.isSome_iff_exists.1 (hok.lvDec _ (Array.getElem_mem hv))
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkLIMax2_spec hok.st.wf hlu hlv hmk
    have hdec' : (st'.decodeL s'.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
    have h32 := lt32_of_decodeL hok' hdec'
    have hw : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = s'.regs.rax.toBitVec.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32]
    refine ConLecheX86.F2.Prove.Twin.out_ret' (by omega) { x.p with st := st', levels := x.p.levels.push s'.regs.rax.toBitVec.toNat } img'
      vi'
      { x.ids with lv := ⟨x.ids.lv.base, x.ids.lv.cells.set x.ids.nl (BitVec.setWidth 32 s'.regs.rax.toBitVec)⟩,
                   nl := x.ids.nl + 1 }
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ⟨?_, ImgOK.pushL hok hX hok' hdec' hnc hw, hvok', hgr,
        by rw [← h14, ← h15]; exact StoreAcc2.of_grow hsa hgr, by rw [← h14]; exact hva', hia, ⟨rfl, rfl, rfl, rfl⟩⟩ ?_
    · rw [hx]
      exact levelEntryF2_imax hie (by omega) hu hv hmk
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

/-- `paLIMax_meets_code` at the twin. -/
theorem paLIMax_meets_codeT {k : Nat} (hk : XInfixAt code k) (V : Tables2) {dg : Nat}
    (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkLIMaxVC V).Meets dg (Kraken.Labels.label! "st_mk_limax")) :
    (paLIMaxCT V).Meets (dg + 16) (Kraken.Labels.label! "pa_limax") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨hok, hvok, hdi, hrg⟩ := hargs
  obtain ⟨u, v, hx⟩ := regs_imax hrg
  exact (cuts V dg x R ra t).runs_label (fun | .entry => r_entryT hk V dg hdg hmk x hx R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal,
      ⟨hok, hvok, hdi, by rw [hx] at hrg ⊢; exact hrg⟩, hacc, hstk⟩ hmem

theorem pa_limax_meetsT {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_limax k) (V : Tables2)
    {dg : Nat} (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkLIMaxVC V).Meets dg (Kraken.Labels.label! "st_mk_limax")) :
    (paLIMaxCT V).Meets (dg + 16) (Kraken.Labels.label! "pa_limax") :=
  paLIMax_meets_codeT (code_eq_text ▸ hk) V hdg hmk

end ConLecheX86.F2.Prove.F1.PaLIMax

namespace ConLecheX86.F2.Prove.F1.PaConst
open_if_ns ConLecheX86.Prove.F1.PaConst
open ConLecheX86.Prove.F1.ListBuf
open ConLecheX86.Prove.F1.Apply (IdCells IdAcc drop3 any_absorb any_frame Kept.trans')

variable [XHost]

abbrev paConstCT (V : Tables2) : Contract (Args V ExprRec) :=
  ConLecheX86.F2.Prove.Twin.applyBCT V exprEntryF2 ConLecheX86.Prove.F1.PaConst.regs ConLecheX86.Prove.F1.PaConst.buf
    ConLecheX86.Prove.F1.PaConst.bufOut ConLecheX86.Prove.F1.PaConst.bufAcc

set_option maxHeartbeats 800000 in
theorem r_entryT {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F1.PaConst.code k) (V : Tables2) (dg : Nat)
    (hdg : dg + 32 < 2 ^ 64)
    (x : Args V ExprRec) {n : Nat} {us : List Nat} (hx : x.r = .const n us) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts V dg x n us R ra t).Region ((paConstCT V).Outcome (dg + 32) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hrdx, hrcx, hal, ⟨hok, hvok, hdi, hrg⟩, ⟨hsa, hva, hia, hba⟩, hstk⟩ := hpre
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    refine hstk.2.within ?_
    have e : s.regs.rsp.toBitVec - 8#64 - (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 32)) =
        BitVec.ofNat 64 (dg + 24) := by
      rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; bv_omega
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hw16 : WrOK (s.regs.rsp.toBitVec - 8#64 - 8#64) 8 := by
    refine hstk.2.within ?_
    have e : s.regs.rsp.toBitVec - 8#64 - 8#64 - (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 32)) =
        BitVec.ofNat 64 (dg + 16) := by
      rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; bv_omega
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hw24 : WrOK (s.regs.rsp.toBitVec - 8#64 - 8#64 - 8#64) 8 := by
    refine hstk.2.within ?_
    have e : s.regs.rsp.toBitVec - 8#64 - 8#64 - 8#64 - (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 32)) =
        BitVec.ofNat 64 (dg + 8) := by
      rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; bv_omega
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hS := hsa.state
  have hNm := hia.1
  have hLv := hia.2.1
  have hEx := hia.2.2
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [hx] at hrg hba
  simp only [ConLecheX86.Prove.F1.PaConst.regs] at hrg
  simp only [ConLecheX86.Prove.F1.PaConst.bufAcc] at hba
  obtain ⟨hsi, hcx, hb8, hu64⟩ := hrg
  simp only [paConstC, paConstCT, applyBC, ConLecheX86.F2.Prove.Twin.applyBCT, IdCells]
  rw [← h14, ← h15]
  have hlen := hok.nm.len
  have hle := hok.nm.le
  have hcap := hok.cap
  have hsz := hok.nm.size
  xrunH hk
  rotate_left 3
  rename_i hne hcp hur
  have hur' : s.regs.rsi.toBitVec.toNat < x.ids.nn := by
    have := hok.nm.le; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hur; omega
  have hq : n < x.p.names.size := by omega
  xrunH hk
  xcut (.loop 0)
  · have hne' : x.i = x.p.exprs.size := by
      have := hok.ex.size; have := hok.ex.le
      rw [← hdi, hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hcp' : x.i < x.ids.cap := by
      have := hok.ex.size; have := hok.ex.le
      rw [hne] at hcp
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hcp
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcp
      omega
    refine ⟨⟨?_, hdf, hkept, h13, h14, h15, ?_, ?_, ?_, rfl, rfl, rfl, Nat.zero_le _, by simp⟩,
      ⟨hok, hvok, by rw [← h14, ← h15]; exact hsa, by rw [← h14]; exact hva, hia, hrdx ▸ hba, hne', hcp', hq,
        hb8, hu64, hsp ▸ hstk, hsp ▸ hal, hdg⟩⟩
    · show s.regs.rsp.toBitVec - 24#64 = t.regs.rsp.toBitVec - 24#64
      rw [hsp]
    · show BitVec.setWidth 64 (x.ids.nm.cells.getD ((s.regs.rsi.toBitVec * 4#64).toNat / 4) 0#32) =
        BitVec.setWidth 64 (x.ids.nm.cells.getD n 0#32)
      have i1 : (s.regs.rsi.toBitVec * 4#64).toNat / 4 = n := by
        rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega
      rw [i1]
    · show s.regs.rdx.toBitVec = t.regs.rdx.toBitVec
      rw [hrdx]
    · show s.regs.rcx.toBitVec = BitVec.ofNat 64 us.length
      apply BitVec.eq_of_toNat_eq
      rw [hcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · show m ⊨ LoopMem V dg x us R ra t (s.regs.rsp.toBitVec - 24#64) 0
    unfold LoopMem
    simp only [IdCells]
    rw [show ConLecheX86.Prove.F1.PaConst.hsOf x.ids.lv us 0 = [] from rfl, LB_nil]
    have e1 : s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
    have e2 : s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 := by bv_omega
    have e3 : s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec := by bv_omega
    rw [e1, e2, e3]
    rw [h12, hbp, hbx, h14, h15, hrdx] at hm
    xsep hm
  · show us.length - 0 + 1 < 2 ^ 64 + 2
    omega
  all_goals
    xend
    exact ConLecheX86.F2.Prove.Twin.outB_end' (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      h14 h15 hdf hkept (drop3 hm)

set_option maxHeartbeats 800000 in
theorem r_loopT {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F1.PaConst.code k) (V : Tables2) (dg : Nat)
    (x : Args V ExprRec) {n : Nat} {us : List Nat} (hx : x.r = .const n us) (R : SepProp) (ra : Int64)
    (t : MachineData) (i : Nat) :
    (cuts V dg x n us R ra t).Region ((paConstCT V).Outcome (dg + 32) x R ra t) (.loop i) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h13, h14, h15, hbx, hbp, h12, hr8, hr9, hcx, hi, hlt⟩,
    ⟨hok, hvok, hsa, hva, hia, hba, hie, hicap, hn, hb8, hu64, hstk, hal, hdg⟩⟩ := hpre
  simp only [LoopMem, IdCells]
  have hlen : (ConLecheX86.Prove.F1.PaConst.hsOf x.ids.lv us i).length = i := by
    simp [ConLecheX86.Prove.F1.PaConst.hsOf, hi]
  have hwl : (ConLecheX86.Prove.F1.PaConst.ids64 us).length = us.length := by
    simp [ConLecheX86.Prove.F1.PaConst.ids64]
  xrunH hk
  rotate_left 1
  rename_i hult
  have hlt' : i < us.length := by
    rw [hcx, h12] at hult
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hult
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hult
    exact hult
  have haddr : s.regs.rbp.toBitVec + s.regs.rcx.toBitVec * 8#64 =
      t.regs.rdx.toBitVec + BitVec.ofNat 64 (8 * (ConLecheX86.Prove.F1.PaConst.hsOf x.ids.lv us i).length) := by
    rw [hbp, hcx, hlen]; congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hacc0 : RdOK (s.regs.rbp.toBitVec + s.regs.rcx.toBitVec * 8#64) 8 := by
    rw [haddr]
    exact (RdOK.of_wr hba).within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, hlen]; omega)
  refine ConLecheX86.Prove.F1.PaConst.wpS_rd
    (LB_rd (ws := ConLecheX86.Prove.F1.PaConst.ids64 us) (by xent) (by rw [hlen, hwl]; exact hlt') haddr)
    (fun r0 => ?_)
  have hwi : (ConLecheX86.Prove.F1.PaConst.ids64 us).getD
      (ConLecheX86.Prove.F1.PaConst.hsOf x.ids.lv us i).length 0#64 = BitVec.ofNat 64 us[i] := by
    rw [hlen, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hwl]; exact hlt'), Option.getD_some]
    simp [ConLecheX86.Prove.F1.PaConst.ids64]
  have hui : us[i] < 2 ^ 64 := hu64 _ (List.getElem_mem hlt')
  have hrsp24 : RdOK s.regs.rsp.toBitVec 24 := by
    rw [hsp]
    refine hstk.1.within ?_
    have e : t.regs.rsp.toBitVec - 24#64 - (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 32)) =
        BitVec.ofNat 64 (dg + 8) := by
      rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; bv_omega
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  xrunH hk
  ·
    rename_i hul
    rw [hwi, hr8] at hul
    have hnl := hok.lv.le
    have hcap := hok.cap
    have hul' : us[i] < x.ids.nl := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hul
      rw [Nat.mod_eq_of_lt hui, Nat.mod_eq_of_lt (by omega)] at hul
      exact hul
    have hk1 : (s.regs.r9.toBitVec + (ConLecheX86.Prove.F1.PaConst.ids64 us).getD
        (ConLecheX86.Prove.F1.PaConst.hsOf x.ids.lv us i).length 0#64 * 4#64 - x.ids.lv.base).toNat =
        4 * us[i] := by
      rw [hr9, hwi, X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hlvl := hok.lv.len
    refine ConLecheX86.Prove.F1.PaConst.wpS_rd
      (ConLecheX86.Prove.F1.PaConst.rd32_at (a := x.ids.lv.base) (vs := x.ids.lv.cells) (by xent) hk1 (by omega))
      (fun r1 => ?_)
    have hacc1 : RdOK (s.regs.r9.toBitVec + (ConLecheX86.Prove.F1.PaConst.ids64 us).getD
        (ConLecheX86.Prove.F1.PaConst.hsOf x.ids.lv us i).length 0#64 * 4#64) 4 :=
      (RdOK.of_wr hia.2.1).within (by rw [hk1]; omega)
    have haddr4 : s.regs.rbp.toBitVec + s.regs.rcx.toBitVec * 4#64 =
        t.regs.rdx.toBitVec + BitVec.ofNat 64 (4 * (ConLecheX86.Prove.F1.PaConst.hsOf x.ids.lv us i).length) := by
      rw [hbp, hcx, hlen]; congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hacc2 : WrOK (s.regs.rbp.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 := by
      rw [haddr4]
      exact hba.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, hlen]; omega)
    refine ConLecheX86.Prove.F1.PaConst.wpS_wr
      (LB_wr (ws := ConLecheX86.Prove.F1.PaConst.ids64 us) (by xent) (by rw [hlen, hwl]; exact hlt')
        (by rw [hwl]; exact hb8) haddr4 (x.ids.lv.cells.getD us[i] 0#32)) (fun w0 => ?_)
    xrunH hk
    have hls := hok.lv.size
    xcut (.loop (i + 1))
    · refine ⟨⟨hsp, hdf, hkept, h13, h14, h15, hbx, hbp, h12, hr8, hr9, ?_, hlt',
          ConLecheX86.Prove.F1.PaConst.take_succ_lt hlt' hlt (by omega)⟩,
        ⟨hok, hvok, hsa, hva, hia, hba, hie, hicap, hn, hb8, hu64, hstk, hal, hdg⟩⟩
      show s.regs.rcx.toBitVec + 1#64 = BitVec.ofNat 64 (i + 1)
      rw [hcx, BitVec.ofNat_add]
    · show m ⊨ LoopMem V dg x us R ra t s.regs.rsp.toBitVec (i + 1)
      unfold LoopMem
      simp only [IdCells]
      rw [ConLecheX86.Prove.F1.PaConst.hsOf_succ _ hlt']
      xsep hm
    · show us.length - (i + 1) + 1 < us.length - i + 1
      omega
  ·
    xrunH hk
    xend
    exact ConLecheX86.F2.Prove.Twin.outB_end' (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) h14 h15 hdf hkept
      (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_frame hm))))))
  ·
    rename_i hge
    have hic : i = us.length := by
      rw [hcx, h12] at hge
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hge
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hge
      omega
    subst hic
    xcut .done
    · exact ⟨⟨hsp, hdf, hkept, h13, h14, h15, hbx, hbp, h12, hr8, hr9, hcx, hi, hlt⟩,
        ⟨hok, hvok, hsa, hva, hia, hba, hie, hicap, hn, hb8, hu64, hstk, hal, hdg⟩⟩
    · exact hm
    · show 0 < us.length - us.length + 1
      omega

set_option maxHeartbeats 800000 in
theorem r_doneT {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F1.PaConst.code k) (V : Tables2)
    (hD : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us) (dg : Nat)
    (hll : ∀ hs, (ConLecheX86.F2.Prove.Store.mkLListVC V hs).Meets dg (Kraken.Labels.label! "st_mk_llist"))
    (hmc : (ConLecheX86.F2.Prove.Store.mkConstVC V).Meets dg (Kraken.Labels.label! "st_mk_const"))
    (x : Args V ExprRec) {n : Nat} {us : List Nat} (hx : x.r = .const n us) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts V dg x n us R ra t).Region ((paConstCT V).Outcome (dg + 32) x R ra t) .done := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h13, h14, h15, hbx, hbp, h12, hr8, hr9, hcx, hi, hlt⟩,
    ⟨hok, hvok, hsa, hva, hia, hba, hie, hicap, hn, hb8, hu64, hstk, hal, hdg⟩⟩ := hpre
  simp only [LoopMem, IdCells]
  have hl : (ConLecheX86.Prove.F1.PaConst.hsOf x.ids.lv us us.length).length =
      (ConLecheX86.Prove.F1.PaConst.ids64 us).length := by
    simp [ConLecheX86.Prove.F1.PaConst.hsOf, ConLecheX86.Prove.F1.PaConst.ids64]
  have hl' : (ConLecheX86.Prove.F1.PaConst.hsOf x.ids.lv us us.length).length = us.length := by
    simp [ConLecheX86.Prove.F1.PaConst.hsOf]
  rw [LB_full hl, ConLecheX86.Prove.F1.PaConst.grant_call _ _ (by omega)]
  rw [← h14, ← h15]
  have hsa' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img := by rw [h14, h15]; exact hsa
  have hva' : V.acc s.regs.r14.toBitVec x.vi := by rw [h14]; exact hva
  have hus : ∀ u ∈ us, u < x.p.levels.size := by rw [List.take_length] at hlt; exact hlt
  xrunH hk
  xcallHe (hll (ConLecheX86.Prove.F1.PaConst.hsOf x.ids.lv us us.length)) with
    (⟨x.p.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkLListVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    rw [hbp]
    xent
  case hal =>
    show (s.regs.rsp.toBitVec).toNat % 16 = 0
    rw [hsp]; bv_omega
  case hdf => exact hdf
  case hacc =>
    refine ⟨hsa', hva', ?_⟩
    show RdOK s.regs.rbp.toBitVec (4 * (ConLecheX86.Prove.F1.PaConst.hsOf x.ids.lv us us.length).length)
    rw [hbp, hl']
    exact (RdOK.of_wr hba).within (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega)
  case hstk =>
    show StackAt dg (s.regs.rsp.toBitVec - 8)
    rw [hsp, show t.regs.rsp.toBitVec - 24#64 - 8 = t.regs.rsp.toBitVec - 32#64 by bv_omega]
    exact ConLecheX86.Prove.F1.PaConst.StackAt.call32 hstk hdg
  case hargs =>
    refine ⟨hok.st, hvok, ConLecheX86.Prove.F1.PaConst.hsOf_dec hok.lv hok.lvDec hus, ?_⟩
    show s.regs.r12.toBitVec.toNat = (ConLecheX86.Prove.F1.PaConst.hsOf x.ids.lv us us.length).length
    rw [h12, hl', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.Twin.outB_end' (Or.inr (Or.inr hends.1)) (hends.2.2.1.trans h14)
      (hends.2.2.2.1.trans h15) hends.2.2.2.2.1 (Kept.trans' hkept hends.2.2.2.2.2)
      (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm')))))))
  case hret =>
    intro s1 _
    refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun st1 img1 vi1 hφ => ?_)
    obtain ⟨hmk1, hok1, hvok1, hva1, hgr1, -⟩ := hφ
    simp only [afterCall] at hmk1
    rw [ConLecheX86.Prove.F1.PaConst.hsOf_toNat hok.lv hus] at hmk1
    have hall : ∀ h ∈ us.map (fun u => x.p.levels[u]?.getD 0), (x.p.st.decodeL h).isSome := by
      intro h hh
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hh
      simp only [Array.getElem?_eq_getElem (hus u hu), Option.getD_some]
      exact hok.lvDec _ (Array.getElem_mem _)
    have hsome := ConLecheX86.Link.decodeLList_isSome x.p.st (us.map (fun u => x.p.levels[u]?.getD 0))
    rw [List.all_eq_true.2 hall] at hsome
    obtain ⟨lus, hlus⟩ := Option.isSome_iff_exists.1 hsome
    obtain ⟨-, hX1, hdls⟩ := ConLecheX86.Link.internLsC2_spec hok.st.wf hlus hmk1
    have hdls' : (st1.decodeLs s1.regs.rax.toBitVec.toNat).isSome := by rw [hdls]; rfl
    have hl32 := lt32_of_decodeLs2 hok1 hdls'
    xrunH hk
    xcallHe hmc with (⟨st1, img1, vi1⟩ : MkArgs2 V) (frame := F2)
    case hd => omega
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkConstVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec).toNat % 16 = 0
      rw [hsp]; bv_omega
    case hdf => rfl
    case hacc => exact ⟨StoreAcc2.of_grow hsa' hgr1, hva1, trivial⟩
    case hstk =>
      show StackAt dg (s.regs.rsp.toBitVec - 8)
      rw [hsp, show t.regs.rsp.toBitVec - 24#64 - 8 = t.regs.rsp.toBitVec - 32#64 by bv_omega]
      exact ConLecheX86.Prove.F1.PaConst.StackAt.call32 hstk hdg
    case hargs =>
      refine ⟨hok1, hvok1, hD _ _ _ hvok1, ?_, ?_⟩
      · simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64]
        rw [hbx, ConLecheX86.Prove.F1.PaConst.toNat_sw32', hok.nm.cell n hn]
        obtain ⟨nq, hnq⟩ := Option.isSome_iff_exists.1 (hok.nmDec _ (Array.getElem_mem hn))
        rw [ConLecheX86.Link.decodeN_ext hX1 hnq]; rfl
      · simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64]
        rw [ConLecheX86.Prove.F1.PaConst.toNat_sw32 hl32]
        exact hdls'
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.Twin.outB_end' (Or.inr (Or.inr hends.1)) (hends.2.2.1.trans h14)
        (hends.2.2.2.1.trans h15) hends.2.2.2.2.1 (Kept.trans' hkept hends.2.2.2.2.2)
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
    case hret =>
      intro s2 _
      refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun st2 img2 vi2 hφ => ?_)
      obtain ⟨hmk2, hok2, hvok2, hva2, hgr2, -⟩ := hφ
      have hnc : x.ids.ne < x.ids.cap := by have := hok.ex.size; omega
      have hcap := hok.cap
      have hlenE := hok.ex.len
      have hleE := hok.ex.le
      have hEx := hia.2.2
      have hS := hsa'.state
      have hrsp32 : RdOK s.regs.rsp.toBitVec 32 := by
        rw [hsp]
        refine hstk.1.within ?_
        have e : t.regs.rsp.toBitVec - 24#64 - (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 32)) =
            BitVec.ofNat 64 (dg + 8) := by
          rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; bv_omega
        rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      xrunH hk
      xend
      simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hmk2
      rw [hbx, ConLecheX86.Prove.F1.PaConst.toNat_sw32', hok.nm.cell n hn,
        ConLecheX86.Prove.F1.PaConst.toNat_sw32 hl32] at hmk2
      obtain ⟨nq, hnq⟩ := Option.isSome_iff_exists.1 (hok.nmDec _ (Array.getElem_mem hn))
      obtain ⟨-, hX2, hdec⟩ :=
        ConLecheX86.Link.mkConst2_spec hok1.wf (ConLecheX86.Link.decodeN_ext hX1 hnq) hdls hmk2
      have hdec' : (st2.decodeE s2.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
      have h32 := (ConLecheX86.Prove.Store.kid_facts2 hok2 hdec').2.2
      have hv : (BitVec.setWidth 32 s2.regs.rax.toBitVec).toNat = s2.regs.rax.toBitVec.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32]
      have hgr := ConLecheX86.F2.Prove.F1.Apply.grow_trans hgr1 hgr2
      have hbo : ConLecheX86.Prove.F1.PaConst.bufOut x.r t.noMem =
          memRegion t.regs.rdx.toBitVec (8 * us.length) := by rw [hx]; rfl
      have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; bv_omega
      refine ConLecheX86.F2.Prove.Twin.outB_ret' (by omega) { x.p with st := st2, exprs := x.p.exprs.push s2.regs.rax.toBitVec.toNat } img2
        vi2
        { x.ids with ex := ⟨x.ids.ex.base, x.ids.ex.cells.set x.ids.ne (BitVec.setWidth 32 s2.regs.rax.toBitVec)⟩,
                     ne := x.ids.ne + 1 }
        (by show s.regs.rsp.toBitVec + 32#64 = _; rw [ht]; bv_omega) rfl ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept
        ⟨?_, ImgOK.pushE hok (hX1.trans hX2) hok2 hdec' hnc hv, hvok2, hgr,
          StoreAcc2.of_grow hsa hgr, by rw [← h14]; exact hva2, hia, ⟨rfl, rfl, rfl, rfl⟩⟩ ?_
      · rw [hx]
        exact exprEntryF2_const hie (by omega) hn hus hmk1 hmk2
      · show m ⊨ _
        have i4 : (BitVec.ofNat 64 x.ids.ne * 4#64).toNat / 4 = x.ids.ne := by
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        have i1 : BitVec.ofNat 64 x.ids.ne + 1#64 = BitVec.ofNat 64 (x.ids.ne + 1) := by
          rw [BitVec.ofNat_add]
        have hwl : (ConLecheX86.Prove.F1.PaConst.ids64 us).length = us.length := by
          simp [ConLecheX86.Prove.F1.PaConst.ids64]
        rw [i4, i1, hbp, hwl] at hm
        rw [hbo, ht, ← h14, ← h15]
        refine Satisfies.mono (ConLecheX86.Prove.F1.PaConst.fin_mem (a := t.regs.r12.toBitVec)
          (b := t.regs.rbp.toBitVec) (d := t.regs.rbx.toBitVec) (w := ra.toBitVec) hl' hb8 hdg) ?_
        simp only [IdCells]
        xsep hm

/-- `paConst_meets_code` at the twin. -/
theorem paConst_meets_codeT {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F1.PaConst.code k) (V : Tables2)
    (hD : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us) {dg : Nat} (hdg : dg + 32 < 2 ^ 64)
    (hll : ∀ hs, (ConLecheX86.F2.Prove.Store.mkLListVC V hs).Meets dg (Kraken.Labels.label! "st_mk_llist"))
    (hmc : (ConLecheX86.F2.Prove.Store.mkConstVC V).Meets dg (Kraken.Labels.label! "st_mk_const")) :
    (paConstCT V).Meets (dg + 32) (Kraken.Labels.label! "pa_const") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨hok, hvok, hdi, hrg⟩ := hargs
  obtain ⟨n, us, hx⟩ := ConLecheX86.Prove.F1.PaConst.regs_const hrg
  have hbuf : ConLecheX86.Prove.F1.PaConst.buf x.r t.noMem =
      (t.regs.rdx.toBitVec ↦₆₄* ConLecheX86.Prove.F1.PaConst.ids64 us) := by rw [hx]; rfl
  simp only [paConstCT, ConLecheX86.F2.Prove.Twin.applyBCT, hbuf] at hmem
  have hacc' : (paConstCT V).acc x t := by
    obtain ⟨a1, a2, a3, a4⟩ := hacc
    refine ⟨a1, a2, a3, ?_⟩
    rw [hx] at a4 ⊢
    exact a4
  exact (cuts V dg x n us R ra t).runs_label
    (fun | .entry => r_entryT hk V dg hdg x hx R ra t
         | .loop i => r_loopT hk V dg x hx R ra t i
         | .done => r_doneT hk V hD dg hll hmc x hx R ra t)
    .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hal,
      ⟨hok, hvok, hdi, by rw [hx] at hrg ⊢; exact hrg⟩, hacc', hstk⟩ hmem

theorem pa_const_meetsT {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_const k) (V : Tables2)
    (hD : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us) {dg : Nat} (hdg : dg + 32 < 2 ^ 64)
    (hll : ∀ hs, (ConLecheX86.F2.Prove.Store.mkLListVC V hs).Meets dg (Kraken.Labels.label! "st_mk_llist"))
    (hmc : (ConLecheX86.F2.Prove.Store.mkConstVC V).Meets dg (Kraken.Labels.label! "st_mk_const")) :
    (paConstCT V).Meets (dg + 32) (Kraken.Labels.label! "pa_const") :=
  paConst_meets_codeT (code_eq_text ▸ hk) V hD hdg hll hmc

end ConLecheX86.F2.Prove.F1.PaConst
