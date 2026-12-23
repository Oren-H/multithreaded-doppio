import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F1.PaLet
import ConLecheX86.F2.Prove.F1.PaNNum
import ConLecheX86.F2.Prove.F1.PaNStr
import ConLecheX86.F2.Prove.F1.PaNatVal
import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

section
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.Twin

namespace ConLecheX86.F2.Prove.F1.PaLet
open_if_ns ConLecheX86.Prove.F1.PaLet
variable [XHost]
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.Apply (IdCells IdImg wpS_open2 any_absorb)

abbrev paLetCT (V : Tables2) : Contract (Args V ExprRec) := applyCT V exprEntryF2 ConLecheX86.Prove.F1.PaLet.regs

theorem r_entryT {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets dg (Kraken.Labels.label! "st_mk_let"))
    (x : Args V ExprRec) {n ty vl bd : Nat} {nd : Bool} (hx : x.r = .letE n ty vl bd nd) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts V dg x R ra t).Region ((paLetCT V).Outcome (dg + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hvok, hdi, hrg⟩, ⟨hsa, hva, hia⟩, hstk⟩ := hpre
  have hrR : RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk (by omega)
  have hS := hsa.state
  have hNm := hia.1
  have hLv := hia.2.1
  have hEx := hia.2.2
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [hx] at hrg
  obtain ⟨hdx, hcx, hr8⟩ := hrg
  simp only [paLetC, paLetCT, applyC, applyCT, IdCells]
  rw [← h14, ← h15]
  have hlen := hok.ex.len
  have hle := hok.ex.le
  have hcap := hok.cap
  have hsz := hok.ex.size
  xrun hk
  rotate_left 5
  rename_i hne hcp hty hvl hbd
  have hty' : s.regs.rdx.toBitVec.toNat < x.ids.ne := by
    have := hok.ex.le; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hty; omega
  have hvl' : s.regs.rcx.toBitVec.toNat < x.ids.ne := by
    have := hok.ex.le; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hvl; omega
  have hbd' : s.regs.r8.toBitVec.toNat < x.ids.ne := by
    have := hok.ex.le; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hbd; omega
  xrun hk
  have hT : ty < x.p.exprs.size := by omega
  have hV : vl < x.p.exprs.size := by omega
  have hB : bd < x.p.exprs.size := by omega
  have eT := cell_at hok hdx hT
  have eV := cell_at hok hcx hV
  have eB := cell_at hok hr8 hB
  rw [ConLecheX86.Prove.F1.PaBVar.grant_pad_call _ _ hdg] at *
  xcallHe hmk with (⟨x.p.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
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
    refine ⟨hok.st, hvok, ?_, ?_, ?_⟩
    · show (x.p.st.decodeE (BitVec.setWidth 64
        (x.ids.ex.cells.getD ((s.regs.rdx.toBitVec * 4#64).toNat / 4) 0#32)).toNat).isSome
      rw [eT]; exact hok.exDec _ (Array.getElem_mem hT)
    · show (x.p.st.decodeE (BitVec.setWidth 64
        (x.ids.ex.cells.getD ((s.regs.rcx.toBitVec * 4#64).toNat / 4) 0#32)).toNat).isSome
      rw [eV]; exact hok.exDec _ (Array.getElem_mem hV)
    · show (x.p.st.decodeE (BitVec.setWidth 64
        (x.ids.ex.cells.getD ((s.regs.r8.toBitVec * 4#64).toNat / 4) 0#32)).toNat).isSome
      rw [eB]; exact hok.exDec _ (Array.getElem_mem hB)
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.Twin.out_end' (Or.inr (Or.inr hends.1)) (hends.2.2.1.trans h14)
      (hends.2.2.2.1.trans h15) hends.2.2.2.2.1 (ConLecheX86.Prove.F1.Apply.Kept.trans' hkept hends.2.2.2.2.2)
      (any_absorb (any_absorb (any_absorb hm')))))
  case hret =>
    intro s' _
    refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun st' img' vi' hφ => ?_)
    obtain ⟨hmk, hok', hvok', hva', hgr, -⟩ := hφ
    have hnc : x.ids.ne < x.ids.cap := by
      rw [hne] at hcp
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hcp
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcp
      exact hcp
    xrun hk
    xend
    simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hmk
    have hmk' : x.p.st.mkLetE2 x.p.exprs[ty] x.p.exprs[vl] x.p.exprs[bd] =
        some (s'.regs.rax.toBitVec.toNat, st') := by
      rw [← eT, ← eV, ← eB]; exact hmk
    have hie : x.i = x.p.exprs.size := by
      rw [← hdi, hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsz]
    obtain ⟨et, het⟩ := Option.isSome_iff_exists.1 (hok.exDec _ (Array.getElem_mem hT))
    obtain ⟨ev, hev⟩ := Option.isSome_iff_exists.1 (hok.exDec _ (Array.getElem_mem hV))
    obtain ⟨eb, heb⟩ := Option.isSome_iff_exists.1 (hok.exDec _ (Array.getElem_mem hB))
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkLetE2_spec hok.st.wf het hev heb hmk'
    have hdec' : (st'.decodeE s'.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
    have h32 := (MkApp.kid_facts2 hok' hdec').2.2
    have hv : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = s'.regs.rax.toBitVec.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32]
    refine ConLecheX86.F2.Prove.Twin.out_ret' (by omega) { x.p with st := st', exprs := x.p.exprs.push s'.regs.rax.toBitVec.toNat } img' vi'
      { x.ids with ex := ⟨x.ids.ex.base, x.ids.ex.cells.set x.ids.ne (BitVec.setWidth 32 s'.regs.rax.toBitVec)⟩,
                   ne := x.ids.ne + 1 }
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ⟨?_, ConLecheX86.F2.Prove.F1.Apply.ImgOK.pushE hok hX hok' hdec' hnc hv, hvok', hgr,
        by rw [← h14, ← h15]; exact StoreAcc2.of_grow hsa hgr, by rw [← h14]; exact hva', hia, ⟨rfl, rfl, rfl, rfl⟩⟩ ?_
    · rw [hx]
      exact exprEntry_letE hie (by omega) hT hV hB hmk'
    · show m ⊨ _
      have i4 : (BitVec.ofNat 64 x.ids.ne * 4#64).toNat / 4 = x.ids.ne := by
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have i1 : BitVec.ofNat 64 x.ids.ne + 1#64 = BitVec.ofNat 64 (x.ids.ne + 1) := by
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

/-- **`pa_let` meets its contract** on every host that holds its code, at every placement `k`, when the code at
`st_mk_let` meets st_mk_let's contract over `V` with any reservation `dg`. -/
theorem paLet_meets_codeT {k : Nat} (hk : XInfixAt code k) (V : Tables2) {dg : Nat}
    (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets dg (Kraken.Labels.label! "st_mk_let")) :
    (paLetCT V).Meets (dg + 16) (Kraken.Labels.label! "pa_let") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨hok, hvok, hdi, hrg⟩ := hargs
  obtain ⟨n, ty, vl, bd, nd, hx⟩ := regs_letE hrg
  exact (cuts V dg x R ra t).runs_label (fun | .entry => r_entryT hk V dg hdg hmk x hx R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, ⟨hok, hvok, hdi, by rw [hx] at hrg ⊢; exact hrg⟩, hacc, hstk⟩ hmem

theorem pa_let_meetsT {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_let k) (V : Tables2)
    {dg : Nat} (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets dg (Kraken.Labels.label! "st_mk_let")) :
    (paLetCT V).Meets (dg + 16) (Kraken.Labels.label! "pa_let") :=
  paLet_meets_codeT (code_eq_text ▸ hk) V hdg hmk

end ConLecheX86.F2.Prove.F1.PaLet

end

section
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Apply (IdCells IdAcc wpS_open2 drop3 any_absorb any_frame sat_open2 StackAt.call16 Kept.trans')
open ConLecheX86.F2.Prove.Twin

namespace ConLecheX86.F2.Prove.F1.PaNNum
open_if_ns ConLecheX86.Prove.F1.PaNNum
variable [XHost]

abbrev paNNumCT (V : Tables2) : Contract (Args V NameRec) := applyCT V nameEntryMkF2 ConLecheX86.Prove.F1.PaNNum.regs

theorem r_entryT {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkNNumVC V).Meets dg (Kraken.Labels.label! "st_mk_nnum"))
    (x : Args V NameRec) {q kn : Nat} (hx : x.r = .num q kn) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dg x R ra t).Region ((paNNumCT V).Outcome (dg + 16) x R ra t) .entry := by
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
  simp only [paNNumC, paNNumCT, applyC, applyCT, IdCells]
  rw [← h14, ← h15]
  have hlen := hok.nm.len
  have hle := hok.nm.le
  have hcap := hok.cap
  have hsz := hok.nm.size
  xrun hk
  rotate_left 3
  rename_i hne hcp hur
  have hur' : s.regs.rsi.toBitVec.toNat < x.ids.nn := by
    have := hok.nm.le; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hur; omega
  have hu : q < x.p.names.size := by omega
  xrun hk
  have hcell := hok.nm.cell_at hok.cap hsi hu
  rw [ConLecheX86.Prove.F1.PaBVar.grant_pad_call _ _ hdg] at *
  xcallHe hmk with (⟨x.p.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkNNumVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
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
    have hnc : x.ids.nn < x.ids.cap := by
      rw [hne] at hcp
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hcp
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcp
      exact hcp
    xrun hk
    xend
    simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hmk
    rw [hcell, hdx] at hmk
    have hie : x.i = x.p.names.size := by
      rw [← hdi, hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsz]
    obtain ⟨nq, hnq⟩ := Option.isSome_iff_exists.1 (hok.nmDec _ (Array.getElem_mem hu))
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkNNum2_spec hok.st.wf hnq hmk
    have hdec' : (st'.decodeN s'.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
    have h32 := lt32_of_decodeN hok' hdec'
    have hv : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = s'.regs.rax.toBitVec.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32]
    refine ConLecheX86.F2.Prove.Twin.out_ret' (by omega) { x.p with st := st', names := x.p.names.push s'.regs.rax.toBitVec.toNat } img'
      vi'
      { x.ids with nm := ⟨x.ids.nm.base, x.ids.nm.cells.set x.ids.nn (BitVec.setWidth 32 s'.regs.rax.toBitVec)⟩,
                   nn := x.ids.nn + 1 }
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ⟨?_, ImgOK.pushN hok hX hok' hdec' hnc hv, hvok', hgr,
        by rw [← h14, ← h15]; exact StoreAcc2.of_grow hsa hgr, by rw [← h14]; exact hva', hia, ⟨rfl, rfl, rfl, rfl⟩⟩ ?_
    · rw [hx]
      exact nameEntryF2_num hie (by omega) hu hmk
    · show m ⊨ _
      have i4 : (BitVec.ofNat 64 x.ids.nn * 4#64).toNat / 4 = x.ids.nn := by
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have i1 : BitVec.ofNat 64 x.ids.nn + 1#64 = BitVec.ofNat 64 (x.ids.nn + 1) := by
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

theorem paNNum_meets_codeT {k : Nat} (hk : XInfixAt code k) (V : Tables2) {dg : Nat}
    (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkNNumVC V).Meets dg (Kraken.Labels.label! "st_mk_nnum")) :
    (paNNumCT V).Meets (dg + 16) (Kraken.Labels.label! "pa_nnum") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨hok, hvok, hdi, hrg⟩ := hargs
  obtain ⟨q, kn, hx⟩ := regs_num hrg
  exact (cuts V dg x R ra t).runs_label (fun | .entry => r_entryT hk V dg hdg hmk x hx R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal,
      ⟨hok, hvok, hdi, by rw [hx] at hrg ⊢; exact hrg⟩, hacc, hstk⟩ hmem

theorem pa_nnum_meetsT {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_nnum k) (V : Tables2)
    {dg : Nat} (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkNNumVC V).Meets dg (Kraken.Labels.label! "st_mk_nnum")) :
    (paNNumCT V).Meets (dg + 16) (Kraken.Labels.label! "pa_nnum") :=
  paNNum_meets_codeT (code_eq_text ▸ hk) V hdg hmk

end ConLecheX86.F2.Prove.F1.PaNNum

end

section
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Apply (IdCells IdAcc)
open ConLecheX86.F2.Prove.Twin

namespace ConLecheX86.F2.Prove.F1.PaNStr
open_if_ns ConLecheX86.Prove.F1.PaNStr
variable [XHost]
open ConLecheX86.Prove.F1.Apply (IdCells any_absorb drop3)

abbrev paNStrCT (V : Tables2) : Contract (Args V NameRec) :=
  applyBCT V nameEntryMkF2 ConLecheX86.Prove.F1.PaNStr.regs ConLecheX86.Prove.F1.PaNStr.buf
    ConLecheX86.Prove.F1.PaNStr.buf ConLecheX86.Prove.F1.PaNStr.bufAcc

theorem r_entryT {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64)
    (hin : ∀ x : String, (ConLecheX86.F2.Prove.Store.internStrVC V x).Meets dg
      (Kraken.Labels.label! "st_intern_str"))
    (hmk : (ConLecheX86.F2.Prove.Store.mkNStrVC V).Meets dg (Kraken.Labels.label! "st_mk_nstr"))
    (x : Args V NameRec) {q : Nat} {xs : String} (hx : x.r = .str q xs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts V dg x xs R ra t).Region ((paNStrCT V).Outcome (dg + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hrdx, hal, ⟨hok, hvok, hdi, hrg⟩, ⟨hsa, hva, hia, hba⟩, hstk⟩ := hpre
  have hrR : RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk (by omega)
  have hwP : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    refine hstk.2.within ?_
    have e : s.regs.rsp.toBitVec - 8#64 - (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) =
        BitVec.ofNat 64 (dg + 8) := by
      rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; bv_omega
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hrP := RdOK.of_wr hwP
  have hS := hsa.state
  have hNm := hia.1
  have hLv := hia.2.1
  have hEx := hia.2.2
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [hx] at hrg hba
  simp only [ConLecheX86.Prove.F1.PaNStr.regs] at hrg
  simp only [ConLecheX86.Prove.F1.PaNStr.bufAcc] at hba
  obtain ⟨hsi, hcx⟩ := hrg
  simp only [paNStrC, paNStrCT, applyBC, applyBCT, IdCells]
  rw [← h14, ← h15]
  have hlen := hok.nm.len
  have hle := hok.nm.le
  have hcap := hok.cap
  have hsz := hok.nm.size
  xrun hk
  rotate_left 3
  rename_i hne hcp hur
  have hur' : s.regs.rsi.toBitVec.toNat < x.ids.nn := by
    have := hok.nm.le; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hur; omega
  have hq : q < x.p.names.size := by omega
  xrun hk
  have hcell := ConLecheX86.Prove.F1.Apply.MapOK.cell_at hok.nm hok.cap hsi hq
  rw [ConLecheX86.Prove.F1.PaBVar.grant_pad_call _ _ hdg] at *
  xcallHe (hin xs) with (⟨x.p.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.internStrVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    have e1 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
    rw [e1]
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
  case hdf => exact hdf
  case hacc => exact ⟨hsa, hva, hba⟩
  case hstk =>
    show StackAt dg (s.regs.rsp.toBitVec - 8#64 - 8)
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by bv_omega]
    exact ConLecheX86.Prove.F1.Apply.StackAt.call16 hstk (by omega)
  case hargs =>
    exact ⟨hok.st, hvok, hcx⟩
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.Twin.outB_end' (Or.inr (Or.inr hends.1)) (hends.2.2.1.trans h14)
      (hends.2.2.2.1.trans h15) hends.2.2.2.2.1 (ConLecheX86.Prove.F1.Apply.Kept.trans' hkept hends.2.2.2.2.2)
      (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
  case hret =>
    intro s1 _
    refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun st1 img1 vi1 hφ => ?_)
    obtain ⟨hmk1, hok1, hvok1, hva1, hgr1, -⟩ := hφ
    simp only [afterCall] at hmk1
    obtain ⟨-, hX1, hdecS⟩ := ConLecheX86.Link.internSC2_spec hok.st.wf hmk1
    have hdecS' : (st1.decodeS s1.regs.rax.toBitVec.toNat).isSome := by rw [hdecS]; rfl
    have hs32 := lt32_of_decodeS hok1 hdecS'
    have hr1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat =
        s1.regs.rax.toBitVec.toNat := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hs32, Nat.mod_eq_of_lt (by omega)]
    xrun hk
    xcallHe hmk with (⟨st1, img1, vi1⟩ : MkArgs2 V) (frame := F2)
    case hd => omega
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkNStrVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      have e1 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
      rw [e1]
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
    case hdf => rfl
    case hacc => exact ⟨StoreAcc2.of_grow hsa hgr1, hva1, trivial⟩
    case hstk =>
      show StackAt dg (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by bv_omega]
      exact ConLecheX86.Prove.F1.Apply.StackAt.call16 hstk (by omega)
    case hargs =>
      refine ⟨hok1, hvok1, ?_, ?_⟩
      · simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64]
        rw [hcell]
        obtain ⟨nq, hnq⟩ := Option.isSome_iff_exists.1 (hok.nmDec _ (Array.getElem_mem hq))
        rw [ConLecheX86.Link.decodeN_ext hX1 hnq]; rfl
      · simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64]
        rw [hr1]
        exact hdecS'
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.Twin.outB_end' (Or.inr (Or.inr hends.1)) (hends.2.2.1.trans h14)
        (hends.2.2.2.1.trans h15) hends.2.2.2.2.1 (ConLecheX86.Prove.F1.Apply.Kept.trans' hkept hends.2.2.2.2.2)
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm')))))))
    case hret =>
      intro s' _
      refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun st' img' vi' hφ => ?_)
      obtain ⟨hmk2, hok', hvok', hva', hgr2, -⟩ := hφ
      simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hmk2
      rw [hcell, hr1] at hmk2
      have hnc : x.ids.nn < x.ids.cap := by
        rw [hne] at hcp
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hcp
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcp
        exact hcp
      xrun hk
      xend
      have hie : x.i = x.p.names.size := by
        rw [← hdi, hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsz]
      obtain ⟨nq, hnq⟩ := Option.isSome_iff_exists.1 (hok.nmDec _ (Array.getElem_mem hq))
      obtain ⟨sx, hsx⟩ := Option.isSome_iff_exists.1 hdecS'
      obtain ⟨-, hX2, hdec⟩ :=
        ConLecheX86.Link.mkNStr2_spec hok1.wf (ConLecheX86.Link.decodeN_ext hX1 hnq) hsx hmk2
      have hdec' : (st'.decodeN s'.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
      have h32 := lt32_of_decodeN hok' hdec'
      have hv : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = s'.regs.rax.toBitVec.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32]
      have hgr := grow_trans hgr1 hgr2
      have hbuf : ConLecheX86.Prove.F1.PaNStr.buf x.r t.noMem =
          (s.regs.rdx.toBitVec ↦ᵣ ((utf8Bytes xs).map UInt8.toBitVec)) := by rw [hx, hrdx]; rfl
      refine ConLecheX86.F2.Prove.Twin.outB_ret' (by omega) { x.p with st := st', names := x.p.names.push s'.regs.rax.toBitVec.toNat } img'
        vi'
        { x.ids with nm := ⟨x.ids.nm.base, x.ids.nm.cells.set x.ids.nn (BitVec.setWidth 32 s'.regs.rax.toBitVec)⟩,
                     nn := x.ids.nn + 1 }
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
        ⟨?_, ImgOK.pushN hok (hX1.trans hX2) hok' hdec' hnc hv, hvok', hgr,
          by rw [← h14, ← h15]; exact StoreAcc2.of_grow hsa hgr, by rw [← h14]; exact hva', hia, ⟨rfl, rfl, rfl, rfl⟩⟩ ?_
      · rw [hx]
        exact nameEntryF2_str hie (by omega) hq hmk1 hmk2
      · show m ⊨ _
        have i4 : (BitVec.ofNat 64 x.ids.nn * 4#64).toNat / 4 = x.ids.nn := by
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        have i1 : BitVec.ofNat 64 x.ids.nn + 1#64 = BitVec.ofNat 64 (x.ids.nn + 1) := by
          rw [BitVec.ofNat_add]
        rw [i4, i1] at hm
        rw [hbuf, ← hsp, ← h14, ← h15, ConLecheX86.Prove.F1.PaBVar.grant_pad_call _ _ hdg]
        simp only [IdCells]
        refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
        refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left
          (pointsTo64_memRegion _ s.regs.rbx.toBitVec)))) ?_
        simp only [Nat.sub_self, memRegion_zero] at hm
        xsep hm
  all_goals
    xend
    exact ConLecheX86.F2.Prove.Twin.outB_end' (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      h14 h15 hdf hkept (drop3 hm)

/-- **`pa_nstr` meets its contract** on every host that holds its code, at every placement `k`, when the code
at `st_intern_str` meets `internStrVC V x` for every string `x` and the code at `st_mk_nstr` meets `mkNStrVC V`,
with any reservation `dg`. -/
theorem paNStr_meets_codeT {k : Nat} (hk : XInfixAt code k) (V : Tables2) {dg : Nat}
    (hdg : dg + 16 < 2 ^ 64)
    (hin : ∀ x : String, (ConLecheX86.F2.Prove.Store.internStrVC V x).Meets dg
      (Kraken.Labels.label! "st_intern_str"))
    (hmk : (ConLecheX86.F2.Prove.Store.mkNStrVC V).Meets dg (Kraken.Labels.label! "st_mk_nstr")) :
    (paNStrCT V).Meets (dg + 16) (Kraken.Labels.label! "pa_nstr") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨hok, hvok, hdi, hrg⟩ := hargs
  obtain ⟨q, xs, hx⟩ := ConLecheX86.Prove.F1.PaNStr.regs_str hrg
  have hbuf : ConLecheX86.Prove.F1.PaNStr.buf x.r t.noMem =
      (t.regs.rdx.toBitVec ↦ᵣ ((utf8Bytes xs).map UInt8.toBitVec)) := by rw [hx]; rfl
  simp only [paNStrC, paNStrCT, applyBC, applyBCT, hbuf] at hmem
  have hacc' : (paNStrCT V).acc x t := by
    obtain ⟨a1, a2, a3, a4⟩ := hacc
    refine ⟨a1, a2, a3, ?_⟩
    rw [hx] at a4 ⊢
    exact a4
  exact (cuts V dg x xs R ra t).runs_label (fun | .entry => r_entryT hk V dg hdg hin hmk x hx R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, hal,
      ⟨hok, hvok, hdi, by rw [hx] at hrg ⊢; exact hrg⟩, hacc', hstk⟩ hmem

theorem pa_nstr_meetsT {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_nstr k) (V : Tables2)
    {dg : Nat} (hdg : dg + 16 < 2 ^ 64)
    (hin : ∀ x : String, (ConLecheX86.F2.Prove.Store.internStrVC V x).Meets dg
      (Kraken.Labels.label! "st_intern_str"))
    (hmk : (ConLecheX86.F2.Prove.Store.mkNStrVC V).Meets dg (Kraken.Labels.label! "st_mk_nstr")) :
    (paNStrCT V).Meets (dg + 16) (Kraken.Labels.label! "pa_nstr") :=
  paNStr_meets_codeT (code_eq_text ▸ hk) V hdg hin hmk

end ConLecheX86.F2.Prove.F1.PaNStr

end

section
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Apply (IdCells IdAcc)
open ConLecheX86.F2.Prove.Twin

namespace ConLecheX86.F2.Prove.F1.PaNatVal
open_if_ns ConLecheX86.Prove.F1.PaNatVal
variable [XHost]
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.Apply (IdImg any_absorb drop3)

noncomputable abbrev paNatValCT (V : Tables2) (lr : BitVec 64) : Contract (Args V (List UInt8)) :=
  applyBICT V natEntry ConLecheX86.Prove.F1.PaNatVal.regs (ConLecheX86.Prove.F1.PaNatVal.buf lr)
    (ConLecheX86.Prove.F1.PaNatVal.buf lr) ConLecheX86.Prove.F1.PaNatVal.bufAcc (fun p => LitResOK p.st lr)

theorem r_entryT {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F1.PaNatVal.code k) (V : Tables2) (lr : BitVec 64)
    (dg : Nat) (hdg : dg + 16 < 2 ^ 64) (x : Args V (List UInt8)) {ds : List UInt8} (hx : x.r = ds) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (ConLecheX86.F2.Prove.F1.PaNatVal.cuts V lr dg x ds R ra t).Region
      ((paNatValCT V lr).Outcome (dg + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hrsi, hrdx, hal, ⟨hok, hvok, hdi, hrg, hinv⟩, ⟨hsa, hva, hia, hba⟩, hstk⟩ := hpre
  have hS := hsa.state
  have hNm := hia.1
  have hLv := hia.2.1
  have hEx := hia.2.2
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [hx] at hrg hba
  simp only [ConLecheX86.Prove.F1.PaNatVal.regs] at hrg
  simp only [ConLecheX86.Prove.F1.PaNatVal.bufAcc] at hba
  simp only [ConLecheX86.F2.Prove.F1.PaNatVal.Mem, IdCells]
  rw [← h14, ← h15]
  have hlen := hok.ex.len
  have hle := hok.ex.le
  have hcap := hok.cap
  have hsz := hok.ex.size
  xrun hk
  rotate_left 3
  · rename_i hne hcp _ hz hle19 _ _
    have hle' : ds.length ≤ 19 := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hle19; rw [← hrg]; simpa using hle19
    have hne' : x.i = x.p.exprs.size := by
      rw [← hdi, hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hcp' : x.i < x.ids.cap := by
      rw [hne] at hcp
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hcp
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcp
      omega
    have hz' : ds ≠ [] := by
      intro h0
      rw [h0, List.length_nil] at hrg
      have : s.regs.rdx.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hrg]; rfl)
      simp [this] at hz
    xcut (.loop 0)
    · refine ⟨⟨hsp, hdf, hkept, ⟨hbx, hbp, h12, h13, h14, h15⟩, hrsi, hrdx, rfl, Nat.zero_le _, by simp⟩, hle', rfl,
        ⟨hok, hvok, hinv, by rw [← h14, ← h15]; exact hsa, by rw [← h14]; exact hva, hia, by rw [← hrsi]; exact hba,
          by rw [← hrdx]; exact hrg, hne', hcp', hz', by rw [← hrg]; exact BitVec.isLt _, hsp ▸ hstk, hsp ▸ hal, hdg⟩⟩
    · show m ⊨ ConLecheX86.F2.Prove.F1.PaNatVal.Mem V lr dg x ds R ra t s.regs.rsp.toBitVec
      simp only [ConLecheX86.F2.Prove.F1.PaNatVal.Mem, IdCells]
      rw [h14, h15] at hm
      xsep hm
    · show ds.length - 0 + 1 < 2 ^ 64 + 2
      omega
  · rename_i hne hcp _ hz hgt _
    have hgt' : 19 < ds.length := by
      simp only [BitVec.ult, decide_eq_true_eq] at hgt; rw [← hrg]; simpa using hgt
    have hne' : x.i = x.p.exprs.size := by
      rw [← hdi, hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hcp' : x.i < x.ids.cap := by
      rw [hne] at hcp
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hcp
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcp
      omega
    have hz' : ds ≠ [] := by
      intro h0; rw [h0, List.length_nil] at hgt'; omega
    have hlt64 : ds.length < 2 ^ 64 := by rw [← hrg]; exact BitVec.isLt _
    xcut (.chk 0)
    · refine ⟨⟨hsp, hdf, hkept, ⟨hbx, hbp, h12, h13, h14, h15⟩, hrsi, hrdx, rfl, Nat.zero_le _, by simp⟩, hgt',
        ⟨hok, hvok, hinv, by rw [← h14, ← h15]; exact hsa, by rw [← h14]; exact hva, hia, by rw [← hrsi]; exact hba,
          by rw [← hrdx]; exact hrg, hne', hcp', hz', hlt64, hsp ▸ hstk, hsp ▸ hal, hdg⟩⟩
    · show m ⊨ ConLecheX86.F2.Prove.F1.PaNatVal.Mem V lr dg x ds R ra t s.regs.rsp.toBitVec
      simp only [ConLecheX86.F2.Prove.F1.PaNatVal.Mem, IdCells]
      rw [h14, h15] at hm
      xsep hm
    · show ds.length - 0 + 1 < 2 ^ 64 + 2
      omega
  all_goals
    xend
    exact ConLecheX86.F2.Prove.Twin.outBI_end' (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      h14 h15 hdf hkept (drop3 hm)

theorem r_loopT {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F1.PaNatVal.code k) (V : Tables2) (lr : BitVec 64)
    (dg : Nat)
    (hmk : (ConLecheX86.F2.Prove.Store.mkNatLitVC V lr).Meets dg (Kraken.Labels.label! "st_mk_natlit"))
    (x : Args V (List UInt8)) {ds : List UInt8} (hx : x.r = ds) (R : SepProp) (ra : Int64)
    (t : MachineData) (i : Nat) :
    (ConLecheX86.F2.Prove.F1.PaNatVal.cuts V lr dg x ds R ra t).Region
      ((paNatValCT V lr).Outcome (dg + 16) x R ra t) (.loop i) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, ⟨hbx, hbp, h12, h13, h14, h15⟩, hrsi, hrdx, hcx, hi, hdi⟩, hle, hax,
    ⟨hok, hvok, hinv, hsa, hva, hia, hba, hdx, hie, hicap, hne, hlt64, hstk, hal, hdg⟩⟩ := hpre
  simp only [ConLecheX86.F2.Prove.F1.PaNatVal.Mem, IdCells]
  xrun hk
  · rename_i hult
    have hlt' : i < ds.length := by
      rw [hcx, hrdx] at hult
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hult
      rw [Nat.mod_eq_of_lt (by omega)] at hult
      omega
    have haddr : s.regs.rsi.toBitVec + s.regs.rcx.toBitVec = t.regs.rsi.toBitVec + BitVec.ofNat 64 i := by
      rw [hrsi, hcx]
    have hacc0 : RdOK (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec) 1 := by
      rw [haddr]
      exact hba.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    refine ConLecheX86.Prove.F1.PaNatVal.wpS_rd (ConLecheX86.Prove.F1.rd_at i .W8 (by xent) (by simp; omega) haddr)
      (fun r0 => ?_)
    xrun hk
    ·
      xend
      exact ConLecheX86.F2.Prove.Twin.outBI_end' (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) h14 h15 hdf hkept (drop3 hm)
    · rename_i hnd _ _ _ _
      have hb := ConLecheX86.Prove.F1.PaNatVal.byte_at hlt'
      have hdig := ConLecheX86.Prove.F1.PaNatVal.digit_of_ult (by rw [hb]; exact ds[i].toNat_lt) hnd
      rw [hb] at hdig
      have hdt : ∀ d ∈ ds.take i, 48 ≤ d.toNat ∧ d.toNat ≤ 57 := hdi
      have hlt18 : ConLecheX86.Prove.F1.PaNatVal.dv (ds.take i) < 10 ^ 18 := by
        have := ConLecheX86.Prove.F1.PaNatVal.dv_lt (ds.take i) hdt
        rw [List.length_take, Nat.min_eq_left (by omega)] at this
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      xcut (.loop (i + 1))
      · refine ⟨⟨hsp, hdf, hkept, ⟨hbx, hbp, h12, h13, h14, h15⟩, hrsi, hrdx, ?_, by omega,
          ConLecheX86.Prove.F1.PaNatVal.take_succ_digits hlt' hdt hdig⟩, hle, ?_,
          ⟨hok, hvok, hinv, hsa, hva, hia, hba, hdx, hie, hicap, hne, hlt64, hstk, hal, hdg⟩⟩
        · show s.regs.rcx.toBitVec + 1#64 = BitVec.ofNat 64 (i + 1)
          rw [hcx, BitVec.ofNat_add]
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (wordOfBytes .W8
              (((ConLecheX86.Prove.F1.PaNatVal.Bs ds).drop i).take 1)) - 48#32) +
            s.regs.rax.toBitVec * 10#64).toNat = ConLecheX86.Prove.F1.PaNatVal.dv (ds.take (i + 1))
          rw [ConLecheX86.Prove.F1.PaNatVal.acc_step (by rw [hb]; exact hdig.1) (by rw [hb]; exact hdig.2)
            (by rw [hax]; exact hlt18), hax, hb, ConLecheX86.Prove.F1.PaNatVal.dv_take_succ hlt']
      · show m ⊨ ConLecheX86.F2.Prove.F1.PaNatVal.Mem V lr dg x ds R ra t s.regs.rsp.toBitVec
        simp only [ConLecheX86.F2.Prove.F1.PaNatVal.Mem, IdCells]
        exact hm
      · show ds.length - (i + 1) + 1 < ds.length - i + 1
        omega
  ·
    rename_i hge
    have hic : i = ds.length := by
      rw [hcx, hrdx] at hge
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hge
      rw [Nat.mod_eq_of_lt (by omega)] at hge
      omega
    subst hic
    rw [List.take_length] at hdi hax
    have hD : ConLecheX86.Prove.F1.PaNatVal.DigitsOK ds := ⟨hne, hdi⟩
    have hS := hsa.state
    have hEx := hia.2.2
    have hsa' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img := by rw [h14, h15]; exact hsa
    have hva' : V.acc s.regs.r14.toBitVec x.vi := by rw [h14]; exact hva
    rw [← h14, ← h15, ConLecheX86.Prove.F1.PaBVar.grant_pad_call _ _ hdg]
    xcallHe hmk with (⟨x.p.st, x.img, x.vi⟩ : MkArgs2 V) (frame := Fs)
    case hd => omega
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkNatLitVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      have e1 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
      rw [e1]
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; rw [hsp]; bv_omega
    case hdf => exact hdf
    case hacc => exact ⟨hsa', hva', trivial⟩
    case hstk =>
      show StackAt dg (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by bv_omega, hsp]
      exact ConLecheX86.Prove.F1.Apply.StackAt.call16 hstk (by omega)
    case hargs => exact ⟨hok.st, hvok, hinv⟩
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.Twin.outBI_end' (Or.inr (Or.inr hends.1)) (hends.2.2.1.trans h14)
        (hends.2.2.2.1.trans h15) hends.2.2.2.2.1 (ConLecheX86.Prove.F1.Apply.Kept.trans' hkept hends.2.2.2.2.2)
        (any_absorb (any_absorb (any_absorb hm')))))
    case hret =>
      intro s' _
      refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun st' img' vi' hφ => ?_)
      obtain ⟨hmk2, hok', hvok', hva2, hgr, -⟩ := hφ
      simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hmk2
      rw [hax] at hmk2
      have hlenE := hok.ex.len
      have hleE := hok.ex.le
      have hcap := hok.cap
      have hsz := hok.ex.size
      have hnc : x.ids.ne < x.ids.cap := by omega
      have hS' := hsa'.state
      have hrR : RdOK s.regs.rsp.toBitVec 8 := by
        rw [hsp]; exact StackOK.ret (t := t) hstk (by omega)
      xrun hk
      xend
      obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkNatLitC2_spec hok.st.wf hmk2
      have hdec' : (st'.decodeE s'.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
      have h32 := (MkApp.kid_facts2 hok' hdec').2.2
      have hv : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = s'.regs.rax.toBitVec.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32]
      have hinv2 : LitResOK st' lr := litResOK_mkNatLitC2 hinv hmk2
      refine ConLecheX86.F2.Prove.Twin.outBI_ret' (by omega) { x.p with st := st', exprs := x.p.exprs.push s'.regs.rax.toBitVec.toNat } img'
        vi'
        { x.ids with ex := ⟨x.ids.ex.base, x.ids.ex.cells.set x.ids.ne (BitVec.setWidth 32 s'.regs.rax.toBitVec)⟩,
                     ne := x.ids.ne + 1 }
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
        ⟨?_, ConLecheX86.F2.Prove.F1.Apply.ImgOK.pushE hok hX hok' hdec' hnc hv, hvok', hgr,
          by rw [← h14, ← h15]; exact StoreAcc2.of_grow hsa' hgr, by rw [← h14]; exact hva2, hia, hinv2, ⟨rfl, rfl, rfl, rfl⟩⟩ ?_
      · rw [hx]
        exact natEntry_ok hD hie (by omega) hmk2
      · show m ⊨ _
        have i4 : (BitVec.ofNat 64 x.ids.ne * 4#64).toNat / 4 = x.ids.ne := by
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        have i1 : BitVec.ofNat 64 x.ids.ne + 1#64 = BitVec.ofNat 64 (x.ids.ne + 1) := by
          rw [BitVec.ofNat_add]
        rw [i4, i1, h14, h15, hsp] at hm
        have hbuf' : ConLecheX86.Prove.F1.PaNatVal.buf lr x.r t.noMem =
            ((t.regs.rsi.toBitVec ↦ᵣ ConLecheX86.Prove.F1.PaNatVal.Bs ds) ∗ LitCell t.regs.r14.toBitVec lr) := by
          rw [hx]; rfl
        rw [hbuf', ConLecheX86.Prove.F1.PaBVar.grant_pad_call _ _ hdg]
        simp only [IdCells]
        refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
        xsep hm

theorem r_chkT {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F1.PaNatVal.code k) (V : Tables2) (lr : BitVec 64)
    (dg : Nat)
    (hfd : ∀ ds, (ConLecheX86.F2.Prove.F1.PaNatVal.fromDecVC V lr ds).Meets dg
      (Kraken.Labels.label! "nat_from_dec"))
    (x : Args V (List UInt8)) {ds : List UInt8} (hx : x.r = ds) (R : SepProp) (ra : Int64)
    (t : MachineData) (i : Nat) :
    (ConLecheX86.F2.Prove.F1.PaNatVal.cuts V lr dg x ds R ra t).Region
      ((paNatValCT V lr).Outcome (dg + 16) x R ra t) (.chk i) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, ⟨hbx, hbp, h12, h13, h14, h15⟩, hrsi, hrdx, hcx, hi, hdi⟩, hgt,
    ⟨hok, hvok, hinv, hsa, hva, hia, hba, hdx, hie, hicap, hne, hlt64, hstk, hal, hdg⟩⟩ := hpre
  simp only [ConLecheX86.F2.Prove.F1.PaNatVal.Mem, IdCells]
  xrun hk
  · rename_i hult
    have hlt' : i < ds.length := by
      rw [hcx, hrdx] at hult
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hult
      rw [Nat.mod_eq_of_lt (by omega)] at hult
      omega
    have haddr : s.regs.rsi.toBitVec + s.regs.rcx.toBitVec = t.regs.rsi.toBitVec + BitVec.ofNat 64 i := by
      rw [hrsi, hcx]
    have hacc0 : RdOK (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec) 1 := by
      rw [haddr]
      exact hba.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    refine ConLecheX86.Prove.F1.PaNatVal.wpS_rd (ConLecheX86.Prove.F1.rd_at i .W8 (by xent) (by simp; omega) haddr)
      (fun r0 => ?_)
    xrun hk
    ·
      xend
      exact ConLecheX86.F2.Prove.Twin.outBI_end' (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) h14 h15 hdf hkept (drop3 hm)
    · rename_i hnd
      have hb := ConLecheX86.Prove.F1.PaNatVal.byte_at hlt'
      have hdig := ConLecheX86.Prove.F1.PaNatVal.digit_of_ult (by rw [hb]; exact ds[i].toNat_lt) hnd
      rw [hb] at hdig
      have hdt : ∀ d ∈ ds.take i, 48 ≤ d.toNat ∧ d.toNat ≤ 57 := hdi
      xcut (.chk (i + 1))
      · refine ⟨⟨hsp, hdf, hkept, ⟨hbx, hbp, h12, h13, h14, h15⟩, hrsi, hrdx, ?_, by omega,
          ConLecheX86.Prove.F1.PaNatVal.take_succ_digits hlt' hdt hdig⟩, hgt,
          ⟨hok, hvok, hinv, hsa, hva, hia, hba, hdx, hie, hicap, hne, hlt64, hstk, hal, hdg⟩⟩
        show s.regs.rcx.toBitVec + 1#64 = BitVec.ofNat 64 (i + 1)
        rw [hcx, BitVec.ofNat_add]
      · show m ⊨ ConLecheX86.F2.Prove.F1.PaNatVal.Mem V lr dg x ds R ra t s.regs.rsp.toBitVec
        simp only [ConLecheX86.F2.Prove.F1.PaNatVal.Mem, IdCells]
        exact hm
      · show ds.length - (i + 1) + 1 < ds.length - i + 1
        omega
  ·
    rename_i hge
    have hic : i = ds.length := by
      rw [hcx, hrdx] at hge
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hge
      rw [Nat.mod_eq_of_lt (by omega)] at hge
      omega
    subst hic
    rw [List.take_length] at hdi
    have hD : ConLecheX86.Prove.F1.PaNatVal.DigitsOK ds := ⟨hne, hdi⟩
    have hS := hsa.state
    have hEx := hia.2.2
    have hsa' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img := by rw [h14, h15]; exact hsa
    have hva' : V.acc s.regs.r14.toBitVec x.vi := by rw [h14]; exact hva
    rw [← h14, ← h15, ConLecheX86.Prove.F1.PaBVar.grant_pad_call _ _ hdg]
    xcallHe (hfd ds) with (⟨x.p.st, x.img, x.vi⟩ : MkArgs2 V) (frame := Fs)
    case hd => omega
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F1.PaNatVal.fromDecVC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      have e1 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
      rw [e1, hrsi]
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; rw [hsp]; bv_omega
    case hdf => exact hdf
    case hacc =>
      refine ⟨hsa', hva', ?_⟩
      show RdOK s.regs.rsi.toBitVec ds.length
      rw [hrsi]; exact hba
    case hstk =>
      show StackAt dg (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by bv_omega, hsp]
      exact ConLecheX86.Prove.F1.Apply.StackAt.call16 hstk (by omega)
    case hargs =>
      refine ⟨hok.st, hvok, hinv, hD, ?_⟩
      show s.regs.rdx.toBitVec.toNat = ds.length
      rw [hrdx]; exact hdx
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.Twin.outBI_end' hends.1 (hends.2.1.trans h14)
        (hends.2.2.1.trans h15) hends.2.2.2.1 (ConLecheX86.Prove.F1.Apply.Kept.trans' hkept hends.2.2.2.2)
        (any_absorb (any_absorb (any_absorb hm')))))
    case hret =>
      intro s' _
      refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun st' img' vi' hφ => ?_)
      obtain ⟨hmk2, hok', hvok', hva2, hgr, -⟩ := hφ
      simp only [afterCall] at hmk2
      have hlenE := hok.ex.len
      have hleE := hok.ex.le
      have hcap := hok.cap
      have hsz := hok.ex.size
      have hnc : x.ids.ne < x.ids.cap := by omega
      have hS' := hsa'.state
      have hrR : RdOK s.regs.rsp.toBitVec 8 := by
        rw [hsp]; exact StackOK.ret (t := t) hstk (by omega)
      xrun hk
      xend
      obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkNatLitC2_spec hok.st.wf hmk2
      have hdec' : (st'.decodeE s'.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
      have h32 := (MkApp.kid_facts2 hok' hdec').2.2
      have hv : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = s'.regs.rax.toBitVec.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32]
      have hinv2 : LitResOK st' lr := litResOK_mkNatLitC2 hinv hmk2
      refine ConLecheX86.F2.Prove.Twin.outBI_ret' (by omega) { x.p with st := st', exprs := x.p.exprs.push s'.regs.rax.toBitVec.toNat } img'
        vi'
        { x.ids with ex := ⟨x.ids.ex.base, x.ids.ex.cells.set x.ids.ne (BitVec.setWidth 32 s'.regs.rax.toBitVec)⟩,
                     ne := x.ids.ne + 1 }
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
        ⟨?_, ConLecheX86.F2.Prove.F1.Apply.ImgOK.pushE hok hX hok' hdec' hnc hv, hvok', hgr,
          by rw [← h14, ← h15]; exact StoreAcc2.of_grow hsa' hgr, by rw [← h14]; exact hva2, hia, hinv2, ⟨rfl, rfl, rfl, rfl⟩⟩ ?_
      · rw [hx]
        exact natEntry_ok hD hie (by omega) hmk2
      · show m ⊨ _
        have i4 : (BitVec.ofNat 64 x.ids.ne * 4#64).toNat / 4 = x.ids.ne := by
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        have i1 : BitVec.ofNat 64 x.ids.ne + 1#64 = BitVec.ofNat 64 (x.ids.ne + 1) := by
          rw [BitVec.ofNat_add]
        rw [i4, i1, h14, h15, hsp, hrsi] at hm
        have hbuf' : ConLecheX86.Prove.F1.PaNatVal.buf lr x.r t.noMem =
            ((t.regs.rsi.toBitVec ↦ᵣ ConLecheX86.Prove.F1.PaNatVal.Bs ds) ∗ LitCell t.regs.r14.toBitVec lr) := by
          rw [hx]; rfl
        rw [hbuf', ConLecheX86.Prove.F1.PaBVar.grant_pad_call _ _ hdg]
        simp only [IdCells]
        refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
        xsep hm

theorem paNatVal_meets_codeT {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F1.PaNatVal.code k) (V : Tables2)
    (lr : BitVec 64) {dg : Nat} (hdg : dg + 16 < 2 ^ 64)
    (hmk : (ConLecheX86.F2.Prove.Store.mkNatLitVC V lr).Meets dg (Kraken.Labels.label! "st_mk_natlit"))
    (hfd : ∀ ds, (ConLecheX86.F2.Prove.F1.PaNatVal.fromDecVC V lr ds).Meets dg
      (Kraken.Labels.label! "nat_from_dec")) :
    (paNatValCT V lr).Meets (dg + 16) (Kraken.Labels.label! "pa_natval") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨hok, hvok, hdi, hrg, hinv⟩ := hargs
  have hbuf : ConLecheX86.Prove.F1.PaNatVal.buf lr x.r t.noMem =
      ((t.regs.rsi.toBitVec ↦ᵣ ConLecheX86.Prove.F1.PaNatVal.Bs x.r) ∗ LitCell t.regs.r14.toBitVec lr) := rfl
  simp only [ConLecheX86.F2.Prove.F1.PaNatVal.paNatValC, paNatValCT, applyBIC, applyBICT, hbuf] at hmem
  exact (ConLecheX86.F2.Prove.F1.PaNatVal.cuts V lr dg x x.r R ra t).runs_label
    (fun | .entry => ConLecheX86.F2.Prove.F1.PaNatVal.r_entryT hk V lr dg hdg x rfl R ra t
         | .loop i => ConLecheX86.F2.Prove.F1.PaNatVal.r_loopT hk V lr dg hmk x rfl R ra t i
         | .chk i => ConLecheX86.F2.Prove.F1.PaNatVal.r_chkT hk V lr dg hfd x rfl R ra t i)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hal,
      ⟨hok, hvok, hdi, hrg, hinv⟩, hacc, hstk⟩ hmem

theorem pa_natval_meetsT {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_natval k) (V : Tables2)
    (lr : BitVec 64) {dg : Nat} (hdg : dg + 16 < 2 ^ 64)
    (hmk : (ConLecheX86.F2.Prove.Store.mkNatLitVC V lr).Meets dg (Kraken.Labels.label! "st_mk_natlit"))
    (hfd : ∀ ds, (ConLecheX86.F2.Prove.F1.PaNatVal.fromDecVC V lr ds).Meets dg
      (Kraken.Labels.label! "nat_from_dec")) :
    (paNatValCT V lr).Meets (dg + 16) (Kraken.Labels.label! "pa_natval") :=
  ConLecheX86.F2.Prove.F1.PaNatVal.paNatVal_meets_codeT (ConLecheX86.F2.Prove.F1.PaNatVal.code_eq_text ▸ hk) V lr
    hdg hmk hfd

end ConLecheX86.F2.Prove.F1.PaNatVal

end
