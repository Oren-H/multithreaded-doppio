import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F1.PaPi
import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.F2.Prove.F1.PaProj
import ConLecheX86.F2.Prove.F1.PaSort
import ConLecheX86.F2.Prove.F1.PaStrVal
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply

namespace ConLecheX86.F2.Prove.F1.PaPi
open_if_ns ConLecheX86.Prove.F1.PaPi

variable [XHost]

abbrev paPiCT (V : Tables2) : Contract (Args V ExprRec) :=
  ConLecheX86.F2.Prove.Twin.applyCT V exprEntryF2 ConLecheX86.Prove.F1.PaPi.regs

open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.Apply (IdCells wpS_open2 any_absorb)

theorem r_entryT {k : Nat} (hk : XInfixAt code k) (V : Tables2) (hV : TablesKeep2 V) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64) (hmk : ConLecheX86.F2.Prove.Store.mkPiC.Meets dg (Kraken.Labels.label! "st_mk_pi"))
    (x : Args V ExprRec) {n : Nat} {bi : BinderInfoRec} {f a : Nat} (hx : x.r = .forallE n bi f a) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dg x R ra t).Region ((paPiCT V).Outcome (dg + 16) x R ra t) .entry := by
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
  simp only [paPiC, paPiCT, applyC, ConLecheX86.F2.Prove.Twin.applyCT, IdCells]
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
  xcallHe hmk with (⟨x.p.st, x.img, x.p.exprs[f], x.p.exprs[a]⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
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
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkForallE2_spec hok.st.wf hef hea hmk
    have hdec' : (st'.decodeE s'.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
    have h32 := (MkApp.kid_facts2 hok' hdec').2.2
    have hv : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = s'.regs.rax.toBitVec.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32]
    refine ConLecheX86.F2.Prove.Twin.out_ret' (by omega)
      { x.p with st := st', exprs := x.p.exprs.push s'.regs.rax.toBitVec.toNat } img' x.vi
      { x.ids with ex := ⟨x.ids.ex.base, x.ids.ex.cells.set x.ids.ne (BitVec.setWidth 32 s'.regs.rax.toBitVec)⟩,
                   ne := x.ids.ne + 1 }
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ⟨?_, ConLecheX86.F2.Prove.F1.Apply.ImgOK.pushE hok hX hok' hdec' hnc hv, hV.pi hmk hok.st hok' hgr hvok, hgr,
        by rw [← h14, ← h15]; exact StoreAcc2.of_grow hsa hgr, by rw [← h14]; exact hva, hia, ⟨rfl, rfl, rfl, rfl⟩⟩ ?_
    · rw [hx]
      exact exprEntry_forallE hie (by omega) hf ha hmk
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

theorem paPi_meets_codeT {k : Nat} (hk : XInfixAt code k) (V : Tables2) (hV : TablesKeep2 V) {dg : Nat}
    (hdg : dg + 16 < 2 ^ 64) (hmk : ConLecheX86.F2.Prove.Store.mkPiC.Meets dg (Kraken.Labels.label! "st_mk_pi")) :
    (paPiCT V).Meets (dg + 16) (Kraken.Labels.label! "pa_pi") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨hok, hvok, hdi, hrg⟩ := hargs
  obtain ⟨n, bi, f, a, hx⟩ := regs_app hrg
  exact (cuts V dg x R ra t).runs_label (fun | .entry => r_entryT hk V hV dg hdg hmk x hx R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, ⟨hok, hvok, hdi, by rw [hx] at hrg ⊢; exact hrg⟩, hacc, hstk⟩ hmem

theorem pa_pi_meetsT {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_pi k) (V : Tables2)
    (hV : TablesKeep2 V) {dg : Nat} (hdg : dg + 16 < 2 ^ 64)
    (hmk : ConLecheX86.F2.Prove.Store.mkPiC.Meets dg (Kraken.Labels.label! "st_mk_pi")) :
    (paPiCT V).Meets (dg + 16) (Kraken.Labels.label! "pa_pi") :=
  paPi_meets_codeT (code_eq_text ▸ hk) V hV hdg hmk

end ConLecheX86.F2.Prove.F1.PaPi

namespace ConLecheX86.F2.Prove.F1.PaProj
open_if_ns ConLecheX86.Prove.F1.PaProj

variable [XHost]

abbrev paProjCT (V : Tables2) : Contract (Args V ExprRec) :=
  ConLecheX86.F2.Prove.Twin.applyCT V exprEntryF2 ConLecheX86.Prove.F1.PaProj.regs

open ConLecheX86.Prove.F1.Apply (IdCells IdAcc wpS_open2 drop3 any_absorb any_frame sat_open2 StackAt.call16 Kept.trans')

/-- `r_entry` at the twin - the region that returns: one component added to the pure block. -/
theorem r_entryT {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (hD : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets dg (Kraken.Labels.label! "st_mk_proj"))
    (x : Args V ExprRec) {tn ix sv : Nat} (hx : x.r = .proj tn ix sv) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts V dg x R ra t).Region ((paProjCT V).Outcome (dg + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hvok, hdi, hrg⟩, ⟨hsa, hva, hia⟩, hstk⟩ := hpre
  have hrR : RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk (by omega)
  have hS := hsa.state
  have hNm := hia.1
  have hLv := hia.2.1
  have hEx := hia.2.2
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [hx] at hrg
  obtain ⟨hsi, hdx, hcx⟩ := hrg
  simp only [paProjC, paProjCT, applyC, ConLecheX86.F2.Prove.Twin.applyCT, IdCells]
  rw [← h14, ← h15]
  have hlen := hok.ex.len
  have hle := hok.ex.le
  have hcap := hok.cap
  have hsz := hok.ex.size
  have hnlen := hok.nm.len
  have hnle := hok.nm.le
  have hnsz := hok.nm.size
  xrun hk
  rotate_left 5
  rename_i hne hcp _ _ hix hnm hsv
  have hnm' : s.regs.rsi.toBitVec.toNat < x.ids.nn := by
    have := hok.nm.le; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hnm; omega
  have hsv' : s.regs.rcx.toBitVec.toNat < x.ids.ne := by
    have := hok.ex.le; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hsv; omega
  xrun hk
  have hT : tn < x.p.names.size := by omega
  have hS : sv < x.p.exprs.size := by omega
  have eT := cell_at hok.nm hok.cap hsi hT
  have eS := cell_at hok.ex hok.cap hcx hS
  rw [ConLecheX86.Prove.F1.PaBVar.grant_pad_call _ _ hdg] at *
  xcallHe hmk with (⟨x.p.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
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
    refine ⟨hok.st, hvok, hD _ _ _ hvok, ?_, ?_⟩
    · show (x.p.st.decodeN (BitVec.setWidth 64
        (x.ids.nm.cells.getD ((s.regs.rsi.toBitVec * 4#64).toNat / 4) 0#32)).toNat).isSome
      rw [eT]; exact hok.nmDec _ (Array.getElem_mem hT)
    · show (x.p.st.decodeE (BitVec.setWidth 64
        (x.ids.ex.cells.getD ((s.regs.rcx.toBitVec * 4#64).toNat / 4) 0#32)).toNat).isSome
      rw [eS]; exact hok.exDec _ (Array.getElem_mem hS)
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.Twin.out_end' (Or.inr (Or.inr hends.1)) (hends.2.2.1.trans h14)
      (hends.2.2.2.1.trans h15) hends.2.2.2.2.1 (Kept.trans' hkept hends.2.2.2.2.2)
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
    have hmk' : x.p.st.mkProj2 x.p.names[tn] ix x.p.exprs[sv] =
        some (s'.regs.rax.toBitVec.toNat, st') := by
      rw [← eT, ← eS, ← hdx]; exact hmk
    have hie : x.i = x.p.exprs.size := by
      rw [← hdi, hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsz]
    obtain ⟨nt, hnt⟩ := Option.isSome_iff_exists.1 (hok.nmDec _ (Array.getElem_mem hT))
    obtain ⟨es, hes⟩ := Option.isSome_iff_exists.1 (hok.exDec _ (Array.getElem_mem hS))
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkProj2_spec hok.st.wf hnt hes hmk'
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
      exact exprEntryF2_proj hie (by omega) hT hS hmk'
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
      h14 h15 hdf hkept (drop3 hm)

/-- `paProj_meets_code` at the twin. -/
theorem paProj_meets_codeT {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (hD : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us) {dg : Nat}
    (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets dg (Kraken.Labels.label! "st_mk_proj")) :
    (paProjCT V).Meets (dg + 16) (Kraken.Labels.label! "pa_proj") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨hok, hvok, hdi, hrg⟩ := hargs
  obtain ⟨tn, ix, sv, hx⟩ := regs_proj hrg
  exact (cuts V dg x R ra t).runs_label (fun | .entry => r_entryT hk V hD dg hdg hmk x hx R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, ⟨hok, hvok, hdi, by rw [hx] at hrg ⊢; exact hrg⟩, hacc, hstk⟩ hmem

theorem pa_proj_meetsT {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_proj k) (V : Tables2)
    (hD : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us)
    {dg : Nat} (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets dg (Kraken.Labels.label! "st_mk_proj")) :
    (paProjCT V).Meets (dg + 16) (Kraken.Labels.label! "pa_proj") :=
  paProj_meets_codeT (code_eq_text ▸ hk) V hD hdg hmk

end ConLecheX86.F2.Prove.F1.PaProj

section
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.Twin

namespace ConLecheX86.F2.Prove.F1.PaSort
open_if_ns ConLecheX86.Prove.F1.PaSort
variable [XHost]
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1.Apply (IdCells IdImg wpS_open2 any_absorb)

abbrev paSortCT (V : Tables2) : Contract (Args V ExprRec) := applyCT V exprEntryF2 ConLecheX86.Prove.F1.PaSort.regs

theorem r_entryT {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkSortVC V).Meets dg (Kraken.Labels.label! "st_mk_sort"))
    (x : Args V ExprRec) {u : Nat} (hx : x.r = .sort u) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dg x R ra t).Region ((paSortCT V).Outcome (dg + 16) x R ra t) .entry := by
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
  simp only [paSortC, paSortCT, applyC, applyCT, IdCells]
  rw [← h14, ← h15]
  have hlen := hok.ex.len
  have hle := hok.ex.le
  have hcap := hok.cap
  have hsz := hok.ex.size
  have hllen := hok.lv.len
  have hlle := hok.lv.le
  have hlsz := hok.lv.size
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
    simp only [ConLecheX86.F2.Prove.Store.mkSortVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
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
    refine ⟨hok.st, hvok, ?_⟩
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    rw [hcell]
    exact hok.lvDec _ (Array.getElem_mem hu)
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
    rw [hcell] at hmk
    have hie : x.i = x.p.exprs.size := by
      rw [← hdi, hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsz]
    obtain ⟨lu, hlu⟩ := Option.isSome_iff_exists.1 (hok.lvDec _ (Array.getElem_mem hu))
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkSort2_spec hok.st.wf hlu hmk
    have hdec' : (st'.decodeE s'.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
    have h32 := (MkApp.kid_facts2 hok' hdec').2.2
    have hv : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = s'.regs.rax.toBitVec.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32]
    refine ConLecheX86.F2.Prove.Twin.out_ret' (by omega) { x.p with st := st', exprs := x.p.exprs.push s'.regs.rax.toBitVec.toNat } img'
      vi'
      { x.ids with ex := ⟨x.ids.ex.base, x.ids.ex.cells.set x.ids.ne (BitVec.setWidth 32 s'.regs.rax.toBitVec)⟩,
                   ne := x.ids.ne + 1 }
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ⟨?_, ConLecheX86.F2.Prove.F1.Apply.ImgOK.pushE hok hX hok' hdec' hnc hv, hvok', hgr,
        by rw [← h14, ← h15]; exact StoreAcc2.of_grow hsa hgr, by rw [← h14]; exact hva', hia, ⟨rfl, rfl, rfl, rfl⟩⟩ ?_
    · rw [hx]
      exact exprEntry_sort hie (by omega) hu hmk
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

/-- **`pa_sort` meets its contract** on every host that holds its code, at every placement `k`, when the code at
`st_mk_sort` meets st_mk_sort's contract over `V` with any reservation `dg`. -/
theorem paSort_meets_codeT {k : Nat} (hk : XInfixAt code k) (V : Tables2) {dg : Nat}
    (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkSortVC V).Meets dg (Kraken.Labels.label! "st_mk_sort")) :
    (paSortCT V).Meets (dg + 16) (Kraken.Labels.label! "pa_sort") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨hok, hvok, hdi, hrg⟩ := hargs
  obtain ⟨u, hx⟩ := regs_sort hrg
  exact (cuts V dg x R ra t).runs_label (fun | .entry => r_entryT hk V dg hdg hmk x hx R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal,
      ⟨hok, hvok, hdi, by rw [hx] at hrg ⊢; exact hrg⟩, hacc, hstk⟩ hmem

theorem pa_sort_meetsT {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_sort k) (V : Tables2)
    {dg : Nat} (hdg : dg + 16 < 2 ^ 64) (hmk : (ConLecheX86.F2.Prove.Store.mkSortVC V).Meets dg (Kraken.Labels.label! "st_mk_sort")) :
    (paSortCT V).Meets (dg + 16) (Kraken.Labels.label! "pa_sort") :=
  paSort_meets_codeT (code_eq_text ▸ hk) V hdg hmk

end ConLecheX86.F2.Prove.F1.PaSort

end

section
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Apply (IdCells IdAcc)

namespace ConLecheX86.F2.Prove.F1.PaStrVal
open_if_ns ConLecheX86.Prove.F1.PaStrVal
variable [XHost]
open ConLecheX86.Prove.F1.Apply (IdCells any_absorb drop3)

abbrev paStrValCT (V : Tables2) (lr : BitVec 64) : Contract (Args V ExprRec) :=
  ConLecheX86.F2.Prove.Twin.applyBICT V exprEntryF2 ConLecheX86.Prove.F1.PaStrVal.regs
    (ConLecheX86.Prove.F1.PaStrVal.buf lr) (ConLecheX86.Prove.F1.PaStrVal.buf lr)
    ConLecheX86.Prove.F1.PaStrVal.bufAcc (fun p => LitResOK p.st lr)

/-- `r_entry` at the twin: the region that returns, with `IdKeep` as the ninth component of the pure block. -/
theorem r_entryT {k : Nat} (hk : XInfixAt code k) (V : Tables2) (lr : BitVec 64) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64)
    (hin : ∀ x : String, (ConLecheX86.F2.Prove.Store.internStrVC V x).Meets dg
      (Kraken.Labels.label! "st_intern_str"))
    (hmk : (ConLecheX86.F2.Prove.Store.mkStrLitVC V lr).Meets dg (Kraken.Labels.label! "st_mk_strlit"))
    (x : Args V ExprRec) {xs : String} (hx : x.r = .strVal xs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts V lr dg x xs R ra t).Region ((paStrValCT V lr).Outcome (dg + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hrsi, hal, ⟨hok, hvok, hdi, hrg, hinv⟩, ⟨hsa, hva, hia, hba⟩, hstk⟩ := hpre
  have hrR : RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk (by omega)
  have hS := hsa.state
  have hNm := hia.1
  have hLv := hia.2.1
  have hEx := hia.2.2
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [hx] at hrg hba
  simp only [ConLecheX86.Prove.F1.PaStrVal.regs] at hrg
  simp only [ConLecheX86.Prove.F1.PaStrVal.bufAcc] at hba
  simp only [paStrValCT, ConLecheX86.F2.Prove.Twin.applyBICT, IdCells]
  rw [← h14, ← h15]
  have hlen := hok.ex.len
  have hle := hok.ex.le
  have hcap := hok.cap
  have hsz := hok.ex.size
  xrun hk
  rotate_left 2
  rename_i hne hcp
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
    exact ⟨hok.st, hvok, hrg⟩
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.Twin.outBI_end' (Or.inr (Or.inr hends.1)) (hends.2.2.1.trans h14)
      (hends.2.2.2.1.trans h15) hends.2.2.2.2.1 (ConLecheX86.Prove.F1.Apply.Kept.trans' hkept hends.2.2.2.2.2)
      (any_absorb (any_absorb (any_absorb hm')))))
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
    have hinv1 : LitResOK st1 lr := LitResOK.internC2 (v := .s xs) hinv hmk1
    xrun hk
    xcallHe hmk with (⟨st1, img1, vi1⟩ : MkArgs2 V) (frame := F2)
    case hd => omega
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkStrLitVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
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
      refine ⟨hok1, hvok1, hinv1, ?_⟩
      simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64]
      rw [hr1]
      exact hdecS'
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.Twin.outBI_end' (Or.inr (Or.inr hends.1)) (hends.2.2.1.trans h14)
        (hends.2.2.2.1.trans h15) hends.2.2.2.2.1 (ConLecheX86.Prove.F1.Apply.Kept.trans' hkept hends.2.2.2.2.2)
        (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hret =>
      intro s' _
      refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun st' img' vi' hφ => ?_)
      obtain ⟨hmk2, hok', hvok', hva', hgr2, -⟩ := hφ
      simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hmk2
      rw [hr1] at hmk2
      have hnc : x.ids.ne < x.ids.cap := by
        rw [hne] at hcp
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hcp
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcp
        exact hcp
      xrun hk
      xend
      have hie : x.i = x.p.exprs.size := by
        rw [← hdi, hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsz]
      obtain ⟨sx, hsx⟩ := Option.isSome_iff_exists.1 hdecS'
      obtain ⟨-, hX2, hdec⟩ := ConLecheX86.Link.mkStrLit2_spec hok1.wf hsx hmk2
      have hdec' : (st'.decodeE s'.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
      have h32 := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hok' hdec').2.2
      have hv : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = s'.regs.rax.toBitVec.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32]
      have hgr := grow_trans hgr1 hgr2
      have hinv2 : LitResOK st' lr := LitResOK.intern (v := .e (.strLit _)) hinv1 hmk2
      have hbuf : ConLecheX86.Prove.F1.PaStrVal.buf lr x.r t.noMem =
          ((s.regs.rsi.toBitVec ↦ᵣ ((utf8Bytes xs).map UInt8.toBitVec)) ∗ LitCell s.regs.r14.toBitVec lr) := by
        rw [hx, hrsi, h14]; rfl
      refine ConLecheX86.F2.Prove.Twin.outBI_ret' (by omega) { x.p with st := st', exprs := x.p.exprs.push s'.regs.rax.toBitVec.toNat } img'
        vi'
        { x.ids with ex := ⟨x.ids.ex.base, x.ids.ex.cells.set x.ids.ne (BitVec.setWidth 32 s'.regs.rax.toBitVec)⟩,
                     ne := x.ids.ne + 1 }
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
        ⟨?_, ImgOK.pushE hok (hX1.trans hX2) hok' hdec' hnc hv, hvok', hgr,
          by rw [← h14, ← h15]; exact StoreAcc2.of_grow hsa hgr, by rw [← h14]; exact hva', hia, hinv2, ⟨rfl, rfl, rfl, rfl⟩⟩ ?_
      · rw [hx]
        exact exprEntryF2_strVal hie (by omega) hmk1 hmk2
      · show m ⊨ _
        have i4 : (BitVec.ofNat 64 x.ids.ne * 4#64).toNat / 4 = x.ids.ne := by
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        have i1 : BitVec.ofNat 64 x.ids.ne + 1#64 = BitVec.ofNat 64 (x.ids.ne + 1) := by
          rw [BitVec.ofNat_add]
        rw [i4, i1] at hm
        rw [hbuf, ← hsp, ← h14, ← h15, ConLecheX86.Prove.F1.PaBVar.grant_pad_call _ _ hdg]
        simp only [IdCells]
        refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
        xsep hm
  all_goals
    xend
    exact ConLecheX86.F2.Prove.Twin.outBI_end' (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      h14 h15 hdf hkept (drop3 hm)

theorem paStrVal_meets_codeT {k : Nat} (hk : XInfixAt code k) (V : Tables2) (lr : BitVec 64) {dg : Nat}
    (hdg : dg + 16 < 2 ^ 64)
    (hin : ∀ x : String, (ConLecheX86.F2.Prove.Store.internStrVC V x).Meets dg
      (Kraken.Labels.label! "st_intern_str"))
    (hmk : (ConLecheX86.F2.Prove.Store.mkStrLitVC V lr).Meets dg (Kraken.Labels.label! "st_mk_strlit")) :
    (paStrValCT V lr).Meets (dg + 16) (Kraken.Labels.label! "pa_strval") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨hok, hvok, hdi, hrg, hinv⟩ := hargs
  obtain ⟨xs, hx⟩ := ConLecheX86.Prove.F1.PaStrVal.regs_strVal hrg
  have hbuf : ConLecheX86.Prove.F1.PaStrVal.buf lr x.r t.noMem =
      ((t.regs.rsi.toBitVec ↦ᵣ ((utf8Bytes xs).map UInt8.toBitVec)) ∗ LitCell t.regs.r14.toBitVec lr) := by
    rw [hx]; rfl
  simp only [paStrValCT, ConLecheX86.F2.Prove.Twin.applyBICT, hbuf] at hmem
  have hacc' : (paStrValCT V lr).acc x t := by
    obtain ⟨a1, a2, a3, a4⟩ := hacc
    refine ⟨a1, a2, a3, ?_⟩
    rw [hx] at a4 ⊢
    exact a4
  exact (cuts V lr dg x xs R ra t).runs_label (fun | .entry => r_entryT hk V lr dg hdg hin hmk x hx R ra t) .entry
    rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, hal,
      ⟨hok, hvok, hdi, by rw [hx] at hrg ⊢; exact hrg, hinv⟩, hacc', hstk⟩ hmem

theorem pa_strval_meetsT {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pa_strval k) (V : Tables2)
    (lr : BitVec 64) {dg : Nat} (hdg : dg + 16 < 2 ^ 64)
    (hin : ∀ x : String, (ConLecheX86.F2.Prove.Store.internStrVC V x).Meets dg
      (Kraken.Labels.label! "st_intern_str"))
    (hmk : (ConLecheX86.F2.Prove.Store.mkStrLitVC V lr).Meets dg (Kraken.Labels.label! "st_mk_strlit")) :
    (paStrValCT V lr).Meets (dg + 16) (Kraken.Labels.label! "pa_strval") :=
  paStrVal_meets_codeT (code_eq_text ▸ hk) V lr hdg hin hmk

end ConLecheX86.F2.Prove.F1.PaStrVal

end
