import ConLecheX86.F2.Prove.Nat.BigCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Nat.Big

open ConLecheX86 ConLecheX86.Prove.Nat ConLecheX86.F2.Prove.Nat.Node
open ConLecheX86.Prove.Nat.Node (maxNat opIdx opValue LimbCells BoolCells)
open ConLecheX86.Pilot (AddResult natAddC)
open ConLecheX86.Prove.Nat.Big (Fr FrameOK arena_split peel ite_cases refused_of_size ordCode_lt3
  ordCode_one ordCode_le1 frame_of_entry opIdx_lt opIdx_inj ult2_false ult2_true beq0_false eq0_toNat shr_big
  ult_false_le size_words shl_ok setw_ne6 ex3_intro lsp_split addr8 pow_ok shr_lt wpS_pure0 size_le noRO_out)
open ConLecheX86.Prove.Exit
open ConLecheX86.F2.Prove.Store.BigPlace (limb0)

set_option linter.unusedSectionVars false

variable [XHost]

theorem r_make {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 48 < 2 ^ 64)
    (hmake : ConLecheX86.F2.Prove.Nat.Make.makeC.Meets dg (Kraken.Labels.label! "nat_make")) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (v : Nat) (lsp' : List (BitVec 64)) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) (.make v lsp') := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hargs, hacc, hW, href, hmz, hres⟩ := hpre
  obtain ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩ := id hargs
  obtain ⟨hsa, hga, hwL⟩ := id hacc
  obtain ⟨hW, hG⟩ := hW
  obtain ⟨hlen', j, hdi, hjr, hval, hcan⟩ := hres
  xrun hk
  simp only [TailCells, LimbCells]
  rw [arena_split x.L lsp' j s.regs.rsi.toBitVec.toNat (by lia)]
  xcallH (makeOwn_meets hmake) with
    (⟨x.st, x.img, x.g, (lsp'.drop j).take s.regs.rsi.toBitVec.toNat, x.lr⟩ : ConLecheX86.F2.Prove.Nat.Make.Args)
  case hd => lia
  case hmem =>
    simp only [makeOwnC, lendC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hdi]
    xnormt
    xent
  case hal => ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    refine ⟨⟨hok, hgen, hpay⟩, hlr, ?_⟩
    show s.regs.rsi.toBitVec.toNat = ((lsp'.drop j).take s.regs.rsi.toBitVec.toNat).length
    rw [ConLecheX86.Prove.Nat.Big.slice_len (by lia)]
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
      SepProp.Satisfies.mono (by repeat (first | exact Make.any_base | refine Make.any_step ?_)) hm'⟩))
  case hacc =>
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨by rw [h14, h15]; exact hsa, hga, ?_⟩
    rw [hdi]
    refine X86WP.RdOK.within_wr hwL ?_
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, ConLecheX86.Prove.Nat.Big.slice_len (by lia)]
    lia
  case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
  case hret =>
    intro s1 _
    simp only [makeOwnC, lendC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xrun hk
    xend
    refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨rfl, rfl, rfl, rfl, h14, h15⟩, ?_⟩, hkept, trivial⟩
    · rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · apply sysv_ret_mem (by lia)
      rw [show dg + 48 = dg + 40 + 8 by lia, peel _ (dg + 40) (by lia),
        show dg + 40 = dg + 32 + 8 by lia, peel _ (dg + 32) (by lia),
        show dg + 32 = dg + 24 + 8 by lia, peel _ (dg + 24) (by lia),
        show dg + 24 = dg + 16 + 8 by lia, peel _ (dg + 16) (by lia),
        show dg + 16 = dg + 8 + 8 by lia, peel _ (dg + 8) (by lia), peel _ dg (by lia), hsp]
      refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left (post_made (o := lsp') href (.inl hmz) (by lia) rfl)))) ?_
      simp only [LimbCells, binopC, MachineData.noMem]
      rw [arena_split x.L lsp' j s.regs.rsi.toBitVec.toNat (by lia)]
      simp only [GenMadePost2, MachineData.noMem, hval, frameTop, BoolCells, litPad] at hm ⊢
      rw [hdi, h14, h15] at hm
      xnormt
      xsep hm

/-- `nat_big__make_l`, the result in the limb space: on to `make` with the slice from `L` on. -/
theorem r_makeL_limb {k : Nat} (hk : XInfixAt code k) (dg : Nat) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (v : Nat) (o' : List (BitVec 64)) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) (.makeL false v o') := by
  xenter hk
  obtain ⟨hfr, hargs, hacc, hW, href, hmz, hroom, h12, hlo, hr, hv, hcan⟩ := hpre
  xrun hk
  xcut (.make v o')
  · refine ⟨hfr, hargs, hacc, hW, href, hmz, hlo, 0, ?_, ?_, ?_, ?_⟩
    · show s.regs.r12.toBitVec = _
      rw [h12]; simp [outPtr]
    · show 0 + s.regs.rax.toBitVec.toNat ≤ _
      lia
    · simpa using hv
    · simpa using hcan
  · simp only [CutMem, TailCells] at hm ⊢
    rw [op_limb _ _ x hlo] at hm
    exact hm

/-- `nat_big__make_l`, the result in the arena: on to `makeP`. -/
theorem r_makeL_place {k : Nat} (hk : XInfixAt code k) (dg : Nat) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (v : Nat) (o' : List (BitVec 64)) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) (.makeL true v o') := by
  xenter hk
  obtain ⟨hfr, hargs, hacc, hW, href, hmz, hroom, h12, hres⟩ := hpre
  xrun hk
  xcut (.makeP v o')
  · exact ⟨hfr, hargs, hacc, hW, href, hmz, hroom, h12, hres⟩
  · exact hm

/-- `nat_big__make`, the result in the arena: `nat_make` with the limbs in their place (`Make.makePlacedC`). The store it sees is the
one with the kernel's words above the top (`BigPlace.imgs_us`), and its post over that image is the post over the image of the call
(`BigPlace.post_us`). -/
theorem r_makeP {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 48 < 2 ^ 64)
    (hmakeP : ConLecheX86.F2.Prove.Nat.Make.makePlacedC.Meets dg (Kraken.Labels.label! "nat_make")) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (v : Nat) (o' : List (BitVec 64)) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) (.makeP v o') := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hargs, hacc, hW, href, hmz, hroom, hdi, hlo, hr, hval, hcan⟩ := hpre
  obtain ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩ := id hargs
  obtain ⟨hsa, hga, hwL⟩ := id hacc
  obtain ⟨hW, hG⟩ := hW
  have hfit : limb0 x.img + 2 * o'.length ≤ x.img.us.length := by rw [hlo]; exact hroom rfl
  have hlen := View.putUs_length hfit
  have hag : ∀ j, j < x.img.top → (View.putUs x.img.us (limb0 x.img) o').getD j 0 = x.img.us.getD j 0 :=
    fun j hj => View.putUs_old hfit (by unfold limb0; lia)
  have himgs := ConLecheX86.F2.Prove.Store.BigPlace.imgs_us hargs.1 hlen hag
  have hlim : x.img.limit = x.img.us.length := by rw [hok.limit, hok.arena.len]
  rw [op_placed s.regs.r15.toBitVec s.regs.r14.toBitVec x hroom hlo]
  xrun hk
  xcallH hmakeP with
    (⟨x.st, { x.img with us := View.putUs x.img.us (limb0 x.img) o' }, x.g, o'.take s.regs.rsi.toBitVec.toNat, x.lr⟩ : ConLecheX86.F2.Prove.Nat.Make.Args)
  case hd => lia
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Nat.Make.makePlacedC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xnormt
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨himgs, hlr, ?_, ?_⟩
    · show s.regs.rsi.toBitVec.toNat = (o'.take s.regs.rsi.toBitVec.toNat).length
      rw [List.length_take_of_le (by lia)]
    · refine View.inPlace_put ?_ hlim hfit (by lia)
      show s.regs.rdi.toBitVec = s.regs.r15.toBitVec + _
      rw [hdi, h15, View.unit_addr]; rfl
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
      SepProp.Satisfies.mono (by repeat (first | exact Make.any_base | refine Make.any_step ?_)) hm'⟩))
  case hacc =>
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨?_, hga⟩
    rw [h14, h15]
    exact hsa.of_geom hlen ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
  case hret =>
    intro s1 _
    simp only [ConLecheX86.F2.Prove.Nat.Make.makePlacedC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xrun hk
    xend
    refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨rfl, rfl, rfl, rfl, h14, h15⟩, ?_⟩, hkept, trivial⟩
    · rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · apply sysv_ret_mem (by lia)
      rw [show dg + 48 = dg + 40 + 8 by lia, peel _ (dg + 40) (by lia),
        show dg + 40 = dg + 32 + 8 by lia, peel _ (dg + 32) (by lia),
        show dg + 32 = dg + 24 + 8 by lia, peel _ (dg + 24) (by lia),
        show dg + 24 = dg + 16 + 8 by lia, peel _ (dg + 16) (by lia),
        show dg + 16 = dg + 8 + 8 by lia, peel _ (dg + 8) (by lia), peel _ dg (by lia), hsp]
      refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left (post_made (o := x.lsp) href (.inl hmz) rfl rfl)))) ?_
      refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left (sepConj_mono_left
        (ConLecheX86.F2.Prove.Store.BigPlace.post_us hlen hag)))))) ?_
      simp only [GenMadePost2, MachineData.noMem, hval, frameTop, BoolCells, LimbCells, litPad] at hm ⊢
      rw [h14, h15] at hm
      xnormt
      xsep hm

theorem r_lit {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 48 < 2 ^ 64)
    (hnl : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit")) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (one : Bool) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) (.lit one) := by
  cases one
  · xenter hk
    obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hargs, hacc, hW, href⟩ := hpre
    obtain ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩ := id hargs
    obtain ⟨hsa, hga, hwL⟩ := id hacc
    obtain ⟨hW, hG⟩ := id hW
    simp only [↓reduceIte, Bool.false_eq_true] at href
    xrun hk
    xcallH hnl with (⟨x.st, x.img, x.g, 0, x.lr⟩ : ConLecheX86.F2.Prove.Store.MkNatLit.Args)
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, NodeCells]
      xnormt
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨⟨hok, hgen, hpay⟩, hlr, ?_⟩
      simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rfl
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends.1 h14 h15 hkept,
        SepProp.Satisfies.mono (by repeat (first | exact Make.any_base | refine Make.any_step ?_)) hm'⟩))
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨by rw [h14, h15]; exact hsa, hga⟩
    case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
    case hret =>
      intro s1 _
      simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xrun hk
      xend
      refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨rfl, rfl, rfl, rfl, h14, h15⟩, ?_⟩, hkept, trivial⟩
      · rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · apply sysv_ret_mem (by lia)
        rw [show dg + 48 = dg + 40 + 8 by lia, peel _ (dg + 40) (by lia),
          show dg + 40 = dg + 32 + 8 by lia, peel _ (dg + 32) (by lia),
          show dg + 32 = dg + 24 + 8 by lia, peel _ (dg + 24) (by lia),
          show dg + 24 = dg + 16 + 8 by lia, peel _ (dg + 16) (by lia),
          show dg + 16 = dg + 8 + 8 by lia, peel _ (dg + 8) (by lia), peel _ dg (by lia), hsp]
        refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_left (post_made (o := x.lsp) href (.inr (by decide)) rfl (litPad_small (by decide)))))) ?_
        simp only [GenMadePost2, MachineData.noMem, frameTop, BoolCells, LimbCells] at hm ⊢
        rw [h14, h15] at hm
        xnormt
        xsep hm
  · xenter hk
    obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hargs, hacc, hW, href⟩ := hpre
    obtain ⟨⟨hok, hgen, hpay⟩, hlr, hbools, hn1, hn2, hl53⟩ := id hargs
    obtain ⟨hsa, hga, hwL⟩ := id hacc
    obtain ⟨hW, hG⟩ := id hW
    simp only [↓reduceIte, Bool.false_eq_true] at href
    xrun hk
    xcallH hnl with (⟨x.st, x.img, x.g, 1, x.lr⟩ : ConLecheX86.F2.Prove.Store.MkNatLit.Args)
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, NodeCells]
      xnormt
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨⟨hok, hgen, hpay⟩, hlr, ?_⟩
      simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rfl
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends.1 h14 h15 hkept,
        SepProp.Satisfies.mono (by repeat (first | exact Make.any_base | refine Make.any_step ?_)) hm'⟩))
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨by rw [h14, h15]; exact hsa, hga⟩
    case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
    case hret =>
      intro s1 _
      simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xrun hk
      xend
      refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨rfl, rfl, rfl, rfl, h14, h15⟩, ?_⟩, hkept, trivial⟩
      · rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · apply sysv_ret_mem (by lia)
        rw [show dg + 48 = dg + 40 + 8 by lia, peel _ (dg + 40) (by lia),
          show dg + 40 = dg + 32 + 8 by lia, peel _ (dg + 32) (by lia),
          show dg + 32 = dg + 24 + 8 by lia, peel _ (dg + 24) (by lia),
          show dg + 24 = dg + 16 + 8 by lia, peel _ (dg + 16) (by lia),
          show dg + 16 = dg + 8 + 8 by lia, peel _ (dg + 8) (by lia), peel _ dg (by lia), hsp]
        refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_left (post_made (o := x.lsp) href (.inr (by decide)) rfl (litPad_small (by decide)))))) ?_
        simp only [GenMadePost2, MachineData.noMem, frameTop, BoolCells, LimbCells] at hm ⊢
        rw [h14, h15] at hm
        xnormt
        xsep hm

theorem r_bool {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 48 < 2 ^ 64) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (b : Bool) :
    (cuts dg x R ra t).Region (binopC.Outcome (dg + 48) x R ra t) (.bool b) := by
  cases b
  all_goals
    xenter hk
    obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept⟩, hargs, hacc, hW, href, hval⟩ := hpre
    obtain ⟨hsa, hga, hwL⟩ := id hacc
    obtain ⟨hW, hG⟩ := id hW
    have hS : X86WP.WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
    simp only [CutMem, NodeCells, BoolCells, frameTop]
    xrun hk
    xend
    refine Or.inl ⟨rfl, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, h14, h15⟩, ?_⟩, hkept, trivial⟩
    · rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · apply sysv_ret_mem (by lia)
      rw [show dg + 48 = dg + 40 + 8 by lia, peel _ (dg + 40) (by lia),
        show dg + 40 = dg + 32 + 8 by lia, peel _ (dg + 32) (by lia),
        show dg + 32 = dg + 24 + 8 by lia, peel _ (dg + 24) (by lia),
        show dg + 24 = dg + 16 + 8 by lia, peel _ (dg + 16) (by lia),
        show dg + 16 = dg + 8 + 8 by lia, peel _ (dg + 8) (by lia), peel _ dg (by lia), hsp]
      refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left (post_bool href hval (by simp))))) ?_
      simp only [MachineData.noMem, frameTop, BoolCells, LimbCells, CutMem, NodeCells] at hm ⊢
      rw [h14, h15] at hm
      xnormt
      xsep hm

end ConLecheX86.F2.Prove.Nat.Big
