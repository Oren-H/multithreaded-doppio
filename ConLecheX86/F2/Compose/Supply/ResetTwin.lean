import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Prove.F10.PartTwinC
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F10.ResetIds
import ConLecheX86.Prove.F10.PartTwinC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1 (GiveUpAt)
open ConLecheX86.F2.Prove.F10.ResetIds
open ConLecheX86.Prove.F10.ResetIds (grantPad sat_open3 wpS_open3 mapOK_one mapOK_empty)
open ConLecheX86.Prove.Twin (IdKeep)
namespace ConLecheX86.F2.Compose.Supply.ResetTwin
open_if_ns ConLecheX86.Compose.Supply.ResetTwin
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Supply

/-! ## Two steps of the consequence argument -/

variable [XHost]

/-! ## The twin contract -/

def frResetTC (V : Tables2) : Contract (Args V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
    (V.cells t.regs.r14.toBitVec x.vi ∗ IdCells t.regs.r14.toBitVec x.ids)
  args x _ := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ ConLecheX86.Prove.F10.ResetIds.IdsRoom x.ids
  post x t _ := ∃∗ p : PState, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ids' : IdImg,
    ⌜startMF2 x.st = .ok p ∧ ImgOK p img' ids' ∧ V.ok p.st img' vi' ∧ Grow2 x.img img' ∧ ids'.cap = x.ids.cap ∧
      StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids' ∧
      IdKeep x.ids ids'⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        (V.cells t.regs.r14.toBitVec vi' ∗ IdCells t.regs.r14.toBitVec ids'))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    IdAcc x.ids

theorem exh_outT {V : Tables2} {dg : Nat} {x : Args V} {R : SepProp} {ra : Int64} {t : MachineData} {n : Nat}
    {a : Int64} {s : MachineData}
    (ha : a = Kraken.Labels.label! "cl_exhausted") (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hdf : s.df = false) (hkept : Kept t s) (hm : s.dmem ⊨ anyHeap ∗ R) :
    Runs a s ((cuts dg x R ra t).Tgt ((frResetTC V).Outcome (dg + 16) x R ra t) n) :=
  Runs.done (Or.inl (Or.inr ⟨⟨Or.inr (Or.inr ha), h14, h15, hdf, hkept⟩, hm⟩))

theorem r_entryT {V : Tables2} {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 16 < 2 ^ 64)
    (hna : (mkNAnonVC V).Meets dg (Kraken.Labels.label! "st_mk_nanon"))
    (hlz : (mkLZeroVC V).Meets dg (Kraken.Labels.label! "st_mk_lzero"))
    (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts dg x R ra t).Region ((frResetTC V).Outcome (dg + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hv, hroom⟩, ⟨hsa, hva, hia⟩, hstk⟩ := hpre
  have hS := hsa.state
  have hNm := hia.1
  have hLv := hia.2.1
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hnm : 0 < x.ids.nm.cells.length := by have := hroom.nm; have := hroom.pos; omega
  have hlv : 0 < x.ids.lv.cells.length := by have := hroom.lv; have := hroom.pos; omega
  have hcap1 : 1 ≤ x.ids.cap := hroom.pos
  have hrR : RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk (by omega)
  have hcapl : x.ids.cap ≤ 2 ^ 32 := hroom.le
  rw [frResetC_pre, grantPad _ _ hdg]
  simp only [IdCells]
  rw [← h14, ← h15]
  xrun hk
  xcallHe hna with (⟨x.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
  case hd => omega
  case hmem =>
    simp only [mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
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
  case hargs => exact ⟨hok, hv, trivial⟩
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨ha, -, h14', h15', hdf', hk'⟩ := hends
    repeat (first
      | exact exh_outT ha (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk') hm'
      | replace hm' := any_absorb hm')
  case hret =>
    intro s' _
    simp only [mkVC2]
    refine wpS_open3 (fun st1 img1 vi1 hφ => ?_)
    obtain ⟨hi1, hok1, hv1, hva1, hgr1, -⟩ := hφ
    have hsa1 := StoreAcc2.of_grow hsa hgr1
    xrun hk
    xcallHe hlz with (⟨st1, img1, vi1⟩ : MkArgs2 V) (frame := F2)
    case hd => omega
    case hmem =>
      simp only [mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      have e1 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
      rw [e1]
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
    case hdf => rfl
    case hacc => exact ⟨hsa1, hva1, trivial⟩
    case hstk =>
      show StackAt dg (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by bv_omega]
      exact StackAt.call16 hstk (by omega)
    case hargs => exact ⟨hok1, hv1, trivial⟩
    case hend =>
      intro ra' a' s'' hends hm'
      obtain ⟨ha, -, h14', h15', hdf', hk'⟩ := hends
      repeat (first
        | exact exh_outT ha (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk') hm'
        | replace hm' := any_absorb hm')
    case hret =>
      intro s'' _
      simp only [mkVC2]
      refine wpS_open3 (fun st2 img2 vi2 hφ => ?_)
      obtain ⟨hi2, hok2, hv2, hva2, hgr2, -⟩ := hφ
      xrun hk
      refine exit_end (fun m' hm' => ?_)
      have hwf1 := hok1.wf
      have hi1' : x.st.mkNAnon2 = some (s'.regs.rax.toBitVec.toNat, st1) := hi1
      have hi2' : st1.mkLZero2 = some (s''.regs.rax.toBitVec.toNat, st2) := hi2
      obtain ⟨-, hX1, hN1⟩ := ConLecheX86.Link.mkNAnon2_spec hok.wf hi1'
      obtain ⟨-, hX2, hN2⟩ := ConLecheX86.Link.mkLZero2_spec hwf1 hi2'
      have hl1 := intern_lt (v := .n .anonymous) hok.wf trivial (by decide) hi1'
      have hl2 := intern_lt (v := .l .zero) hwf1 trivial (by decide) hi2'
      have hstart : startMF2 x.st = .ok ⟨st2, #[s'.regs.rax.toBitVec.toNat], #[s''.regs.rax.toBitVec.toNat], #[], #[]⟩ := by
        rw [startMF2]; simp [liftO, hi1', hi2', bind, Except.bind]; rfl
      have himg : ConLecheX86.F2.Prove.F1.Apply.ImgOK ⟨st2, #[s'.regs.rax.toBitVec.toNat], #[s''.regs.rax.toBitVec.toNat], #[], #[]⟩ img2
          { x.ids with nm := ⟨x.ids.nm.base, x.ids.nm.cells.set 0 (BitVec.setWidth 32 s'.regs.rax.toBitVec)⟩,
                       lv := ⟨x.ids.lv.base, x.ids.lv.cells.set 0 (BitVec.setWidth 32 s''.regs.rax.toBitVec)⟩,
                       nn := 1, nl := 1, ne := 0 } := by
        refine ⟨hok2, mapOK_one hroom.nm hroom.pos rfl hl1, mapOK_one hroom.lv hroom.pos rfl hl2,
          mapOK_empty hroom.ex, hroom.le, ?_, ?_, ?_⟩
        · intro g hg
          simp only [List.mem_toArray, List.mem_singleton] at hg
          subst hg
          have hN1' : st1.decodeN s'.regs.rax.toBitVec.toNat = some .anonymous := hN1
          show (st2.decodeN _).isSome = true
          rw [ConLecheX86.Link.decodeN_ext hX2 hN1']; rfl
        · intro g hg
          simp only [List.mem_toArray, List.mem_singleton] at hg
          subst hg
          have hN2' : st2.decodeL s''.regs.rax.toBitVec.toNat = some .zero := hN2
          show (st2.decodeL _).isSome = true
          rw [hN2']; rfl
        · intro g hg
          simp at hg
      have hsa2 := StoreAcc2.of_grow hsa1 hgr2
      refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨hbx, hbp, h12, h13, h14, h15⟩, ?_⟩, hkept, trivial⟩
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8; rw [hsp]; rfl
      · apply sysv_ret_mem (by omega)
        simp only [frResetTC, MachineData.noMem]
        have hva2' : V.acc t.regs.r14.toBitVec vi2 := by rw [← h14]; exact hva2
        rw [h14, h15] at hsa2
        refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
          (Entails.sepExists_right _ (Entails.sepExists_right img2 (Entails.sepExists_right vi2
            (Entails.sepExists_right _ (SepProp.pure_intro
              ⟨hstart, himg, hv2, Grow2.trans hgr1 hgr2, rfl, hsa2, hva2', hia,
                ⟨rfl, rfl, rfl, rfl⟩⟩)))))))) ?_
        rw [← hsp, grantPad _ _ hdg]
        simp only [IdCells]
        rw [← h14, ← h15]
        refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
        xsep hm'

theorem frResetT_meets_code {V : Tables2} {k : Nat} (hk : XInfixAt code k) {dg : Nat} (hdg : dg + 16 < 2 ^ 64)
    (hna : (mkNAnonVC V).Meets dg (Kraken.Labels.label! "st_mk_nanon"))
    (hlz : (mkLZeroVC V).Meets dg (Kraken.Labels.label! "st_mk_lzero")) :
    (frResetTC V).Meets (dg + 16) (Kraken.Labels.label! "fr_reset_ids") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts dg x R ra t).runs_label (fun | .entry => r_entryT hk dg hdg hna hlz x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

theorem fr_reset_ids_meetsT {V : Tables2} {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.fr_reset_ids k)
    {dg : Nat} (hdg : dg + 16 < 2 ^ 64)
    (hna : (mkNAnonVC V).Meets dg (Kraken.Labels.label! "st_mk_nanon"))
    (hlz : (mkLZeroVC V).Meets dg (Kraken.Labels.label! "st_mk_lzero")) :
    (frResetTC V).Meets (dg + 16) (Kraken.Labels.label! "fr_reset_ids") :=
  frResetT_meets_code (code_eq_text ▸ hk) hdg hna hlz

end ConLecheX86.F2.Compose.Supply.ResetTwin
