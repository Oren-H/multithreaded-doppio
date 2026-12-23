import ConLecheX86.F2.Prove.Nat.Make
import ConLecheX86.F2.Prove.Nat.MakeCode
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.Prove.Nat.Make
import X86WP.Loop.Tactic
import X86WP.Rules.Gap.Stack

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Nat.Make

open ConLecheX86 ConLecheX86.Pilot

/-- The handle `mkNatLitC2` returns is at most the placement, so the pad fact at the placement gives it at the
handle. -/
theorem pad_ret_of_place {st st' : Store} {img img' : StoreImg2} {v h : Nat} (hok : StoreImgOK2 st img)
    (hm : st.mkNatLitC2 v = some (h, st')) (hp : Pad02 img img' (placeU img.top (.e (.natLit v)))) :
    Pad02 img img' h := by
  obtain ⟨-, -, hN, hor⟩ := Store.internC2_spec_WF2 (v := .e (.natLit v)) hok.wf2 trivial hm
  intro hlt
  apply hp
  rcases hor with he | he
  · exfalso
    unfold Store.node? at hN
    rw [he] at hN
    obtain ⟨ent, hent, -⟩ := Option.map_eq_some_iff.mp hN
    have h1 : h + ent.node.units ≤ st.top := Nat.le_trans (hok.wf2.span h ent hent).2 (Nat.le_refl _)
    have h2 := Node.units_pos ent.node
    rw [hok.top] at hlt
    omega
  · rw [he, ← hok.top] at hlt
    exact hlt

theorem made_ret_of_place {st : Store} {img : StoreImg2} {g : GenImg} {fw : List Nat} {v : Nat}
    {t s : MachineData} (hok : StoreImgOK2 st img) :
    GenMadePost2 (st.mkNatLitC2 v) img g fw (placeU img.top (.e (.natLit v))) t s ⊢
      GenMadePost2 (st.mkNatLitC2 v) img g fw s.regs.rax.toBitVec.toNat t s := by
  unfold GenMadePost2
  refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => Entails.sepExists_elim fun g' => ?_
  refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right g' ?_))
  exact Entails.pure_left fun ⟨hm, h1, h2, h3, h4, h5, h6, h7, hp⟩ =>
    SepProp.pure_intro ⟨hm, h1, h2, h3, h4, h5, h6, h7, pad_ret_of_place hok hm hp⟩

/-- **The pad of the `k ≥ 2` arm**: `mkBigNatC`'s post (pad at the placement, value `limbVal`) gives `makeC`'s (pad
at `litPad`, value `natOfWords`). -/
theorem made_pad {st : Store} {img : StoreImg2} {g : GenImg} {ls : List (BitVec 64)} {t s : MachineData}
    (hok : StoreImgOK2 st img) :
    GenMadePost2 (st.mkNatLitC2 (limbVal ls)) img g [2] (placeU img.top (.e (.natLit (limbVal ls)))) t s ⊢
      GenMadePost2 (st.mkNatLitC2 (natOfWords ls)) img g [2]
        (ConLecheX86.F2.Prove.Nat.Node.litPad img (natOfWords ls) s) t s := by
  rw [ConLecheX86.Prove.Nat.Make.limbVal_eq]
  unfold ConLecheX86.F2.Prove.Nat.Node.litPad
  split
  · exact made_ret_of_place hok
  · exact SepProp.entails_refl _

theorem litPad_lt {img : StoreImg2} {v : Nat} {s : MachineData} (hv : v < 2 ^ 64) :
    ConLecheX86.F2.Prove.Nat.Node.litPad img v s = s.regs.rax.toBitVec.toNat := by
  simp only [ConLecheX86.F2.Prove.Nat.Node.litPad, hv, ↓reduceIte]

theorem litPad_zero (img : StoreImg2) (s : MachineData) :
    ConLecheX86.F2.Prove.Nat.Node.litPad img 0 s = s.regs.rax.toBitVec.toNat :=
  litPad_lt (by decide)

theorem litPad_word (img : StoreImg2) (w : BitVec 64) (s : MachineData) :
    ConLecheX86.F2.Prove.Nat.Node.litPad img w.toNat s = s.regs.rax.toBitVec.toNat :=
  litPad_lt w.isLt

variable [XHost]

inductive Cut | entry

def cuts (dg : Nat) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "nat_make"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ makeC.args x s ∧ makeC.acc x s ∧
        X86WP.WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 24) ∧ s.regs.rdi = t.regs.rdi
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ (makeC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.Prove.Nat.Make.code k) (dg : Nat) (hdg : dg + 16 < 2 ^ 64)
    (hnl : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit"))
    (hbn : ConLecheX86.F2.Prove.Store.MkBigNat.mkBigNatC.Meets dg (Kraken.Labels.label! "st_mk_bignat"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts dg x R ra t).Region (makeC.Outcome (dg + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hlr, hsi⟩, ⟨hsa, hga, hrd⟩, hW, hdi⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [makeC, MachineData.noMem]
  rw [← hdi, ← h14, ← h15, ConLecheX86.Prove.Nat.Make.grant_pad_call _ _ hdg]
  xrun hk
  ·
    xcallH hbn with (⟨x.st, x.img, x.g, x.ls, x.lr⟩ : ConLecheX86.F2.Prove.Store.MkBigNat.Args)
    case hd => omega
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.MkBigNat.mkBigNatC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      xnormt
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
    case hdf => exact hdf
    case hargs => exact ⟨hok, hlr, hsi⟩
    case hacc => exact ⟨hsa, hga, hrd⟩
    case hstk => exact ConLecheX86.Prove.Nat.Make.stk_call hW
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends.1 h14 h15 hkept,
        SepProp.Satisfies.mono (by repeat (first | exact ConLecheX86.Prove.Nat.Make.any_base |
          refine ConLecheX86.Prove.Nat.Make.any_step ?_)) hm'⟩))
    case hret =>
      intro s1 _
      xrun hk
      xend
      refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨hbx, hbp, h12, h13, h14, h15⟩, ?_⟩, hkept, trivial⟩
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]
      · apply sysv_ret_mem (by omega)
        rw [← hsp, ConLecheX86.Prove.Nat.Make.grant_pad_call _ _ hdg]
        refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
        refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left
          (sepConj_mono_left (made_pad hok.1)))))) ?_
        simp only [ConLecheX86.F2.Prove.Store.MkBigNat.mkBigNatC, GenMadePost2, callEntry, MachineData.noMem,
          Reg64s.get64, Reg64s.set64] at hm ⊢
        rw [h14, h15, hdi] at hm
        xsep hm
  ·
    have h0 : s.regs.rsi.toBitVec = 0#64 := by assumption
    have hl0 : x.ls = [] := List.eq_nil_of_length_eq_zero (by rw [← hsi, h0]; rfl)
    xcallH hnl with (⟨x.st, x.img, x.g, 0, x.lr⟩ : ConLecheX86.F2.Prove.Store.MkNatLit.Args)
    case hd => omega
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      xnormt
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
    case hdf => exact hdf
    case hargs => exact ⟨hok, hlr, rfl⟩
    case hacc => exact ⟨hsa, hga⟩
    case hstk => exact ConLecheX86.Prove.Nat.Make.stk_call hW
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends.1 h14 h15 hkept,
        SepProp.Satisfies.mono (by repeat (first | exact ConLecheX86.Prove.Nat.Make.any_base |
          refine ConLecheX86.Prove.Nat.Make.any_step ?_)) hm'⟩))
    case hret =>
      intro s1 _
      xrun hk
      xend
      refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨hbx, hbp, h12, h13, h14, h15⟩, ?_⟩, hkept, trivial⟩
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]
      · apply sysv_ret_mem (by omega)
        rw [← hsp, ConLecheX86.Prove.Nat.Make.grant_pad_call _ _ hdg]
        refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
        simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, GenMadePost2, callEntry, MachineData.noMem,
          Reg64s.get64, Reg64s.set64, hl0, natOfWords_nil, litPad_zero] at hm ⊢
        rw [h14, h15, hdi] at hm
        xsep hm
  ·
    have h1 : s.regs.rsi.toBitVec = 1#64 := by assumption
    have hl1 : x.ls.length = 1 := by rw [← hsi, h1]; rfl
    obtain ⟨w, hw⟩ : ∃ w, x.ls = [w] := by
      cases hls : x.ls with
      | nil => simp [hls] at hl1
      | cons w ws =>
        cases ws with
        | nil => exact ⟨w, rfl⟩
        | cons _ _ => simp [hls] at hl1
    have hrd8 : RdOK s.regs.rdi.toBitVec 8 := by
      have h := hrd; rw [hl1] at h; exact h
    rw [hw, pointsToWords64RO_cons, pointsToWords64RO_nil]
    xrun hk
    xcallH hnl with (⟨x.st, x.img, x.g, w.toNat, x.lr⟩ : ConLecheX86.F2.Prove.Store.MkNatLit.Args)
    case hd => omega
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      xnormt
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
    case hdf => exact hdf
    case hargs => exact ⟨hok, hlr, rfl⟩
    case hacc => exact ⟨hsa, hga⟩
    case hstk => exact ConLecheX86.Prove.Nat.Make.stk_call hW
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends.1 h14 h15 hkept,
        SepProp.Satisfies.mono (by repeat (first | exact ConLecheX86.Prove.Nat.Make.any_base |
          refine ConLecheX86.Prove.Nat.Make.any_step ?_)) hm'⟩))
    case hret =>
      intro s1 _
      xrun hk
      xend
      refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨hbx, hbp, h12, h13, h14, h15⟩, ?_⟩, hkept, trivial⟩
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]
      · apply sysv_ret_mem (by omega)
        rw [← hsp, ConLecheX86.Prove.Nat.Make.grant_pad_call _ _ hdg]
        refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
        simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, GenMadePost2, callEntry, MachineData.noMem,
          Reg64s.get64, Reg64s.set64, hw, natOfWords, Nat.mul_zero, Nat.add_zero, litPad_word,
          pointsToWords64RO_cons, pointsToWords64RO_nil] at hm ⊢
        rw [h14, h15, hdi] at hm
        xsep hm

theorem make_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.Prove.Nat.Make.code k) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64)
    (hnl : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit"))
    (hbn : ConLecheX86.F2.Prove.Store.MkBigNat.mkBigNatC.Meets dg (Kraken.Labels.label! "st_mk_bignat")) :
    makeC.Meets (dg + 16) (Kraken.Labels.label! "nat_make") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts dg x R ra t).runs_label (fun | .entry => r_entry hk dg hdg hnl hbn x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk.2, rfl⟩ hmem

theorem nat_make_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_make k) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64)
    (hnl : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dg (Kraken.Labels.label! "st_mk_natlit"))
    (hbn : ConLecheX86.F2.Prove.Store.MkBigNat.mkBigNatC.Meets dg (Kraken.Labels.label! "st_mk_bignat")) :
    makeC.Meets (dg + 16) (Kraken.Labels.label! "nat_make") :=
  make_meets_code (code_eq_text_f2 ▸ hk) dg hdg hnl hbn

end ConLecheX86.F2.Prove.Nat.Make
