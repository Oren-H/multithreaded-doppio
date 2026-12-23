import ConLecheX86.Prove.F9.PinCrecOk
import ConLecheX86.Prove.F9.PinsB.Forms
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86Text.F2
import ConLecheX86.Prove.F9.PinCrecV
import ConLecheX86.F2.Prove.F9.PinCrecSpec
import ConLecheX86.F2.Prove.F9.PinsB.Forms
import ConLecheX86.F2.Prove.F9.PinCvOk
import ConLecheX86.F2.Prove.F9.PinCrecOk

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env hiding FindArgs FindPre envFindC envFindTableC envFindProjC
open ConLecheX86.F2.Prove.Env (FindArgs FindPre envFindC envFindTableC envFindProjC)
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.F9.PinsB hiding PArgs PCells PRep PAcc PSig CArgs cvSig pC find_rax
open ConLecheX86.F2.Prove.F9.PinsB (PArgs PCells PRep PAcc PSig CArgs cvSig pC find_rax)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.PinCrec hiding sig pinCrecC crec_where
open ConLecheX86.F2.Prove.F9.PinCrec (sig pinCrecC crec_where)
open ConLecheX86.Prove.F9.PinsB.CrecV hiding sigV pinCrecVC meets_pinCrecC
open ConLecheX86.F2.Prove.F9.PinsB.CrecV (sigV pinCrecVC meets_pinCrecC)

namespace ConLecheX86.F2.Prove.F9.PinCrecV
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9
open ConLecheX86.Prove.F9.PinCrecV (toA crecModelV_eq pin_boundV CutV)

section Region
variable [XHost]

/-- **A return** of `pin_crec_ok` (rax 0 or 1 = the model's answer), the frame given back. -/
theorem crec_retV {x : CArgs CrecVA} {R : SepProp} {ra : Int64} {t st : MachineData} {f' : Nat}
    (hf : f' ≤ x.x.f) (hlo : x.x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = if crecModelV x.x.st x.x.V x.a then 1#64 else 0#64)
    {v1 v2 v3 : BitVec 64}
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((((t.regs.rsp.toBitVec - 24#64) ↦₆₄ v1) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ v2) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ v3) ∗
      memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
      memRegion x.x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.x.lo.toNat)) ∗ PCells x.x f' ∗ R)) :
    pinCrecVC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨_, rfl, hres⟩⟩
  apply sysv_ret_mem (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 0 = t.regs.rsp.toBitVec by simp, memRegion_zero, emp_sepConj]
  simp only [pinCrecVC, pC, sigV, MachineData.noMem]
  have hm2 : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      ((PCells x.x f' ∗ emp ∗ memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat)) ∗ R) := by
    have h3 := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (frame_close _ _ hlo v1 v2 v3))) hm
    simp only [PCells] at h3 ⊢
    xsep h3
  refine Satisfies.mono ?_ hm2
  refine sepConj_mono_right (sepConj_mono_left ?_)
  refine entails_trans ?_ (sepExists_intro f')
  exact pure_intro hf

/-- The frame handed to `pin_cv_ok` at the tail jump. -/
def jFrameV (x : CArgs CrecVA) (R : SepProp) (r : BitVec 64) (Rest : SepProp) (f1 : Nat) (v1 v2 v3 : BitVec 64) :
    SepProp :=
  (StoreCells2 x.x.B x.x.S x.x.img ∗ Rest ∗ FuelCell x.x.S f1 ∗ LimitCell x.x.S x.x.lim) ∗
    (((r - 24#64) ↦₆₄ v1) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 8#64) ↦₆₄ v3) ∗ memRegion (r - 32#64) 8 ∗
      memRegion x.x.lo ((r - 32#64).toNat - x.x.lo.toNat)) ∗ R

/-- `pin_cv_ok`'s cells and the frame are `pin_crec_ok`'s post and the caller's frame. -/
theorem reasmV {x : CArgs CrecVA} {R : SepProp} {t : MachineData} {base : BitVec 64} {ws : List (BitVec 64)}
    {Rest : SepProp} {f1 : Nat} {v1 v2 v3 : BitVec 64} (hf1 : f1 ≤ x.x.f)
    (hlo : x.x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hEC : EnvCells x.x.S x.x.e = (base ↦₆₄* ws) ∗ Rest) :
    (X86WP.Heap.pointsToWords32 (x.x.S + 8192#64) x.x.hs ∗ (base ↦₆₄* ws)) ∗ jFrameV x R t.regs.rsp.toBitVec Rest f1 v1 v2 v3 ⊢
      pinCrecVC.post x t.noMem t.noMem ∗ R := by
  simp only [jFrameV]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (frame_close _ _ hlo v1 v2 v3)))) ?_
  simp only [pinCrecVC, pC, sigV, MachineData.noMem]
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro f1))
  refine entails_trans ?_ (sepConj_mono_left (pure_intro hf1))
  simp only [PCells, HCells]
  rw [hEC]
  xent

/-! ## The region -/

def cutsV (x : CArgs CrecVA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts CutV where
  lab | .entry => "pin_crec_ok"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ pinCrecVC.args x s ∧ pinCrecVC.acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (pinCrecVC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

/-- The contract's `pre`, unfolded. -/
theorem crec_preV (x : CArgs CrecVA) (t : MachineData) :
    pinCrecVC.pre x t = (StoreCells2 x.x.B x.x.S x.x.img ∗ EnvCells x.x.S x.x.e ∗ FuelCell x.x.S x.x.f ∗
      LimitCell x.x.S x.x.lim ∗ X86WP.Heap.pointsToWords32 (x.x.S + 8192#64) x.x.hs) ∗ emp ∗
      memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat) := rfl

/-- **The tail jump to `pin_cv_ok`** on the found CREC (name, its list at `base + 8 p`, type) against the pin record:
`pin_cv_ok`'s contract, its answer turned into the model's by `pinCv_model`, and its cells given back. -/
theorem crec_jmpV (hV : PinCv.pinCvC.Meets 0 (Kraken.Labels.label! "pin_cv_ok"))
    {x : CArgs CrecVA} {R : SepProp} {ra : Int64} {t : MachineData} {c : CInfoH} {v : ConstantVal}
    {base : BitVec 64} {ws : List (BitVec 64)} {lim o : Nat} {Rest : SepProp} {f1 : Nat} {v1 v2 v3 : BitVec 64}
    (sj : MachineData)
    (hrsp : sj.regs.rsp = t.regs.rsp) (hdf : sj.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t sj)
    (hkept : Kept t sj) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hlo : x.x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat) (hsa : StackArea x.x.lo t.regs.rsp.toBitVec)
    (hcx : sj.regs.rcx.toBitVec = (x.x.S + 8192#64) + BitVec.ofNat 64 (4 * x.a.b))
    (hsi : sj.regs.rsi.toBitVec = base + BitVec.ofNat 64 (8 * fld (ws.getD (o + 1) 0#64) 32 32))
    (hdi : sj.regs.rdi.toBitVec = BitVec.ofNat 64 c.cv.name)
    (hdx : sj.regs.rdx.toBitVec = BitVec.ofNat 64 c.cv.type)
    (hcrec : CRecOK ws lim o c) (hlim : lim ≤ ws.length)
    (hEC : EnvCells x.x.S x.x.e = (base ↦₆₄* ws) ∗ Rest) (hwrB : WrOK base (8 * ws.length))
    (hrep : PRep x.x) (hhacc : RdOK (x.x.S + 8192#64) (4 * x.x.hs.length))
    (hrec : cvG gH x.a.b = some x.a.pin) (hf1 : f1 ≤ x.x.f)
    (hcv : x.x.st.decCV c.cv = some v)
    (hdec : crecModelV x.x.st x.x.V x.a = matchesPinH x.x.st c.cv x.a.pin)
    (hm : sj.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((X86WP.Heap.pointsToWords32 (x.x.S + 8192#64) x.x.hs ∗ (base ↦₆₄* ws)) ∗
        jFrameV x R t.regs.rsp.toBitVec Rest f1 v1 v2 v3)) :
    X86WP.Runs (Kraken.Labels.label! "pin_cv_ok") sj ((cutsV x R ra t).Tgt (pinCrecVC.Outcome 0 x R ra t) 0) := by
  have hlist := hcrec.2.2.1
  obtain ⟨hc0', hci', hclen'⟩ := PinCv.listAt_halves hlist hlim
  have hc0 : PinCv.cnt ⟨x.x.S + 8192#64, x.x.hs, x.a.b, base, ws, fld (ws.getD (o + 1) 0#64) 32 32⟩ =
      c.cv.lps.length := hc0'
  have hci : ∀ i (hi : i < c.cv.lps.length),
      ((halves ws).getD (2 * fld (ws.getD (o + 1) 0#64) 32 32 + 1 + i) 0#32).toNat = c.cv.lps[i] := hci'
  have hclen : 2 * fld (ws.getD (o + 1) 0#64) 32 32 + 1 +
      PinCv.cnt ⟨x.x.S + 8192#64, x.x.hs, x.a.b, base, ws, fld (ws.getD (o + 1) 0#64) 32 32⟩ ≤
      (halves ws).length := by rw [hc0]; exact hclen'
  have hpr := PinsOK.cvAt hrep.pins hrec
  have hkb := pin_boundV hrep.pins hrec
  have hn32 : c.cv.name < 2 ^ 32 := by rw [← hcrec.2.1]; exact Nat.mod_lt _ (by decide)
  have ht32 : c.cv.type < 2 ^ 32 := by rw [← hcrec.2.2.2.1]; exact Nat.mod_lt _ (by decide)
  have hstk : StackOK 0 sj := by
    show StackAt 0 sj.regs.rsp.toBitVec
    rw [hrsp]; exact hsa.guard (by omega)
  refine hV.use (x := ⟨x.x.S + 8192#64, x.x.hs, x.a.b, base, ws, fld (ws.getD (o + 1) 0#64) 32 32⟩)
    (R := jFrameV x R t.regs.rsp.toBitVec Rest f1 v1 v2 v3) (ra := ra)
    (PinCv.call0 (by rw [hrsp]; exact hal) hdf (by rw [hrsp]; exact hm)) ?_ ?_ hstk ?_
  · refine ⟨hcx, hsi, hkb, ?_⟩
    rw [halves_length] at hclen; exact hclen
  · exact ⟨hhacc, RdOK.of_wr hwrB⟩
  · intro st ho
    apply Eventually.done
    refine Or.inl ?_
    rcases ho with ⟨hpc, ⟨hrsp1, hdf1, hsv1, hm1'⟩, hkp1, hres1⟩ | ⟨he, -⟩
    · refine Or.inl ⟨hpc, ⟨?_, hdf1, ?_, ?_⟩, ?_, ?_⟩
      · rw [hrsp1]; show sj.regs.rsp.toBitVec + 8 = _; rw [hrsp]
      · exact ⟨hsv1.1.trans hsaved.1, hsv1.2.1.trans hsaved.2.1, hsv1.2.2.1.trans hsaved.2.2.1,
          hsv1.2.2.2.1.trans hsaved.2.2.2.1, hsv1.2.2.2.2.1.trans hsaved.2.2.2.2.1,
          hsv1.2.2.2.2.2.trans hsaved.2.2.2.2.2⟩
      · rw [← hrsp]
        refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
          (fun _ h' => SepProp.Satisfies.mono (reasmV hf1 hlo hEC) h') h) hm1'
      · exact ⟨hkp1.1.trans hkept.1, hkp1.2.1.trans hkept.2.1, hkp1.2.2.1.trans hkept.2.2.1,
          hkp1.2.2.2.trans hkept.2.2.2⟩
      · refine ⟨_, rfl, ?_⟩
        show st.data.regs.rax.toBitVec = _
        rw [hres1.1, hdec]
        exact PinCv.pinCv_model (t := sj.noMem) hrep.img.wf hcv hpr hkb hdi hn32 hdx ht32 hc0 hci hclen
    · exact he.elim

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem r_entryV {k : Nat} (hk : XInfixAt PinCv.codeC k) (hF : envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hV : PinCv.pinCvC.Meets 0 (Kraken.Labels.label! "pin_cv_ok"))
    (x : CArgs CrecVA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsV x R ra t).Region (pinCrecVC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hdN, hsi, hrec, hdx, hcx, hP32, hF32⟩, hrep, hneed⟩,
    ⟨⟨hsacc, heacc, hhacc⟩, -, hsa⟩⟩ := hpre
  simp only [pinCrecVC, pC, sigV, MachineData.noMem] at hneed hdi hsi hdx hcx
  rw [crec_preV]
  rw [← hsp]
  rw [stack_split x.x.lo s.regs.rsp.toBitVec 32 (by omega), region32]
  have hst : StackAt 32 s.regs.rsp.toBitVec := hsa.guard (by omega)
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  obtain ⟨hrd32, hwr32⟩ := hst
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr32.within (by bv_omega)
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hwr32.within (by bv_omega)
  have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := hwr32.within (by bv_omega)
  have hw32 : WrOK (s.regs.rsp.toBitVec - 32#64) 8 := hwr32.within (by bv_omega)
  have hrep0 := hrep
  obtain ⟨himg, henv, hokv, hpins, hfuel, -⟩ := hrep0
  rw [← h14, ← h15]
  xrun hk
  xcallHe hF with (⟨x.x.st, x.x.V, x.x.img, x.x.e, x.a.n, 0, x.x.f⟩ : FindArgs) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [envFindC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by bv_omega, memRegion_zero]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; bv_omega
  case hdf => exact hdf
  case hargs =>
    refine ⟨⟨himg, henv, node_of_decodeN hdN, ?_⟩, hfuel⟩
    simp only [callEntry, MachineData.noMem, Reg64s.set64, Reg64s.get64, afterCall]
    exact hdi
  case hacc =>
    simp only [envFindC, callEntry, MachineData.noMem, Reg64s.set64, Reg64s.get64, afterCall]
    rw [h14, h15]; exact ⟨hsacc, heacc⟩
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8)
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by bv_omega]
    refine ⟨?_, ?_⟩ <;> simp only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero, Nat.zero_add]
    · exact RdOK.of_wr hw32
    · exact hw32
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
    intro s1 hres1
    simp only [envFindC]
    refine wpS_open1 (fun f1 hf1 => ?_)
    obtain ⟨hfind, -, h91, h101, h111⟩ := hres1
    simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hfind h91 h101 h111 ⊢
    rcases hfv : x.x.V.findV x.x.st x.a.n with _ | c
    ·
      rw [hfv] at hfind
      obtain ⟨hax, -⟩ := hfind
      xrun hk
      refine exit_end fun m2 hm2 => ?_
      rw [hsp, h14, h15] at hm2
      refine crec_retV (f' := f1) (v1 := s.regs.r12.toBitVec) (v2 := s.regs.rbp.toBitVec)
        (v3 := s.regs.rbx.toBitVec) hf1 (by rw [← hsp]; exact hneed)
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl (by exact hsaved) (by exact hkept) ?_
        (by simp only [PCells, HCells]; xsep hm2)
      show (0#64 : BitVec 64) = _
      rw [crecModelV_eq, crecModel_findV (a := toA x.a) hokv hdN, show (toA x.a).n = x.a.n from rfl, hfv, crecModelO_none]; rfl
    · rw [hfv] at hfind
      obtain ⟨base, ws, lim, o, Rest, hax, hdx1, hcrec, hlim, hEC, hwrB, hgeo⟩ :=
        crec_where henv heacc hfind s.regs.r14.toBitVec
      have ho6 := hcrec.1
      rw [hEC, crec_cells base ws o (by omega), ← hax]
      have hrA : RdOK s1.regs.rax.toBitVec 32 := by
        rw [hax]; exact (RdOK.of_wr hwrB).sub (8 * o) 32 (by omega)
      have hnz : s1.regs.rax.toBitVec ≠ 0#64 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero henv hfind
      xrun hk
      · refine exit_end fun m2 hm2 => ?_
        rw [hax, ← crec_cells base ws o (by omega), ← hEC, hsp, h14, h15] at hm2
        refine crec_retV (f' := f1) (v1 := s.regs.r12.toBitVec) (v2 := s.regs.rbp.toBitVec)
          (v3 := s.regs.rbx.toBitVec) hf1 (by rw [← hsp]; exact hneed)
          (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl (by exact hsaved) (by exact hkept) ?_
          (by simp only [PCells, HCells]; xsep hm2)
        show (0#64 : BitVec 64) = _
        rw [crecModelV_eq, crecModel_findV (a := toA x.a) hokv hdN, show (toA x.a).n = x.a.n from rfl, hfv, crecModelO_kind_ne (a := toA x.a) (kind_ne' hcrec hdx (by assumption))]; rfl
      · refine exit_end fun m2 hm2 => ?_
        rw [hax, ← crec_cells base ws o (by omega), ← hEC, hsp, h14, h15] at hm2
        refine crec_retV (f' := f1) (v1 := s.regs.r12.toBitVec) (v2 := s.regs.rbp.toBitVec)
          (v3 := s.regs.rbx.toBitVec) hf1 (by rw [← hsp]; exact hneed)
          (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl (by exact hsaved) (by exact hkept) ?_
          (by simp only [PCells, HCells]; xsep hm2)
        show (0#64 : BitVec 64) = _
        rw [crecModelV_eq, crecModel_findV (a := toA x.a) hokv hdN, show (toA x.a).n = x.a.n from rfl, hfv, crecModelO_cnt_ne (a := toA x.a) (kind_eq' hcrec hdx (by assumption)) (Or.inl (k_ctor hdx (by assumption))) hcrec.2.2.2.2 hP32 hF32 (c3_ne hcx hP32 hF32 (by assumption))]; rfl
      · refine exit_runs fun m1 hm1 => ?_
        rw [hax, ← crec_cells base ws o (by omega), hsp, h14, h15] at hm1
        have hkind := kind_eq' hcrec hdx (by assumption)
        obtain ⟨C, hC⟩ := ConLecheX86.Link.SharedL.findV_decCI hokv hfv
        refine crec_jmpV hV (v1 := s.regs.r12.toBitVec) (v2 := s.regs.rbp.toBitVec) (v3 := s.regs.rbx.toBitVec) _
          (by exact hsp) rfl (by exact hsaved) (by exact hkept)
          (by rw [← hsp]; exact hal) (by rw [← hsp]; exact hneed) (by rw [← hsp]; exact hsa)
          (by show s.regs.rsi.toBitVec = _; rw [hsi, rcx_pin])
          (by show s1.regs.rdx.toBitVec + _ = _; rw [hdx1, sw_hi8])
          (by show BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 1) 0#64)) = _
              rw [sw_lo]; exact congrArg (BitVec.ofNat 64) hcrec.2.1)
          (by show BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 2) 0#64)) = _
              rw [sw_lo]; exact congrArg (BitVec.ofNat 64) hcrec.2.2.2.1)
          hcrec hlim (by rw [← h14]; exact hEC) hwrB hrep hhacc hrec hf1
          (ConLecheX86.Link.SharedL.decCI_cv hC) ?_ (by simp only [jFrameV]; xsep hm1)
        rw [crecModelV_eq, crecModel_findV (a := toA x.a) hokv hdN, show (toA x.a).n = x.a.n from rfl, hfv]
        exact crecModelO_cv (a := toA x.a) hkind hcrec.2.2.2.2 hP32 hF32 (fun _ => c3_eq hcx hP32 hF32 (by assumption))
      · refine exit_runs fun m1 hm1 => ?_
        rw [hax, ← crec_cells base ws o (by omega), hsp, h14, h15] at hm1
        have hkind := kind_eq' hcrec hdx (by assumption)
        obtain ⟨C, hC⟩ := ConLecheX86.Link.SharedL.findV_decCI hokv hfv
        refine crec_jmpV hV (v1 := s.regs.r12.toBitVec) (v2 := s.regs.rbp.toBitVec) (v3 := s.regs.rbx.toBitVec) _
          (by exact hsp) rfl (by exact hsaved) (by exact hkept)
          (by rw [← hsp]; exact hal) (by rw [← hsp]; exact hneed) (by rw [← hsp]; exact hsa)
          (by show s.regs.rsi.toBitVec = _; rw [hsi, rcx_pin])
          (by show s1.regs.rdx.toBitVec + _ = _; rw [hdx1, sw_hi8])
          (by show BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 1) 0#64)) = _
              rw [sw_lo]; exact congrArg (BitVec.ofNat 64) hcrec.2.1)
          (by show BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 2) 0#64)) = _
              rw [sw_lo]; exact congrArg (BitVec.ofNat 64) hcrec.2.2.2.1)
          hcrec hlim (by rw [← h14]; exact hEC) hwrB hrep hhacc hrec hf1
          (ConLecheX86.Link.SharedL.decCI_cv hC) ?_ (by simp only [jFrameV]; xsep hm1)
        rw [crecModelV_eq, crecModel_findV (a := toA x.a) hokv hdN, show (toA x.a).n = x.a.n from rfl, hfv]
        exact crecModelO_cv (a := toA x.a) hkind hcrec.2.2.2.2 hP32 hF32 (fun h => absurd h (k_not_cr hdx (by assumption) (by assumption)))
      · refine exit_end fun m2 hm2 => ?_
        rw [hax, ← crec_cells base ws o (by omega), ← hEC, hsp, h14, h15] at hm2
        refine crec_retV (f' := f1) (v1 := s.regs.r12.toBitVec) (v2 := s.regs.rbp.toBitVec)
          (v3 := s.regs.rbx.toBitVec) hf1 (by rw [← hsp]; exact hneed)
          (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl (by exact hsaved) (by exact hkept) ?_
          (by simp only [PCells, HCells]; xsep hm2)
        show (0#64 : BitVec 64) = _
        rw [crecModelV_eq, crecModel_findV (a := toA x.a) hokv hdN, show (toA x.a).n = x.a.n from rfl, hfv, crecModelO_cnt_ne (a := toA x.a) (kind_eq' hcrec hdx (by assumption)) (Or.inr (k_recr hdx (by assumption))) hcrec.2.2.2.2 hP32 hF32 (c3_ne hcx hP32 hF32 (by assumption))]; rfl
      · refine exit_runs fun m1 hm1 => ?_
        rw [hax, ← crec_cells base ws o (by omega), hsp, h14, h15] at hm1
        have hkind := kind_eq' hcrec hdx (by assumption)
        obtain ⟨C, hC⟩ := ConLecheX86.Link.SharedL.findV_decCI hokv hfv
        refine crec_jmpV hV (v1 := s.regs.r12.toBitVec) (v2 := s.regs.rbp.toBitVec) (v3 := s.regs.rbx.toBitVec) _
          (by exact hsp) rfl (by exact hsaved) (by exact hkept)
          (by rw [← hsp]; exact hal) (by rw [← hsp]; exact hneed) (by rw [← hsp]; exact hsa)
          (by show s.regs.rsi.toBitVec = _; rw [hsi, rcx_pin])
          (by show s1.regs.rdx.toBitVec + _ = _; rw [hdx1, sw_hi8])
          (by show BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 1) 0#64)) = _
              rw [sw_lo]; exact congrArg (BitVec.ofNat 64) hcrec.2.1)
          (by show BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 2) 0#64)) = _
              rw [sw_lo]; exact congrArg (BitVec.ofNat 64) hcrec.2.2.2.1)
          hcrec hlim (by rw [← h14]; exact hEC) hwrB hrep hhacc hrec hf1
          (ConLecheX86.Link.SharedL.decCI_cv hC) ?_ (by simp only [jFrameV]; xsep hm1)
        rw [crecModelV_eq, crecModel_findV (a := toA x.a) hokv hdN, show (toA x.a).n = x.a.n from rfl, hfv]
        exact crecModelO_cv (a := toA x.a) hkind hcrec.2.2.2.2 hP32 hF32 (fun _ => c3_eq hcx hP32 hF32 (by assumption))

/-- **`pin_crec_ok` meets `pinCrecVC`** on every host that holds its code, given `env_find`'s and `pin_cv_ok`'s
contracts at their labels. -/
theorem pinCrec_meets_codeV {k : Nat} (hk : XInfixAt PinCv.codeC k)
    (hF : envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hV : PinCv.pinCvC.Meets 0 (Kraken.Labels.label! "pin_cv_ok")) :
    pinCrecVC.Meets 0 (Kraken.Labels.label! "pin_crec_ok") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsV x R ra t).runs_label (fun | .entry => r_entryV hk hF hV x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`pin_crec_ok` meets `pinCrecVC`**: the code the reader reads from the pinned text, placed anywhere in any host program, for every input, every caller's frame and return address;
relative to `env_find`'s contract and `lps_eq`'s; `pin_cv_ok`, the tail
jump's target in the same text, is proved here too (`PinCv.pin_cv_ok_meets`). -/
theorem pin_crec_ok_meetsV {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pin_cv_ok k)
    (hF : envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hl : LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq")) :
    pinCrecVC.Meets 0 (Kraken.Labels.label! "pin_crec_ok") :=
  pinCrec_meets_codeV (X86WP.infix_append_right
    ((ConLecheX86.Prove.F9.PinCv.code_eq_text.trans ConLecheX86.F2.Prove.F9.PinCv.text_eq.symm) ▸ hk)) hF
    (ConLecheX86.F2.Prove.F9.PinCv.pin_cv_ok_meets hk hl)

end Region

end ConLecheX86.F2.Prove.F9.PinCrecV
