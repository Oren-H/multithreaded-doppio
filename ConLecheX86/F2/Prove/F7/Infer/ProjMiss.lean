import ConLecheX86.F2.Prove.F7.Infer.ProjBase
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.Frame
import ConLecheX86.F2.Prove.F7.Infer.GuardSig
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.Infer.ProjMiss

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer.Body.Proj
open_if_ns ConLecheX86.Prove.F7.Infer.Body.Proj
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer ConLecheX86.F2.Prove.F7.Infer.Body

section PmissCalls

variable [XHost]

theorem ft_call {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "env_find_table").toBitVec)
    (hc : ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table")) (x : ConLecheX86.F2.Prove.Env.FindArgs)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ EnvCells s.regs.r14.toBitVec x.e) ∗ F))
    (hback : memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ EnvCells s.regs.r14.toBitVec x.e) ∗ F) ⊢ P)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hok : StoreImgOK2 x.st x.img) (hrep : EnvRep x.st x.V x.img x.e) (hname : ∃ v, x.st.node? x.n = some (.n v))
    (hdi : s.regs.rdi.toBitVec.toNat = x.n)
    (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∧ EnvAcc x.e)
    (hstk : StackAt 0 (s.regs.rsp.toBitVec - 8))
    (hret : ∀ s' : MachineData, wpS rest Q E (afterCall s s') (SepProp.Satisfies P)) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  refine wpS_callR' (x := x) (F := F) (D := 8) htgt hc (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ hstk
  · show P ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      ((StoreCells2 (callEntry s 0).noMem.regs.r15.toBitVec (callEntry s 0).noMem.regs.r14.toBitVec x.img ∗
        EnvCells (callEntry s 0).noMem.regs.r14.toBitVec x.e) ∗ F)
    rw [callEntry_r15, callEntry_r14]; exact hmem
  · exact ⟨hok, hrep, hname, hdi⟩
  · intro s' _
    refine wpS_conseq (M' := SepProp.Satisfies P) (fun _ hm => SepProp.Satisfies.mono ?_ hm) (hret s')
    show memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      ((StoreCells2 (callEntry s 0).noMem.regs.r15.toBitVec (callEntry s 0).noMem.regs.r14.toBitVec x.img ∗
        EnvCells (callEntry s 0).noMem.regs.r14.toBitVec x.e) ∗ F) ⊢ P
    rw [callEntry_r15, callEntry_r14]; exact hback
  · intro _ _ _ h; exact h.elim
  · show StoreAcc2 (callEntry s 0).noMem.regs.r15.toBitVec (callEntry s 0).noMem.regs.r14.toBitVec x.img ∧ _
    rw [callEntry_r15, callEntry_r14]; exact hacc

theorem fe_call {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "env_find").toBitVec)
    (hc : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) (x : ConLecheX86.F2.Prove.Env.FindArgs)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ EnvCells s.regs.r14.toBitVec x.e ∗
        ConLecheX86.Prove.Env.FuelCell s.regs.r14.toBitVec x.f) ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hok : StoreImgOK2 x.st x.img) (hrep : EnvRep x.st x.V x.img x.e) (hname : ∃ v, x.st.node? x.n = some (.n v))
    (hdi : s.regs.rdi.toBitVec.toNat = x.n) (hf : x.f < 2 ^ 64)
    (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∧ EnvAcc x.e)
    (hstk : StackAt 0 (s.regs.rsp.toBitVec - 8))
    (hret : ∀ (s' : MachineData) (f' : Nat), f' ≤ x.f →
      (match x.V.findV x.st x.n with
        | none => s'.regs.rax.toBitVec = 0#64 ∧ s'.regs.rdx.toBitVec = 0#64
        | some c => CRecAt x.e c s'.regs.rax.toBitVec s'.regs.rdx.toBitVec) →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ EnvCells s.regs.r14.toBitVec x.e ∗
          ConLecheX86.Prove.Env.FuelCell s.regs.r14.toBitVec f') ∗ F))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  refine wpS_callR' (x := x) (F := F) (D := 8) htgt hc (by omega) (by decide) ?_ hal hdf ?_ ?_ hend ?_ hstk
  · show P ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      ((StoreCells2 (callEntry s 0).noMem.regs.r15.toBitVec (callEntry s 0).noMem.regs.r14.toBitVec x.img ∗
        EnvCells (callEntry s 0).noMem.regs.r14.toBitVec x.e ∗ ConLecheX86.Prove.Env.FuelCell (callEntry s 0).noMem.regs.r14.toBitVec x.f) ∗ F)
    rw [callEntry_r15, callEntry_r14]; exact hmem
  · exact ⟨⟨hok, hrep, hname, hdi⟩, hf⟩
  · intro s' hres m hm
    obtain ⟨hres1, -⟩ := hres
    obtain ⟨f', hf', hm'⟩ := ConLecheX86.Prove.F7.Infer.Body.Proj.sat_open1 hm
    refine hret s' f' hf' hres1 m ?_
    try simp only at hm'
    exact hm'
  · show StoreAcc2 (callEntry s 0).noMem.regs.r15.toBitVec (callEntry s 0).noMem.regs.r14.toBitVec x.img ∧ _
    rw [callEntry_r15, callEntry_r14]; exact hacc

/-- `movl c(%rax), r` with `rax` at word `o` of a word list: the load. -/
theorem rec_rd32 {P F : SepProp} {b : BitVec 64} {ws : List (BitVec 64)} {o c : Nat}
    (ho : (BitVec.ofNat 64 (8 * o)).toNat = 8 * o) (h : P ⊢ (b ↦₆₄* ws) ∗ F) (hb : o + c / 8 < ws.length)
    (hc : c % 8 + 4 ≤ 8) (h64 : 8 * o + c < 2 ^ 64) :
    MemRd (Satisfies P) (b + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 c) .W32
      ((ws.getD (((BitVec.ofNat 64 (8 * o)).toNat + c) / 8) 0#64 >>>
        (8 * (((BitVec.ofNat 64 (8 * o)).toNat + c) % 8))).setWidth 32) :=
  MemRd.of_words64_ix1_at (w := .W32) rfl rfl (by omega) rfl rfl h
    (by show ((BitVec.ofNat 64 (8 * o)).toNat + c) % 8 + 4 ≤ 8; omega) (by omega)

/-- The access of `rec_rd32` stays in the word list. -/
theorem rec_acc32 {b : BitVec 64} {n o c : Nat} (ho : (BitVec.ofNat 64 (8 * o)).toNat = 8 * o) (h : WrOK b (8 * n))
    (hb : o + c / 8 < n) (hc : c % 8 + 4 ≤ 8) :
    RdOK (b + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 c) 4 := by
  refine (RdOK.of_wr h).within ?_
  rw [show b + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 c - b = BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 c by bv_omega]
  rw [BitVec.toNat_add, ho, BitVec.toNat_ofNat]; omega

end PmissCalls

section Pmiss

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 16000000 in
/-- **The block `infer_body__pmiss`**: from `PmissPre` / `PmissMem` every run reaches a give-up. -/
theorem r_pmiss {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (hft : ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
    (hfe : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (sn fi pe T us : Nat) (w0 : BitVec 64) (x2 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (σ2 : RState) (φ2 : Nat) :
    (cuts L W K n y R ra t).Region ((bodyC L W K n).Outcome 0 y R ra t) (.pmiss sn fi pe T us w0 x2 σ2 φ2) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hent, hv2, hrep2, hgeo2, hacc2, hφ2, hTN, hT32⟩ := hpre
  obtain ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent
  have hS' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  obtain ⟨hsn, hlo88, harea8, hal0⟩ := ConLecheX86.Prove.F7.Infer.Body.Proj.stack_facts hsp hlimt hslack harea hal
  have henv2 : x2.env = y.x.env := hgeo2.2.2.1
  have hER2 : EnvRep σ2.store y.fe x2.img y.x.env := henv2 ▸ hrep2.2.2.1.1
  have hNM : NamesOK σ2.store y.fe := hrep2.2.2.1.2
  have hEA : EnvAcc y.x.env := henv2 ▸ hacc2.2.2.1
  have hacc2' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x2.img ∧ EnvAcc y.x.env :=
    ⟨by rw [hB', hS']; exact hacc2.1, hEA⟩
  have hBw : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := hB' ▸ hacc2.1.2.1
  obtain ⟨-, hi8, hcap⟩ := view_spanW hrep2.1 hv2 8 rfl
  have hu6 : s.regs.rbx.toBitVec.toNat + 24 / 4 + 1 < x2.img.us.length := by rw [hbx]; omega
  have hac6 : RdOK (s.regs.r15.toBitVec + s.regs.rbx.toBitVec * 4#64 + BitVec.ofNat 64 24) 8 := by
    refine hBw.within ?_
    rw [show s.regs.r15.toBitVec + s.regs.rbx.toBitVec * 4#64 + BitVec.ofNat 64 24 - s.regs.r15.toBitVec =
      s.regs.rbx.toBitVec * 4#64 + BitVec.ofNat 64 24 by bv_omega]
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul]; omega
  have hcs : cStackSlack = 331776 := rfl
  obtain ⟨hsr, hsw⟩ : StackAt 88 t.regs.rsp.toBitVec := harea.guard (by omega)
  have hb88' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 88 := hsp
  rw [← hb88'] at hsr hsw
  have hφ64 : φ2 < 2 ^ 64 := by unfold fuelTop at hφt; omega
  have hstk0 : StackAt 0 (s.regs.rsp.toBitVec - 8) := StackArea.guard (slack := 0) harea8 (by have := harea8.1; omega)
  delta PmissMem
  xrunH hk
  refine ft_call (F := ?Ft) (by xtgt) hft
    { st := σ2.store, V := y.fe, img := x2.img, e := y.x.env, n := T } ?hm ?hb hal0 (by first | rfl | exact hdf)
    hrep2.1 hER2 hTN ?hdi hacc2' hstk0 ?hret
  case hm =>
    rw [ConLecheX86.Prove.F7.Infer.Body.Proj.slot_split y.lo s.regs.rsp.toBitVec (by omega)]
    delta KRestP SRest ConLecheX86.Prove.F7.Infer.Body.Proj.ERest StoreCells2 EnvCells
    rw [henv2]
    xent
  case hb =>
    rw [ConLecheX86.Prove.F7.Infer.Body.Proj.slot_split y.lo s.regs.rsp.toBitVec (by omega)]
    delta KRestP SRest ConLecheX86.Prove.F7.Infer.Body.Proj.ERest StoreCells2 EnvCells
    rw [henv2]
    xent
  case hdi => show (BitVec.ofNat 64 T).toNat = T; rw [BitVec.toNat_ofNat]; omega
  case hret =>
  intro s1
  xrunH hk
  all_goals (try (xgive ConLecheX86.Prove.Exit.GiveUp.reject; done))
  refine fe_call (F := ?Fe) (by xtgt) hfe
    { st := σ2.store, V := y.fe, img := x2.img, e := y.x.env, n := T, f := φ2 } ?hm2 hal0
    (by first | rfl | exact hdf) hrep2.1 hER2 hTN ?hdi2 hφ64 hacc2' hstk0 ?hret2 ?hend2
  case hm2 =>
    rw [ConLecheX86.Prove.F7.Infer.Body.Proj.slot_split y.lo s.regs.rsp.toBitVec (by omega)]
    delta KRestP SRest ConLecheX86.Prove.F7.Infer.Body.Proj.ERest StoreCells2 EnvCells ConLecheX86.Prove.Env.FuelCell
    rw [henv2]
    xent
  case hdi2 => show (BitVec.ofNat 64 T).toNat = T; rw [BitVec.toNat_ofNat]; omega
  case hend2 =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (ConLecheX86.Prove.F7.Infer.Body.Proj.end_any hm' (by xent))))
  case hret2 =>
  intro s2 f1 hf1 hres
  have hres' : (match y.fe.findV σ2.store T with
      | none => s2.regs.rax.toBitVec = 0#64 ∧ s2.regs.rdx.toBitVec = 0#64
      | some c => CRecAt y.x.env c s2.regs.rax.toBitVec s2.regs.rdx.toBitVec) := hres
  delta StoreCells2 EnvCells ConLecheX86.Prove.Env.FuelCell
  rcases hfvc : y.fe.findV σ2.store T with _ | c
  · rw [hfvc] at hres'
    obtain ⟨hax, hdx⟩ := hres'
    rw [ConLecheX86.Prove.F7.Infer.Body.Proj.state_rax_rdx hax hdx]
    xrunH hk
    all_goals (try (xgive ConLecheX86.Prove.Exit.GiveUp.reject; done))
  rw [hfvc] at hres'
  have hebg := hER2.eb_geom
  have hrbg := hER2.rb_geom
  have het := hER2.et_le
  have hrt := hER2.rt_le
  have hEw : WrOK y.x.env.eb (8 * y.x.env.ews.length) := hEA.1
  have hRw : WrOK y.x.env.rb (8 * y.x.env.rws.length) := hEA.2.2.2
  obtain ⟨o, ⟨hax, hdx, hcrec⟩ | ⟨hax, hdx, hcrec⟩⟩ := hres'
  · have ho6 := hcrec.1
    have ho8 : (BitVec.ofNat 64 (8 * o)).toNat = 8 * o := by rw [BitVec.toNat_ofNat]; omega
    rw [ConLecheX86.Prove.F7.Infer.Body.Proj.state_rax_rdx hax hdx]
    bv_hiddenK (xstep 4)
    all_goals bv_pruneK
    all_goals (try (exact absurd ‹y.x.env.eb + BitVec.ofNat 64 (8 * o) = 0#64› (ConLecheX86.Prove.F7.Infer.Body.Proj.base_off_ne0 hebg.1 (by omega))))
    all_goals (try (xgive ConLecheX86.Prove.Exit.GiveUp.reject; done))
    refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
      (rec_rd32 (b := y.x.env.eb) (ws := y.x.env.ews) (o := o) (c := 36) ho8 (by xent) (by omega) (by decide) (by omega))
      (rec_acc32 (o := o) (c := 36) ho8 hEw (by omega) (by decide)))) WrM.reg32 ?_
    bv_hiddenK (xstep 1)
    have hk4 : BitVec.setWidth 8 (y.x.env.ews.getD ((BitVec.ofNat 64 (8 * o)).toNat / 8) 0#64) = 4#8 := by
      assumption
    have hk4' : ConLecheX86.Prove.Store.fld (y.x.env.ews.getD o 0#64) 0 8 = 4 := by
      have := congrArg BitVec.toNat hk4
      rw [ho8, show 8 * o / 8 = o by omega] at this
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      delta ConLecheX86.Prove.Store.fld; omega
    obtain ⟨cvF2, capsF2, rfl⟩ := ConLecheX86.Prove.F7.Infer.Body.Proj.ind_of_kind hcrec.2.2.2.2 hk4'
    obtain ⟨-, -, -, -, -, -, -, hLc⟩ := hcrec.2.2.2.2
    obtain ⟨hLw, hL0, hLe⟩ := hLc
    have hlw : listWords capsF2.ctors.length = (capsF2.ctors.length + 2) / 2 := rfl
    rw [hlw] at hLw
    replace hLw : ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 4) 0#64) 32 32 + (capsF2.ctors.length + 2) / 2 ≤ y.x.env.et := hLw
    have hp32 : ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 4) 0#64) 32 32 < 2 ^ 32 := by delta ConLecheX86.Prove.Store.fld; omega
    have hrcx : y.x.env.eb + BitVec.setWidth 64 (BitVec.setWidth 32
          (y.x.env.ews.getD (((BitVec.ofNat 64 (8 * o)).toNat + 36) / 8) 0#64 >>>
            (8 * (((BitVec.ofNat 64 (8 * o)).toNat + 36) % 8)))) * 8#64 =
        y.x.env.eb + BitVec.ofNat 64 (8 * ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 4) 0#64) 32 32) := by
      rw [ho8, show (8 * o + 36) / 8 = o + 4 by omega, show (8 * o + 36) % 8 = 4 by omega, ConLecheX86.Prove.F7.Infer.Body.Proj.hi32_fld]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
      omega
    rw [hrcx]
    xrunH hk
    all_goals (try (xgive ConLecheX86.Prove.Exit.GiveUp.reject; done))
    have hP8 : (BitVec.ofNat 64 (8 * ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 4) 0#64) 32 32)).toNat =
        8 * ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 4) 0#64) 32 32 := by rw [BitVec.toNat_ofNat]; omega
    have hc1 : BitVec.setWidth 32 (y.x.env.ews.getD
        ((BitVec.ofNat 64 (8 * ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 4) 0#64) 32 32)).toNat / 8) 0#64) = 1#32 := by
      assumption
    rw [hP8, show 8 * ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 4) 0#64) 32 32 / 8 = ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 4) 0#64) 32 32 by
      omega] at hc1
    replace hL0 : ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 4) 0#64) 32 32) 0#64) 0 32 =
        capsF2.ctors.length := hL0
    have hlen : capsF2.ctors.length = 1 := by
      generalize y.x.env.ews.getD (ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 4) 0#64) 32 32) 0#64 = wP at hc1 hL0
      have := congrArg BitVec.toNat hc1
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      rw [← hL0]; delta ConLecheX86.Prove.Store.fld; omega
    have h0 : 0 < capsF2.ctors.length := by omega
    obtain ⟨c0, hc0e, hc0n⟩ : ∃ c0, u32At y.x.env.ews (ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 4) 0) 32 32) (0 + 1) = c0 ∧
        IsNameN σ2.store c0 :=
      ⟨_, hLe 0 h0, (hNM.find hfvc).1 _ (List.getElem_mem h0)⟩
    replace hc0e : ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 4) 0#64) 32 32) 0#64) 32 32 = c0 := hc0e
    have hc032 : c0 < 2 ^ 32 := by rw [← hc0e]; delta ConLecheX86.Prove.Store.fld; omega
    have hrdi : BitVec.setWidth 64 (BitVec.setWidth 32
          (y.x.env.ews.getD (((BitVec.ofNat 64 (8 * ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 4) 0#64) 32 32)).toNat + 4) / 8)
              0#64 >>>
            (8 * (((BitVec.ofNat 64 (8 * ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 4) 0#64) 32 32)).toNat + 4) % 8)))) =
        BitVec.ofNat 64 c0 := by
      rw [hP8, show (8 * ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 4) 0#64) 32 32 + 4) / 8 =
          ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 4) 0#64) 32 32 by omega,
        show (8 * ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 4) 0#64) 32 32 + 4) % 8 = 4 by omega, ConLecheX86.Prove.F7.Infer.Body.Proj.hi32_fld, hc0e]
    rw [hrdi]
    have hf1' : f1 ≤ φ2 := hf1
    refine fe_call (F := ?Fe2) (by xtgt) hfe
      { st := σ2.store, V := y.fe, img := x2.img, e := y.x.env, n := c0, f := f1 } ?hm3 hal0
      (by first | rfl | exact hdf) hrep2.1 hER2 hc0n ?hdi3 (by show f1 < 2 ^ 64; omega) hacc2' hstk0 ?hret3 ?hend3
    case hm3 =>
      delta StoreCells2 EnvCells ConLecheX86.Prove.Env.FuelCell
      xent
    case hdi3 => show (BitVec.ofNat 64 c0).toNat = c0; rw [BitVec.toNat_ofNat]; omega
    case hend3 =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (ConLecheX86.Prove.F7.Infer.Body.Proj.end_any hm' (by xent))))
    case hret3 =>
    intro s3 f2 hf2 hres2
    have hres2' : (match y.fe.findV σ2.store c0 with
        | none => s3.regs.rax.toBitVec = 0#64 ∧ s3.regs.rdx.toBitVec = 0#64
        | some c => CRecAt y.x.env c s3.regs.rax.toBitVec s3.regs.rdx.toBitVec) := hres2
    delta StoreCells2 EnvCells ConLecheX86.Prove.Env.FuelCell
    rcases hfvc2 : y.fe.findV σ2.store c0 with _ | c2
    · rw [hfvc2] at hres2'
      obtain ⟨hax2, hdx2⟩ := hres2'
      rw [ConLecheX86.Prove.F7.Infer.Body.Proj.state_rax_rdx hax2 hdx2]
      xrunH hk
      all_goals (try (xgive ConLecheX86.Prove.Exit.GiveUp.reject; done))
    rw [hfvc2] at hres2'
    obtain ⟨o2, ⟨hax2, hdx2, hcrec2⟩ | ⟨hax2, hdx2, hcrec2⟩⟩ := hres2'
    · have ho26 := hcrec2.1
      have ho28 : (BitVec.ofNat 64 (8 * o2)).toNat = 8 * o2 := by rw [BitVec.toNat_ofNat]; omega
      rw [ConLecheX86.Prove.F7.Infer.Body.Proj.state_rax_rdx hax2 hdx2]
      bv_hiddenK (xstep 4)
      all_goals bv_pruneK
      all_goals (try (exact absurd ‹y.x.env.eb + BitVec.ofNat 64 (8 * o2) = 0#64› (ConLecheX86.Prove.F7.Infer.Body.Proj.base_off_ne0 hebg.1 (by omega))))
      all_goals (try (xgive ConLecheX86.Prove.Exit.GiveUp.reject; done))
      refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
        (rec_rd32 (b := y.x.env.eb) (ws := y.x.env.ews) (o := o2) (c := 28) ho28 (by xent) (by omega) (by decide) (by omega))
        (rec_acc32 (o := o2) (c := 28) ho28 hEw (by omega) (by decide)))) WrM.reg32 ?_
      refine wpS_cmp (RdM.mem AddrEq.base_idx_disp
        (MemRd.of_words32_ix_u64U (a := s.regs.r15.toBitVec) (idx := s.regs.rbx.toBitVec) (us := x2.img.us) (c := 24)
          rfl rfl rfl (by decide) (by xent) hu6) hac6) (OpRdM.of_rm RdM.reg64) ?_
      xrunH hk
      all_goals (try (xgive ConLecheX86.Prove.Exit.GiveUp.reject; done))
      all_goals (try (xgive ConLecheX86.Prove.Exit.GiveUp.decline; done))
    · have ho26 := hcrec2.1
      have ho28 : (BitVec.ofNat 64 (8 * o2)).toNat = 8 * o2 := by rw [BitVec.toNat_ofNat]; omega
      rw [ConLecheX86.Prove.F7.Infer.Body.Proj.state_rax_rdx hax2 hdx2]
      bv_hiddenK (xstep 4)
      all_goals bv_pruneK
      all_goals (try (exact absurd ‹y.x.env.rb + BitVec.ofNat 64 (8 * o2) = 0#64› (ConLecheX86.Prove.F7.Infer.Body.Proj.base_off_ne0 hrbg.1 (by omega))))
      all_goals (try (xgive ConLecheX86.Prove.Exit.GiveUp.reject; done))
      refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
        (rec_rd32 (b := y.x.env.rb) (ws := y.x.env.rws) (o := o2) (c := 28) ho28 (by xent) (by omega) (by decide) (by omega))
        (rec_acc32 (o := o2) (c := 28) ho28 hRw (by omega) (by decide)))) WrM.reg32 ?_
      refine wpS_cmp (RdM.mem AddrEq.base_idx_disp
        (MemRd.of_words32_ix_u64U (a := s.regs.r15.toBitVec) (idx := s.regs.rbx.toBitVec) (us := x2.img.us) (c := 24)
          rfl rfl rfl (by decide) (by xent) hu6) hac6) (OpRdM.of_rm RdM.reg64) ?_
      xrunH hk
      all_goals (try (xgive ConLecheX86.Prove.Exit.GiveUp.reject; done))
      all_goals (try (xgive ConLecheX86.Prove.Exit.GiveUp.decline; done))
  · have ho6 := hcrec.1
    have ho8 : (BitVec.ofNat 64 (8 * o)).toNat = 8 * o := by rw [BitVec.toNat_ofNat]; omega
    rw [ConLecheX86.Prove.F7.Infer.Body.Proj.state_rax_rdx hax hdx]
    bv_hiddenK (xstep 4)
    all_goals bv_pruneK
    all_goals (try (exact absurd ‹y.x.env.rb + BitVec.ofNat 64 (8 * o) = 0#64› (ConLecheX86.Prove.F7.Infer.Body.Proj.base_off_ne0 hrbg.1 (by omega))))
    all_goals (try (xgive ConLecheX86.Prove.Exit.GiveUp.reject; done))
    refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
      (rec_rd32 (b := y.x.env.rb) (ws := y.x.env.rws) (o := o) (c := 36) ho8 (by xent) (by omega) (by decide) (by omega))
      (rec_acc32 (o := o) (c := 36) ho8 hRw (by omega) (by decide)))) WrM.reg32 ?_
    bv_hiddenK (xstep 1)
    have hk4 : BitVec.setWidth 8 (y.x.env.rws.getD ((BitVec.ofNat 64 (8 * o)).toNat / 8) 0#64) = 4#8 := by
      assumption
    have hk4' : ConLecheX86.Prove.Store.fld (y.x.env.rws.getD o 0#64) 0 8 = 4 := by
      have := congrArg BitVec.toNat hk4
      rw [ho8, show 8 * o / 8 = o by omega] at this
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      delta ConLecheX86.Prove.Store.fld; omega
    obtain ⟨cvF2, capsF2, rfl⟩ := ConLecheX86.Prove.F7.Infer.Body.Proj.ind_of_kind hcrec.2.2.2.2 hk4'
    obtain ⟨-, -, -, -, -, -, -, hLc⟩ := hcrec.2.2.2.2
    obtain ⟨hLw, hL0, hLe⟩ := hLc
    have hlw : listWords capsF2.ctors.length = (capsF2.ctors.length + 2) / 2 := rfl
    rw [hlw] at hLw
    replace hLw : ConLecheX86.Prove.Store.fld (y.x.env.rws.getD (o + 4) 0#64) 32 32 + (capsF2.ctors.length + 2) / 2 ≤ y.x.env.rt := hLw
    have hp32 : ConLecheX86.Prove.Store.fld (y.x.env.rws.getD (o + 4) 0#64) 32 32 < 2 ^ 32 := by delta ConLecheX86.Prove.Store.fld; omega
    have hrcx : y.x.env.rb + BitVec.setWidth 64 (BitVec.setWidth 32
          (y.x.env.rws.getD (((BitVec.ofNat 64 (8 * o)).toNat + 36) / 8) 0#64 >>>
            (8 * (((BitVec.ofNat 64 (8 * o)).toNat + 36) % 8)))) * 8#64 =
        y.x.env.rb + BitVec.ofNat 64 (8 * ConLecheX86.Prove.Store.fld (y.x.env.rws.getD (o + 4) 0#64) 32 32) := by
      rw [ho8, show (8 * o + 36) / 8 = o + 4 by omega, show (8 * o + 36) % 8 = 4 by omega, ConLecheX86.Prove.F7.Infer.Body.Proj.hi32_fld]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
      omega
    rw [hrcx]
    xrunH hk
    all_goals (try (xgive ConLecheX86.Prove.Exit.GiveUp.reject; done))
    have hP8 : (BitVec.ofNat 64 (8 * ConLecheX86.Prove.Store.fld (y.x.env.rws.getD (o + 4) 0#64) 32 32)).toNat =
        8 * ConLecheX86.Prove.Store.fld (y.x.env.rws.getD (o + 4) 0#64) 32 32 := by rw [BitVec.toNat_ofNat]; omega
    have hc1 : BitVec.setWidth 32 (y.x.env.rws.getD
        ((BitVec.ofNat 64 (8 * ConLecheX86.Prove.Store.fld (y.x.env.rws.getD (o + 4) 0#64) 32 32)).toNat / 8) 0#64) = 1#32 := by
      assumption
    rw [hP8, show 8 * ConLecheX86.Prove.Store.fld (y.x.env.rws.getD (o + 4) 0#64) 32 32 / 8 = ConLecheX86.Prove.Store.fld (y.x.env.rws.getD (o + 4) 0#64) 32 32 by
      omega] at hc1
    replace hL0 : ConLecheX86.Prove.Store.fld (y.x.env.rws.getD (ConLecheX86.Prove.Store.fld (y.x.env.rws.getD (o + 4) 0#64) 32 32) 0#64) 0 32 =
        capsF2.ctors.length := hL0
    have hlen : capsF2.ctors.length = 1 := by
      generalize y.x.env.rws.getD (ConLecheX86.Prove.Store.fld (y.x.env.rws.getD (o + 4) 0#64) 32 32) 0#64 = wP at hc1 hL0
      have := congrArg BitVec.toNat hc1
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      rw [← hL0]; delta ConLecheX86.Prove.Store.fld; omega
    have h0 : 0 < capsF2.ctors.length := by omega
    obtain ⟨c0, hc0e, hc0n⟩ : ∃ c0, u32At y.x.env.rws (ConLecheX86.Prove.Store.fld (y.x.env.rws.getD (o + 4) 0) 32 32) (0 + 1) = c0 ∧
        IsNameN σ2.store c0 :=
      ⟨_, hLe 0 h0, (hNM.find hfvc).1 _ (List.getElem_mem h0)⟩
    replace hc0e : ConLecheX86.Prove.Store.fld (y.x.env.rws.getD (ConLecheX86.Prove.Store.fld (y.x.env.rws.getD (o + 4) 0#64) 32 32) 0#64) 32 32 = c0 := hc0e
    have hc032 : c0 < 2 ^ 32 := by rw [← hc0e]; delta ConLecheX86.Prove.Store.fld; omega
    have hrdi : BitVec.setWidth 64 (BitVec.setWidth 32
          (y.x.env.rws.getD (((BitVec.ofNat 64 (8 * ConLecheX86.Prove.Store.fld (y.x.env.rws.getD (o + 4) 0#64) 32 32)).toNat + 4) / 8)
              0#64 >>>
            (8 * (((BitVec.ofNat 64 (8 * ConLecheX86.Prove.Store.fld (y.x.env.rws.getD (o + 4) 0#64) 32 32)).toNat + 4) % 8)))) =
        BitVec.ofNat 64 c0 := by
      rw [hP8, show (8 * ConLecheX86.Prove.Store.fld (y.x.env.rws.getD (o + 4) 0#64) 32 32 + 4) / 8 =
          ConLecheX86.Prove.Store.fld (y.x.env.rws.getD (o + 4) 0#64) 32 32 by omega,
        show (8 * ConLecheX86.Prove.Store.fld (y.x.env.rws.getD (o + 4) 0#64) 32 32 + 4) % 8 = 4 by omega, ConLecheX86.Prove.F7.Infer.Body.Proj.hi32_fld, hc0e]
    rw [hrdi]
    have hf1' : f1 ≤ φ2 := hf1
    refine fe_call (F := ?Fe2) (by xtgt) hfe
      { st := σ2.store, V := y.fe, img := x2.img, e := y.x.env, n := c0, f := f1 } ?hm3 hal0
      (by first | rfl | exact hdf) hrep2.1 hER2 hc0n ?hdi3 (by show f1 < 2 ^ 64; omega) hacc2' hstk0 ?hret3 ?hend3
    case hm3 =>
      delta StoreCells2 EnvCells ConLecheX86.Prove.Env.FuelCell
      xent
    case hdi3 => show (BitVec.ofNat 64 c0).toNat = c0; rw [BitVec.toNat_ofNat]; omega
    case hend3 =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (ConLecheX86.Prove.F7.Infer.Body.Proj.end_any hm' (by xent))))
    case hret3 =>
    intro s3 f2 hf2 hres2
    have hres2' : (match y.fe.findV σ2.store c0 with
        | none => s3.regs.rax.toBitVec = 0#64 ∧ s3.regs.rdx.toBitVec = 0#64
        | some c => CRecAt y.x.env c s3.regs.rax.toBitVec s3.regs.rdx.toBitVec) := hres2
    delta StoreCells2 EnvCells ConLecheX86.Prove.Env.FuelCell
    rcases hfvc2 : y.fe.findV σ2.store c0 with _ | c2
    · rw [hfvc2] at hres2'
      obtain ⟨hax2, hdx2⟩ := hres2'
      rw [ConLecheX86.Prove.F7.Infer.Body.Proj.state_rax_rdx hax2 hdx2]
      xrunH hk
      all_goals (try (xgive ConLecheX86.Prove.Exit.GiveUp.reject; done))
    rw [hfvc2] at hres2'
    obtain ⟨o2, ⟨hax2, hdx2, hcrec2⟩ | ⟨hax2, hdx2, hcrec2⟩⟩ := hres2'
    · have ho26 := hcrec2.1
      have ho28 : (BitVec.ofNat 64 (8 * o2)).toNat = 8 * o2 := by rw [BitVec.toNat_ofNat]; omega
      rw [ConLecheX86.Prove.F7.Infer.Body.Proj.state_rax_rdx hax2 hdx2]
      bv_hiddenK (xstep 4)
      all_goals bv_pruneK
      all_goals (try (exact absurd ‹y.x.env.eb + BitVec.ofNat 64 (8 * o2) = 0#64› (ConLecheX86.Prove.F7.Infer.Body.Proj.base_off_ne0 hebg.1 (by omega))))
      all_goals (try (xgive ConLecheX86.Prove.Exit.GiveUp.reject; done))
      refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
        (rec_rd32 (b := y.x.env.eb) (ws := y.x.env.ews) (o := o2) (c := 28) ho28 (by xent) (by omega) (by decide) (by omega))
        (rec_acc32 (o := o2) (c := 28) ho28 hEw (by omega) (by decide)))) WrM.reg32 ?_
      refine wpS_cmp (RdM.mem AddrEq.base_idx_disp
        (MemRd.of_words32_ix_u64U (a := s.regs.r15.toBitVec) (idx := s.regs.rbx.toBitVec) (us := x2.img.us) (c := 24)
          rfl rfl rfl (by decide) (by xent) hu6) hac6) (OpRdM.of_rm RdM.reg64) ?_
      xrunH hk
      all_goals (try (xgive ConLecheX86.Prove.Exit.GiveUp.reject; done))
      all_goals (try (xgive ConLecheX86.Prove.Exit.GiveUp.decline; done))
    · have ho26 := hcrec2.1
      have ho28 : (BitVec.ofNat 64 (8 * o2)).toNat = 8 * o2 := by rw [BitVec.toNat_ofNat]; omega
      rw [ConLecheX86.Prove.F7.Infer.Body.Proj.state_rax_rdx hax2 hdx2]
      bv_hiddenK (xstep 4)
      all_goals bv_pruneK
      all_goals (try (exact absurd ‹y.x.env.rb + BitVec.ofNat 64 (8 * o2) = 0#64› (ConLecheX86.Prove.F7.Infer.Body.Proj.base_off_ne0 hrbg.1 (by omega))))
      all_goals (try (xgive ConLecheX86.Prove.Exit.GiveUp.reject; done))
      refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
        (rec_rd32 (b := y.x.env.rb) (ws := y.x.env.rws) (o := o2) (c := 28) ho28 (by xent) (by omega) (by decide) (by omega))
        (rec_acc32 (o := o2) (c := 28) ho28 hRw (by omega) (by decide)))) WrM.reg32 ?_
      refine wpS_cmp (RdM.mem AddrEq.base_idx_disp
        (MemRd.of_words32_ix_u64U (a := s.regs.r15.toBitVec) (idx := s.regs.rbx.toBitVec) (us := x2.img.us) (c := 24)
          rfl rfl rfl (by decide) (by xent) hu6) hac6) (OpRdM.of_rm RdM.reg64) ?_
      xrunH hk
      all_goals (try (xgive ConLecheX86.Prove.Exit.GiveUp.reject; done))
      all_goals (try (xgive ConLecheX86.Prove.Exit.GiveUp.decline; done))

end Pmiss

end ConLecheX86.F2.Prove.F7.Infer.Body.Proj
