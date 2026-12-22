import ConLecheX86.F2.Prove.F7.IotaRecC
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.IotaBCallees
import ConLecheX86.F2.Prove.F7.IotaRecBase
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.IotaRecCDeq
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName BufOK BufCells BufAcc hs)

namespace ConLecheX86.F2.Prove.F7.IotaRec.RC
open_if_ns ConLecheX86.Prove.F7.IotaRec.RC
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open_if_ns ConLecheX86.F2.Prove.F7

section Deq

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **At `iota_rec__nidx`** (after `iota_certs_full` answered 1 and `mI ≠ rP`): the ghost `g` (its frame with
`tyCtor` at slot 22, the image, state and fuel after `iota_certs_full`), XD's facts but the model's run, the
arguments of `iota_index_ok` but `r9` (`rdi` = `tyCtor`, live; `rsi` = the margs buffer; `rdx` = `nm | cnP << 32`;
`rcx` = `args + 4 rP`; `r8` = `mI - rP`, truncated at 0); the model's run is `iotaIndexOkH`, then `kontC`. The
memory is XD's (`InMem` with the bytes between `rsp` and the margs buffer free). -/
def NidxPre (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (t : MachineData) (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (ty : Handle) (s : MachineData) : Prop :=
  InPre W K n x t g s ∧ FrB x.a x.x.env g ∧ MB x.a x.x.env t g ∧ MB2 g ∧ MN g ∧ g.sp.toNat ≤ g.mb.toNat ∧
    x.lim.toNat ≤ g.sp.toNat ∧ LiveE g.σc.store ty ∧ x.a.mI ≠ x.a.rP ∧
    s.regs.rdi.toBitVec.toNat = ty ∧ s.regs.rsi.toBitVec = g.mb ∧
    s.regs.rdx.toBitVec.toNat = g.mvs.length + 2 ^ 32 * g.cnP ∧
    s.regs.rcx.toBitVec = x.a.buf + BitVec.ofNat 64 (4 * x.a.rP) ∧ s.regs.r8.toBitVec.toNat = x.a.mI - x.a.rP ∧
    theRun W K n x x.σ = (iotaIndexOkHF2 x.fe x.e (K x.fe n x.e) x.a.d x.a.mI x.a.rP g.cnP ty g.margs
      (((hs x.a.vs).take x.a.mI).drop x.a.rP) >>= kontC W x g) g.σc

/-- The piece from `iota_rec__nidx` as a table of one cut (its target region C's: the exits `ok` / `none`). -/
def nidx_cuts (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (ty : Handle) : Cuts Unit where
  lab _ := "iota_rec__nidx"
  pre _ := NidxPre W K n x t g ty
  mem _ _ := SepProp.Satisfies (InMem W x R ra t g (memRegion g.sp (g.mb.toNat - g.sp.toNat) ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs))
  meas _ _ := 1

omit [XHost] in
/-- The bytes between `rsp` and the margs buffer, the buffer and its padding: the bytes up to the frame. -/
theorem nidx_close {sp mb : BitVec 64} {N : Nat} {cs : List (BitVec 32)} (hle : sp.toNat ≤ mb.toNat)
    (hN : mb.toNat + ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length = N) (hN64 : N < 2 ^ 64) :
    memRegion sp (mb.toNat - sp.toNat) ∗ (BufCells mb cs ∗
        memRegion (mb + BitVec.ofNat 64 (4 * cs.length)) (ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length - 4 * cs.length)) ⊢
      memRegion sp (N - sp.toNat) := by
  have h4 : 4 * cs.length ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
  have e : N - sp.toNat = (mb.toNat - sp.toNat) + (4 * cs.length + (ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length - 4 * cs.length)) := by
    omega
  have hc : sp + BitVec.ofNat 64 (mb.toNat - sp.toNat) = mb := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := mb.isLt
    omega
  rw [e, memRegion_split sp (mb.toNat - sp.toNat) (4 * cs.length + (ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length - 4 * cs.length))
    (by omega), hc, memRegion_split mb (4 * cs.length) (ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length - 4 * cs.length) (by omega)]
  exact sepConj_mono_right (sepConj_mono_left (ConLecheX86.Prove.F7.IotaRec.RC.nidx_words32_region mb cs (by omega)))

/-- The memory at `ok` gives the memory at `none` (the margs buffer and the bytes below it given up). -/
theorem nidx_ok_none {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA} {R : SepProp} {ra : Int64} {t : MachineData}
    {g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)} (hle : g.sp.toNat ≤ g.mb.toNat)
    (hmb : g.mb.toNat + ConLecheX86.Prove.F7.IotaRec.rnd16 g.mvs.length = (fb t).toNat) :
    InMem W x R ra t g (memRegion g.sp (g.mb.toNat - g.sp.toNat) ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs) ⊢
      InMem W x R ra t g (memRegion g.sp ((fb t).toNat - g.sp.toNat)) := by
  unfold InMem ConLecheX86.Prove.F7.IotaRec.Buf
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (nidx_close hle hmb (fb t).isLt)))))

/-- The argument cells `iota_index_ok` reads (`[rP, mI)` of the argument buffer): handed over at a larger store,
readable, their count, and the buffer split around them. -/
theorem nidx_ibuf {st st' : Store} {buf : BitVec 64} {vs : List (BitVec 32)} {mI rP : Nat}
    (hx : st.Ext st') (hok : BufOK LiveE st buf vs) (hacc : BufAcc buf vs) (hmI : mI ≤ vs.length) :
    BufOK LiveE st' (buf + BitVec.ofNat 64 (4 * rP)) ((vs.take mI).drop rP) ∧
      BufAcc (buf + BitVec.ofNat 64 (4 * rP)) ((vs.take mI).drop rP) ∧
      ((vs.take mI).drop rP).length = mI - rP ∧
      ∃ Rst : SepProp, BufCells buf vs = BufCells (buf + BitVec.ofNat 64 (4 * rP)) ((vs.take mI).drop rP) ∗ Rst := by
  obtain ⟨h4, hw, h32, hl⟩ := hok
  have hlen : ((vs.take mI).drop rP).length = mI - rP := by
    simp only [List.length_drop, List.length_take]; omega
  by_cases h : rP ≤ mI
  · have e : (buf + BitVec.ofNat 64 (4 * rP)).toNat = buf.toNat + 4 * rP := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine ⟨⟨by rw [e]; omega, by rw [e, hlen]; omega, by rw [hlen]; omega,
      fun v hv => LiveE.ext hx (hl v (List.mem_of_mem_take (List.mem_of_mem_drop hv)))⟩, ?_, hlen, ?_⟩
    · unfold BufAcc at hacc ⊢
      rw [hlen]
      exact hacc.sub _ _ (by omega)
    · have ev : vs = ((vs.take mI).take rP ++ (vs.take mI).drop rP) ++ vs.drop mI := by
        rw [List.take_append_drop, List.take_append_drop]
      have hA : ((vs.take mI).take rP).length = rP := by simp only [List.length_take]; omega
      have hAB : ((vs.take mI).take rP ++ (vs.take mI).drop rP).length = mI := by
        rw [List.take_append_drop, List.length_take]; omega
      refine ⟨BufCells buf ((vs.take mI).take rP) ∗ BufCells (buf + BitVec.ofNat 64 (4 * mI)) (vs.drop mI), ?_⟩
      unfold BufCells
      conv => lhs; rw [ev]
      rw [pointsToWords32_append, hAB, pointsToWords32_append, hA]
      ac_rfl
  · have e0 : (vs.take mI).drop rP = [] := List.drop_eq_nil_of_le (by simp only [List.length_take]; omega)
    rw [e0]
    refine ⟨⟨?_, ?_, by simp, by simp⟩, ?_, by simp only [List.length_nil]; omega, BufCells buf vs, ?_⟩
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; exact BitVec.isLt _
    · unfold BufAcc; simp only [List.length_nil, Nat.mul_zero]; exact RdOK.zero _
    · show _ = emp ∗ _
      rw [emp_sepConj]

/-- The margs buffer (on the stack, ending at the frame): handed over and readable. -/
theorem nidx_mbuf {st : Store} {mb fbt lo r : BitVec 64} {cs : List (BitVec 32)}
    (hl : ∀ v ∈ cs, LiveE st v.toNat) (h32 : cs.length < 2 ^ 32) (hmb : mb.toNat + ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length = fbt.toNat)
    (hal : fbt.toNat % 16 = 0) (harea : StackArea lo r) (hlo : lo.toNat ≤ mb.toNat) (hr : fbt.toNat ≤ r.toNat) :
    BufOK LiveE st mb cs ∧ BufAcc mb cs := by
  obtain ⟨_, hr8, hw⟩ := harea
  have h4 : 4 * cs.length ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
  have h16 : ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length % 16 = 0 := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
  refine ⟨⟨by omega, by omega, h32, hl⟩, ?_⟩
  unfold BufAcc
  refine RdOK.within_wr hw ?_
  have := mb.isLt; have := lo.isLt
  rw [BitVec.toNat_sub]
  omega

set_option x86wp.loop.litIndex true in
set_option maxHeartbeats 4000000 in
/-- The region of the piece's one cut (block b25). -/
theorem nidx_region {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp)
    (ra : Int64) (t : MachineData)
    (hix : (ConLecheX86.F2.Prove.F7.IotaB.iotaIndexOkK (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "iota_index_ok"))
    (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (ty : Handle) :
    (nidx_cuts W K n x R ra t g ty).Region ((cutsC W K n x R ra t).Tgt (Post W K n x R ra t) 1) () := by
  xenter hk
  obtain ⟨hin, hfrb, hmb, hmb2, hmn, hsplb, hlim, hty, hmIrP, hdi, hsi, hdx, hcx, h8, hrun⟩ := hpre
  obtain ⟨harea, hfw, hB, hS, hwB, hacc, hxacc, hregs, hslack, hlimt, hfb⟩ := inpre_facts W K n x t hin
  obtain ⟨hT, hbp, hsp, h14, h15, hdf, hkept, hal, hlo, hsf, hrep, hgeo, hext, hφ, hext_pk, hfrl, hfe, hra⟩ := id hin
  obtain ⟨halt, _, ⟨⟨_, _, _, _, hφn, hφt, _, _⟩, _⟩, _, _⟩ := id hT
  obtain ⟨_, _, _, _, _, _, hbok, _, hmI1, _⟩ := id hregs
  obtain ⟨hcrec, hrule, hfind, hkm, hmvs, hhsm, hlive, happ, hvH1, hargs, hext1, hmbf⟩ := id hmb
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs24, hks, hs26⟩ := id hfe
  simp only [slot] at hs5
  have hslack' : x.lo.toNat + 1048576 ≤ x.lim.toNat := hslack
  obtain ⟨hibok, hiacc, hilen, Rst, hsplit⟩ :=
    nidx_ibuf (mI := x.a.mI) (rP := x.a.rP) hext hbok hxacc (by omega)
  have hmaj : g.major < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 (LiveE.ext hext1 hlive)
  have hmaj' := Nat.lt_iff_add_one_le.1 hmaj
  have hml : g.margs.length ≤ g.major := by simpa using ConLecheX86.Prove.F7.IotaRec.RC.nidx_args_len g.major hargs
  have hfb16 : (fb t).toNat % 16 = 0 := by omega
  obtain ⟨hmbok, hmacc⟩ := nidx_mbuf (st := g.σc.store) (lo := x.lo) (r := t.regs.rsp.toBitVec)
    (fun v hv => LiveE.ext hext1 (hmb2 _ (by rw [← hhsm]; exact List.mem_map.2 ⟨v, hv, rfl⟩)))
    (by omega) hmbf hfb16 harea (by omega) (by omega)
  have hcn : g.cnP < 2 ^ 32 := by have := s.regs.rdx.toBitVec.isLt; omega
  have hsp8 : (g.sp - 8#64).toNat = g.sp.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := g.sp.isLt; omega
  have harea8 : StackArea x.lo (g.sp - 8#64) := ConLecheX86.Prove.F7.IotaRec.RC.nidx_area harea (by rw [hsp8]; omega) (by rw [hsp8]; omega)
  have hiM : hs ((x.a.vs.take x.a.mI).drop x.a.rP) = ((hs x.a.vs).take x.a.mI).drop x.a.rP := by
    unfold hs; rw [List.map_drop, List.map_take]
  simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf]
  rw [← hbp, hsplit]
  xrun hk stops ["iota_rec__ok", "iota_rec__none"]
  xcallK2 hix with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x g.xc g.σc g.φc
    (⟨ty, g.mb, g.mvs, g.cnP, x.a.buf + BitVec.ofNat 64 (4 * x.a.rP), (x.a.vs.take x.a.mI).drop x.a.rP, x.a.d,
      x.a.mI, x.a.rP⟩ : IotaB.IdxA)) (frame := F1)
  case hmem =>
    simp only [KAt, ConLecheX86.F2.Prove.F7.KArgs.next, IotaB.indexSig, hsp]
    xent
  case h14 => exact hS
  case h15 => exact hB
  case hregs => exact ⟨hdi, hsi, hdx, hcn, hcx, by rw [hilen]; exact h8, hs5, hmIrP, hty, hmbok, hibok⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφn
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hslack
  case hneed =>
    show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
    rw [hsp]; omega
  case hacc => exact hacc
  case hxacc => exact ⟨hmacc, hiacc⟩
  case harea =>
    show StackArea x.lo (s.regs.rsp.toBitVec - 8#64)
    rw [hsp]; exact harea8
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsp]; exact hal
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (Or.inl (by
      unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC
      rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
      exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (ConLecheX86.Prove.F7.IotaRec.RC.nidx_end_any hm' (by xent)))))
  case hret =>
    intro s1 v σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext2 hφ1 hext2_pk
    have hm1' : iotaIndexOkHF2 x.fe x.e (K x.fe n x.e) x.a.d x.a.mI x.a.rP g.cnP ty g.margs
        (((hs x.a.vs).take x.a.mI).drop x.a.rP) g.σc = .ok (v, σ1) := by
      rw [← hhsm, ← hiM]; exact hm1
    rw [RM.bind_ok hm1'] at hrun
    simp only [KAt]
    xrun hk stops ["iota_rec__ok", "iota_rec__none"]
    ·
      rename_i _ hz
      have hv : v = false := resB_false hres1 hz
      subst hv
      refine ConLecheX86.Prove.F7.IotaRec.RC.nidx_lift ?_
      xcut (.none { g with xc := x1, σc := σ1, φc := φ1 })
      · exact ⟨⟨hT, hbp, hsp, h14, h15, rfl, hkept, hal, hlo, hsf, hrep1, hgeo.trans hgeo1, hext.trans hext2,
          Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk hext2_pk), hfrl, hfe, hra⟩, by rw [hrun]; rfl⟩
      · have hok : m ⊨ InMem W x R ra t { g with xc := x1, σc := σ1, φc := φ1 }
            (memRegion g.sp (g.mb.toNat - g.sp.toNat) ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs) := by
          simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf]
          rw [← hbp, hsplit]
          simp only [IotaB.indexSig, hsp] at hm
          xsep hm
        exact SepProp.Satisfies.mono (nidx_ok_none W hsplb hmbf) hok
    ·
      rename_i _ hz
      have hv : v = true := resB_true hres1 hz
      subst hv
      refine ConLecheX86.Prove.F7.IotaRec.RC.nidx_lift ?_
      xcut (.ok { g with xc := x1, σc := σ1, φc := φ1 })
      · exact ⟨⟨hT, hbp, hsp, h14, h15, rfl, hkept, hal, hlo, hsf, hrep1, hgeo.trans hgeo1, hext.trans hext2,
          Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk hext2_pk), hfrl, hfe, hra⟩, hfrb, ⟨hcrec, hrule, hfind, hkm, hmvs, hhsm, hlive, happ, hvH1,
          hargs, hext1.trans hext2, hmbf⟩, hmb2, hmn, hsplb, hlim, by rw [hrun]; rfl⟩
      · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf]
        rw [← hbp, hsplit]
        simp only [IotaB.indexSig, hsp] at hm
        xsep hm

set_option x86wp.loop.litIndex true in
set_option maxHeartbeats 4000000 in
/-- **From `iota_rec__nidx`** (block b25): `iota_index_ok`, then `iota_rec__ok` (answer 1) or `iota_rec__none`
(answer 0). -/
theorem r_nidx {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp)
    (ra : Int64) (t : MachineData)
    (hix : (ConLecheX86.F2.Prove.F7.IotaB.iotaIndexOkK (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "iota_index_ok"))
    (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (ty : Handle) (s : MachineData) (hpre : NidxPre W K n x t g ty s) (m : DataMem)
    (hm : m ⊨ InMem W x R ra t g (memRegion g.sp (g.mb.toNat - g.sp.toNat) ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs)) :
    Runs (Kraken.Labels.label! "iota_rec__nidx") { s with dmem := m }
      ((cutsC W K n x R ra t).Tgt (Post W K n x R ra t) 1) := by
  exact (nidx_cuts W K n x R ra t g ty).runs_label (fun | () => nidx_region W K hk n x R ra t hix g ty) () rfl
    hpre hm

omit [XHost] in
set_option maxRecDepth 100000 in
theorem deqmin_off : (b0 ++ b1 ++ ConLecheX86.Prove.F7.IotaRec.b2 ++ ConLecheX86.Prove.F7.IotaRec.b3 ++ ConLecheX86.Prove.F7.IotaRec.b4 ++ ConLecheX86.Prove.F7.IotaRec.b5 ++ ConLecheX86.Prove.F7.IotaRec.b6 ++ ConLecheX86.Prove.F7.IotaRec.b7 ++ ConLecheX86.Prove.F7.IotaRec.b8 ++ ConLecheX86.Prove.F7.IotaRec.b9 ++ ConLecheX86.Prove.F7.IotaRec.b10 ++ ConLecheX86.Prove.F7.IotaRec.b11 ++ ConLecheX86.Prove.F7.IotaRec.b12 ++ b13 ++ ConLecheX86.Prove.F7.IotaRec.b14 ++
    b14c ++ b15 ++ ConLecheX86.Prove.F7.IotaRec.b16 ++ ConLecheX86.Prove.F7.IotaRec.b17 ++ b18 ++ ConLecheX86.Prove.F7.IotaRec.b19 ++ ConLecheX86.Prove.F7.IotaRec.b20 ++ ConLecheX86.Prove.F7.IotaRec.b21 ++ ConLecheX86.Prove.F7.IotaRec.b22 ++ ConLecheX86.Prove.F7.IotaRec.b23).length = 280 := by rfl

/-- `b24` (`iota_rec__deqmin`) sits at `k + 280` of the code at `k`. -/
theorem deqmin_infix {k : Nat} (hk : XInfixAt code k) : XInfixAt ConLecheX86.Prove.F7.IotaRec.b24 (k + 280) := by
  have hk1 : XInfixAt (b0 ++ b1 ++ ConLecheX86.Prove.F7.IotaRec.b2 ++ ConLecheX86.Prove.F7.IotaRec.b3 ++ ConLecheX86.Prove.F7.IotaRec.b4 ++ ConLecheX86.Prove.F7.IotaRec.b5 ++ ConLecheX86.Prove.F7.IotaRec.b6 ++ ConLecheX86.Prove.F7.IotaRec.b7 ++ ConLecheX86.Prove.F7.IotaRec.b8 ++ ConLecheX86.Prove.F7.IotaRec.b9 ++ ConLecheX86.Prove.F7.IotaRec.b10 ++ ConLecheX86.Prove.F7.IotaRec.b11 ++ ConLecheX86.Prove.F7.IotaRec.b12 ++ b13 ++ ConLecheX86.Prove.F7.IotaRec.b14 ++
      b14c ++ b15 ++ ConLecheX86.Prove.F7.IotaRec.b16 ++ ConLecheX86.Prove.F7.IotaRec.b17 ++ b18 ++ ConLecheX86.Prove.F7.IotaRec.b19 ++ ConLecheX86.Prove.F7.IotaRec.b20 ++ ConLecheX86.Prove.F7.IotaRec.b21 ++ ConLecheX86.Prove.F7.IotaRec.b22 ++ ConLecheX86.Prove.F7.IotaRec.b23 ++ ConLecheX86.Prove.F7.IotaRec.b24) k := by
    unfold code at hk
    exact infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left
      (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left hk)))))))))
  have h2 := infix_append_right hk1
  rwa [deqmin_off] at h2

omit [XHost] in
/-- A buffer's cells split at `k`. -/
theorem deqmin_split (a a' : BitVec 64) (l : List (BitVec 32)) (k : Nat) (hk : k ≤ l.length)
    (ha : a' = a + BitVec.ofNat 64 (4 * k)) : BufCells a l = BufCells a (l.take k) ∗ BufCells a' (l.drop k) := by
  unfold BufCells
  conv => lhs; rw [← List.take_append_drop k l]
  rw [pointsToWords32_append, List.length_take, Nat.min_eq_left hk, ha]

omit [XHost] in
/-- A buffer handed over: its first `k` cells too. -/
theorem deqmin_bufok_take {P : Store → Handle → Prop} {st : Store} {a : BitVec 64} {l : List (BitVec 32)}
    (h : BufOK P st a l) (k : Nat) : BufOK P st a (l.take k) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have : (l.take k).length ≤ l.length := by rw [List.length_take]; omega
  exact ⟨h1, by omega, by omega, fun v hv => h4 v (List.mem_of_mem_take hv)⟩

/-- A readable span: its prefix. -/
theorem deqmin_rd_le {a : BitVec 64} {N n : Nat} (h : RdOK a N) (hn : n ≤ N) : RdOK a n :=
  fun j hj => h j (by omega)

/-- A span of the stack area is readable. -/
theorem deqmin_rd_stack {lo r a : BitVec 64} {n : Nat} (ha : StackArea lo r) (h1 : lo.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ r.toNat) : RdOK a n := by
  obtain ⟨_, h8, hw⟩ := ha
  refine RdOK.within_wr hw ?_
  have e : (a - lo).toNat = a.toNat - lo.toNat := by
    have := a.isLt; simp only [BitVec.toNat_sub]; omega
  rw [e]; omega

omit [XHost] in
theorem deqmin_args_len {st : Store} :
    ∀ (h : Handle) (acc L : List Handle), Red.appArgsAccS st h acc = some L → L.length ≤ acc.length + h := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc L hL
    rw [Red.appArgsAccS] at hL
    split at hL
    next f a _ =>
      by_cases hf : f < h
      · simp only [hf, ↓reduceIte] at hL
        have := ih f hf (a :: acc) L hL
        have hf' : @LT.lt Nat _ f h := hf
        simp only [List.length_cons] at this
        omega
      · simp only [hf, ↓reduceIte] at hL; cases hL
    next => cases hL; omega
    next => cases hL

omit [XHost] in
theorem deqmin_none_ent {Xc : SepProp} {sp lb mb F : BitVec 64} {mvs : List (BitVec 32)}
    (hreg : Xc ∗ memRegion lb (mb.toNat - lb.toNat) ⊢ memRegion sp (mb.toNat - sp.toNat))
    (hF : mb.toNat + ConLecheX86.Prove.F7.IotaRec.rnd16 mvs.length = F.toNat) (hsm : sp.toNat ≤ mb.toNat) :
    Xc ∗ memRegion lb (mb.toNat - lb.toNat) ∗ BufCells mb mvs ∗
        memRegion (mb + BitVec.ofNat 64 (4 * mvs.length)) (ConLecheX86.Prove.F7.IotaRec.rnd16 mvs.length - 4 * mvs.length) ⊢
      memRegion sp (F.toNat - sp.toNat) := by
  have hr : 4 * mvs.length ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 mvs.length := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
  have hF' := F.isLt
  have e1 : memRegion mb (ConLecheX86.Prove.F7.IotaRec.rnd16 mvs.length) = memRegion mb (4 * mvs.length) ∗
      memRegion (mb + BitVec.ofNat 64 (4 * mvs.length)) (ConLecheX86.Prove.F7.IotaRec.rnd16 mvs.length - 4 * mvs.length) := by
    rw [← ConLecheX86.Prove.F7.IotaRec.RC.deqmin_cat (a := mb) (i := 4 * mvs.length) (j := ConLecheX86.Prove.F7.IotaRec.rnd16 mvs.length - 4 * mvs.length) rfl (by omega),
      Nat.add_sub_cancel' hr]
  have e2 : memRegion sp (F.toNat - sp.toNat) =
      memRegion sp (mb.toNat - sp.toNat) ∗ memRegion mb (ConLecheX86.Prove.F7.IotaRec.rnd16 mvs.length) := by
    rw [← ConLecheX86.Prove.F7.IotaRec.RC.deqmin_cat (a := sp) (i := mb.toNat - sp.toNat) (j := ConLecheX86.Prove.F7.IotaRec.rnd16 mvs.length) ?_ (by omega)]
    · congr 1; omega
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; have := sp.isLt; omega
  rw [e2, e1, ← sepConj_assoc Xc]
  exact sepConj_mono hreg (sepConj_mono_left (ConLecheX86.Prove.F7.IotaRec.RC.deqmin_w32 mb mvs (by omega)))

/-- `InMem` is monotone in its buffers. -/
theorem deqmin_inmem {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA} {R : SepProp} {ra : Int64} {t : MachineData}
    {g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {B1 B2 : SepProp} (h : B1 ⊢ B2) :
    InMem W x R ra t g B1 ⊢ InMem W x R ra t g B2 := by
  unfold InMem
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left h))))

omit [XHost] in
/-- A buffer's facts in a larger store. -/
theorem deqmin_bufok_ext {st st' : Store} {a : BitVec 64} {l : List (BitVec 32)} (h : BufOK LiveE st a l)
    (hx : st.Ext st') : BufOK LiveE st' a l :=
  ⟨h.1, h.2.1, h.2.2.1, fun v hv => (h.2.2.2 v hv).ext hx⟩

set_option x86wp.loop.litIndex true in
set_option maxHeartbeats 4000000 in
/-- **From `iota_rec__deqmin`** (block b24): `rdi` = the margs buffer, `rsi` = the comparands' cells, `rdx` =
`min(cnP, ncmp)`; `defeq_list`, the count test, `const_ty_at(H)`, `iota_certs_full`, the test `mI = rP`, the
arguments of `iota_index_ok`; the exits `ok`, `none`, and `iota_rec__nidx` (by `hnidx`). -/
theorem r_deqmin {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp)
    (ra : Int64) (t : MachineData)
    (hdl : (ConLecheX86.F2.Prove.F7.IotaB.defeqListK (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "defeq_list"))
    (hct : (ConLecheX86.F2.Prove.F5c.constTyAtK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0 (Kraken.Labels.label! "const_ty_at"))
    (hcf : (ConLecheX86.F2.Prove.F7.IotaB.iotaCertsFullK (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "iota_certs_full"))
    (hnidx : ∀ (g' : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (ty : Handle) (s' : MachineData), NidxPre W K n x t g' ty s' →
      ∀ m', m' ⊨ InMem W x R ra t g' (memRegion g'.sp (g'.mb.toNat - g'.sp.toNat) ∗ ConLecheX86.Prove.F7.IotaRec.Buf g'.mb g'.mvs) →
        Runs (Kraken.Labels.label! "iota_rec__nidx") { s' with dmem := m' }
          ((cutsC W K n x R ra t).Tgt (Post W K n x R ra t) 1))
    (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (cb : BitVec 64) (cs : List (BitVec 32)) (Xc Yc : SepProp) (s : MachineData)
    (hpre : DeqPre W K n x t g cb cs Xc Yc s) (hdi : s.regs.rdi.toBitVec = g.mb) (hsi : s.regs.rsi.toBitVec = cb)
    (hdx : s.regs.rdx.toBitVec.toNat = min g.cnP cs.length) (m : DataMem)
    (hm : m ⊨ InMem W x R ra t g (Xc ∗ memRegion g.lb (g.mb.toNat - g.lb.toNat) ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs)) :
    Runs (Kraken.Labels.label! "iota_rec__deqmin") { s with dmem := m }
      ((cutsC W K n x R ra t).Tgt (Post W K n x R ra t) 1) := by
  obtain ⟨hcp, h20, h21, hbok, hbacc, heq, hreg, hsplb, hrun⟩ := hpre
  obtain ⟨hin, hfrb, hmb, hmb2, hmn, hlim, h18, h19, hlvs, hhs, hlv, hus, husl, hlb, h12⟩ := hcp
  obtain ⟨harea, hfw, hB, hS, hwB, hacc, hxacc, hregs, hslack, hlimt, hfb⟩ := inpre_facts W K n x t hin
  obtain ⟨hT, hbp, hsp, h14, h15, hdf, hkept, hal, hlo, hsf, hrep, hgeo, hext, hφ, hext_pk, hfr, hfe, hra⟩ := id hin
  obtain ⟨-, -, ⟨⟨-, -, -, -, hφn, hφt, -, -⟩, -⟩, -, -⟩ := id hT
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs24, hks, hs26⟩ := id hfe
  obtain ⟨hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17⟩ := id hfrb
  obtain ⟨hcrec, hrule, hfind, hmlen, hmvlen, hmvs, hlive, happ, hvH1, hargs, hext1, hmbf⟩ := id hmb
  simp only [slot] at hs8 hs9 hs10 hs11 hs12 hs13 hs14 hs15 hs16 hs17 h20 h21
  obtain ⟨mm, hmmd⟩ : ∃ mm, mm = min g.cnP cs.length := ⟨_, rfl⟩
  have hmm1 : mm ≤ g.mvs.length := by omega
  have hmm2 : mm ≤ cs.length := by omega
  obtain ⟨mb2, hmb2d⟩ : ∃ a, a = g.mb + BitVec.ofNat 64 (4 * mm) := ⟨_, rfl⟩
  obtain ⟨cb2, hcb2d⟩ : ∃ a, a = cb + BitVec.ofNat 64 (4 * mm) := ⟨_, rfl⟩
  have hsplM := deqmin_split g.mb mb2 g.mvs mm hmm1 hmb2d
  have hsplC := deqmin_split cb cb2 cs mm hmm2 hcb2d
  have hb24 := deqmin_infix hk
  refine X86WP.Loop.region_enter hb24 (X86WP.Loop.label_head hb24 rfl) hm ?_
  simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf]
  rw [← hbp]
  have hfb16 : (fb t).toNat % 16 = 0 := by have := hT.1; omega
  have hmb16 : g.mb.toNat % 16 = 0 := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16 at hmbf; omega
  have hr16 : 4 * g.mvs.length ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 g.mvs.length := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
  have hmaj32 : @LT.lt Nat _ g.major (2 ^ 32) := (hlive.ext hext1).lt32 hrep.1.wf
  have hml32 : g.mvs.length < 2 ^ 32 := by
    have := deqmin_args_len g.major [] g.margs hargs; simp only [List.length_nil] at this
    omega
  have hmvok : BufOK LiveE g.σc.store g.mb g.mvs := by
    refine ⟨by omega, by have := (fb t).isLt; omega, hml32, fun v hv => ?_⟩
    have hv' : v.toNat ∈ g.margs := by rw [← hmvs]; exact List.mem_map_of_mem hv
    exact (hmb2 _ hv').ext hext1
  have hrdM : RdOK g.mb (4 * g.mvs.length) :=
    deqmin_rd_stack harea (by omega) (by omega)
  have hsp8 : (s.regs.rsp.toBitVec - 8#64).toNat = g.sp.toNat - 8 := by
    rw [hsp]; have := g.sp.isLt; unfold cStackSlack at hslack; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) :=
    ConLecheX86.Prove.F7.IotaRec.RC.deqmin_area harea (by rw [hsp8]; unfold cStackSlack at hslack; omega) (by rw [hsp8]; omega)
  xrun hk stops ["iota_rec__nidx"]
  xcallK2 hdl with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x g.xc g.σc g.φc
      (⟨g.mb, g.mvs.take mm, cb, cs.take mm, x.a.d⟩ : IotaB.PairA)) (frame := F1)
  case hmem =>
    refine ConLecheX86.Prove.F7.IotaRec.RC.deqmin_rep (A := BufCells x.a.buf x.a.vs ∗ Xc) (B := BufCells cb cs ∗ Yc) (F := ?Fr)
      (by rw [heq]; exact SepProp.entails_refl _) ?h1 ?h2
    case h1 => xent
    case h2 =>
      rw [hsplC, hsplM]
      simp only [KAt, IotaB.pairSig]
      rw [hsp]
      xent
  case h14 => exact hS
  case h15 => exact hB
  case hregs =>
    refine ⟨hdi, hsi, ?_, ?_, hs5, deqmin_bufok_take hmvok mm, deqmin_bufok_take hbok mm⟩
    · show s.regs.rdx.toBitVec.toNat = (g.mvs.take mm).length
      rw [hdx, List.length_take]; omega
    · simp only [List.length_take]; omega
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφn
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hslack
  case hneed =>
    show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
    rw [hsp]; unfold cStackSlack at hslack; omega
  case hacc => exact hacc
  case hxacc =>
    refine ⟨deqmin_rd_le hrdM ?_, deqmin_rd_le hbacc ?_⟩ <;> simp only [List.length_take] <;> omega
  case harea => exact harea8
  case hal => rw [hsp]; exact hal
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl ?_)
    unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC
    rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
    exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' (by rw [callEntry_r14]; exact h14) (by rw [callEntry_r15]; exact h15) hkept
      (ConLecheX86.Prove.F7.IotaRec.RC.deqmin_end_any hm' (by xent))
  case hret =>
    intro s1 r1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1' hφ1 hext1'_pk
    have hG1 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x1 := hgeo.trans hgeo1
    have hX1 : x.σ.store.Ext σ1.store := hext.trans hext1'
    have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1' hext_pk hext1'_pk)
    have hΦ1 : φ1 ≤ x.φ := Nat.le_trans hφ1 hφ
    have hrax1 : s1.regs.rax.toBitVec.toNat = r1.toNat := hres1
    have hmm3 : mm ≤ g.cnP := by omega
    have hcnp : g.cnP ≤ g.margs.length := by omega
    have hdl1 : defEqListH x.fe x.e (K x.fe n x.e) x.a.d
        ((g.margs.take g.cnP).take (min (g.margs.take g.cnP).length (hs cs).length))
        ((hs cs).take (min (g.margs.take g.cnP).length (hs cs).length)) g.σc = .ok (r1, σ1) := by
      have e1 : min (g.margs.take g.cnP).length (hs cs).length = mm := by
        simp only [List.length_take, hs, List.length_map]; omega
      rw [e1, List.take_take, Nat.min_eq_left hmm3, ← hmvs]
      simpa only [hs, List.map_take] using hm1
    have hM1 : theRun W K n x x.σ = ((if (r1 && (g.cnP == cs.length)) = true then
        segTail x.fe x.e (K x.fe n x.e) x.a.d g.cj g.usj x.a.mI x.a.rP g.cnP ((hs x.a.vs).take (x.a.mI + 1)) g.margs
        else pure false) >>= kontC W x g) σ1 := by
      rw [hrun]; unfold kontD
      refine ConLecheX86.Prove.F7.IotaRec.RC.bind_congr_run ?_
      unfold segDeq
      rw [deqR hdl1, show (g.margs.take g.cnP).length = g.cnP by rw [List.length_take]; omega,
        show (hs cs).length = cs.length by simp only [hs, List.length_map]]
    refine ConLecheX86.Prove.F7.IotaRec.RC.deqmin_ent (P' := InMem W x R ra t { g with xc := x1, σc := σ1, φc := φ1 }
      (Xc ∗ memRegion g.lb (g.mb.toNat - g.lb.toNat) ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs)) ?ent ?cont
    case ent =>
      refine ConLecheX86.Prove.F7.IotaRec.RC.deqmin_rep (A := BufCells cb cs ∗ Yc) (B := BufCells x.a.buf x.a.vs ∗ Xc) (F := ?Fr2)
        (by rw [heq]; exact SepProp.entails_refl _) ?e1 ?e2
      case e1 =>
        rw [hsplC]
        simp only [KAt, IotaB.pairSig]
        rw [hsp]
        xent
      case e2 =>
        simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf]
        rw [hsplM, ← hbp]
        xent
    case cont =>
      simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf]
      rw [← hbp]
      have hsm : g.sp.toNat ≤ g.mb.toNat := by omega
      xrun hk stops ["iota_rec__nidx"]
      ·
        rename_i hb
        have hv := resB_false hrax1 hb
        xcut (.none { g with xc := x1, σc := σ1, φc := φ1 })
        · refine ⟨⟨hT, hbp, hsp, h14, h15, rfl, hkept, hal, hlo, hsf, hrep1, hG1, hX1, hΦ1, hX1_pk, hfr, hfe, hra⟩, ?_⟩
          rw [hM1, hv]; rfl
        · refine SepProp.Satisfies.mono ?_ hm
          refine SepProp.entails_trans ?_ (deqmin_inmem W (deqmin_none_ent hreg hmbf hsm))
          simp only [InMem, Frame]; rw [← hbp]; exact SepProp.entails_refl _
      ·
        rename_i hb hne
        have hv := resB_true hrax1 hb
        have hcn : (g.cnP == cs.length) = false := by
          rw [← hs13, ← h21]
          simp only [beq_eq_false_iff_ne, ne_eq] at hne ⊢
          intro h; exact hne (BitVec.eq_of_toNat_eq h)
        xcut (.none { g with xc := x1, σc := σ1, φc := φ1 })
        · refine ⟨⟨hT, hbp, hsp, h14, h15, rfl, hkept, hal, hlo, hsf, hrep1, hG1, hX1, hΦ1, hX1_pk, hfr, hfe, hra⟩, ?_⟩
          rw [hM1, hv, hcn]; rfl
        · refine SepProp.Satisfies.mono ?_ hm
          refine SepProp.entails_trans ?_ (deqmin_inmem W (deqmin_none_ent hreg hmbf hsm))
          simp only [InMem, Frame]; rw [← hbp]; exact SepProp.entails_refl _
      · rename_i hb heq13
        have hv := resB_true hrax1 hb
        have hcn : g.cnP = cs.length := by rw [← hs13, ← h21, heq13]
        have hvH : σ1.store.viewE? g.H = some (.const g.cj g.usj) := (hext1.trans hext1').viewE? hvH1
        obtain ⟨-, -, hH32, -, -, -⟩ := const_facts hrep1.1 hvH
        have hM1' : theRun W K n x x.σ = (segTail x.fe x.e (K x.fe n x.e) x.a.d g.cj g.usj x.a.mI x.a.rP g.cnP
            ((hs x.a.vs).take (x.a.mI + 1)) g.margs >>= kontC W x g) σ1 := by
          rw [hM1, hv, show (g.cnP == cs.length) = true from beq_iff_eq.mpr hcn]; rfl
        xcallK2 hct with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x1 σ1 φ1 (⟨g.H⟩ : F5c.CK)) (frame := F2)
        case hmem =>
          simp only [KAt, emp_sepConj]
          rw [hsp]
          xent
        case h14 => exact hS
        case h15 => exact hB
        case hregs => exact ⟨zx32 hs11 hH32, g.cj, g.usj, hvH⟩
        case hrep => exact hrep1
        case hn => first | exact Nat.le_trans hΦ1 hφt | exact Nat.le_trans hΦ1 hφn
        case htop => exact Nat.le_trans hΦ1 hφt
        case hlo => exact hslack
        case hneed =>
          show x.lo.toNat + 80 + 8 ≤ s.regs.rsp.toBitVec.toNat
          rw [hsp]; unfold cStackSlack at hslack; omega
        case hacc => exact hacc.of_geom hgeo1
        case hxacc => trivial
        case harea => exact harea8
        case hal => rw [hsp]; exact hal
        case hdf => rfl
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl ?_)
          unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC
          rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
          exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' (by rw [callEntry_r14]; exact h14) (by rw [callEntry_r15]; exact h15) hkept
            (ConLecheX86.Prove.F7.IotaRec.RC.deqmin_end_any hm' (by xent))
        case hret =>
          intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
          have hG2 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x2 := hG1.trans hgeo2
          have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
          have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk)
          have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ1
          have hrax2 : s2.regs.rax.toBitVec.toNat = v2 := hres2.1
          have hlv2 : LiveE σ2.store v2 := hres2.2
          have hv232 : @LT.lt Nat _ v2 (2 ^ 32) := hlv2.lt32 hrep2.1.wf
          have hm2' : constTyAtFH x.fe (constTyComputeF2 x.fe) g.H σ1 = .ok (v2, σ2) := hm2
          refine ConLecheX86.Prove.F7.IotaRec.RC.deqmin_ent (P' := InMem W x R ra t { g with xc := x2, σc := σ2, φc := φ2 }
            (Xc ∗ memRegion g.lb (g.mb.toNat - g.lb.toNat) ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs)) ?ent2 ?cont2
          case ent2 =>
            simp only [KAt, emp_sepConj, InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf]
            rw [hsp, ← hbp]
            xent
          case cont2 =>
            simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf]
            rw [← hbp]
            xrun hk stops ["iota_rec__nidx"]
            have hw : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = v2 := zx32 hrax2 hv232
            have e5 : (g.fr.set 22 (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec))).getD 5 0#64 =
                slot g.fr 5 := slot_set_ne (by decide)
            have e15 : (g.fr.set 22 (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec))).getD 15 0#64 =
                g.mb := (slot_set_ne (by decide)).trans hs15
            have e16 : (g.fr.set 22 (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec))).getD 16 0#64 =
                slot g.fr 16 := slot_set_ne (by decide)
            have hmvok2 : BufOK LiveE σ2.store g.mb g.mvs := deqmin_bufok_ext hmvok (hext1'.trans hext2)
            xcallK2 hcf with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x2 σ2 φ2
                (⟨v2, g.mb, g.mvs, x.a.d⟩ : IotaB.TBD)) (frame := F3)
            case hmem =>
              simp only [KAt, IotaB.certsSig]
              rw [hsp]
              xent
            case h14 => exact hS
            case h15 => exact hB
            case hregs =>
              refine ⟨hw, e15, ?_, ?_, hlv2, hmvok2⟩
              · show (BitVec.toNat _) = _
                rw [e16, hmvlen]; exact hs16
              · show (BitVec.toNat _) = _
                rw [e5]; exact hs5
            case hrep => exact hrep2
            case hn => exact Nat.le_trans hΦ2 hφn
            case htop => exact Nat.le_trans hΦ2 hφt
            case hlo => exact hslack
            case hneed =>
              show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
              rw [hsp]; unfold cStackSlack at hslack; omega
            case hacc => exact (hacc.of_geom hgeo1).of_geom hgeo2
            case hxacc => exact hrdM
            case harea => exact harea8
            case hal => rw [hsp]; exact hal
            case hdf => rfl
            case hend =>
              intro ra' a' s' hg' hm'
              refine Runs.done (Or.inl ?_)
              unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC
              rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
              exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' (by rw [callEntry_r14]; exact h14) (by rw [callEntry_r15]; exact h15)
                hkept (ConLecheX86.Prove.F7.IotaRec.RC.deqmin_end_any hm' (by xent))
            case hret =>
              intro s3 c σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
              have hG3 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x3 := hG2.trans hgeo3
              have hX3 : x.σ.store.Ext σ3.store := hX2.trans hext3
              have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)
              have hΦ3 : φ3 ≤ x.φ := Nat.le_trans hφ3 hΦ2
              have hrax3 : s3.regs.rax.toBitVec.toNat = c.toNat := hres3
              have hm3' : iotaCertsFullHF2 x.fe x.e (K x.fe n x.e) x.a.d v2 (hs g.mvs) σ2 = .ok (c, σ3) := hm3
              rw [hmvs] at hm3'
              have hM2 : theRun W K n x x.σ = ((if c = true then
                  iotaIndexOkHF2 x.fe x.e (K x.fe n x.e) x.a.d x.a.mI x.a.rP g.cnP v2 g.margs
                    ((((hs x.a.vs).take (x.a.mI + 1)).take x.a.mI).drop x.a.rP)
                  else pure false) >>= kontC W x g) σ3 := by
                rw [hM1']
                refine ConLecheX86.Prove.F7.IotaRec.RC.bind_congr_run ?_
                unfold segTail
                refine (RM.bind_ok (mkE_hit hrep1.1.wf hvH)).trans ?_
                refine (RM.bind_ok hm2').trans ?_
                refine (RM.bind_ok hm3').trans ?_
                rfl
              have hfr4 : (g.fr.set 22 (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec))).length = 27 := by
                rw [List.length_set]; exact hfr
              have hfe4 := FrE.set hfe (i := 22) (by omega) (by omega)
                (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec))
              refine ConLecheX86.Prove.F7.IotaRec.RC.deqmin_ent (P' := InMem W x R ra t
                { g with xc := x3, σc := σ3, φc := φ3,
                         fr := g.fr.set 22 (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)) }
                (Xc ∗ memRegion g.lb (g.mb.toNat - g.lb.toNat) ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs)) ?ent3 ?cont3
              case ent3 =>
                simp only [KAt, IotaB.certsSig, InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf]
                rw [hsp, ← hbp]
                xent
              case cont3 =>
                simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf]
                rw [← hbp]
                have fs : ∀ i, i ≠ 22 → (g.fr.set 22 (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec))).getD i 0#64 = g.fr.getD i 0#64 :=
                  fun i hi => slot_set_ne (Ne.symm hi)
                have f22 : (g.fr.set 22 (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec))).getD 22 0#64 = (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)) := slot_set_eq (by omega)
                have hs3' : g.fr.getD 3 0#64 = x.a.buf := hs3
                have hs6' : (g.fr.getD 6 0#64).toNat = x.a.mI := hs6
                have hs7' : (g.fr.getD 7 0#64).toNat = x.a.rP := hs7
                have hextc : g.σ₁.store.Ext σ3.store := hext1.trans ((hext1'.trans hext2).trans hext3)
                xrun hk stops ["iota_rec__nidx"]
                ·
                  rename_i hb
                  have hc := resB_false hrax3 hb
                  xcut (.none { g with xc := x3, σc := σ3, φc := φ3, fr := g.fr.set 22 (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)) })
                  · refine ⟨⟨hT, hbp, hsp, h14, h15, rfl, hkept, hal, hlo, hsf, hrep3, hG3, hX3, hΦ3, hX3_pk, hfr4, hfe4, hra⟩,
                      ?_⟩
                    rw [hM2, hc]; rfl
                  · refine SepProp.Satisfies.mono ?_ hm
                    refine SepProp.entails_trans ?_ (deqmin_inmem W (deqmin_none_ent hreg hmbf hsm))
                    simp only [InMem, Frame]; rw [← hbp]; exact SepProp.entails_refl _
                ·
                  rename_i hb heq67
                  have hc := resB_true hrax3 hb
                  rw [fs 6 (by decide), fs 7 (by decide)] at heq67
                  have hmr : x.a.mI = x.a.rP := by
                    rw [← hs6', ← hs7', heq67]
                  xcut (.ok { g with xc := x3, σc := σ3, φc := φ3, fr := g.fr.set 22 (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)) })
                  · refine ⟨⟨hT, hbp, hsp, h14, h15, rfl, hkept, hal, hlo, hsf, hrep3, hG3, hX3, hΦ3, hX3_pk, hfr4, hfe4, hra⟩,
                      FrB.set hfrb (by omega) _,
                      ⟨hcrec, hrule, hfind, hmlen, hmvlen, hmvs, hlive, happ, hvH1, hargs, hextc, hmbf⟩,
                      hmb2, hmn, hsm, hlim, ?_⟩
                    rw [hM2, hc]
                    have hi : iotaIndexOkHF2 x.fe x.e (K x.fe n x.e) x.a.d x.a.mI x.a.rP g.cnP v2 g.margs
                        ((((hs x.a.vs).take (x.a.mI + 1)).take x.a.mI).drop x.a.rP) = (Pure.pure true : RM Bool) := by
                      unfold iotaIndexOkHF2; simp only [hmr, ↓reduceIte]
                    rw [hi]; rfl
                  · refine SepProp.Satisfies.mono ?_ hm
                    refine SepProp.entails_trans ?_ (deqmin_inmem W (ConLecheX86.Prove.F7.IotaRec.RC.deqmin_ok_ent hreg))
                    simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf]; rw [← hbp]; exact SepProp.entails_refl _
                ·
                  rename_i hb hne67 _ _ _ hult
                  have hc := resB_true hrax3 hb
                  rw [fs 6 (by decide), fs 7 (by decide)] at hne67 hult
                  have hmr : x.a.mI ≠ x.a.rP := by
                    intro h; rw [← hs6', ← hs7'] at h
                    simp only [beq_eq_false_iff_ne, ne_eq] at hne67; exact hne67 (BitVec.eq_of_toNat_eq h)
                  have hle : x.a.rP ≤ x.a.mI := by
                    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hult; omega
                  refine exit_runs (fun m' hm' => hnidx { g with xc := x3, σc := σ3, φc := φ3, fr := g.fr.set 22 (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)) } v2 _ ?_ m' ?_)
                  · refine ⟨⟨hT, hbp, hsp, h14, h15, rfl, hkept, hal, hlo, hsf, hrep3, hG3, hX3, hΦ3, hX3_pk, hfr4, hfe4, hra⟩,
                      FrB.set hfrb (by omega) _,
                      ⟨hcrec, hrule, hfind, hmlen, hmvlen, hmvs, hlive, happ, hvH1, hargs, hextc, hmbf⟩,
                      hmb2, hmn, hsm, hlim, hlv2.ext hext3, hmr, ?_, e15, ?_, ?_, ?_, ?_⟩
                    · show BitVec.toNat ((g.fr.set 22 (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec))).getD 22 0#64) = v2
                      rw [f22]; exact hw
                    · show BitVec.toNat (((g.fr.set 22 (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec))).getD 13 0#64 <<< 32) |||
                          (g.fr.set 22 (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec))).getD 16 0#64) = g.mvs.length + 2 ^ 32 * g.cnP
                      rw [fs 13 (by decide), fs 16 (by decide), ConLecheX86.Prove.F7.IotaRec.RC.deqmin_shl_or _ _ (by omega) (by omega)]
                      omega
                    · show (g.fr.set 22 (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec))).getD 3 0#64 + (g.fr.set 22 (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec))).getD 7 0#64 * 4#64 =
                          x.a.buf + BitVec.ofNat 64 (4 * x.a.rP)
                      rw [fs 3 (by decide), fs 7 (by decide), hs3']
                      apply BitVec.eq_of_toNat_eq
                      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hs7']
                      omega
                    · show BitVec.toNat ((g.fr.set 22 (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec))).getD 6 0#64 - (g.fr.set 22 (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec))).getD 7 0#64) =
                          x.a.mI - x.a.rP
                      rw [fs 6 (by decide), fs 7 (by decide), BitVec.toNat_sub, hs6', hs7']
                      have := (g.fr.getD 6 0#64).isLt
                      omega
                    · rw [hM2, hc, List.take_take, Nat.min_eq_left (Nat.le_succ _)]; rfl
                  · refine SepProp.Satisfies.mono ?_ hm'
                    refine SepProp.entails_trans ?_ (deqmin_inmem W (ConLecheX86.Prove.F7.IotaRec.RC.deqmin_ok_ent hreg))
                    simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf]; rw [← hbp]; exact SepProp.entails_refl _
                ·
                  rename_i hb hne67 _ _ _ hult _
                  have hc := resB_true hrax3 hb
                  rw [fs 6 (by decide), fs 7 (by decide)] at hne67 hult
                  have hmr : x.a.mI ≠ x.a.rP := by
                    intro h; rw [← hs6', ← hs7'] at h
                    simp only [beq_eq_false_iff_ne, ne_eq] at hne67; exact hne67 (BitVec.eq_of_toNat_eq h)
                  have hlt : x.a.mI < x.a.rP := by
                    simp only [BitVec.ult, decide_eq_true_eq] at hult; omega
                  refine exit_runs (fun m' hm' => hnidx { g with xc := x3, σc := σ3, φc := φ3, fr := g.fr.set 22 (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)) } v2 _ ?_ m' ?_)
                  · refine ⟨⟨hT, hbp, hsp, h14, h15, rfl, hkept, hal, hlo, hsf, hrep3, hG3, hX3, hΦ3, hX3_pk, hfr4, hfe4, hra⟩,
                      FrB.set hfrb (by omega) _,
                      ⟨hcrec, hrule, hfind, hmlen, hmvlen, hmvs, hlive, happ, hvH1, hargs, hextc, hmbf⟩,
                      hmb2, hmn, hsm, hlim, hlv2.ext hext3, hmr, ?_, e15, ?_, ?_, ?_, ?_⟩
                    · show BitVec.toNat ((g.fr.set 22 (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec))).getD 22 0#64) = v2
                      rw [f22]; exact hw
                    · show BitVec.toNat (((g.fr.set 22 (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec))).getD 13 0#64 <<< 32) |||
                          (g.fr.set 22 (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec))).getD 16 0#64) = g.mvs.length + 2 ^ 32 * g.cnP
                      rw [fs 13 (by decide), fs 16 (by decide), ConLecheX86.Prove.F7.IotaRec.RC.deqmin_shl_or _ _ (by omega) (by omega)]
                      omega
                    · show (g.fr.set 22 (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec))).getD 3 0#64 + (g.fr.set 22 (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec))).getD 7 0#64 * 4#64 =
                          x.a.buf + BitVec.ofNat 64 (4 * x.a.rP)
                      rw [fs 3 (by decide), fs 7 (by decide), hs3']
                      apply BitVec.eq_of_toNat_eq
                      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hs7']
                      omega
                    · show BitVec.toNat (0#64) = x.a.mI - x.a.rP
                      simp only [BitVec.toNat_ofNat]
                      omega
                    · rw [hM2, hc, List.take_take, Nat.min_eq_left (Nat.le_succ _)]; rfl
                  · refine SepProp.Satisfies.mono ?_ hm'
                    refine SepProp.entails_trans ?_ (deqmin_inmem W (ConLecheX86.Prove.F7.IotaRec.RC.deqmin_ok_ent hreg))
                    simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf]; rw [← hbp]; exact SepProp.entails_refl _

set_option x86wp.loop.litIndex true in
set_option maxHeartbeats 4000000 in
/-- **The region of the cut `.deq`** (`iota_rec__deq`, block b23, then `r_deqmin` and `r_nidx`). -/
theorem r_deq {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp)
    (ra : Int64) (t : MachineData)
    (hdl : (ConLecheX86.F2.Prove.F7.IotaB.defeqListK (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "defeq_list"))
    (hct : (ConLecheX86.F2.Prove.F5c.constTyAtK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0 (Kraken.Labels.label! "const_ty_at"))
    (hcf : (ConLecheX86.F2.Prove.F7.IotaB.iotaCertsFullK (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "iota_certs_full"))
    (hix : (ConLecheX86.F2.Prove.F7.IotaB.iotaIndexOkK (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "iota_index_ok"))
    (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (cb : BitVec 64) (cs : List (BitVec 32)) (Xc Yc : SepProp) :
    (cutsC W K n x R ra t).Region (Post W K n x R ra t) (.deq g cb cs Xc Yc) := by
  xenter hk
  have hpre0 := hpre
  obtain ⟨hcp, h20, h21, hbok, hbacc, heq, hreg, hsplb, hrun⟩ := hpre
  have hin := hcp.1
  obtain ⟨harea, hfw, hB, hS, hwB, hacc, hxacc, hregs, hslack, hlimt, hfb⟩ := inpre_facts W K n x t hin
  have hbp : s.regs.rbp.toBitVec = fb t := hin.2.1
  have hfr : g.fr.length = 27 := hin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs24, hks, hs26⟩ := hin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17⟩ := hcp.2.1
  simp only [slot] at hs8 hs9 hs10 hs11 hs12 hs13 hs14 hs15 hs16 hs17 h20 h21
  simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf]
  rw [← hbp]
  xrun hk stops ["iota_rec__deqmin"]
  all_goals
    rename_i hc
    refine exit_runs (fun m hm => r_deqmin W K hk n x R ra t hdl hct hcf
      (fun g' ty s' hp m' hm' => r_nidx W K hk n x R ra t hix g' ty s' hp m' hm') g cb cs Xc Yc _ ?_ ?_ ?_
      ?_ m ?_)
    · exact hpre0
    · exact hs15
    · exact h20
    · show (BitVec.toNat _) = _
      simp only [BitVec.ult, decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_lt] at hc
      first | (rw [hs13]; omega) | (rw [h21]; omega)
    · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf]
      rw [← hbp]
      exact hm

end Deq

end ConLecheX86.F2.Prove.F7.IotaRec.RC
