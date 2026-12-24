import ConLecheX86.F2.Prove.F7.IotaRecC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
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
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName BufOK BufCells BufAcc hs)

namespace ConLecheX86.F2.Prove.F7.IotaRec.RC
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaRec ConLecheX86.Prove.F7.IotaRec.RC

open_if_ns ConLecheX86.F2.Prove.F7

/-- The answers after the store of `v` into cell `i`: one more answer. -/
theorem hs_take_set {cs : List (BitVec 32)} {i : Nat} {v : BitVec 32} (hi : i < cs.length) :
    hs ((cs.set i v).take (i + 1)) = hs (cs.take i) ++ [v.toNat] := by
  rw [List.take_add_one, List.take_set_of_le (Nat.le_refl i), List.getElem?_set]
  simp [hs, hi]

/-- A zero-extended u32 read back as a number. -/
theorem zx_ofNat32 {v : Nat} (h : v < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat = v := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia

section Regions

variable [XHost]

/-- **A buffer with its padding is an owned region**: the cells and the pad make `N` bytes at `a`. -/
theorem pin_buf_region (a : BitVec 64) (cs : List (BitVec 32)) {p N : Nat} (hp : 4 * cs.length + p = N)
    (hN : N ≤ 2 ^ 64) :
    (BufCells a cs ∗ memRegion (a + BitVec.ofNat 64 (4 * cs.length)) p) ⊢ memRegion a N := by
  subst hp
  rw [memRegion_split a (4 * cs.length) p (by lia)]
  exact sepConj_mono (words32_region a cs (by lia)) (SepProp.entails_refl _)

/-- Two neighbouring regions joined. -/
theorem region_join {a c : BitVec 64} {i j N : Nat} (hc : a + BitVec.ofNat 64 i = c) (hN : i + j = N)
    (h : N ≤ 2 ^ 64) : memRegion a i ∗ memRegion c j ⊢ memRegion a N := by
  subst hN; subst hc
  rw [memRegion_split a i j h]
  exact SepProp.entails_refl _

/-- The same for a store. -/
theorem pin_wpS_wr {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} {M : DataMem → Prop}
    (hw : MemWr (Satisfies P) a w v M) (k : MemWr (Satisfies P) a w v M → wpS p Q E s (Satisfies P)) :
    wpS p Q E s (Satisfies P) := k hw

theorem area_acc {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {base : BitVec 64}
    {ws : List (BitVec 64)} {lim : Nat} (hc : RecArea e base ws lim) (hr : EnvRep st V img e) (ha : EnvAcc e) :
    lim ≤ ws.length ∧ WrOK base (8 * ws.length) ∧ base.toNat + 8 * ws.length ≤ 2 ^ 64 := by
  obtain ⟨hb, hw, hl⟩ | ⟨hb, hw, hl⟩ := hc
  · subst hb; subst hw; subst hl; exact ⟨hr.et_le, ha.1, hr.eb_geom.2⟩
  · subst hb; subst hw; subst hl; exact ⟨hr.rt_le, ha.2.2.2, Nat.le_of_lt hr.rb_geom.2⟩

/-- The access check of a u32 read inside an area. -/
theorem pin_rdok_u32 {a ea : BitVec 64} {N m : Nat} (hw : WrOK a N)
    (he : ea = a + BitVec.ofNat 64 (4 * m)) (hb : 4 * m + 4 ≤ N) (hN : N ≤ 2 ^ 64) : RdOK ea 4 := by
  refine RdOK.within_wr hw ?_
  have e : ea - a = BitVec.ofNat 64 (4 * m) := by rw [he]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  lia

/-- A memory that satisfies the stronger assertion satisfies the weaker one. -/
theorem sat_mono {P Q : SepProp} {m : Mem 64} (h : Q ⊢ P) (hm : m ⊨ Q) : m ⊨ P := by
  obtain ⟨hp, hh, hk⟩ := hm
  exact ⟨hp, h hp hh, hk⟩

end Regions

/-- A u32 field is below `2 ^ 32`. -/
theorem fld32_lt (w : BitVec 64) (lo : Nat) : ConLecheX86.Prove.Store.fld w lo 32 < 2 ^ 32 :=
  Nat.mod_lt _ (Nat.two_pow_pos 32)

theorem pin_p_jbe {a b : BitVec 64} {mI rP : Nat} (ha : a.toNat = mI) (hb : b.toNat = rP) (h1 : mI + 1 < 2 ^ 64)
    (h : (a + 1#64).ult b = false) : b.toNat = min rP (mI + 1) := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_add, BitVec.toNat_ofNat] at h
  lia

theorem pin_p_lt {a b : BitVec 64} {mI rP : Nat} (ha : a.toNat = mI) (hb : b.toNat = rP) (h1 : mI + 1 < 2 ^ 64)
    (h : (a + 1#64).ult b = true) : (a + 1#64).toNat = min rP (mI + 1) := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
  lia

/-- `testq %rcx, %rcx; je` not taken: `subq $1` is the cursor `rP - 1`. -/
theorem p_sub1 {b : BitVec 64} {rP : Nat} (hb : b.toNat = rP) (h : (b == 0#64) = false) :
    (b - 1#64).toNat = rP - 1 := by
  have hz : b.toNat ≠ 0 := by
    intro h0
    rw [show b = 0#64 from BitVec.eq_of_toNat_eq (by rw [h0]; rfl)] at h
    simp at h
  have := b.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

/-- `testq %rcx, %rcx; je` taken: the cursor is 0 and so is `rP - 1`. -/
theorem p_zero {b : BitVec 64} {rP : Nat} (hb : b.toNat = rP) (h : b = 0#64) :
    b.toNat = rP - 1 := by
  have hb0 : b.toNat = 0 := by rw [h]; rfl
  lia

/-- The handles `inst_spine` is handed: the first `min rP (mI + 1)` cells of the argument buffer. -/
theorem hs_take_min (vs : List (BitVec 32)) (a b : Nat) :
    hs (vs.take (min b a)) = ((hs vs).take a).take b := by
  simp only [hs, List.map_take, List.take_take]

/-- The call's arguments with another image, state, fuel and argument. -/
def pin_re {V : KView} {α β : Type} (x : KArgs V α) (xi : KImg V) (σ : RState) (φ : Nat) (a : β) : KArgs V β :=
  { S := x.S, B := x.B, fe := x.fe, x := xi, σ := σ, φ := φ, e := x.e, lo := x.lo, lim := x.lim, a := a }

theorem pin_MB_st [XHost] {V : KView} {a : IRA} {en : EnvImg} {t : MachineData} {g : IRG V} {x' : KImg V}
    {σ' : RState} {φ' : Nat} (h : MB a en t g) (hx : g.σc.store.Ext σ'.store) :
    MB a en t { g with xc := x', σc := σ', φc := φ' } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11.trans hx, h12⟩

/-- A buffer split at its first `m` cells (what `inst_spine` is handed: the first `min rP (mI+1)` arguments). -/
theorem words32_split (a : BitVec 64) (vs : List (BitVec 32)) (m : Nat) :
    ConLecheX86.Prove.Store.pointsToWords32 a vs =
      ConLecheX86.Prove.Store.pointsToWords32 a (vs.take m) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (a + BitVec.ofNat 64 (4 * (vs.take m).length))
          (vs.drop m) := by
  conv => lhs; rw [← List.take_append_drop m vs]
  exact ConLecheX86.Prove.Store.pointsToWords32_append a _ _

/-- A level view survives a larger store. -/
theorem pin_viewL_isSome_ext {st st' : Store} (hx : st.Ext st') {h : Handle} (hd : (st.viewL? h).isSome) :
    (st'.viewL? h).isSome := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hd
  rw [hx.viewL? hu]; rfl

/-- A frame weakened under `anyHeap`. -/
theorem pin_any_drop [XHost] {F R X : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ F) (h : F ⊢ R ∗ X) :
    m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono (sepConj_mono_right h) hm
  rw [sepConj_comm R X, ← sepConj_assoc] at h1
  exact SepProp.Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) h1

section PinRegion

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- A callee's give-up is `iota_rec`'s. -/
theorem pin_post_end_of (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData)
    {t' st : MachineData} {pc : Int64} (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc st)
    (h14 : t'.regs.r14 = t.regs.r14) (h15 : t'.regs.r15 = t.regs.r15) (hk : Kept t t')
    (hm : st.dmem ⊨ anyHeap ∗ R) : Post W K n x R ra t ⟨st, pc⟩ := by
  unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC
  rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
  exact ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) h h14 h15 hk hm

set_option maxHeartbeats 8000000 in
theorem r_pin {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp)
    (ra : Int64) (t : MachineData) (nd : Nat) (hnd : nd ≤ 65536)
    (hilp : (instLPK W nd).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (his : (ConLecheX86.F2.Prove.F7.IotaB.instSpineK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst_spine"))
    (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (j : Nat) (ps : List (BitVec 32)) (lvls pins : List Handle) :
    (cutsC W K n x R ra t).Region (Post W K n x R ra t) (.pin g j ps lvls pins) := by
  xenter hk
  obtain ⟨hC, hfire, h20, h21, hsplb, hpsl, hbx, hjp, h13, hla, hlive, hrun⟩ := hpre
  obtain ⟨hIn, hfrb, hmb, hmb2, hmn, hlim, h18, h19, hlvs, hhs, hlv, hus, husl, hlbm, h12⟩ := id hC
  obtain ⟨harea, hfw, hB, hS, hwB, hacc, hxacc, hregs, hslack, hlimt, hfb⟩ := inpre_facts W K n x t hIn
  obtain ⟨hT, hbp, hsp, h14, h15, hdf, hkept, hal, hlo, hsf, hrep, hgeo, hext, hφ, hext_pk, hfr, hfe, hra⟩ := id hIn
  have hmbf : g.mb.toNat + rnd16 g.mvs.length = (fb t).toNat := hmb.2.2.2.2.2.2.2.2.2.2.2
  have hpl32 : pins.length < 2 ^ 32 := by
    rw [← listAt_count hla]; unfold u32W; exact Nat.mod_lt _ (Nat.two_pow_pos 32)
  have hmblt := g.mb.isLt
  have hlblt := g.lb.isLt
  have hlolt := x.lo.isLt
  have hr16eq : rnd16 ps.length = rnd16 pins.length := by rw [hpsl]
  have hr16p : 4 * ps.length ≤ rnd16 ps.length := by unfold rnd16; lia
  have hr16l : 4 * g.lvs.length ≤ rnd16 g.lvs.length := by unfold rnd16; lia
  have hBL : Buf g.lb g.lvs ⊢ memRegion g.lb (g.mb.toNat - g.lb.toNat) := by
    simp only [Buf]
    exact pin_buf_region g.lb g.lvs (by lia) (by lia)
  simp only [InMem, Frame, Buf, BufCells]
  rw [← hbp]
  xrun hk
  case ht =>
    rename_i heq
    have h21' : (g.fr.getD 21 0#64).toNat = pins.length := h21
    have hjn : j = pins.length := by
      have hq := congrArg BitVec.toNat heq
      rw [hbx] at hq; lia
    have hptk : ps.take j = ps := List.take_of_length_le (by lia)
    xcut (CutC.deq g g.sp ps (Buf g.sp ps)
      (BufCells x.a.buf x.a.vs ∗
        memRegion (g.sp + BitVec.ofNat 64 (4 * ps.length)) (rnd16 ps.length - 4 * ps.length)))
    · refine ⟨⟨hIn, hfrb, hmb, hmb2, hmn, hlim, h18, h19, hlvs, hhs, hlv, hus, husl, hlbm, h12⟩, h20,
        h21.trans hpsl.symm, ⟨by lia, by lia, by lia, fun v hv => ?_⟩, ?_, ?_, ?_, by lia, ?_⟩
      · exact hlive v.toNat (by simp only [hs, hptk]; exact List.mem_map_of_mem hv)
      · refine RdOK.within_wr harea.2.2 ?_
        rw [show (g.sp - x.lo).toNat = g.sp.toNat - x.lo.toNat by simp only [BitVec.toNat_sub]; lia]
        lia
      · simp only [Buf]; rw [sepConj_left_comm]
      · refine SepProp.entails_trans (sepConj_mono_left (show Buf g.sp ps ⊢ memRegion g.sp (rnd16 ps.length) from
          by simp only [Buf]; exact pin_buf_region g.sp ps (by lia) (by lia))) ?_
        refine region_join (c := g.lb) ?_ (by lia) (by lia)
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        lia
      · rw [hrun, hptk, pinR_end (by lia)]
    · refine sat_mono (SepProp.entails_trans ?_
        (inmem_mono _ _ _ _ _ _ (A := Buf g.sp ps ∗ Buf g.lb g.lvs ∗ Buf g.mb g.mvs)
          (sepConj_mono_right (sepConj_mono_left hBL)))) hm
      simp only [InMem, Frame, Buf, BufCells]
      rw [← hbp]
      xent
    · lia
  case h.hf.h.h.h.h =>
    rename_i hne
    have h21' : (g.fr.getD 21 0#64).toNat = pins.length := h21
    have hjlt : j < pins.length := by
      have hj2 : j ≠ pins.length := by
        intro he
        apply absurd hne
        simp only [beq_iff_eq, Bool.not_eq_false]
        apply BitVec.eq_of_toNat_eq
        lia
      lia
    have henv : g.xc.env = x.x.env := hgeo.2.2.1
    have hra' : RecArea g.xc.env x.a.base g.aws g.alim := by rw [henv]; exact hra.1
    obtain ⟨hlimA, hwA, hgA⟩ := area_acc hra' hrep.2.2.1.1 hacc.2.2.1
    obtain ⟨Rst, hKC⟩ := kcells_open W (S := x.S) (B := x.B) hra'
    have hpAt : u32W g.aws (2 * pinsOff g lvls + 1 + j) = pins[j] := listAt_elem hla hjlt
    have hcnt : u32W g.aws (2 * pinsOff g lvls) = pins.length := listAt_count hla
    have hlw : pinsOff g lvls + (pins.length + 2) / 2 ≤ g.alim := hla.1
    have hadr : s.regs.r13.toBitVec + s.regs.rbx.toBitVec * 4#64 + 4#64 =
        x.a.base + BitVec.ofNat 64 (4 * (2 * pinsOff g lvls + 1 + j)) := by
      rw [h13]
      have hb : s.regs.rbx.toBitVec.toNat = j := hbx
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hrdok : RdOK (s.regs.r13.toBitVec + s.regs.rbx.toBitVec * 4#64 + 4#64) 4 :=
      pin_rdok_u32 hwA hadr (by lia) (by lia)
    rw [hKC]
    refine wpS_rd (MemRd.of_words64_u32 (a := x.a.base) (ws := g.aws)
      (m := 2 * pinsOff g lvls + 1 + j) (by xent) hadr (by lia) (by lia)) (fun hrd => ?_)
    rw [hpAt] at hrd
    xnorm_at hrd
    xnorm_at hrdok
    xrun hk
    obtain ⟨hs0, hs1, hs2, hs3, hs5, hs6, hs7, hs24⟩ := id hfe
    obtain ⟨-, -, ⟨q, hs25, hq⟩, hs26⟩ := id hfrb
    have hspn : (g.sp - 8#64).toNat = g.sp.toNat - 8 := by
      have := g.sp.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      unfold cStackSlack at hslack
      lia
    have hA8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      rw [hsp]
      refine ⟨by rw [hspn]; unfold cStackSlack at hslack; lia,
        by rw [hspn]; have := g.sp.isLt; lia, ?_⟩
      rw [hspn]
      refine harea.2.2.within ?_
      rw [show (x.lo - x.lo).toNat = 0 by simp]
      unfold cStackSlack at hslack
      lia
    obtain ⟨halt, hdft, hargsT, hacc0, hlimtT⟩ := id hT
    obtain ⟨⟨h14t, h15t, hregsT, hrepx, hφn, hφt, hloT, hneedT⟩, hxiT⟩ := id hargsT
    obtain ⟨hrdi, hrsi, hrdx, hrcx, hr8, hr9, hbuf, hlsl, hmIlt, hcc, hty, hrn, hcn, hfl2⟩ := id hregsT
    xcallKX2 hilp with (pin_re x g.xc g.σc g.φc
      (⟨.env x.a.base q, .arena (x.a.us + 4), x.a.cv.lps, g.usL, pins[j]⟩ : ILA)) (frame := F1)
    case h14 => exact hS
    case h15 => exact hB
    case hrep => exact hrep
    case hn => simp only [pin_re]; lia
    case htop => simp only [pin_re]; lia
    case hlo => exact hslack
    case hneed =>
      show x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat
      rw [hsp]; unfold cStackSlack at hslack; lia
    case hacc => exact hacc
    case hxacc => exact ⟨trivial, trivial⟩
    case harea => exact hA8
    case hal => rw [hsp]; exact hal
    case hdf => exact hdf
    case hxi =>
      simp only [pin_re, ConLecheX86.F2.Prove.F7.ILA.xi, ILA.n]
      rw [show min x.a.cv.lps.length g.usL.length = x.a.cv.lps.length from by lia]
      refine ⟨?_, ?_⟩
      · rw [henv]; exact hq
      · exact ls_holds hrep.1 hus g.xc.env (by lia)
    case hregs =>
      have hpj32 : pins[j] < 2 ^ 32 := by
        rw [← hpAt]; unfold u32W; exact Nat.mod_lt _ (Nat.two_pow_pos 32)
      have hrl : g.rl ∈ x.a.rules := List.mem_of_find?_eq_some hmb.2.2.1
      have hfl := (hIn.live W K n x t).2.2.2 g.rl hrl
      rw [hfire] at hfl
      simp only [pin_re]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hfl.2 pins[j] (List.getElem_mem hjlt)⟩
      · exact hs25
      · exact (ls_addr s.regs.r15.toBitVec hs2 (ls_facts hrep.1 hus).2.2.2.1).symm
      · show (slot g.fr 26).toNat = min x.a.cv.lps.length g.usL.length
        rw [hs26]; lia
      · show (BitVec.setWidth 64 (BitVec.ofNat 32 pins[j])).toNat = pins[j]
        exact zx_ofNat32 hpj32
      · intro v hv
        exact ls_decode hrep.1.wf hus v (List.mem_of_mem_take hv)
    case hmem =>
      simp only [KAt, pin_re, ILA.xcells, KLoc.cells, sepConj_emp, emp_sepConj]
      rw [hKC, hsp]
      xent
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (pin_post_end_of W K n x R ra t hg' (by rw [callEntry_r14]; exact h14)
        (by rw [callEntry_r15]; exact h15) hkept (pin_any_drop hm' (by xent))))
    case hret =>
      intro s1 pi σ1 x1 φ1 hres1 hrr1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [pin_re] at hres1 hrr1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [KAt, pin_re, ILA.xcells, KLoc.cells, sepConj_emp, emp_sepConj]
      xrun hk
      all_goals (
        rw [words32_split x.a.buf x.a.vs (min x.a.rP (x.a.mI + 1))]
        xcallK2 his with (pin_re x x1 σ1 φ1
          (⟨pi, x.a.buf, x.a.vs.take (min x.a.rP (x.a.mI + 1)), x.a.rP - 1⟩ : IotaB.EB)) (frame := F2)
        case h14 => exact hS
        case h15 => exact hB
        case hrep => exact hrep1
        case hn => simp only [pin_re]; lia
        case htop => simp only [pin_re]; lia
        case hlo => exact hslack
        case hneed =>
          show x.lo.toNat + nd + 8 ≤ _
          rw [hsp]; unfold cStackSlack at hslack; lia
        case hacc => exact hacc.of_geom hgeo1
        case hxacc =>
          have hle : 4 * (x.a.vs.take (min x.a.rP (x.a.mI + 1))).length ≤ 4 * x.a.vs.length := by
            rw [List.length_take]; lia
          exact fun i hi => hxacc i (Nat.lt_of_lt_of_le hi hle)
        case harea => exact hA8
        case hal => rw [hsp]; exact hal
        case hdf => rfl
        case hmem =>
          simp only [KAt, pin_re, IotaB.instSpineSig, BufCells]
          rw [hsp]
          xent
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (pin_post_end_of W K n x R ra t hg' (by rw [callEntry_r14]; exact h14)
            (by rw [callEntry_r15]; exact h15) hkept (pin_any_drop hm' (by xent))))
        case hregs =>
          have hpi32 : pi < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hrr1.2
          have hrax : s1.regs.rax.toBitVec.toNat = pi := hrr1.1
          have hvs32 : x.a.vs.length < 2 ^ 32 := hbuf.2.2.1
          have hrP32 : x.a.rP < 2 ^ 32 := by
            obtain ⟨-, -, -, -, -, -, -, hrp, -, -⟩ := hra.2.2.1
            rw [← hrp]; exact fld32_lt _ _
          have hxt : x.σ.store.Ext σ1.store := hext.trans hext1
          have hxt_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
          have hlen : (x.a.vs.take (min x.a.rP (x.a.mI + 1))).length = min x.a.rP (x.a.mI + 1) := by
            rw [List.length_take]; lia
          simp only [pin_re, IotaB.instSpineSig, IotaB.EB.regsT, IotaB.EB.regs]
          refine ⟨⟨?_, hs3, ?_, hrr1.2, ⟨hbuf.1, ?_, ?_, ?_⟩⟩, ?_, by lia⟩
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = pi
            rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hrax, Nat.mod_eq_of_lt hpi32]
            exact Nat.mod_eq_of_lt (Nat.lt_trans hpi32 (by lia))
          · rw [hlen]
            first
              | exact pin_p_lt hs6 hs7 (by lia) (by assumption)
              | exact pin_p_jbe hs6 hs7 (by lia) (by assumption)
          · rw [hlen]; have := hbuf.2.1; lia
          · rw [hlen]; lia
          · exact fun v hv => LiveE.ext hxt (hbuf.2.2.2 v (List.mem_of_mem_take hv))
          · first
              | exact p_sub1 hs7 (by assumption)
              | exact p_zero hs7 (by assumption)
        case hret =>
          intro s2 pv σ2 x2 φ2 hres2 hrr2 hrep2 hgeo2 hext2 hφ2 hext2_pk
          simp only [pin_re] at hres2 hrr2 hrep2 hgeo2 hext2 hφ2 hext2_pk
          simp only [KAt, pin_re, IotaB.instSpineSig, BufCells]
          have hpv32 : pv < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep2.1.wf2 hrr2.2
          have hrax2 : s2.regs.rax.toBitVec.toNat = pv := hrr2.1
          have hxt2 : g.σc.store.Ext σ2.store := hext1.trans hext2
          have hxt2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
          have hjps : j < ps.length := by lia
          have hv32 : (BitVec.setWidth 32 s2.regs.rax.toBitVec).toNat = pv := by
            rw [BitVec.toNat_setWidth, hrax2]; exact Nat.mod_eq_of_lt hpv32
          have hadr2 : g.fr.getD 20 0#64 + s.regs.rbx.toBitVec * 4#64 = g.sp + BitVec.ofNat 64 (4 * j) := by
            rw [show g.fr.getD 20 0#64 = g.sp from h20]
            have hb : s.regs.rbx.toBitVec.toNat = j := hbx
            ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          have hwrok : WrOK (g.fr.getD 20 0#64 + s.regs.rbx.toBitVec * 4#64) 4 := by
            refine harea.2.2.within ?_
            rw [hadr2, show (g.sp + BitVec.ofNat 64 (4 * j) - x.lo).toNat = g.sp.toNat + 4 * j - x.lo.toNat from by
              simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
              lia]
            lia
          refine pin_wpS_wr (MemWr.of_words32_in (a := g.sp) (vs := ps) (off := 4 * j)
            (v := BitVec.setWidth 32 s2.regs.rax.toBitVec)
            (ea := g.fr.getD 20 0#64 + s.regs.rbx.toBitVec * 4#64) (by xent) ?_ (by lia) (by lia))
            (fun hw => ?_)
          case _ =>
            rw [hadr2, show g.sp + BitVec.ofNat 64 (4 * j) - g.sp = BitVec.ofNat 64 (4 * j) from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
          xnorm_at hw
          xnorm_at hwrok
          xrun hk
          have hA : hs (x.a.vs.take (min x.a.rP (x.a.mI + 1)))
              = ((hs x.a.vs).take (x.a.mI + 1)).take x.a.rP := hs_take_min x.a.vs (x.a.mI + 1) x.a.rP
          have h2s : Red.instSpineHF2 (((hs x.a.vs).take (x.a.mI + 1)).take x.a.rP) (x.a.rP - 1) pi σ1
              = .ok (pv, σ2) := by rw [← hA]; exact hres2
          xcut (CutC.pin { g with xc := x2, σc := σ2, φc := φ2 } (j + 1)
            (ps.set j (BitVec.setWidth 32 s2.regs.rax.toBitVec)) lvls pins)
          · refine ⟨⟨⟨hT, hbp, hsp, h14, h15, by first | rfl | exact hdf, hkept, hal, hlo, hsf, hrep2,
                hgeo.trans (hgeo1.trans hgeo2), hext.trans hxt2,
                Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hxt2 hext_pk hxt2_pk), hfr, hfe, hra⟩,
              hfrb, pin_MB_st hmb hxt2, hmb2, hmn, hlim, h18, h19, hlvs, hhs,
              fun v hv => pin_viewL_isSome_ext hxt2 (hlv v hv), hxt2.viewLs? hus, husl, hlbm, h12⟩,
              hfire, h20, h21, hsplb, by rw [List.length_set]; exact hpsl, ?_, by lia, h13, hla, ?_, ?_⟩
            · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
            · rw [hs_take_set hjps, hv32]
              intro v hv
              rcases List.mem_append.mp hv with h | h
              · exact LiveE.ext hxt2 (hlive v h)
              · rw [List.mem_singleton.mp h]; exact hrr2.2
            · rw [hs_take_set hjps, hv32]
              show theRun W K n x x.σ
                  = pinRest x.a.cv.lps g.usL (((hs x.a.vs).take (x.a.mI + 1)).take x.a.rP) (x.a.rP - 1) pins
                      (kontD W K n x g) (j + 1) (hs (ps.take j) ++ [pv]) σ2
              rw [hrun]
              exact pinR_step hjlt hres1 h2s
          · rw [show 4 * j / 4 = j from by lia] at hm
            refine sat_mono ?_ hm
            simp only [InMem, Frame, Buf, BufCells, List.length_set]
            rw [← hbp, hsp, words32_split x.a.buf x.a.vs (min x.a.rP (x.a.mI + 1))]
            xent
          · lia)

end PinRegion

end ConLecheX86.F2.Prove.F7.IotaRec.RC
