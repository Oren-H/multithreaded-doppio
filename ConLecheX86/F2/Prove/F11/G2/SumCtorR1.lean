import ConLecheX86.F2.Prove.F11.G2.SumCtorSeg
import ConLecheX86.F2.Prove.F11.G2.SumCtorS1
import ConLecheX86.F2.Prove.F11.G2.SumCtorS2
import ConLecheX86.F2.Prove.F11.G2.SumCtorS3
import ConLecheX86.F2.Prove.F11.Nest.PiChainRun
import ConLecheX86.F2.Prove.F11.G2.SumCtorEC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G2.SumCtorR1

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G2.SumCtor
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2

open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf
open ConLecheX86.Prove.F11.G2.SumCtor (b0 b1 b2 b4 b5 b6 sms sc St zx wpS_ent' roAcc_rd ro_agree free8 am_get_bind
  am_bind_ok am_bind_inv am_pure_inv am_pure_eq am_unwrap am_fail_ne viewApp_eq viewFVarTy_eq etag tagOf_eq
  tagOf_none getAppFn_ro getAppArgs_ro fvarTypeD_fvar structDomsB_ok viewBind_fa stripPis_ro stripBody_run cell_top
  cell_next frame88 wpS_take' Hid Hid.mk Hid.get wpS_front cells3 cells5 fr88 fr80 fr72 fr64 fr56 fr48 fr40 fr32 fr24
  fr16 fr8 seg1_wpS_pure2 seg1_out_pull)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

local syntax "xcallIEk " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallIEk $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F11.wpS_callIE _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-! ## The strip only reads -/

section StripRO

variable {σ : Type} [I : IndCtx σ]

end StripRO

section R1

variable [XHost] (T : TierI)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- **S0**: the entry to point 1, or a give-up. -/
theorem s0 {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hcv : (ConLecheX86.F2.Prove.F11.G2.SumCtor.ccvEC T nd).Meets 0 (Kraken.Labels.label! "check_constant_val"))
    (hsp : (ConLecheX86.F2.Prove.F11.G2.SumCtor.stripPisBodyEC T nd).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (hres : (ctorResidG T nd).Meets 0 (Kraken.Labels.label! "ib_struct_ctor_resid"))
    (hop : (openPisEC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (a : IArgs T SumA) (R : SepProp) (ra : Int64) (t : MachineData)
    (hs1 : ∀ (s : MachineData) (g : SG T), P1 T nd a t s g →
      wpS (b0.drop 39) (SegQ T nd k a R ra t) (SegE T nd a R ra t) s (SepProp.Satisfies (M1 T a R ra t s g))) :
    (cuts T nd a R ra t).Region ((sumC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp0, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨⟨hdi, -, hlive⟩, hi, hj, ⟨hdr, hinH, hsh, hsi, e0, hinE0, hel0, hdx⟩, hcx, htb⟩, hrep, hφ,
    hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  obtain ⟨hl9, -, hNP, hRS, hLg, hLps, hMS⟩ := id hsh
  obtain ⟨e, hinE, hel, hname, htype, -, hnidx, -, hlpsE, hcsE⟩ := hMS a.a.i hi
  have hms : a.a.p.members.getD a.a.i default = a.a.p.members[a.a.i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have hj' : a.a.j < (a.a.p.members[a.a.i]).ctors.length := hms ▸ hj
  obtain ⟨cw, hinC, hcl, hcname, hctype, hcnF, hclps⟩ := hcsE a.a.j hj'
  have hcs : (a.a.p.members[a.a.i]).ctors.getD a.a.j default = (a.a.p.members[a.a.i]).ctors[a.a.j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; rfl
  simp only [sumC, sumSig] at hmem
  delta ibXC ibC MachineData.noMem at hmem
  dsimp only at hmem
  rw [hsp0] at hmem
  have hinE' : InRO a.a.R (MsAddr hdr a.a.i) e := hinE
  have hag : e0.getD 2 0#64 = e.getD 2 0#64 :=
    ro_agree hinE0 hinE' (Q := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (KCells T.V a.S a.B a.x ∗
      KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗ a.a.b.cells ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R) (by xent) hmem 2 (by omega) (by omega)
      (by decide)
  have hdx' : s.regs.rdx.toBitVec = CsAddr hdr e a.a.j := by
    rw [hdx]; unfold CsAddr; simp only [lo32]; rw [hag]
  have hinC' : InRO a.a.R (CsAddr hdr e a.a.j) cw := hinC
  have hneed' : a.lo.toNat + (96 + nd) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h88 : a.lo.toNat + 88 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 88) h88
  have hrh : RdOK a.a.pa (8 * hdr.length) := roAcc_rd hRacc hinH
  have hre : RdOK (MsAddr hdr a.a.i) (8 * e.length) := roAcc_rd hRacc hinE'
  have hrc : RdOK (CsAddr hdr e a.a.j) (8 * cw.length) := roAcc_rd hRacc hinC'
  refine wpS_ent' (P' := (CsAddr hdr e a.a.j ↦₆₄ᵣ* cw) ∗ (a.a.pa ↦₆₄ᵣ* hdr) ∗ (MsAddr hdr a.a.i ↦₆₄ᵣ* e) ∗
    (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ KCells T.V a.S a.B a.x ∗
    KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗ ROCells a.a.R ∗ a.a.b.cells ∗
    memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 16) 8 ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 8 ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 32) 8 ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 40) 8 ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 48) 8 ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 56) 8 ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 64) 8 ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 72) 8 ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 80) 8 ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 88) 8 ∗
    memRegion a.lo ((s.regs.rsp.toBitVec - BitVec.ofNat 64 88).toNat - a.lo.toNat) ∗ R) ?_ ?_
  · simp only [sumC, sumSig]
    delta ibXC ibC MachineData.noMem
    dsimp only
    rw [← hsp0, frame88 h88]
    have hT : ROCells a.a.R ⊢ ROCells a.a.R ∗ ((a.a.pa ↦₆₄ᵣ* hdr) ∗ ((MsAddr hdr a.a.i ↦₆₄ᵣ* e) ∗
        (CsAddr hdr e a.a.j ↦₆₄ᵣ* cw))) :=
      SepProp.entails_trans (ro_take hinH) (SepProp.entails_trans (sepConj_mono_left (ro_take hinE'))
        (SepProp.entails_trans (sepConj_mono_left (sepConj_mono_left (ro_take hinC'))) (by xent)))
    refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left hT))))))) ?_
    xent
  rw [← hdi, ← hsi, ← hdx']
  rw [← hdi] at hrh hinH
  rw [← hsi] at hre hinE'
  rw [← hdx'] at hrc hinC'
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  have hsc : sc a.a = (a.a.p.members[a.a.i]).ctors[a.a.j] := by
    show (a.a.p.members.getD a.a.i default).ctors.getD a.a.j default = _
    rw [hms]; exact hcs
  have hmI : sms a.a ∈ a.a.p.members := by
    show a.a.p.members.getD a.a.i default ∈ _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have hcI : sc a.a ∈ (sms a.a).ctors := by
    show (sms a.a).ctors.getD a.a.j default ∈ _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.getElem_mem hj
  have hcvl : CVLive a.σ.store (sc a.a).1 := ((hlive.1 _ hmI).2.2 _ hcI).1
  have hcnm := ((hlive.1 _ hmI).2.2 _ hcI).2
  rw [← hsc] at hcname hctype hcnF hclps
  rw [← hms] at hname htype hnidx hlpsE
  have hr88 : (s.regs.rsp.toBitVec - 88#64).toNat = s.regs.rsp.toBitVec.toNat - 88 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := s.regs.rsp.toBitVec.isLt; omega
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 88#64 - 8#64) := by
    have := harea.below (n := 96) (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 88#64 - 8#64 by bv_omega] at this
  have hal' : (s.regs.rsp.toBitVec - 88#64).toNat % 16 = 0 := by omega
  have HH := Hid.mk (And.intro hal (And.intro hcx (And.intro hφ (And.intro hlim (And.intro hneed'
    (And.intro hNP (And.intro hname (And.intro htype (And.intro hnidx (And.intro hcname (And.intro hctype
    (And.intro hcnF (And.intro hi (And.intro hj (And.intro hr88 hal')))))))))))))))
  clear hsc hal hcx hφ hlim hneed' hNP hname htype hnidx hcname hctype hcnF hr88 hal' h88 hneed hag hdx hel0
    hinE0 e0 hcsE hMS hcs hj' hms hj hi hmem
  change wpS (⸨prog|
ib_check_sum_ctor:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $56, %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rdx, %r12
  movq %rcx, 0(%rsp)
  movl 12(%rbx), %r13d
  movl 0(%r12), %edi
  movq 16(%r12), %rsi
  movl 4(%r12), %edx
  xorl %ecx, %ecx
  callq check_constant_val
  movl 8(%r12), %edi
  addq %r13, %rdi
  movl 4(%r12), %esi
  callq ib_strip_pis_body
  testl %eax, %eax
  je cl_decline
  movl %eax, %r9d
  movl 0(%rbp), %edi
  movq 32(%rbx), %rsi
  movq %r13, %rdx
  movl 8(%r12), %ecx
  movl 12(%rbp), %r8d
  callq ib_struct_ctor_resid
  testl %eax, %eax
  je cl_reject
  movq %r13, %rdi
  movl 4(%r12), %esi
  xorl %edx, %edx
  callq ib_open_pis
  testq %rax, %rax
  je cl_decline
  movq %rax, 32(%rsp)
  movq %rdx, 8(%rsp)⸩ ++ b0.drop 39) _ _ _ _
  simp only [List.cons_append, List.nil_append]
  obtain ⟨w0, w1, w2, rfl⟩ : ∃ w0 w1 w2, cw = [w0, w1, w2] := by
    rcases cw with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, rest⟩⟩⟩⟩ <;> simp at hcl
    exact ⟨w0, w1, w2, rfl⟩
  obtain ⟨v0, v1, v2, v3, v4, rfl⟩ : ∃ v0 v1 v2 v3 v4, e = [v0, v1, v2, v3, v4] := by
    rcases e with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, rest⟩⟩⟩⟩⟩⟩ <;> simp at hel
    exact ⟨v0, v1, v2, v3, v4, rfl⟩
  simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp]
  have hwf0 : a.σ.store.WF := hrep.1.wf
  xrun hk
  xcallIEk hcv with (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl,
      ⟨(sc a.a).1, a.a.b, w2, false, false, false⟩⟩ : IArgs T CcvA) (frame := F1)
  case hxargs => trivial
  case hmem =>
    delta IAt ccvSig
    dsimp only
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    obtain ⟨-, -, -, -, -, -, -, -, -, hcname, hctype, -⟩ := HH.get
    refine ⟨?_, rfl, ?_, rfl, hclps, hcvl, htb, hcnm.1, hcnm.2⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 w0)).toNat = _
      rw [zx]; exact hcname
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (w0 >>> 32))).toNat = _
      rw [zx]; exact hctype
  case hrep => exact hrep
  case htop => exact HH.get.2.2.1
  case hlo => exact HH.get.2.2.2.1
  case hneed =>
    obtain ⟨-, -, -, -, hneed', -, -, -, -, -, -, -, -, -, hr88, -⟩ := HH.get
    show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 88#64).toNat
    omega
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra
  case hxacc => exact hbacc
  case harea => exact harea'
  case hal => exact HH.get.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ibXC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14'
    · rw [F7.callEntry_r15]; exact h15'
    · exact Satisfies.mono (by seg1Drop) hm'
  case hret =>
    intro s1 v1 σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 henv1
    cases v1
    have hφ1' : φ1 ≤ a.φ := hφ1
    have hrt1' : a.rt.toNat ≤ rt1.toNat := hrt1
    have hext1' : a.σ.store.Ext σ1.store := hext1
    have hext1'_pk := hext1_pk
    have HH1 := Hid.mk (And.intro hφ1' hrt1')
    clear hφ1 hrt1 hφ1' hrt1'
    delta IAt ccvSig
    dsimp only
    xrun hk
    xcallIEk hsp with (⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1, a.rl,
        ⟨a.a.p.nP + (sc a.a).2, (sc a.a).1.type⟩⟩ : IArgs T NE) (frame := F2)
    case hxargs => trivial
    case hmem =>
      simp only [IAt]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs =>
      obtain ⟨-, -, -, -, -, hNP, -, -, -, -, hctype, hcnF, -⟩ := HH.get
      refine ⟨?_, ?_, hcvl.2.ext hext1'⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 1 0#64 >>> 32)) +
          BitVec.setWidth 64 (BitVec.setWidth 32 w1)).toNat = a.a.p.nP + (sc a.a).2
        have e1 : (BitVec.setWidth 32 w1).toNat = (sc a.a).2 := hcnF
        have e2 : (BitVec.setWidth 32 (hdr.getD 1 0#64 >>> 32)).toNat = a.a.p.nP := hNP
        have b1 := (BitVec.setWidth 32 w1).isLt
        have b2 := (BitVec.setWidth 32 (hdr.getD 1 0#64 >>> 32)).isLt
        rw [BitVec.toNat_add, zx, zx, e1, e2]
        exact Nat.mod_eq_of_lt (by omega)
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (w0 >>> 32))).toNat = _
        rw [zx]; exact hctype
    case hrep => exact hrep1
    case htop => exact Nat.le_trans HH1.get.1 HH.get.2.2.1
    case hlo => exact HH.get.2.2.2.1
    case hneed =>
      obtain ⟨-, -, -, -, hneed', -, -, -, -, -, -, -, -, -, hr88, -⟩ := HH.get
      show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 88#64).toNat
      omega
    case hroom => exact hroom1
    case hacc => exact hka1
    case hracc => exact hra.mono HH1.get.2 hroom1.le2
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact HH.get.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ibXC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14'
      · rw [F7.callEntry_r15]; exact h15'
      · exact Satisfies.mono (by seg1Drop) hm'
    case hret =>
      intro s2 v2 σ2 x2 φ2 rt2 hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 henv2
      obtain ⟨hσ21, r, hr, rfl⟩ := stripBody_run (I := T.I) hM2
      subst σ2
      have hφ2' : φ2 ≤ φ1 := hφ2
      have hrt2' : rt1.toNat ≤ rt2.toNat := hrt2
      have HH2 := Hid.mk (And.intro hφ2' hrt2')
      clear hφ2 hrt2 hφ2' hrt2'
      simp only [IAt]
      xrun hk
      · xend
        exact ibXC.out_end T GiveUp.decline h14' h15' (by first | rfl | exact hdf) hkept (Satisfies.mono (by seg1Drop) hm)
      rename_i hnz
      obtain ⟨⟨ds, cbody⟩, rfl⟩ : ∃ q, r = some q := by
        cases r with
        | none =>
          exfalso
          have h0 : s2.regs.rax.toBitVec.toNat = 0 := hres2
          have : s2.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
          rw [this] at hnz
          simp at hnz
        | some q => exact ⟨q, rfl⟩
      obtain ⟨hrax, hlb⟩ : s2.regs.rax.toBitVec.toNat = cbody ∧ LiveE σ1.store cbody := hres2
      have hcb32 : cbody < 2 ^ 32 := ConLecheX86.Prove.F7.LiveE.lt32 hrep2.1.wf hlb
      have hbnd : 3 * (a.a.p.nP + (sc a.a).2) < 2 ^ 32 :=
        ConLecheX86.F2.Prove.F11.Nest.PiChainRun.stripPis_run_lt T hrep2.1.wf (hcvl.2.ext hext1') hr
      have hr9 : (BitVec.setWidth 32 s2.regs.rax.toBitVec).toNat = cbody := by
        rw [BitVec.toNat_setWidth, hrax]; exact Nat.mod_eq_of_lt hcb32
      clear hrax
      xcallK hres with (⟨a.S, a.B, a.fe, x2, σ1, φ2, false, a.lo, a.lim,
          ⟨a.a.R, (sms a.a).cvT.name, hdr.getD 4 0#64, a.a.p.lps, a.a.p.nP, (sc a.a).2, (sms a.a).nIdx,
            cbody⟩⟩ : KArgs T.V ResA) (frame := F3)
      case hmem =>
        delta ConLecheX86.F2.Prove.F7.KAt
        dsimp only
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs =>
        obtain ⟨-, -, -, -, -, hNP, hname, -, hnidx, -, -, hcnF, -⟩ := HH.get
        refine ⟨?_, rfl, ?_, ?_, ?_, ?_, hLps, fun n hn => LiveNm.ext hext1' (hlive.2.2 n hn),
          ((hlive.1 _ hmI).1.2.1).ext hext1', hlb, ?_, ?_, ?_⟩
        · show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 v0))).toNat = _
          rw [BitVec.toNat_setWidth, zx, Nat.mod_eq_of_lt (BitVec.isLt _)]; exact hname
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 1 0#64 >>> 32))).toNat = _
          rw [zx]; exact hNP
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 w1)).toNat = _
          rw [zx]; exact hcnF
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (v1 >>> 32))).toNat = _
          rw [zx]; exact hnidx
        · show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec))).toNat = cbody
          rw [BitVec.toNat_setWidth, zx, Nat.mod_eq_of_lt (BitVec.isLt _)]; exact hr9
        · rw [← hNP]; exact BitVec.isLt _
        · rw [← hcnF]; exact BitVec.isLt _
        · rw [← hnidx]; exact BitVec.isLt _
      case hrep => exact hrep2
      case hn => exact Nat.le_trans HH2.get.1 (Nat.le_trans HH1.get.1 HH.get.2.2.1)
      case htop => exact Nat.le_trans HH2.get.1 (Nat.le_trans HH1.get.1 HH.get.2.2.1)
      case hlo => exact HH.get.2.2.2.1
      case hneed =>
        obtain ⟨-, -, -, -, hneed', -, -, -, -, -, -, -, -, -, hr88, -⟩ := HH.get
        show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 88#64).toNat
        omega
      case hacc => exact hka2
      case hxacc => exact hRacc
      case harea => exact harea'
      case hal => exact HH.get.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ibXC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14'
        · rw [F7.callEntry_r15]; exact h15'
        · exact Satisfies.mono (by seg1Drop) hm'
      case hret =>
        intro s3 v3 σ3 x3 φ3 hM3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        have hext3' : σ1.store.Ext σ3.store := hext3
        have hext3'_pk := hext3_pk
        have hφ3' : φ3 ≤ φ2 := hφ3
        have hgeo3' : KGeom T.V x2 x3 := hgeo3
        have HH3 := Hid.mk hφ3'
        clear hφ3 hφ3'
        delta ConLecheX86.F2.Prove.F7.KAt
        dsimp only
        xrun hk
        · xend
          exact ibXC.out_end T GiveUp.reject h14' h15' (by first | rfl | exact hdf) hkept (Satisfies.mono (by seg1Drop) hm)
        have hz3 : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by assumption
        have hv3 := resB_true hres3 hz3
        subst hv3
        xcallIEk hop with (⟨a.S, a.B, a.fe, x3, σ3, φ3, a.lo, a.lim, a.rb, rt2, a.rl,
            ⟨a.a.p.nP, (sc a.a).1.type, 0⟩⟩ : IArgs T OpA) (frame := F4)
        case hxargs => trivial
        case hmem =>
          delta IAt
          dsimp only
          xent
        case h14 => exact h14
        case h15 => exact h15
        case hregs =>
          obtain ⟨-, -, -, -, -, hNP, -, -, -, -, hctype, -⟩ := HH.get
          refine ⟨?_, ?_, rfl, (hcvl.2.ext hext1').ext hext3'⟩
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 1 0#64 >>> 32))).toNat = _
            rw [zx]; exact hNP
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 (w0 >>> 32))).toNat = _
            rw [zx]; exact hctype
        case hrep => exact hrep3
        case htop => exact Nat.le_trans HH3.get (Nat.le_trans HH2.get.1 (Nat.le_trans HH1.get.1 HH.get.2.2.1))
        case hlo => exact HH.get.2.2.2.1
        case hneed =>
          obtain ⟨-, -, -, -, hneed', -, -, -, -, -, -, -, -, -, hr88, -⟩ := HH.get
          show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 88#64).toNat
          omega
        case hroom => exact hroom2
        case hacc => exact ConLecheX86.F2.Prove.F7.KAcc.of_geom hka2 hgeo3'
        case hracc => exact hra.mono (Nat.le_trans HH1.get.2 HH2.get.2) hroom2.le2
        case hxacc => trivial
        case harea => exact harea'
        case hal => exact HH.get.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (ibXC.out_end_of T hg' ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14]; exact h14'
          · rw [F7.callEntry_r15]; exact h15'
          · exact Satisfies.mono (by seg1Drop) hm'
        case hret =>
          intro s4 v4 σ4 x4 φ4 rt4 hM4 hres4 hrep4 hgeo4 hka4 hext4 hφ4 hext4_pk hrt4 hroom4 henv4
          rcases v4 with _ | ⟨cq1, cq2⟩
          · delta IAt
            dsimp only
            xrun hk
            · xend
              exact ibXC.out_end T GiveUp.decline h14' h15' (by first | rfl | exact hdf) hkept (Satisfies.mono (by seg1Drop) hm)
            · have hz : (s4.regs.rax.toBitVec == 0#64) = false := by assumption
              exfalso
              have h0 : s4.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hres4
              rw [h0] at hz; simp at hz
          · delta IAt RoomWith
            dsimp only
            refine wpS_conseq (M' := SepProp.Satisfies (⌜?φ4⌝ ∗ (⌜?ψ4⌝ ∗ ?Y4))) (fun m hm => ?k1)
              (seg1_wpS_pure2 (fun hlen4 hb4 => ?k2))
            case k1 =>
              rw [seg1_out_pull] at hm
              exact hm
            case k2 =>
              have hb4' : rt2.toNat ≤ s4.regs.rdx.toBitVec.toNat ∧
                  s4.regs.rdx.toBitVec.toNat + 4 * cq1.length ≤ rt4.toNat := hb4
              have hres4' : s4.regs.rax.toBitVec.toNat = cq2 ∧ LiveE σ4.store cq2 ∧
                  ∀ f ∈ cq1, ∃ i ty, σ4.store.viewE? f = some (.fvar i ty) ∧ LiveE σ4.store ty := hres4
              have hφ4' : φ4 ≤ φ3 := hφ4
              have hrt4' : rt2.toNat ≤ rt4.toNat := hrt4
              have hext4' : σ3.store.Ext σ4.store := hext4
              have hext4'_pk := hext4_pk
              have HH4 := Hid.mk (And.intro hφ4' (And.intro hrt4' hb4'))
              clear hb4 hres4 hφ4 hrt4 hφ4' hrt4' hb4'
              xrun hk
              · xend
                exact ibXC.out_end T GiveUp.decline h14' h15' (by first | rfl | exact hdf) hkept (Satisfies.mono (by seg1Drop) hm)
              obtain ⟨hal, hcx, hφ, hlim, hneed', hNP, hname, htype, hnidx, hcname, hctype, hcnF, hi, hj, hr88,
                hal'⟩ := HH.get
              obtain ⟨hφ1, hrt1⟩ := HH1.get
              obtain ⟨hφ2, hrt2⟩ := HH2.get
              have hφ3 := HH3.get
              obtain ⟨hφ4, hrt4, hb4⟩ := HH4.get
              have hcq32 : cq2 < 2 ^ 32 := ConLecheX86.Prove.F7.LiveE.lt32 hrep4.1.wf hres4'.2.1
              have hxr : s4.regs.rax.toBitVec = BitVec.ofNat 64 cq2 := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_ofNat, ← hres4'.1, Nat.mod_eq_of_lt (BitVec.isLt _)]
              have hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (a.a.isProp.toNat + 2 * a.a.p.large.toNat) := by
                apply BitVec.eq_of_toNat_eq
                rw [hcx, BitVec.toNat_ofNat]
                exact (Nat.mod_eq_of_lt (by cases a.a.isProp <;> cases a.a.p.large <;> decide)).symm
              have hJ : memRegion a.rt (rt1.toNat - a.rt.toNat) ∗ (memRegion rt1 (rt2.toNat - rt1.toNat) ∗
                  memRegion rt2 (s4.regs.rdx.toBitVec.toNat - rt2.toNat)) ⊢
                  memRegion a.rt (s4.regs.rdx.toBitVec.toNat - a.rt.toNat) := by
                rw [← sepConj_assoc, junk_join hrt1 hrt2, junk_join (Nat.le_trans hrt1 hrt2) hb4.1]
                exact SepProp.entails_refl _
              have hG : ((ROCells a.a.R ∗ (s.regs.rdi.toBitVec ↦₆₄ᵣ* hdr)) ∗
                  ((s.regs.rsi.toBitVec ↦₆₄ᵣ v0) ∗ (((s.regs.rsi.toBitVec + 8#64) ↦₆₄ᵣ v1) ∗
                    (((s.regs.rsi.toBitVec + 16#64) ↦₆₄ᵣ v2) ∗ (((s.regs.rsi.toBitVec + 24#64) ↦₆₄ᵣ v3) ∗
                      ((s.regs.rsi.toBitVec + 32#64) ↦₆₄ᵣ v4)))))) ∗
                  ((s.regs.rdx.toBitVec ↦₆₄ᵣ w0) ∗ (((s.regs.rdx.toBitVec + 8#64) ↦₆₄ᵣ w1) ∗
                    ((s.regs.rdx.toBitVec + 16#64) ↦₆₄ᵣ w2))) ⊢ ROCells a.a.R := by
                rw [cells5, cells3]
                exact SepProp.entails_trans (sepConj_mono_left (SepProp.entails_trans
                  (sepConj_mono_left (ro_give hinH)) (ro_give hinE'))) (ro_give hinC')
              have hlen4' : cq1.length = a.a.p.nP := hlen4
              rw [hxr, hlen4']
              refine wpS_ent' (SepProp.entails_trans ?e1 (SepProp.entails_trans
                (sepConj_mono_left (Q := ?F) (sepConj_mono hJ hG)) ?e2))
                (hs1 _ ⟨hdr, [v0, v1, v2, v3, v4], [w0, w1, w2], (cq1, cq2), s4.regs.rdx.toBitVec, ([], 0), 0#64,
                  0, [], σ4, x4, φ4, rt4⟩ ?hp)
              case e1 => xent
              case e2 =>
                delta M1 SegMem Room1 free8
                dsimp only
                try simp only [u32s]
                rw [fr88, fr80, fr72, fr64, fr56, fr48, fr40, fr32, fr24, fr16, fr8, ← hbx, ← hbp, ← h12, ← h13, ← hrcx]
                xent
              case hp =>
                refine ⟨⟨?b1, hdi, hsi, hdx', ?b5, h14', h15', rfl, hkept, ?b10, ?b11, ⟨s, hsp0, hargs, hacc⟩,
                  ?b13, ?b14, hsh, ?b16, hel, hname, htype, hnidx, ?b21, hcl, hcname, hctype, hcnF,
                  hrep4, ?geo, hka4, ?ext, ?phi, ?pk, ?rt, hroom4,
                  henv4.trans ((hgeo3.2.2.1).trans (henv2.trans henv1))⟩,
                  ⟨σ1, σ3, ds, cbody, hM1, hr, hM3, hM4⟩, hlen4', hres4'.2.1, hres4'.2.2, ?c1, ?c2, hbnd⟩
                case b1 =>
                  show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 88#64 + 88#64
                  rw [BitVec.sub_add_cancel, hsp0]
                case b5 =>
                  show (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 1 0#64 >>> 32))).toNat = _
                  rw [zx]; exact hNP
                case b10 => rw [← h14']; exact h14
                case b11 => rw [← h15']; exact h15
                case b13 => rw [← hsp0]; exact hal
                case b14 => rw [← hdi]; exact hinH
                case b16 => rw [← hsi]; exact hinE'
                case b21 => rw [← hdx']; exact hinC'
                case geo =>
                  exact IGeom.trans T (IGeom.trans T hgeo1 hgeo2) (IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo3') hgeo4)
                case ext => exact ConLecheX86.Model.Store.Ext.trans (ConLecheX86.Model.Store.Ext.trans (ConLecheX86.Model.Store.Ext.trans hext1' hext2) hext3') hext4'
                case phi => exact Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ1))
                case pk =>
                  have p12 := ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1' hext2 hext1'_pk hext2_pk
                  have p123 := ConLecheX86.F2.Prove.F7.KPadsKept.trans
                    (ConLecheX86.Model.Store.Ext.trans hext1' hext2) hext3' p12 hext3'_pk
                  exact ConLecheX86.F2.Prove.F7.KPadsKept.trans
                    (ConLecheX86.Model.Store.Ext.trans (ConLecheX86.Model.Store.Ext.trans hext1' hext2) hext3') hext4'
                    p123 hext4'_pk
                case rt => exact Nat.le_trans hrt1 (Nat.le_trans hrt2 hrt4)
                case c1 => exact Nat.le_trans hrt1 (Nat.le_trans hrt2 hb4.1)
                case c2 => rw [← hlen4']; exact hb4.2

/-- **R1 (`r_entry`)**: S0, then the three segments (`seg1_pf`, `seg2_pf`, `seg3_pf`). -/
theorem r_entry_pf {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hcv : (ConLecheX86.F2.Prove.F11.G2.SumCtor.ccvEC T nd).Meets 0 (Kraken.Labels.label! "check_constant_val"))
    (hsp : (ConLecheX86.F2.Prove.F11.G2.SumCtor.stripPisBodyEC T nd).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (hres : (ctorResidG T nd).Meets 0 (Kraken.Labels.label! "ib_struct_ctor_resid"))
    (hop : (openPisEC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hsd : (structDomsG T nd).Meets 0 (Kraken.Labels.label! "ib_check_struct_doms"))
    (hpl : (paramLevelsG T nd).Meets 0 (Kraken.Labels.label! "ib_param_levels"))
    (hmc : (mkConstK T nd).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (hsl : (spineLenK T nd).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hal : (allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsf : (spineFillG T nd).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (a : IArgs T SumA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd a R ra t).Region ((sumC T nd).Outcome 0 a R ra t) .entry :=
  s0 T hk nd hcv hsp hres hop a R ra t (fun s g hp =>
    seg1_pf (T := T) hk nd hop hsd a R ra t (fun s g hp =>
      seg2_pf (T := T) hk nd hpl hmc hsl a R ra t (fun s g hp =>
        seg3_pf (T := T) hk nd hal hsf a R ra t s g hp) s g hp) s g hp)

end R1

end ConLecheX86.F2.Prove.F11.G2.SumCtor
