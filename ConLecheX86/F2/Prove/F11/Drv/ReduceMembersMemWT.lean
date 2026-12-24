import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersMemMS
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersCode
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.RappsCode
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.ReduceMembers
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.ReduceMembers

open ConLecheX86.F2.Prove.F11.Drv.ReduceMembersCode

section Machine

variable [XHost] (T : TierI)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem mem_wt {k : Nat} (hk : XInfixAt code k) (nd nw ns nq : Nat) (hle : nw ≤ nd ∧ ns ≤ nd ∧ nq ≤ nd)
    (hwt : (ConLecheX86.F2.Prove.F11.Leaf.whnfTeleK T nw).Meets 0 (Kraken.Labels.label! "ib_whnf_tele"))
    (hms : (ConLecheX86.F2.Prove.F11.Leaf.mkSortK T ns).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hct : (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T nq).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hdq : (defeqC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "defeq"))
    (a : IArgs T RMA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GM T) (u : MachineData)
    (hpre : MemRegs T nd a t u g) (hlt : g.i < a.a.p.members.length)
    (x2 : KImg T.V) (φ2 : Nat) (σ2 : RState) (rt1 : BitVec 64)
    (hrep2 : KRep T.V a.fe x2 σ2) (hgeo2 : IGeom T a.x x2) (hka2 : KAcc T.V a.S a.B x2)
    (hext2 : g.σ.store.Ext σ2.store) (hφ2 : φ2 ≤ a.φ) (hext2_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store σ2.store g.x.img x2.img)
    (hK : ∀ (σ3 σ4 σ5 σ6 : RState) (bs : List Handle) (s srt ty : Handle),
      @whnfTelescopeF2 RState T.I a.a.mode a.fe 0 (a.a.p.nP + a.a.p.members[g.i].nIdx) a.a.p.members[g.i].cvT.type [] σ2 =
        .ok ((bs, s), σ3) →
      @internSortEF2 RState T.I s σ3 = .ok (srt, σ4) →
      @closeTelescopeF2 RState T.I bs 0 srt σ4 = .ok (ty, σ5) →
      (T.K a.fe fuelTop false).defeq 0 a.a.p.members[g.i].cvT.type ty σ5 = .ok (true, σ6) →
      @reduceMemberF2 RState T.I a.a.mode a.fe a.a.p.members[g.i] a.a.p.nP g.σ =
        .ok ({ a.a.p.members[g.i] with cvT := { a.a.p.members[g.i].cvT with type := ty } }, σ6))
    (hrt1 : g.rt.toNat ≤ rt1.toNat) (hroom1 : IbRoomOK a.rb rt1 a.rl)
    (hdi : (u.regs.rdi.toBitVec.setWidth 32).toNat = a.a.p.members[g.i].cvT.type)
    (hsi : u.regs.rsi.toBitVec.toNat = (a.a.p.nP + a.a.p.members[g.i].nIdx)) (hdx : u.regs.rdx.toBitVec.toNat = 0) :
    wpS (⸨prog|
  callq ib_whnf_tele
  movq %rdx, 8(%rsp)
  movl %eax, %edi
  callq st_mk_sort
  movq 8(%rsp), %rdi
  movl 12(%rbp), %esi
  addq %r12, %rsi
  xorl %edx, %edx
  movl %eax, %ecx
  callq ib_close_tele
  movq %rax, 16(%rsp)
  movl 4(%rbp), %edi
  movl %eax, %esi
  xorl %edx, %edx
  callq defeq
  testl %eax, %eax
  je cl_reject
  movl 16(%rsp), %eax
  movl %eax, 4(%rbp)⸩)
      (fun s' =>
        Runs (Host.addrOf (k + List.length b0 + List.length b1 + List.length b2 + List.length b3 + List.length b4)) s'
          ((cuts T nd a R ra t).Tgt ((rmIC T nd).Outcome 0 a R ra t) (a.a.p.k - g.i)))
      (fun a_1 s' => Runs a_1 s' ((cuts T nd a R ra t).Tgt ((rmIC T nd).Outcome 0 a R ra t) (a.a.p.k - g.i)))
      u
      (SepProp.Satisfies (KCells T.V a.S a.B x2 ∗ KnotWords a.S a.lim φ2 false ∗ IbRoom a.S a.rb rt1 a.rl ∗
        memRegion a.lo (u.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗
        memRegion (u.regs.rsp.toBitVec + 16#64) 8 ∗ memRegion (u.regs.rsp.toBitVec + 8#64) 8 ∗
        a.a.b.cells ∗ (u.regs.rbp.toBitVec ↦₆₄* a.a.mw.drop (5 * g.i)) ∗
        memRegion (a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k))
          (g.rt.toNat - (a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k)).toNat) ∗
        memRegion g.rt (rt1.toNat - g.rt.toNat) ∗
        WKeep T ra t u.regs.rsp.toBitVec a g ∗ R)) := by
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hMsW⟩, hrbp, hr13, hr12, hik,
    hdone, hlv, hdnl, hdn1, hdn2, hrep, hgeo, hka, hext, hφ, hext_pk, hrtk, hroom⟩ := id hpre
  obtain ⟨-, -, ⟨hdi0, hIh, hSH, hIm, hml, hlive, hbtop⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  obtain ⟨hl9, hK9, hNP, -, -, -, hMS⟩ := id hSH
  obtain ⟨hnm, hty, hnI, hlps⟩ := hMsW g.i hlt
  have hmemb : a.a.p.members[g.i] ∈ a.a.p.members := List.getElem_mem hlt
  have hneed' : a.lo.toNat + (64 + nd) ≤ s0.regs.rsp.toBitVec.toNat := hneed
  have hs0t : s0.regs.rsp.toBitVec = u.regs.rsp.toBitVec + 56#64 := by rw [hs0, htsp]
  have hsN : s0.regs.rsp.toBitVec.toNat = u.regs.rsp.toBitVec.toNat + 56 := by
    have h1 := congrArg BitVec.toNat hs0t
    rw [BitVec.toNat_add] at h1; simp only [BitVec.toNat_ofNat] at h1; lia
  have harea' : StackArea a.lo (u.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show s0.regs.rsp.toBitVec - BitVec.ofNat 64 64 = u.regs.rsp.toBitVec - 8#64 by rw [hs0t]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  have hal' : u.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [← hs0] at hal16; lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (show a.lo.toNat + 56 ≤ s0.regs.rsp.toBitVec.toNat by lia)
  rw [show s0.regs.rsp.toBitVec - BitVec.ofNat 64 56 = u.regs.rsp.toBitVec by rw [hs0t]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hsr hsw
  have hrl := a.rl.isLt
  have hlty2 : LiveE σ2.store a.a.p.members[g.i].cvT.type :=
    (((hlive.1 _ hmemb).1.1).ext (hext.trans hext2)).2
  have hnP32 : a.a.p.nP < 2 ^ 32 := by rw [← hNP]; exact (hi32 a.a.hdr 1).isLt
  have hnI32 : a.a.p.members[g.i].nIdx < 2 ^ 32 := by
    rw [← hnI]; exact (hi32 a.a.mw (5 * g.i + 1)).isLt
  have hrt1acc : IbRoomAcc a.S rt1 a.rl := hra.mono (by lia) hroom1.le2
  xcallKx hwt with (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim,
      ⟨a.a.mode, a.a.p.members[g.i].cvT.type, a.a.p.nP + a.a.p.members[g.i].nIdx, 0, a.S, a.rb, rt1, a.rl⟩⟩ :
      KArgs T.V Leaf.WtA) (frame := F1)
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.KAt, Leaf.whnfTeleSig]
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    refine ⟨hdi, hsi, hdx, hlty2, ?_, ?_, hroom1⟩
    · show (0 : Nat) + (a.a.p.nP + a.a.p.members[g.i].nIdx) < 2 ^ 62
      lia
    · show (callEntry u 0).noMem.regs.r14.toBitVec = a.S
      rw [F7.callEntry_r14, h14]; exact hS
  case hp => rfl
  case hrep => exact hrep2
  case hn => exact Nat.le_trans hφ2 hφt
  case htop => exact Nat.le_trans hφ2 hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nw + 8 ≤ u.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hka2
  case hxacc => trivial
  case hiacc => exact hrt1acc
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · xdrop hm'
  case hret =>
    intro s3 v3 σ3 x3 φ3 hM3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
    obtain ⟨bs, sv⟩ := v3
    simp only [ConLecheX86.F2.Prove.F7.KAt, Leaf.whnfTeleSig, Leaf.wtTop]
    dsimp only at hM3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk ⊢
    obtain ⟨hrax3, hsv, hbsl⟩ := hres3
    simp only [emp_sepConj, sepConj_assoc, sepConj_pure_left_comm]
    refine wpS_pure_l (fun ⟨hbl, hrdx, hfit⟩ => ?_)
    have hsv32 : sv < 2 ^ 32 := liveL_lt32 hrep3.1.wf2 hsv
    have hrt3N : (rt1 + BitVec.ofNat 64 (round8 (4 * (a.a.p.nP + a.a.p.members[g.i].nIdx)))).toNat =
        rt1.toNat + round8 (4 * (a.a.p.nP + a.a.p.members[g.i].nIdx)) := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; lia
    have hr8 : round8 (4 * (a.a.p.nP + a.a.p.members[g.i].nIdx)) % 8 = 0 := by unfold round8; lia
    have hroom3 : IbRoomOK a.rb (rt1 + BitVec.ofNat 64 (round8 (4 * (a.a.p.nP + a.a.p.members[g.i].nIdx)))) a.rl :=
      ⟨by rw [hrt3N]; have := hroom1.le1; lia, by rw [hrt3N]; lia,
        by rw [hrt3N]; have := hroom1.al_top; lia, hroom1.al_lim⟩
    have hrax3' : s3.regs.rax.toBitVec.toNat = sv := hrax3
    have hrdx' : s3.regs.rdx.toBitVec = rt1 := hrdx
    xnorm
    xstep
    refine wpS_conseq (fun m hm => ?hmem2) (mem_ms T hk nd ns nq ⟨hle.2.1, hle.2.2⟩ hms hct hdq a R ra t g _
      ?hpre2 hlt x3 φ3 σ3 rt1 (rt1 + BitVec.ofNat 64 (round8 (4 * (a.a.p.nP + a.a.p.members[g.i].nIdx)))) rt1
      bs sv hrep3 (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo2 (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo3)) (hka2.of_geom hgeo3) (hext2.trans hext3)
      (Nat.le_trans hφ3 hφ2) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hext3_pk)
      (fun σ4 σ5 σ6 srt ty h1 h2 h3 => hK σ3 σ4 σ5 σ6 bs sv srt ty hM3 h1 h2 h3)
      hsv hbsl rfl hrt1 hbl rfl hfit hroom3 ?hdi2)
    case hmem2 =>
      rw [hrdx'] at hm
      exact SepProp.Satisfies.mono (by xent) hm
    case hpre2 =>
      exact MemRegs.of_eq T hpre rfl rfl rfl rfl rfl rfl rfl (by first | rfl | exact hdf)
        ⟨rfl, rfl, rfl, rfl⟩
    case hdi2 =>
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)),
        BitVec.toNat_setWidth, hrax3', Nat.mod_eq_of_lt hsv32]

end Machine

end ConLecheX86.F2.Prove.F11.Drv.ReduceMembers
