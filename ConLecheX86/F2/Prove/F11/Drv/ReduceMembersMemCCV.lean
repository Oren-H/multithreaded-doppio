import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersMemWT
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
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.Whnf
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

/-- A 32-bit value zero-extended and cut back is itself. -/
theorem ccv_sw32_zx (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)),
    Nat.mod_eq_of_lt x.isLt]

/-- The number of a 32-bit value zero-extended. -/
theorem ccv_zx_toNat (x : BitVec 32) : (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

section Machine

variable [XHost] (T : TierI)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem mem_ccv {k : Nat} (hk : XInfixAt code k) (nd nc nw ns nq : Nat)
    (hle : nc ≤ nd ∧ nw ≤ nd ∧ ns ≤ nd ∧ nq ≤ nd)
    (hcv : (ccvIC T nc).Meets 0 (Kraken.Labels.label! "check_constant_val"))
    (hwt : (ConLecheX86.F2.Prove.F11.Leaf.whnfTeleK T nw).Meets 0 (Kraken.Labels.label! "ib_whnf_tele"))
    (hms : (ConLecheX86.F2.Prove.F11.Leaf.mkSortK T ns).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hct : (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T nq).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hdq : (defeqC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "defeq"))
    (a : IArgs T RMA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GM T) (u : MachineData)
    (hpre : MemRegs T nd a t u g) (hlt : g.i < a.a.p.members.length)
    (x1 : KImg T.V) (φ1 : Nat) (σ1 : RState)
    (hrep1 : KRep T.V a.fe x1 σ1) (hgeo1 : IGeom T a.x x1) (hka1 : KAcc T.V a.S a.B x1)
    (hext1 : g.σ.store.Ext σ1.store) (hφ1 : φ1 ≤ a.φ) (hext1_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store σ1.store g.x.img x1.img)
    (hK : ∀ (σ2 σ3 σ4 σ5 σ6 : RState) (bs : List Handle) (s srt ty : Handle),
      T.I.checkConstantVal a.fe a.a.p.members[g.i].cvT false false false σ1 = .ok ((), σ2) →
      @whnfTelescopeF2 RState T.I a.a.mode a.fe 0 (a.a.p.nP + a.a.p.members[g.i].nIdx) a.a.p.members[g.i].cvT.type [] σ2 =
        .ok ((bs, s), σ3) →
      @internSortEF2 RState T.I s σ3 = .ok (srt, σ4) →
      @closeTelescopeF2 RState T.I bs 0 srt σ4 = .ok (ty, σ5) →
      (T.K a.fe fuelTop false).defeq 0 a.a.p.members[g.i].cvT.type ty σ5 = .ok (true, σ6) →
      @reduceMemberF2 RState T.I a.a.mode a.fe a.a.p.members[g.i] a.a.p.nP g.σ =
        .ok ({ a.a.p.members[g.i] with cvT := { a.a.p.members[g.i].cvT with type := ty } }, σ6))
    (hdi : u.regs.rdi.toBitVec.toNat = a.a.p.members[g.i].cvT.name)
    (hsi : u.regs.rsi.toBitVec = a.a.mw.getD (5 * g.i + 3) 0#64)
    (hdx : u.regs.rdx.toBitVec.toNat = a.a.p.members[g.i].cvT.type) (hcx : u.regs.rcx.toBitVec.toNat = 0) :
    wpS (⸨prog|
  callq check_constant_val
  movl 4(%rbp), %edi
  movl 12(%rbp), %esi
  addq %r12, %rsi
  xorl %edx, %edx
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
      (SepProp.Satisfies (KCells T.V a.S a.B x1 ∗ KnotWords a.S a.lim φ1 false ∗ IbRoom a.S a.rb g.rt a.rl ∗
        memRegion a.lo (u.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗
        memRegion (u.regs.rsp.toBitVec + 16#64) 8 ∗ memRegion (u.regs.rsp.toBitVec + 8#64) 8 ∗
        a.a.b.cells ∗ (u.regs.rbp.toBitVec ↦₆₄* a.a.mw.drop (5 * g.i)) ∗
        memRegion (a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k))
          (g.rt.toNat - (a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k)).toNat) ∗
        WKeep T ra t u.regs.rsp.toBitVec a g ∗ R)) := by
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hMsW⟩, hrbp, hr13, hr12, hik,
    hdone, hlv, hdnl, hdn1, hdn2, hrep, hgeo, hka, hext, hφ, hext_pk, hrtk, hroom⟩ := id hpre
  obtain ⟨-, -, ⟨hdi0, hIh, hSH, hIm, hml, hlive, hbtop⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  obtain ⟨hl9, hK9, hNP, -, -, -, hMS⟩ := id hSH
  obtain ⟨hnm, hty, hnI, hlps⟩ := hMsW g.i hlt
  have hik' : g.i < a.a.p.k := hlt
  have hmemb : a.a.p.members[g.i] ∈ a.a.p.members := List.getElem_mem hlt
  have hcvl : CVLive σ1.store a.a.p.members[g.i].cvT := ((hlive.1 _ hmemb).1.1).ext (hext.trans hext1)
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
  have hgl := hroom.le2
  have hrt72 : (a.rt + 72#64).toNat = a.rt.toNat + 72 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; lia
  have hrbpN : u.regs.rbp.toBitVec.toNat = a.rt.toNat + 72 + 40 * g.i := by
    rw [hrbp, BitVec.toNat_add (a.rt + 72#64), hrt72, BitVec.toNat_ofNat]; lia
  have hwm : WrOK u.regs.rbp.toBitVec (40 * (a.a.p.k - g.i)) := by
    refine hra.2.2.2.within ?_
    rw [BitVec.toNat_sub, hrbpN]; lia
  have hLl : (a.a.mw.drop (5 * g.i)).length = 5 * (a.a.p.k - g.i) := by
    rw [List.length_drop, hml]; lia
  have hnP32 : a.a.p.nP < 2 ^ 32 := by
    have h2 := (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64 >>> 32)).isLt
    first
    | (rw [← hNP]; exact BitVec.isLt _)
    | lia
  have hnI32 : a.a.p.members[g.i].nIdx < 2 ^ 32 := by
    have h1 : (BitVec.setWidth 32 (a.a.mw.getD (5 * g.i + 1) 0#64 >>> 32)).toNat =
      a.a.p.members[g.i].nIdx := hnI
    have h2 := (BitVec.setWidth 32 (a.a.mw.getD (5 * g.i + 1) 0#64 >>> 32)).isLt
    lia
  simp only [WKeep]
  xcallI hcv with (⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, g.rt, a.rl,
      ⟨a.a.p.members[g.i].cvT, a.a.b, a.a.mw.getD (5 * g.i + 3) 0#64, false, false, false⟩⟩ : IArgs T CcvA)
      (frame := F1)
  case hmem =>
    delta IAt
    simp only [ccvSig]
    first
    | xent
    | xentU
    | (dsimp only; first | xent | xentU)
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    exact ⟨hdi, hsi, hdx, hcx, hlps, hcvl, hbtop, Leaf.LiveNm.ext (hext.trans hext1) (hlive.1 _ hmemb).1.2.1,
      fun n hn => Leaf.LiveNm.ext (hext.trans hext1) ((hlive.1 _ hmemb).1.2.2 n hn)⟩
  case hrep => exact hrep1
  case htop => exact Nat.le_trans hφ1 hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nc + 8 ≤ u.regs.rsp.toBitVec.toNat; lia
  case hroom => exact hroom
  case hacc => exact hka1
  case hracc => exact hra.mono (show a.rt.toNat ≤ g.rt.toNat by lia) hgl
  case hxacc => exact hbacc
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
    intro s2 v2 σ2 x2 φ2 rt2 hM2 _ hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
    dsimp only at hM2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
    delta IAt
    simp only [ccvSig]
    have hgl2 := hroom2.le2
    have hK' : ∀ (σ3 σ4 σ5 σ6 : RState) (bs : List Handle) (s srt ty : Handle),
        @whnfTelescopeF2 RState T.I a.a.mode a.fe 0 (a.a.p.nP + a.a.p.members[g.i].nIdx)
            a.a.p.members[g.i].cvT.type [] σ2 = .ok ((bs, s), σ3) →
        @internSortEF2 RState T.I s σ3 = .ok (srt, σ4) →
        @closeTelescopeF2 RState T.I bs 0 srt σ4 = .ok (ty, σ5) →
        (T.K a.fe fuelTop false).defeq 0 a.a.p.members[g.i].cvT.type ty σ5 = .ok (true, σ6) →
        @reduceMemberF2 RState T.I a.a.mode a.fe a.a.p.members[g.i] a.a.p.nP g.σ =
          .ok ({ a.a.p.members[g.i] with cvT := { a.a.p.members[g.i].cvT with type := ty } }, σ6) :=
      fun σ3 σ4 σ5 σ6 bs sv srt ty ht hs hc hq => hK σ2 σ3 σ4 σ5 σ6 bs sv srt ty hM2 ht hs hc hq
    xrun hk
    refine wpS_ent' ?_ (mem_wt T hk nd nw ns nq ⟨hle.2.1, hle.2.2.1, hle.2.2.2⟩ hwt hms hct hdq a R ra t g _ ?_ hlt
      x2 φ2 σ2 rt2 hrep2 (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 hgeo2) hka2 (hext1.trans hext2) (Nat.le_trans hφ2 hφ1) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk) hK' hrt2
      hroom2 ?_ ?_ ?_)
    · first
      | (simp only [WKeep]; first | xent | xentU)
      | xent
      | xentU
    · refine MemRegs.of_eq T hpre ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        first | rfl | exact hdf | exact ⟨rfl, rfl, rfl, rfl⟩
    · first
      | (show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
             ((List.drop (5 * g.i) a.a.mw).getD 0 0#64 >>> 32)))).toNat = _
         rw [ccv_sw32_zx, getD_drop64, Nat.add_zero]; exact hty)
    · first
      | (show (u.regs.r12.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32
             ((List.drop (5 * g.i) a.a.mw).getD 1 0#64 >>> 32))).toNat = _
         rw [BitVec.toNat_add, ccv_zx_toNat, getD_drop64, hr12]
         have h1 : (BitVec.setWidth 32 (a.a.mw.getD (5 * g.i + 1) 0#64 >>> 32)).toNat = _ := hnI
         lia)
    · first
      | rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem mem_tocc {k : Nat} (hk : XInfixAt code k) (nd nc nw ns nq : Nat)
    (hle : nc ≤ nd ∧ nw ≤ nd ∧ ns ≤ nd ∧ nq ≤ nd) (hpins : PinsLaw T)
    (hcv : (ccvIC T nc).Meets 0 (Kraken.Labels.label! "check_constant_val"))
    (hwt : (ConLecheX86.F2.Prove.F11.Leaf.whnfTeleK T nw).Meets 0 (Kraken.Labels.label! "ib_whnf_tele"))
    (hms : (ConLecheX86.F2.Prove.F11.Leaf.mkSortK T ns).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hct : (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T nq).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hdq : (defeqC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "defeq"))
    (a : IArgs T RMA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GM T) (s : MachineData)
    (hpre : MemRegs T nd a t s g) (hlt : g.i < a.a.p.members.length)
    (s1 : MachineData) (v1 : Nat) (x1 : KImg T.V) (φ1 : Nat) (w : NodeE)
    (hM1 : @piResult RState T.I coreWalkFuel a.a.p.members[g.i].cvT.type g.σ = .ok (v1, g.σ))
    (hrep1 : KRep T.V a.fe x1 g.σ) (hgeo1 : KGeom T.V g.x x1) (hφ1 : φ1 ≤ g.φ)
    (hφ1_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store g.σ.store g.x.img x1.img) (hka1 : KAcc T.V a.S a.B x1)
    (hw : g.σ.store.viewE? v1 = some w) (hrax1 : s1.regs.rax.toBitVec.toNat = v1)
    (hix : s1.regs.rax.toBitVec.toNat < x1.img.us.length)
    (htag : (BitVec.setWidth 8 (x1.img.us.getD s1.regs.rax.toBitVec.toNat 0#32) == 3#8) = false)
    (h100 : (BitVec.setWidth 32 ((List.drop (5 * g.i) a.a.mw).getD 0 0#64) == x1.hs.getD 100 0#32) = false)
    (h19 : (BitVec.setWidth 32 ((List.drop (5 * g.i) a.a.mw).getD 0 0#64) == x1.hs.getD 19 0#32) = false)
    (h20 : (BitVec.setWidth 32 ((List.drop (5 * g.i) a.a.mw).getD 0 0#64) == x1.hs.getD 20 0#32) = false)
    (h42 : (BitVec.setWidth 32 ((List.drop (5 * g.i) a.a.mw).getD 0 0#64) == x1.hs.getD 42 0#32) = false)
    (h95 : (BitVec.setWidth 32 ((List.drop (5 * g.i) a.a.mw).getD 0 0#64) == x1.hs.getD 95 0#32) = false)
    (h97 : (BitVec.setWidth 32 ((List.drop (5 * g.i) a.a.mw).getD 0 0#64) == x1.hs.getD 97 0#32) = false)
    (h99 : (BitVec.setWidth 32 ((List.drop (5 * g.i) a.a.mw).getD 0 0#64) == x1.hs.getD 99 0#32) = false)
    (af : Bool) :
    wpS (⸨prog|
  callq check_constant_val
  movl 4(%rbp), %edi
  movl 12(%rbp), %esi
  addq %r12, %rsi
  xorl %edx, %edx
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
    {
      regs :=
        { rax := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (5 * g.i) a.a.mw).getD 0 0#64)) },
          rbx := s.regs.rbx, rcx := { toBitVec := 0#64 },
          rdx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (5 * g.i) a.a.mw).getD 0 0#64 >>> 32)) },
          rsi := { toBitVec := (List.drop (5 * g.i) a.a.mw).getD 3 0#64 },
          rdi := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (5 * g.i) a.a.mw).getD 0 0#64)) },
          rsp := s.regs.rsp, rbp := s.regs.rbp, r8 := s1.regs.r8, r9 := s1.regs.r9, r10 := s1.regs.r10,
          r11 := s1.regs.r11, r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 },
      zmms := s1.zmms, status := Flags.logic (0#32) af, df := false, dmem := s1.dmem }
    (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x1.img.us ∗
            (a.S + 72#64) ↦₆₄ BitVec.ofNat 64 x1.img.top ∗
              (a.S + 80#64) ↦₆₄ BitVec.ofNat 64 x1.img.limit ∗ ((a.S + 88#64) ↦₆₄ BitVec.ofNat 64 (x1.img.limit - 3)) ∗
                HotCellsApp2 a.S x1.img.tapp ∗
                  HotCellsLam2 a.S x1.img.tlam ∗
                    HotCellsPi2 a.S x1.img.tpi) ∗
          T.V.T.cells a.S x1.tv ∗
            T.V.envCells a.S a.B x1.env ∗
              ConLecheX86.Prove.Store.pointsToWords32 (s.regs.r14.toBitVec + 8192#64) x1.hs ∗
                T.V.keptCells a.S a.B x1.kept) ∗
        KnotWords a.S a.lim φ1 false ∗
          memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗
            ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec ∗
                (s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec ∗
                  (s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec ∗
                    (s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec ∗
                      (s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec ∗
                        memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗
                          memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗ s.regs.rsp.toBitVec ↦₆₄ a.rt) ∗
              IbRoom a.S a.rb g.rt a.rl ∗
                ROCells a.a.R ∗
                  a.a.b.cells ∗
                    a.rt ↦₆₄* hdrN a.a.hdr a.rt ∗
                      (a.rt + 72#64) ↦₆₄* g.dn ∗
                        s.regs.rbp.toBitVec ↦₆₄* List.drop (5 * g.i) a.a.mw ∗
                          memRegion (a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k))
                              (g.rt.toNat - (a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k)).toNat) ∗
                            R).Satisfies := by
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hMsW⟩, hrbp, hr13, hr12, hik,
    hdone, hlv, hdnl, hdn1, hdn2, hrep, hgeo, hka, hext, hφ, hext_pk, hrtk, hroom⟩ := id hpre
  obtain ⟨hnm, hty, hnI, hlps⟩ := hMsW g.i hlt
  have hka1' : KAcc T.V a.S a.B x1 := hka.of_geom hgeo1
  have hgeo1' : IGeom T a.x x1 := ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1)
  have hBr : a.B = s.regs.r15.toBitVec := by rw [h15, hB]
  have hlv1 : LiveE g.σ.store v1 := by
    show (g.σ.store.viewE? v1).isSome = true
    simp [hw]
  have hv32 : v1 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hlv1
  have htg : (x1.img.us.getD v1 0#32).toNat % 256 = tagOf (.e w) :=
    ConLecheX86.F2.Prove.F11.viewE_tag hrep1.1.arena hw
  have hwns : tagV w ≠ .sort := by
    refine tag_not_sort ?_
    intro h3
    have hb : (BitVec.setWidth 8 (x1.img.us.getD s1.regs.rax.toBitVec.toNat 0#32) == 3#8) = true := by
      rw [hrax1]
      refine beq_iff_eq.mpr (BitVec.eq_of_toNat_eq ?_)
      rw [h3] at htg
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      lia
    rw [htag] at hb
    exact Bool.false_ne_true hb
  have hd := decl_run T hpins (σ1 := g.σ) hrep1.2.2.2.1 hrep1.1.wf2
  have hne : ∀ j : Nat,
      (BitVec.setWidth 32 ((List.drop (5 * g.i) a.a.mw).getD 0 0#64) == x1.hs.getD j 0#32) = false →
      a.a.p.members[g.i].cvT.name ≠ (x1.hs.getD j 0#32).toNat := by
    intro j hj he
    refine beq_eq_false_iff_ne.mp hj (BitVec.eq_of_toNat_eq ?_)
    rw [getD_drop64, Nat.add_zero]
    exact hnm.trans he
  have hnc := not_pinned (hne 100 h100) (hne 19 h19) (hne 20 h20) (hne 42 h42) (hne 95 h95) (hne 97 h97) (hne 99 h99)
  refine wpS_ent' ?_ (mem_ccv T hk nd nc nw ns nq hle hcv hwt hms hct hdq a R ra t g _
    ?_ hlt x1 φ1 g.σ hrep1 hgeo1'
    hka1' (Store.Ext.refl _) (Nat.le_trans hφ1 hφ) hφ1_pk
    (fun σ2 σ3 σ4 σ5 σ6 bs sv srt ty hc ht hs hct' hq =>
      rm_headed T hM1 hw hwns hd hnc hc ht hs hct' hq)
    ?_ ?_ ?_ ?_)
  · first
    | (simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, WKeep]
       try rw [show (X86WP.Heap.pointsToWords32 a.B x1.img.us) =
           (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x1.img.us) by rw [hBr]]
       try rw [show a.S + 8192#64 = s.regs.r14.toBitVec + 8192#64 by rw [h14, hS]]
       first | xent | xentU)
  · refine MemRegs.of_eq T hpre ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | rfl | exact hdf | exact ⟨rfl, rfl, rfl, rfl⟩
  · first
    | (show (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (5 * g.i) a.a.mw).getD 0 0#64))).toNat = _
       rw [ccv_zx_toNat, getD_drop64, Nat.add_zero]; exact hnm)
  · first
    | (show (List.drop (5 * g.i) a.a.mw).getD 3 0#64 = _
       rw [getD_drop64])
  · first
    | (show (BitVec.setWidth 64 (BitVec.setWidth 32
         ((List.drop (5 * g.i) a.a.mw).getD 0 0#64 >>> 32))).toNat = _
       rw [ccv_zx_toNat, getD_drop64, Nat.add_zero]; exact hty)
  · first
    | rfl
    | simp

end Machine

end ConLecheX86.F2.Prove.F11.Drv.ReduceMembers
