import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersMemF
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

theorem zx_toNat32 (x : BitVec 32) : (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

section Machine

variable [XHost] (T : TierI)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem mem_ct {k : Nat} (hk : XInfixAt code k) (nd nq : Nat) (hle : nq ≤ nd)
    (hct : (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T nq).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hdq : (defeqC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "defeq"))
    (a : IArgs T RMA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GM T) (u : MachineData)
    (hpre : MemRegs T nd a t u g) (hlt : g.i < a.a.p.members.length)
    (x4 : KImg T.V) (φ4 : Nat) (σ4 : RState) (rt2 rt3 v8 : BitVec 64) (bs : List Handle) (srt : Handle)
    (hrep4 : KRep T.V a.fe x4 σ4) (hgeo4 : IGeom T a.x x4) (hka4 : KAcc T.V a.S a.B x4)
    (hext4 : g.σ.store.Ext σ4.store) (hφ4 : φ4 ≤ a.φ) (hext4_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store σ4.store g.x.img x4.img)
    (hK : ∀ (σ5 σ6 : RState) (ty : Handle),
      @closeTelescopeF2 RState T.I bs 0 srt σ4 = .ok (ty, σ5) →
      (T.K a.fe fuelTop false).defeq 0 a.a.p.members[g.i].cvT.type ty σ5 = .ok (true, σ6) →
      @reduceMemberF2 RState T.I a.a.mode a.fe a.a.p.members[g.i] a.a.p.nP g.σ =
        .ok ({ a.a.p.members[g.i] with cvT := { a.a.p.members[g.i].cvT with type := ty } }, σ6))
    (hsrt : LiveE σ4.store srt) (hbs : ∀ h ∈ bs, LiveE σ4.store h)
    (hrt2 : g.rt.toNat ≤ rt2.toNat) (hbl : bs.length = (a.a.p.nP + a.a.p.members[g.i].nIdx))
    (hrt3 : rt3 = rt2 + BitVec.ofNat 64 (round8 (4 * (a.a.p.nP + a.a.p.members[g.i].nIdx))))
    (hfit : rt2.toNat + round8 (4 * (a.a.p.nP + a.a.p.members[g.i].nIdx)) ≤ a.rl.toNat)
    (hroom3 : IbRoomOK a.rb rt3 a.rl)
    (hdi : u.regs.rdi.toBitVec = rt2) (hsi : u.regs.rsi.toBitVec.toNat = (a.a.p.nP + a.a.p.members[g.i].nIdx))
    (hdx : u.regs.rdx.toBitVec.toNat = 0) (hcx : (u.regs.rcx.toBitVec.setWidth 32).toNat = srt) :
    wpS (⸨prog|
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
      (SepProp.Satisfies (KCells T.V a.S a.B x4 ∗ KnotWords a.S a.lim φ4 false ∗ IbRoom a.S a.rb rt3 a.rl ∗
        memRegion a.lo (u.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗
        memRegion (u.regs.rsp.toBitVec + 16#64) 8 ∗ ((u.regs.rsp.toBitVec + 8#64) ↦₆₄ v8) ∗
        a.a.b.cells ∗ (u.regs.rbp.toBitVec ↦₆₄* a.a.mw.drop (5 * g.i)) ∗
        memRegion (a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k))
          (g.rt.toNat - (a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k)).toNat) ∗
        memRegion g.rt (rt2.toNat - g.rt.toNat) ∗ IbList rt2 (Leaf.u32s bs) ∗
        memRegion (rt2 + BitVec.ofNat 64 (4 * (a.a.p.nP + a.a.p.members[g.i].nIdx)))
          (round8 (4 * (a.a.p.nP + a.a.p.members[g.i].nIdx)) - 4 * (a.a.p.nP + a.a.p.members[g.i].nIdx)) ∗
        WKeep T ra t u.regs.rsp.toBitVec a g ∗ R)) := by
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hMsW⟩, hrbp, hr13, hr12, hik,
    hdone, hlv, hdnl, hdn1, hdn2, hrep, hgeo, hka, hext, hφ, hext_pk, hrtk, hroom⟩ := id hpre
  obtain ⟨-, -, ⟨hdi0, hIh, hSH, hIm, hml, hlive, hbtop⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  obtain ⟨hl9, hK9, hNP, -, -, -, hMS⟩ := id hSH
  obtain ⟨hnm, hty, hnI, hlps⟩ := hMsW g.i hlt
  have hik' : g.i < a.a.p.k := hlt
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
  have hbs61 : bs.length < 2 ^ 61 := by
    have h1 := (hi32 a.a.hdr 1).isLt
    have h2 := (hi32 a.a.mw (5 * g.i + 1)).isLt
    lia
  have hr8 : 4 * bs.length ≤ round8 (4 * bs.length) := by unfold round8; lia
  have hfit' : rt2.toNat + round8 (4 * bs.length) ≤ a.rl.toNat := by rw [hbl]; exact hfit
  have hrdbs : RdOK rt2 (4 * bs.length) := by
    refine RdOK.within_wr hra.2.2.2 ?_
    rw [BitVec.toNat_sub]; lia
  xcallK hct with (⟨a.S, a.B, a.fe, x4, σ4, φ4, false, a.lo, a.lim, ⟨rt2, bs, 0, srt⟩⟩ : KArgs T.V Leaf.ClA)
    (frame := FQ)
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    exact ⟨hdi, by show u.regs.rsi.toBitVec.toNat = bs.length; rw [hbl]; exact hsi, hdx, hcx, hbs, hsrt,
      show bs.length < 2 ^ 61 from hbs61⟩
  case hrep => exact hrep4
  case hn => exact Nat.le_trans hφ4 hφt
  case htop => exact Nat.le_trans hφ4 hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nq + 8 ≤ u.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hka4
  case hxacc => exact hrdbs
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
    intro s5 ty σ5 x5 φ5 hM5 hres5 hrep5 hgeo5 hext5 hφ5 hext5_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    dsimp only at hM5 hres5 hrep5 hgeo5 hext5 hφ5 hext5_pk
    obtain ⟨hrax5, hty5⟩ := id hres5
    have hrax5' : s5.regs.rax.toBitVec.toNat = ty := hrax5
    have hty32 : ty < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep5.1.wf2 hty5
    xrun hk
    refine wpS_ent' ?_ (mem_dq T hk nd hdq a R ra t g _ ?_ hlt x5 φ5 σ5 rt2 rt3 v8
      s5.regs.rax.toBitVec bs ty hrep5
      (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo4 (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo5)) (hka4.of_geom hgeo5) (hext4.trans hext5)
      (Nat.le_trans hφ5 hφ4) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext4 hext5 hext4_pk hext5_pk) (fun σ6 h6 => hK σ5 σ6 ty hM5 h6) hty5 hrax5' hrt2 hbl hrt3 hfit hroom3
      ?_ ?_ ?_)
    · xent
    · refine MemRegs.of_eq T hpre ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        first | rfl | exact hdf | exact ⟨rfl, rfl, rfl, rfl⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32
        ((List.drop (5 * g.i) a.a.mw).getD 0 0#64 >>> 32))).toNat = _
      rw [zx_toNat32, getD_drop64, Nat.add_zero]; exact hty
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s5.regs.rax.toBitVec)).toNat = ty
      rw [zx_toNat32, BitVec.toNat_setWidth, hrax5', Nat.mod_eq_of_lt hty32]
    · rfl

end Machine

end ConLecheX86.F2.Prove.F11.Drv.ReduceMembers
