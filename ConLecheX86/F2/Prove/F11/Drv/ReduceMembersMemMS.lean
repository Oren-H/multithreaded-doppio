import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersMemCT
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
theorem mem_ms {k : Nat} (hk : XInfixAt code k) (nd ns nq : Nat) (hle : ns ≤ nd ∧ nq ≤ nd)
    (hms : (ConLecheX86.F2.Prove.F11.Leaf.mkSortK T ns).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hct : (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T nq).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hdq : (defeqC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "defeq"))
    (a : IArgs T RMA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GM T) (u : MachineData)
    (hpre : MemRegs T nd a t u g) (hlt : g.i < a.a.p.members.length)
    (x3 : KImg T.V) (φ3 : Nat) (σ3 : RState) (rt2 rt3 v8 : BitVec 64) (bs : List Handle) (s : Handle)
    (hrep3 : KRep T.V a.fe x3 σ3) (hgeo3 : IGeom T a.x x3) (hka3 : KAcc T.V a.S a.B x3)
    (hext3 : g.σ.store.Ext σ3.store) (hφ3 : φ3 ≤ a.φ) (hext3_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store σ3.store g.x.img x3.img)
    (hK : ∀ (σ4 σ5 σ6 : RState) (srt ty : Handle),
      @internSortEF2 RState T.I s σ3 = .ok (srt, σ4) →
      @closeTelescopeF2 RState T.I bs 0 srt σ4 = .ok (ty, σ5) →
      (T.K a.fe fuelTop false).defeq 0 a.a.p.members[g.i].cvT.type ty σ5 = .ok (true, σ6) →
      @reduceMemberF2 RState T.I a.a.mode a.fe a.a.p.members[g.i] a.a.p.nP g.σ =
        .ok ({ a.a.p.members[g.i] with cvT := { a.a.p.members[g.i].cvT with type := ty } }, σ6))
    (hs : Leaf.LiveL σ3.store s) (hbs : ∀ h ∈ bs, LiveE σ3.store h) (hv8 : v8 = rt2)
    (hrt2 : g.rt.toNat ≤ rt2.toNat) (hbl : bs.length = (a.a.p.nP + a.a.p.members[g.i].nIdx))
    (hrt3 : rt3 = rt2 + BitVec.ofNat 64 (round8 (4 * (a.a.p.nP + a.a.p.members[g.i].nIdx))))
    (hfit : rt2.toNat + round8 (4 * (a.a.p.nP + a.a.p.members[g.i].nIdx)) ≤ a.rl.toNat)
    (hroom3 : IbRoomOK a.rb rt3 a.rl)
    (hdi : u.regs.rdi.toBitVec.toNat = s) :
    wpS (⸨prog|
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
      (SepProp.Satisfies (KCells T.V a.S a.B x3 ∗ KnotWords a.S a.lim φ3 false ∗ IbRoom a.S a.rb rt3 a.rl ∗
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
  have hneed' : a.lo.toNat + (64 + nd) ≤ s0.regs.rsp.toBitVec.toNat := hneed
  have hs0t : s0.regs.rsp.toBitVec = u.regs.rsp.toBitVec + 56#64 := by rw [hs0, htsp]
  have hsN : s0.regs.rsp.toBitVec.toNat = u.regs.rsp.toBitVec.toNat + 56 := by
    have h1 := congrArg BitVec.toNat hs0t
    rw [BitVec.toNat_add] at h1
    simp only [BitVec.toNat_ofNat] at h1
    lia
  have harea' : StackArea a.lo (u.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show s0.regs.rsp.toBitVec - BitVec.ofNat 64 64 = u.regs.rsp.toBitVec - 8#64 by rw [hs0t]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  have hal' : u.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [← hs0] at hal16; lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (show a.lo.toNat + 56 ≤ s0.regs.rsp.toBitVec.toNat by lia)
  rw [show s0.regs.rsp.toBitVec - BitVec.ofNat 64 56 = u.regs.rsp.toBitVec by rw [hs0t]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hsr hsw
  have hik' : g.i < a.a.p.k := hlt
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
  xcallK hms with (⟨a.S, a.B, a.fe, x3, σ3, φ3, false, a.lo, a.lim, ⟨s⟩⟩ : KArgs T.V N1) (frame := F5)
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs => exact ⟨hdi, hs⟩
  case hrep => exact hrep3
  case hn => exact Nat.le_trans hφ3 hφt
  case htop => exact Nat.le_trans hφ3 hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + ns + 8 ≤ u.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hka3
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · simp only [← SepProp.sepConj_assoc] at hm'
      exact SepProp.Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm'
  case hret =>
    intro s4 v4 σ4 x4 φ4 hM4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    dsimp only at hM4 hrep4 hgeo4 hext4 hφ4 hext4_pk
    obtain ⟨hrax4, hsrt4⟩ := id hres4
    have hrax4' : s4.regs.rax.toBitVec.toNat = v4 := hrax4
    have hv432 : v4 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep4.1.wf2 hsrt4
    have hb1 := (hi32 a.a.hdr 1).isLt
    have hb2 := (hi32 a.a.mw (5 * g.i + 1)).isLt
    xrun hk
    refine wpS_ent' ?_ (mem_ct T hk nd nq hle.2 hct hdq a R ra t g _ ?_ hlt x4 φ4 σ4 rt2 rt3 v8 bs v4
      hrep4 (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo3 (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo4)) (hka3.of_geom hgeo4) (hext3.trans hext4)
      (Nat.le_trans hφ4 hφ3) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext3 hext4 hext3_pk hext4_pk) (fun σ5 σ6 ty h5 h6 => hK σ4 σ5 σ6 v4 ty hM4 h5 h6) hsrt4
      (fun h hh => LiveE.ext hext4 (hbs h hh)) hrt2 hbl hrt3 hfit hroom3 ?_ ?_ ?_ ?_)
    · xent
    · refine MemRegs.of_eq T hpre ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        first | rfl | exact hdf | exact ⟨rfl, rfl, rfl, rfl⟩
    ·
      first | exact hv8 | simpa using hv8 | trace_state
    ·
      have hvv : (BitVec.setWidth 64 (BitVec.setWidth 32
          ((List.drop (5 * g.i) a.a.mw).getD 1 0#64 >>> 32))).toNat
          = (hi32 a.a.mw (5 * g.i + 1)).toNat := by
        rw [zx_toNat32, getD_drop64] <;> rfl
      first
      | (simp only [BitVec.toNat_add, hr12, hvv]; lia)
      | (simp only [BitVec.toNat_add, hvv, hr12]; lia)
      | trace_state
    ·
      first | rfl | simp | trace_state
    ·
      show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec))).toNat = v4
      have h32' : s4.regs.rax.toBitVec.toNat < 2 ^ 32 := by rw [hrax4']; exact hv432
      first
      | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      | (rw [← hrax4']; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      | (simp only [BitVec.toNat_setWidth]; lia)
      | (simp only [BitVec.toNat_setWidth, Nat.mod_mod_of_dvd, hrax4']; lia)
      | trace_state

end Machine

end ConLecheX86.F2.Prove.F11.Drv.ReduceMembers
