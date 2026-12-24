import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersStep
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
import ConLecheX86.F2.Prove.F11.InstPisWithModel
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

/-- The low half of a word after a 32-bit store at byte 4 is the old low half. -/
theorem putW4_lo (x : BitVec 64) (v : BitVec 32) : (putW x 4 .W32 v).setWidth 32 = x.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, toNat_putW x 4 .W32 v (by decide)]
  have e : Width.bytes Width.W32 = 4 := rfl
  try rw [e]
  have hx := x.isLt
  have hv := v.isLt
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at hx hv ⊢
  lia

/-- The high half of a word after a 32-bit store at byte 4 is the stored value. -/
theorem putW4_hi (x : BitVec 64) (v : BitVec 32) : ((putW x 4 .W32 v) >>> 32).setWidth 32 = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, toNat_putW x 4 .W32 v (by decide),
    Nat.shiftRight_eq_div_pow]
  have e : Width.bytes Width.W32 = 4 := rfl
  try rw [e]
  have hx := x.isLt
  have hv := v.isLt
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at hx hv ⊢
  lia

/-- `tail_merge` without a rest. -/
theorem tail_merge4 {base gr rt2 rt3 : BitVec 64} {bsl : List (BitVec 32)} {n : Nat}
    (h1 : base.toNat ≤ gr.toNat) (h2 : gr.toNat ≤ rt2.toNat) (hl : bsl.length = n)
    (h3 : rt3 = rt2 + BitVec.ofNat 64 (round8 (4 * n))) (h4 : rt2.toNat + round8 (4 * n) < 2 ^ 64) :
    memRegion base (gr.toNat - base.toNat) ∗ (memRegion gr (rt2.toNat - gr.toNat) ∗
      (X86WP.Heap.pointsToWords32 rt2 bsl ∗ memRegion (rt2 + BitVec.ofNat 64 (4 * n)) (round8 (4 * n) - 4 * n))) ⊢
    memRegion base (rt3.toNat - base.toNat) := by
  have h := tail_merge (Rest := emp) h1 h2 hl h3 h4
  simpa only [sepConj_emp] using h

/-- The parts of the member loop's memory a member's step does not touch, but the caller's frame `R`: the frame's
saved words and its slot 0, the chunks, the new SHAPE, the MS words done. (`R` stays outside so that a give-up
exit can keep it.) -/
def WKeep (ra : Int64) (t : MachineData) (r : BitVec 64) (a : IArgs T RMA) (g : GM T) : SepProp :=
  ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((r + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (r ↦₆₄ a.rt) ∗
    ROCells a.a.R ∗ (a.rt ↦₆₄* hdrN a.a.hdr a.rt) ∗ ((a.rt + 72#64) ↦₆₄* g.dn)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem mem_dq {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hdq : (defeqC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "defeq"))
    (a : IArgs T RMA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GM T) (u : MachineData)
    (hpre : MemRegs T nd a t u g) (hlt : g.i < a.a.p.members.length)
    (x5 : KImg T.V) (φ5 : Nat) (σ5 : RState) (rt2 rt3 v8 v16 : BitVec 64) (bs : List Handle) (ty : Handle)
    (hrep5 : KRep T.V a.fe x5 σ5) (hgeo5 : IGeom T a.x x5) (hka5 : KAcc T.V a.S a.B x5)
    (hext5 : g.σ.store.Ext σ5.store) (hφ5 : φ5 ≤ a.φ) (hext5_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store σ5.store g.x.img x5.img)
    (hK : ∀ σ6, (T.K a.fe fuelTop false).defeq 0 a.a.p.members[g.i].cvT.type ty σ5 = .ok (true, σ6) →
      @reduceMemberF2 RState T.I a.a.mode a.fe a.a.p.members[g.i] a.a.p.nP g.σ =
        .ok ({ a.a.p.members[g.i] with cvT := { a.a.p.members[g.i].cvT with type := ty } }, σ6))
    (hty5 : LiveE σ5.store ty) (hv16 : v16.toNat = ty)
    (hrt2 : g.rt.toNat ≤ rt2.toNat) (hbl : bs.length = a.a.p.nP + a.a.p.members[g.i].nIdx)
    (hrt3 : rt3 = rt2 + BitVec.ofNat 64 (round8 (4 * (a.a.p.nP + a.a.p.members[g.i].nIdx))))
    (hfit : rt2.toNat + round8 (4 * (a.a.p.nP + a.a.p.members[g.i].nIdx)) ≤ a.rl.toNat)
    (hroom3 : IbRoomOK a.rb rt3 a.rl)
    (hdi : u.regs.rdi.toBitVec.toNat = a.a.p.members[g.i].cvT.type)
    (hsi : u.regs.rsi.toBitVec.toNat = ty) (hdx : u.regs.rdx.toBitVec.toNat = 0) :
    wpS (⸨prog|
  callq defeq
  testl %eax, %eax
  je cl_reject
  movl 16(%rsp), %eax
  movl %eax, 4(%rbp)⸩)
      (fun s' =>
        Runs (Host.addrOf (k + List.length b0 + List.length b1 + List.length b2 + List.length b3 + List.length b4)) s'
          ((cuts T nd a R ra t).Tgt ((rmIC T nd).Outcome 0 a R ra t) (a.a.p.k - g.i)))
      (fun a_1 s' => Runs a_1 s' ((cuts T nd a R ra t).Tgt ((rmIC T nd).Outcome 0 a R ra t) (a.a.p.k - g.i))) u
      (SepProp.Satisfies (KCells T.V a.S a.B x5 ∗ KnotWords a.S a.lim φ5 false ∗ IbRoom a.S a.rb rt3 a.rl ∗
        memRegion a.lo (u.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗
        ((u.regs.rsp.toBitVec + 16#64) ↦₆₄ v16) ∗ ((u.regs.rsp.toBitVec + 8#64) ↦₆₄ v8) ∗ a.a.b.cells ∗
        (u.regs.rbp.toBitVec ↦₆₄* a.a.mw.drop (5 * g.i)) ∗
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
  have hty32 : ty < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep5.1.wf2 hty5
  have hlty5 : LiveE σ5.store a.a.p.members[g.i].cvT.type :=
    (((hlive.1 _ hmemb).1.1).ext (hext.trans hext5)).2
  xcallK hdq with (⟨a.S, a.B, a.fe, x5, σ5, φ5, false, a.lo, a.lim, ⟨a.a.p.members[g.i].cvT.type, ty, 0⟩⟩ :
      KArgs T.V HHD) (frame := F6)
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs => exact ⟨hdi, hsi, hdx, hlty5, hty5⟩
  case hrep => exact hrep5
  case hn => exact Nat.le_trans hφ5 hφt
  case htop => exact Nat.le_trans hφ5 hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + 0 + 8 ≤ u.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hka5
  case hxacc => trivial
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
    intro s6 v6 σ6 x6 φ6 hM6 hres6 hrep6 hgeo6 hext6 hφ6 hext6_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    dsimp only at hM6 hrep6 hgeo6 hext6 hφ6 hext6_pk
    have hres6' : s6.regs.rax.toBitVec.toNat = v6.toNat := hres6
    xrun hk
    ·
      refine X86WP.Loop.exit_end (fun m hm => ?_)
      refine ConLecheX86.F2.Prove.F11.ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept ?_
      simp only [← SepProp.sepConj_assoc] at hm
      exact SepProp.Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm
    ·
      rename_i hb
      have hv6 : v6 = true := resB_true hres6' hb
      subst hv6
      have hc := hK σ6 hM6
      have hdone' := ConLecheX86.F2.Prove.F11.InstPis.Done.step hlt hdone hc
      have hlv' : ∀ ms ∈ g.vs ++ [{ a.a.p.members[g.i] with cvT := { a.a.p.members[g.i].cvT with type := ty } }],
          LiveE σ6.store ms.cvT.type := by
        intro ms hms
        rcases List.mem_append.mp hms with h | h
        · exact LiveE.ext (hext5.trans hext6) (hlv ms h)
        · rw [List.mem_singleton.mp h]; exact LiveE.ext hext6 hty5
      have hml1 : 5 * (g.i + 1) ≤ a.a.mw.length := by rw [hml]; lia
      have hdF := dn_facts (w := putW ((List.drop (5 * g.i) a.a.mw).getD 0 0#64) 4 .W32 (BitVec.setWidth 32 v16))
        (m' := { a.a.p.members[g.i] with cvT := { a.a.p.members[g.i].cvT with type := ty } })
        hml1 hdnl hdn1 hdn2 hdone.1 (by rw [putW4_lo, getD_drop64, Nat.add_zero])
        (by rw [putW4_hi, BitVec.toNat_setWidth, hv16, Nat.mod_eq_of_lt hty32])
      have hrt3N : rt3.toNat = rt2.toNat + round8 (4 * (a.a.p.nP + a.a.p.members[g.i].nIdx)) := by
        rw [hrt3, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      have htop : (a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k)).toNat = a.rt.toNat + 72 + 40 * a.a.p.k := by
        rw [BitVec.toNat_add (a.rt + 72#64), hrt72, BitVec.toNat_ofNat]; lia
      xcut (.mem ⟨g.i + 1, σ6, x6, φ6, rt3, g.vs ++ [{ a.a.p.members[g.i] with
        cvT := { a.a.p.members[g.i].cvT with type := ty } }], g.dn ++ ((a.a.mw.drop (5 * g.i)).set 0
          (putW ((List.drop (5 * g.i) a.a.mw).getD 0 0#64) 4 .W32 (BitVec.setWidth 32 v16))).take 5⟩)
      · refine ⟨⟨htsp, hrbx, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16,
          hMsW⟩, ?_, ?_, hr12, hik', hdone', hlv', hdF.1, hdF.2.1, hdF.2.2, hrep6,
          ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo5 (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo6), hka5.of_geom hgeo6, (hext.trans hext5).trans hext6,
          Nat.le_trans hφ6 hφ5, (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hext.trans hext5) hext6 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext5 hext_pk hext5_pk) hext6_pk), (show a.rt.toNat + 72 + 40 * a.a.p.k ≤ rt3.toNat by lia), hroom3⟩
        · apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, hrbpN, BitVec.toNat_add (a.rt + 72#64), hrt72]
          simp only [BitVec.toNat_ofNat]
          lia
        · rw [BitVec.toNat_sub, hr13]
          simp only [BitVec.toNat_ofNat]
          lia
      · have hr : u.regs.rbp.toBitVec = (a.rt + 72#64) + BitVec.ofNat 64 (8 * g.dn.length) := by
          rw [hrbp, hdnl, show 8 * (5 * g.i) = 40 * g.i by lia]
        have hl5 : 5 ≤ ((a.a.mw.drop (5 * g.i)).set 0
            (putW ((List.drop (5 * g.i) a.a.mw).getD 0 0#64) 4 .W32 (BitVec.setWidth 32 v16))).length := by
          rw [List.length_set, hLl]; lia
        have hd5 : ((a.a.mw.drop (5 * g.i)).set 0
            (putW ((List.drop (5 * g.i) a.a.mw).getD 0 0#64) 4 .W32 (BitVec.setWidth 32 v16))).drop 5 =
            a.a.mw.drop (5 * (g.i + 1)) := by
          rw [drop_set0, List.drop_drop, show 5 * g.i + 5 = 5 * (g.i + 1) by lia]
        have hbl' : (Leaf.u32s bs).length = a.a.p.nP + a.a.p.members[g.i].nIdx := by
          show (bs.map (BitVec.ofNat 32)).length = _
          rw [List.length_map]; exact hbl
        simp only [WKeep] at hm
        rw [show IbList rt2 (Leaf.u32s bs) = X86WP.Heap.pointsToWords32 rt2 (Leaf.u32s bs) from rfl] at hm
        have hm2 := sat_ent hm (by xent) (by rw [dn_mem _ _ _ _ hr hl5]; exact SepProp.entails_refl _ :
          ((a.rt + 72#64) ↦₆₄* g.dn) ∗ (u.regs.rbp.toBitVec ↦₆₄* ((a.a.mw.drop (5 * g.i)).set 0
            (putW ((List.drop (5 * g.i) a.a.mw).getD 0 0#64) 4 .W32 (BitVec.setWidth 32 v16)))) ⊢
          ((a.rt + 72#64) ↦₆₄* (g.dn ++ ((a.a.mw.drop (5 * g.i)).set 0
            (putW ((List.drop (5 * g.i) a.a.mw).getD 0 0#64) 4 .W32 (BitVec.setWidth 32 v16))).take 5)) ∗
          ((u.regs.rbp.toBitVec + 40#64) ↦₆₄* ((a.a.mw.drop (5 * g.i)).set 0
            (putW ((List.drop (5 * g.i) a.a.mw).getD 0 0#64) 4 .W32 (BitVec.setWidth 32 v16))).drop 5))
        have hm3 := sat_ent hm2 (by xent) (tail_merge4 (base := a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k))
          (by rw [htop]; exact hrtk) hrt2 hbl' hrt3 (by lia))
        have hm4 := sat_ent hm3 (by xent) (sepConj_mono (pointsTo64_memRegion (u.regs.rsp.toBitVec + 16#64) v16)
          (pointsTo64_memRegion (u.regs.rsp.toBitVec + 8#64) v8))
        rw [hd5] at hm4
        delta Frame
        xsep hm4
      · lia

end Machine

end ConLecheX86.F2.Prove.F11.Drv.ReduceMembers
