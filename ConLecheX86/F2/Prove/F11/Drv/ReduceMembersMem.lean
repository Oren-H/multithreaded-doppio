import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersStep
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersDone
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersMemCCV
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersMemSX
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
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Tag2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.GivenSlots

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

theorem sw32_zx (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)),
    Nat.mod_eq_of_lt x.isLt]

section Machine

variable [XHost] (T : TierI)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem r_mem {k : Nat} (hk : XInfixAt code k) (nd na nc nw ns np nq : Nat)
    (hle : na ≤ nd ∧ nc ≤ nd ∧ nw ≤ nd ∧ nq ≤ nd ∧ ns ≤ nd ∧ np ≤ nd) (hpins : PinsLaw T)
    (hpi : (piResultG T np).Meets 0 (Kraken.Labels.label! "ib_pi_result"))
    (hcv : (ccvIC T nc).Meets 0 (Kraken.Labels.label! "check_constant_val"))
    (hwt : (ConLecheX86.F2.Prove.F11.Leaf.whnfTeleK T nw).Meets 0 (Kraken.Labels.label! "ib_whnf_tele"))
    (hms : (ConLecheX86.F2.Prove.F11.Leaf.mkSortK T ns).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hct : (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T nq).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hdq : (defeqC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "defeq"))
    (a : IArgs T RMA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GM T) :
    (cuts T nd a R ra t).Region ((rmIC T nd).Outcome 0 a R ra t) (.mem g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hMsW⟩, hrbp, hr13, hr12, hik,
    hdone, hlv, hdnl, hdn1, hdn2, hrep, hgeo, hka, hext, hφ, hext_pk, hrtk, hroom⟩ := hpre
  obtain ⟨-, -, ⟨hdi, hIh, hSH, hIm, hml, hlive, hbtop⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  obtain ⟨hl9, hK, hNP, -, -, -, hMS⟩ := id hSH
  have hneed' : a.lo.toNat + (64 + nd) ≤ s0.regs.rsp.toBitVec.toNat := hneed
  have hs0t : s0.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 := by rw [hs0, htsp]
  have hsN : s0.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 56 := by
    have h1 := congrArg BitVec.toNat hs0t
    rw [BitVec.toNat_add] at h1; simp only [BitVec.toNat_ofNat] at h1; lia
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show s0.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [hs0t]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [← hs0] at hal16; lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (show a.lo.toNat + 56 ≤ s0.regs.rsp.toBitVec.toNat by lia)
  rw [show s0.regs.rsp.toBitVec - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec by rw [hs0t]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hsr hsw
  have hrl := a.rl.isLt
  have hgl := hroom.le2
  have hrt72 : (a.rt + 72#64).toNat = a.rt.toNat + 72 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; lia
  have hrbpN : s.regs.rbp.toBitVec.toNat = a.rt.toNat + 72 + 40 * g.i := by
    rw [hrbp, BitVec.toNat_add (a.rt + 72#64), hrt72, BitVec.toNat_ofNat]; lia
  have hwm : WrOK s.regs.rbp.toBitVec (40 * (a.a.p.k - g.i)) := by
    refine hra.2.2.2.within ?_
    rw [BitVec.toNat_sub, hrbpN]; lia
  have hLl : (a.a.mw.drop (5 * g.i)).length = 5 * (a.a.p.k - g.i) := by
    rw [List.length_drop, hml]; lia
  delta Frame
  xnormt
  xrun hk
  ·
    rename_i hbr
    have hik' : g.i < a.a.p.k := by
      have h1 : s.regs.r13.toBitVec ≠ 0#64 := by simpa using hbr
      have h2 : s.regs.r13.toBitVec.toNat ≠ 0 := fun h => h1 (BitVec.eq_of_toNat_eq (by simpa using h))
      lia
    have hlt : g.i < a.a.p.members.length := hik'
    obtain ⟨hnm, hty, hnI, hlps⟩ := hMsW g.i hlt
    have hmemb : a.a.p.members[g.i] ∈ a.a.p.members := List.getElem_mem hlt
    have hcvl : CVLive g.σ.store a.a.p.members[g.i].cvT := ((hlive.1 _ hmemb).1.1).ext hext
    have hlty : LiveE g.σ.store a.a.p.members[g.i].cvT.type := hcvl.2
    xrun hk
    xcallK hpi with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨a.a.p.members[g.i].cvT.type⟩⟩ :
        KArgs T.V PiA) (frame := F1)
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨?_, hlty⟩
      show (BitVec.setWidth 32 (BitVec.setWidth 64
        (BitVec.setWidth 32 ((List.drop (5 * g.i) a.a.mw).getD 0 0#64 >>> 32)))).toNat = _
      rw [sw32_zx, getD_drop64, Nat.add_zero]; exact hty
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + np + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hka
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
      intro s1 v1 σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      dsimp only at hM1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨rfl, hv1⟩ := @piResult_run RState T.I _ _ _ _ _ hM1
      rw [T.store_eq] at hv1
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv1
      have hrax1 : s1.regs.rax.toBitVec.toNat = v1 := hres1
      have hspan := viewE_span hrep1.1.wf2 hrep1.1.arena hw
      have hix : s1.regs.rax.toBitVec.toNat < x1.img.us.length := by
        have h1 := Node.units_pos (Node.e w)
        have h2 := hspan.2
        rw [hrax1]; exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h1) h2
      have hBr : a.B = s.regs.r15.toBitVec := by rw [h15, hB]
      have hka1 := hka.of_geom hgeo1
      have hBw : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by rw [← hBr]; exact hka1.1.2.1
      have hHr : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x1.hs.length) := by
        rw [h14, hS]; exact hka1.2.2.2.1
      have hH100 : 100 < x1.hs.length :=
        (hpins a.fe g.σ.store x1.hs hrep1.2.2.2.1 (ConLeche.stringOfByteArrayName, 100) (by simp [declPins])).1
      simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [show (X86WP.Heap.pointsToWords32 a.B x1.img.us) =
          (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x1.img.us) by rw [hBr],
        show a.S + 8192#64 = s.regs.r14.toBitVec + 8192#64 by rw [h14, hS]]
      xnormt
      refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x1.img.us) (by xent) hBw (fun hU => ?_)
      obtain ⟨rt0, at0⟩ := hU.tag s1.regs.rax.toBitVec hix
      refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r14.toBitVec + 8192#64) (us := x1.hs) 
        (by rw [ConLecheX86.F2.Store.Given.words32_store (s.regs.r14.toBitVec + 8192#64) x1.hs]; xent) hHr (fun hH => ?_)
      xstep 2
      rotate_left
      clear rt0 at0
      xstep 1
      obtain ⟨rh, ah⟩ := hH.word (ea := s.regs.r14.toBitVec + 8592#64) 100 (by rw [BitVec.add_assoc]; rfl) (by lia)
      xstep 2
      rotate_left
      clear rh ah
      obtain ⟨rh, ah⟩ := hH.word (ea := s.regs.r14.toBitVec + 8268#64) 19 (by rw [BitVec.add_assoc]; rfl) (by lia)
      xstep 2
      rotate_left
      clear rh ah
      obtain ⟨rh, ah⟩ := hH.word (ea := s.regs.r14.toBitVec + 8272#64) 20 (by rw [BitVec.add_assoc]; rfl) (by lia)
      xstep 2
      rotate_left
      clear rh ah
      obtain ⟨rh, ah⟩ := hH.word (ea := s.regs.r14.toBitVec + 8360#64) 42 (by rw [BitVec.add_assoc]; rfl) (by lia)
      xstep 2
      rotate_left
      clear rh ah
      obtain ⟨rh, ah⟩ := hH.word (ea := s.regs.r14.toBitVec + 8572#64) 95 (by rw [BitVec.add_assoc]; rfl) (by lia)
      xstep 2
      rotate_left
      clear rh ah
      obtain ⟨rh, ah⟩ := hH.word (ea := s.regs.r14.toBitVec + 8580#64) 97 (by rw [BitVec.add_assoc]; rfl) (by lia)
      xstep 2
      rotate_left
      clear rh ah
      obtain ⟨rh, ah⟩ := hH.word (ea := s.regs.r14.toBitVec + 8588#64) 99 (by rw [BitVec.add_assoc]; rfl) (by lia)
      xstep 2
      rotate_left
      clear rh ah
      xrun hk
      rotate_left 2
      · exact mem_decline T nd a R ra t g s s1 x1 φ1 100 h14 h15 hdf hkept
      · exact mem_decline T nd a R ra t g s s1 x1 φ1 19 h14 h15 hdf hkept
      · exact mem_decline T nd a R ra t g s s1 x1 φ1 20 h14 h15 hdf hkept
      · exact mem_decline T nd a R ra t g s s1 x1 φ1 42 h14 h15 hdf hkept
      · exact mem_decline T nd a R ra t g s s1 x1 φ1 95 h14 h15 hdf hkept
      · exact mem_decline T nd a R ra t g s s1 x1 φ1 97 h14 h15 hdf hkept
      · exact mem_decline T nd a R ra t g s s1 x1 φ1 99 h14 h15 hdf hkept
      · rename_i htag h100 h19 h20 h42 h95 h97 h99 af
        exact mem_tocc T hk nd nc nw ns nq ⟨hle.2.1, hle.2.2.1, hle.2.2.2.2.1, hle.2.2.2.1⟩ hpins hcv hwt hms hct
          hdq a R ra t g s ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hMsW⟩,
            hrbp, hr13, hr12, hik, hdone, hlv, hdnl, hdn1, hdn2, hrep, hgeo, hka, hext, hφ, hext_pk, hrtk, hroom⟩ hlt
          s1 v1 x1 φ1 w hM1 hrep1 hgeo1 hφ1 hext1_pk hka1 hw hrax1 hix htag h100 h19 h20 h42 h95 h97 h99 af
      · xrun hk
        rename_i htag
        exact mem_sortexit T nd a R ra t g s ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
            hal16, hMsW⟩, hrbp, hr13, hr12, hik, hdone, hlv, hdnl, hdn1, hdn2, hrep, hgeo, hka, hext, hφ, hext_pk, hrtk,
            hroom⟩ hlt s1 v1 x1 φ1 w hM1 hrep1 hgeo1 hφ1 hext1_pk hka1 hw hrax1 hix htag
  ·
    rename_i hbr
    exact mem_done T nd a R ra t g s ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hMsW⟩,
      hrbp, hr13, hr12, hik, hdone, hlv, hdnl, hdn1, hdn2, hrep, hgeo, hka, hext, hφ, hext_pk, hrtk, hroom⟩ hbr

end Machine

end ConLecheX86.F2.Prove.F11.Drv.ReduceMembers
