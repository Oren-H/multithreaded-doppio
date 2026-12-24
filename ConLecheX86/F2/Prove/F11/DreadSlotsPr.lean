import ConLecheX86.F2.Prove.F11.DreadSlotsCuts
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.Code.IbClassReadSlots
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.RappsCode
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DreadSlotsPr

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s ihWords SlotFits)

namespace ConLecheX86.F2.Prove.F11.Dread.SlotsProof
open_if_ns ConLecheX86.Prove.F11.Dread.SlotsProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open_if_ns ConLecheX86.Prove.F11.Dread.SlotsModel
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dread
open ConLecheX86.F2.Prove.F11.Code.IbClassReadSlots (code)

set_option linter.unusedVariables false

/-! ## The room around the SLOT of slot `j` -/

variable (T : TierI) [XHost]

set_option maxHeartbeats 8000000 in
theorem r_pr {k : Nat} (hk : XInfixAt code k) {nd nm : Nat}
    (hnd : 144 ≤ nd) (hnm : nm + 144 ≤ nd)
    (hmi : (minorC T nm).Meets 0 (Kraken.Labels.label! "ib_class_read_minor"))
    (a : IArgs T SlotsArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i : It T) (dom body h : Handle) (g : ConLecheX86.Prove.F11.Dread.SlotsProof.VC) :
    (cuts T nd a R ra t).Region ((slotsC T nd).Outcome 0 a R ra t) (.pr i dom body h g) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13⟩, hok, hfix, ⟨hjn, hinv, hve, hg48, hg56⟩, hrax, hrcx, hlh,
    hpr⟩ := hpre
  have hB : a.B = s.regs.r15.toBitVec := by rw [h15, hfix.B]
  have hS : a.S = s.regs.r14.toBitVec := by rw [h14, hfix.S]
  have hBw : RdOK s.regs.r15.toBitVec (4 * i.x.img.us.length) := hB ▸ hok.acc.1.2.1
  obtain ⟨hh0, hh3, hwl, hhl, hh32⟩ := sl_live hok.rep.1 hlh
  obtain ⟨hdl, hbl, hd3, hb3⟩ := echild2 hok.rep.1.wf hve (Or.inr (Or.inr rfl))
  obtain ⟨hd0, -, -, hdw, hd32⟩ := sl_live hok.rep.1 hdl
  have hneed := hfix.need
  have htl := t.regs.rsp.toBitVec.isLt
  obtain ⟨hsr0, hsw0⟩ := hfix.area.guard (slack := 144) (by lia)
  have e8 : s.regs.rsp.toBitVec - (t.regs.rsp.toBitVec - 144#64) = 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsr : RdOK s.regs.rsp.toBitVec 136 := hsr0.within (by rw [e8]; simp)
  have hsw : WrOK s.regs.rsp.toBitVec 136 := hsw0.within (by rw [e8]; simp)
  simp only [MemI, Core, Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars]
  rw [KCells_arena, hB, ← hsp]
  obtain ⟨ev, hv⟩ := Option.isSome_iff_exists.1 hlh
  xrun hk
  ·
    have ht7 : BitVec.setWidth 32 (BitVec.setWidth 8 (i.x.img.us.getD s.regs.rcx.toBitVec.toNat 0#32)) = 7#32 := by
      assumption
    rw [hrcx, sl_tag hok.rep.1.arena hv] at ht7
    obtain ⟨th, bh, rfl⟩ : ∃ th bh, ev = .forallE th bh := by
      cases ev <;> simp [ConLecheX86.Prove.Store.tagOf] at ht7 ⊢
    obtain ⟨-, hfb⟩ : i.x.img.us.getD (h + 1) 0 = BitVec.ofNat 32 th ∧ i.x.img.us.getD (h + 2) 0 = BitVec.ofNat 32 bh :=
      (ConLecheX86.Prove.Store.live_facts2 hok.rep.1 hv).2.1
    obtain ⟨-, hbhl, hth3, hbh3⟩ := echild2 hok.rep.1.wf hv (Or.inr (Or.inr rfl))
    have hbh32 := ConLecheX86.Prove.F11.Dread.SlotsProof.pr_lt32 hbh3 hh32
    have hth32 := ConLecheX86.Prove.F11.Dread.SlotsProof.pr_lt32 hth3 hh32
    have hbhh := ConLecheX86.Prove.F11.Dread.SlotsProof.pr_lt3 hbh3
    xcut (.pr i dom body bh g)
    · refine ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13⟩, hok, hfix,
        ⟨hjn, hinv, hve, hg48, hg56⟩, hrax, ?_, hbhl, ?_⟩
      · show (BitVec.setWidth 64 (i.x.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)).toNat = bh
        rw [hrcx]; exact ConLecheX86.Prove.Store.unit_val hfb hbh32
      · rw [← hpr, piResP_pi hv hbhh]
    · simp only [MemI, Core, Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars]
      rw [KCells_arena, hB, ← hsp]
      xsep hm
    · simp only [ConLecheX86.Prove.F11.Dread.SlotsProof.wK, ConLecheX86.Prove.F11.Dread.SlotsProof.wW]; lia
  ·
    have ht3 : BitVec.setWidth 32 (BitVec.setWidth 8 (i.x.img.us.getD s.regs.rcx.toBitVec.toNat 0#32)) = 3#32 := by
      assumption
    rw [hrcx, sl_tag hok.rep.1.arena hv] at ht3
    obtain ⟨u, rfl⟩ : ∃ u, ev = .sort u := by
      cases ev <;> simp [ConLecheX86.Prove.Store.tagOf] at ht3 ⊢
    have hres : i.σ.store.viewE? (piResP i.σ.store dom) = some (.sort u) := by
      rw [← hpr, piResP_not (by intro t b hh; rw [hv] at hh; cases hh)]; exact hv
    obtain ⟨evd, hvd⟩ := Option.isSome_iff_exists.1 hdl
    have hn7 : (BitVec.setWidth 32 (BitVec.setWidth 8 (i.x.img.us.getD s.regs.rax.toBitVec.toNat 0#32)) == 7#32)
        = false := by assumption
    rw [hrax, sl_tag hok.rep.1.arena hvd] at hn7
    have hne : ∀ x y, i.σ.store.viewE? dom ≠ some (.forallE x y) := by
      rintro x y hxy; rw [hvd] at hxy; cases hxy; simp [ConLecheX86.Prove.Store.tagOf] at hn7
    have hwf' : (T.I.store i.σ).WF := by rw [ConLecheX86.F2.Prove.F11.TierI.store_eq]; exact hok.rep.1.wf
    have hdl' : LiveX (T.I.store i.σ) dom := by rw [ConLecheX86.F2.Prove.F11.TierI.store_eq]; exact hdl
    have hres' : (T.I.store i.σ).viewE? (piResP (T.I.store i.σ) dom) = some (.sort u) := by
      rw [ConLecheX86.F2.Prove.F11.TierI.store_eq]; exact hres
    have hnil : piTysP (T.I.store i.σ) dom = [] := by rw [ConLecheX86.F2.Prove.F11.TierI.store_eq]; exact piTysP_not hne
    have hve' : (T.I.store i.σ).viewE? i.e = some (.forallE dom body) := by rw [ConLecheX86.F2.Prove.F11.TierI.store_eq]; exact hve
    have hrun := @ConLecheX86.F2.Prove.F11.Dread.SlotsModel.inv_slot_none RState T.I _ _ _ _ _ _ _ _ _ _ _ _ _ hinv hjn hve'
      (@ConLecheX86.F2.Prove.F11.Dread.SlotsModel.slot_nobind RState T.I _ _ _ _ _ _ _ hwf' hdl' hd32 _ hres' hnil)
    have hn32 := hfix.n32
    have hrl := a.rl.isLt
    have hr2 := hfix.room2
    have hM : (sM T a).toNat = (sA T a).toNat + 24 * a.a.n := ConLecheX86.Prove.F11.Dread.SlotsProof.ofNat_toNat_add (by lia)
    have htop := hok.top
    have hsA : (sA T a).toNat = a.rt.toNat := rfl
    have hPs : i.Ps.length = i.sls.length := hok.plen.trans hok.len.symm
    xcut (.none i.σ i.x i.φ i.top g)
    · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hfix, hrun, hok.rep, hok.geo, hok.acc, hok.ext,
        hok.φle, hok.ext_pk, hok.room, by lia⟩
    · have hm' := SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left (ConLecheX86.Prove.F11.Dread.SlotsProof.roomS_region hPs hok.len (Nat.le_of_lt hjn) hM (by lia)))))) hm
      simp only [MemN, Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core]
      rw [KCells_arena, hB, ← hsp]
      xsep hm'
    · simp only [ConLecheX86.Prove.F11.Dread.SlotsProof.wK, ConLecheX86.Prove.F11.Dread.SlotsProof.wW]; lia
  ·
    have ht3 : BitVec.setWidth 32 (BitVec.setWidth 8 (i.x.img.us.getD s.regs.rcx.toBitVec.toNat 0#32)) = 3#32 := by
      assumption
    rw [hrcx, sl_tag hok.rep.1.arena hv] at ht3
    obtain ⟨u, rfl⟩ : ∃ u, ev = .sort u := by
      cases ev <;> simp [ConLecheX86.Prove.Store.tagOf] at ht3 ⊢
    have hres : i.σ.store.viewE? (piResP i.σ.store dom) = some (.sort u) := by
      rw [← hpr, piResP_not (by intro t b hh; rw [hv] at hh; cases hh)]; exact hv
    obtain ⟨evd, hvd⟩ := Option.isSome_iff_exists.1 hdl
    have hd7 : BitVec.setWidth 32 (BitVec.setWidth 8 (i.x.img.us.getD s.regs.rax.toBitVec.toNat 0#32)) = 7#32 := by
      assumption
    rw [hrax, sl_tag hok.rep.1.arena hvd] at hd7
    obtain ⟨td, bd, rfl⟩ : ∃ td bd, evd = .forallE td bd := by
      cases evd <;> simp [ConLecheX86.Prove.Store.tagOf] at hd7 ⊢
    xcut (.lb i dom body dom g)
    · exact ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13⟩, hok, hfix,
        ⟨hjn, hinv, hve, hg48, hg56⟩, ConLecheX86.Prove.F11.Dread.SlotsProof.sl_zext32 hrax hd32, ⟨u, hres⟩, ⟨td, bd, hvd⟩, rfl⟩
    · simp only [MemI, Core, Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars]
      rw [KCells_arena, hB, ← hsp]
      xsep hm
    · simp only [ConLecheX86.Prove.F11.Dread.SlotsProof.wK, ConLecheX86.Prove.F11.Dread.SlotsProof.wW]; lia
  ·
    have hn7 : (BitVec.setWidth 32 (BitVec.setWidth 8 (i.x.img.us.getD s.regs.rcx.toBitVec.toNat 0#32)) == 7#32)
        = false := by assumption
    have hn3 : (BitVec.setWidth 32 (BitVec.setWidth 8 (i.x.img.us.getD s.regs.rcx.toBitVec.toNat 0#32)) == 3#32)
        = false := by assumption
    rw [hrcx, sl_tag hok.rep.1.arena hv] at hn7 hn3
    have hnpi : ∀ x y, i.σ.store.viewE? h ≠ some (.forallE x y) := by
      rintro x y hxy; rw [hv] at hxy; cases hxy; simp [ConLecheX86.Prove.Store.tagOf] at hn7
    have hns : ∀ u, ev ≠ .sort u := by rintro u rfl; simp [ConLecheX86.Prove.Store.tagOf] at hn3
    have hres : i.σ.store.viewE? (piResP i.σ.store dom) = some ev := by rw [← hpr, piResP_not hnpi]; exact hv
    have hwf' : (T.I.store i.σ).WF := by rw [ConLecheX86.F2.Prove.F11.TierI.store_eq]; exact hok.rep.1.wf
    have hdl' : LiveX (T.I.store i.σ) dom := by rw [ConLecheX86.F2.Prove.F11.TierI.store_eq]; exact hdl
    have hres' : (T.I.store i.σ).viewE? (piResP (T.I.store i.σ) dom) = some ev := by
      rw [ConLecheX86.F2.Prove.F11.TierI.store_eq]; exact hres
    have hve' : (T.I.store i.σ).viewE? i.e = some (.forallE dom body) := by rw [ConLecheX86.F2.Prove.F11.TierI.store_eq]; exact hve
    have hslot := @ConLecheX86.F2.Prove.F11.Dread.SlotsModel.slot_minor RState T.I a.a.p a.fe a.a.p.nP (motPosOf i.sls) (a.a.p.nP + i.j) dom i.σ hwf' hdl'
      hd32 ev hres' hns
    have hn32 := hfix.n32
    have hnpn := hfix.npn
    have hrl := a.rl.isLt
    have hr2 := hfix.room2
    have hlen := hok.len
    have hmpl : (motPosOf i.sls).length ≤ i.j := hlen ▸ motPosOf_length_le _
    have hposOf : posOf (ConLecheX86.Prove.F11.Dread.SlotsProof.mpWords i.sls) = motPosOf i.sls :=
      posOf_u32s (fun x hx => by have := motPosOf_lt hx; lia)
    have hM : (sM T a).toNat = (sA T a).toNat + 24 * a.a.n := ConLecheX86.Prove.F11.Dread.SlotsProof.ofNat_toNat_add (by lia)
    have htop := hok.top
    have hroom := hok.room
    have hsA : (sA T a).toNat = a.rt.toNat := rfl
    have hPs : i.Ps.length = i.sls.length := hok.plen.trans hok.len.symm
    have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 136 := by
      rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have hal := hfix.al
    rw [ConLecheX86.Prove.F11.Dread.SlotsProof.roomS_hole hjn (by lia)]
    refine ConLecheX86.F2.Prove.F11.Dread.SlotsProof.wpS_callIW_lend _ (F := ?F1)
      (fun x v _ rt rt' => ConLecheX86.Prove.F11.Dread.SlotsProof.minorOut_noRO x.out v rt rt') (by xtgt) hmi
      (⟨a.S, a.B, a.fe, i.x, i.σ, i.φ, a.lo, a.lim, a.rb, i.top, a.rl,
        ⟨a.a.p.nP, sM T a, ConLecheX86.Prove.F11.Dread.SlotsProof.mpWords i.sls, a.a.p.nP + i.j, dom, sA T a + BitVec.ofNat 64 (24 * i.j)⟩⟩ :
        IArgs T MinorArgs)
      (IbList (sM T a) (ConLecheX86.Prove.F11.Dread.SlotsProof.mpWords i.sls)) (pointsToWords32RO (sM T a) (ConLecheX86.Prove.F11.Dread.SlotsProof.mpWords i.sls)) emp
      ?hl ?hx ?hdup ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc
      ?harea ?hal ?hdf ?hret ?hend
    case hl => exact lends_words32 _ _
    case hx => rw [sepConj_emp]; exact entails_refl _
    case hdup => rw [sepConj_emp]; exact entails_refl _
    case hmem =>
      delta IAt
      dsimp only
      rw [KCells_arena, hB]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs =>
      refine ⟨?_, rfl, ?_, ?_, ?_, ?_, hdl, (show a.a.p.nP < 2 ^ 32 by lia), (show a.a.p.nP + i.j < 2 ^ 32 by lia), ?_⟩
      · show (BitVec.ofNat 64 a.a.p.nP).toNat = a.a.p.nP
        rw [BitVec.toNat_ofNat]; lia
      · show s.regs.r12.toBitVec = BitVec.ofNat 64 (ConLecheX86.Prove.F11.Dread.SlotsProof.mpWords i.sls).length
        apply BitVec.eq_of_toNat_eq
        rw [h12, BitVec.toNat_ofNat]
        simp only [ConLecheX86.Prove.F11.Dread.SlotsProof.mpWords, u32s, List.length_map]
        lia
      · show (BitVec.ofNat 64 a.a.p.nP + s.regs.rbx.toBitVec).toNat = a.a.p.nP + i.j
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, hbx]; lia
      · show g.c48.toNat = dom
        rw [hg48, BitVec.toNat_ofNat]; lia
      · show s.regs.r13.toBitVec = sA T a + BitVec.ofNat 64 (24 * i.j)
        exact h13
      · show (ConLecheX86.Prove.F11.Dread.SlotsProof.mpWords i.sls).length < 2 ^ 32
        simp only [ConLecheX86.Prove.F11.Dread.SlotsProof.mpWords, u32s, List.length_map]
        lia
    case hrep => exact hok.rep
    case htop => exact Nat.le_trans hok.φle hfix.top
    case hlo => exact hfix.slack
    case hneed => show a.lo.toNat + nm + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hroom => exact hok.room
    case hw => trivial
    case hacc => exact hok.acc
    case hracc => exact ConLecheX86.Prove.F11.Dread.SlotsProof.racc_mono hfix.racc (show a.rt.toNat ≤ i.top.toNat by lia) hroom.le2
    case hxacc =>
      refine ⟨RdOK.of_wr (hfix.racc.2.2.2.sub (24 * a.a.n) _ ?_), hfix.racc.2.2.2.sub (24 * i.j) 24 ?_⟩
      · simp only [ConLecheX86.Prove.F11.Dread.SlotsProof.mpWords, u32s, List.length_map]
        have := ConLecheX86.Prove.F11.Dread.SlotsProof.le_round8 (4 * a.a.n)
        lia
      · lia
    case harea =>
      have := hfix.area.below (n := 144) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at this
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact ConLecheX86.Prove.F11.Dread.SlotsProof.sl_end hm' (by xent)
    case hret =>
      intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
      have hM1' : (@classReadMinorF2 RState T.I a.a.p.nP (motPosOf i.sls) (a.a.p.nP + i.j) dom).run i.σ =
          .ok (v, σ1) := by rw [← hposOf]; exact hM1
      have h1 := hslot.trans hM1'
      have hrax1 : s1.regs.rax.toBitVec.toNat = if v.isSome then 1 else 0 := hres1
      have hrep1' : KRep T.V a.fe x1 σ1 := hrep1
      have hext' : a.σ.store.Ext σ1.store :=
        ⟨fun h e he => hext1.nodes h e (hok.ext.nodes h e he), Nat.le_trans hok.ext.top hext1.top,
          hext1.cap.trans hok.ext.cap, hext1.ctx.trans hok.ext.ctx⟩
      have hpk' : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ1.store a.x.img x1.img :=
        ConLecheX86.F2.Prove.F7.KPadsKept.trans hok.ext hext1 hok.ext_pk hext1_pk
      have hrt1' : i.top.toNat ≤ rt1.toNat := hrt1
      have hφ1' : φ1 ≤ i.φ := hφ1
      delta IAt
      dsimp only [minorSig]
      rw [KCells_arena, hB]
      rcases v with _ | sl
      ·
        have hrun := @ConLecheX86.F2.Prove.F11.Dread.SlotsModel.inv_slot_none RState T.I _ _ _ _ _ _ _ _ _ _ _ _ _ hinv hjn hve' h1
        simp only [minorOut]
        have hz : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by
          apply BitVec.eq_of_toNat_eq
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hrax1
          simp only [BitVec.toNat_setWidth, hrax1, BitVec.toNat_ofNat, Nat.zero_mod]
        xrun hk
        ·
          xcut (.none σ1 x1 φ1 rt1 g)
          · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hfix, hrun, hrep1', IGeom.trans' T hok.geo hgeo1,
              hka1, hext', Nat.le_trans hφ1' hok.φle, hpk', hroom1, by lia⟩
          · simp only [MemN]
            refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
              (sepConj_mono_left (ConLecheX86.Prove.F11.Dread.SlotsProof.roomH_none hPs hlen hjn hM (by lia) hrt1'))))) ?_
            simp only [Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core]
            rw [KCells_arena, hB, ← hsp]
            xsep hm
          · simp only [ConLecheX86.Prove.F11.Dread.SlotsProof.wK, ConLecheX86.Prove.F11.Dread.SlotsProof.wW]; lia
      · obtain ⟨c, cn, ihs, rfl⟩ := @ConLecheX86.F2.Prove.F11.Dread.SlotsModel.minor_is_minor RState T.I a.a.p.nP (motPosOf i.sls) (a.a.p.nP + i.j) dom i.σ σ1 sl
          hM1'
        simp only [minorOut, sepExists_sepConj_left, sepExists_sepConj_right]
        refine ConLecheX86.Prove.F11.Dread.SlotsProof.wpS_sepExists fun P => ?_
        have hz : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = 1 := by
          simp only [Option.isSome_some, ↓reduceIte] at hrax1
          simp only [BitVec.toNat_setWidth, hrax1]
        xrun hk
        ·
          have he : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by assumption
          rw [he] at hz
          exact absurd hz (by decide)
        ·
          have hbl1 : LiveE σ1.store body := LiveE.ext hext1 hbl
          have hdl1 : LiveE σ1.store dom := LiveE.ext hext1 hdl
          xcut (.next ⟨i.j + 1, i.sls ++ [.minor c cn ihs], i.Ps ++ [P], σ1, x1, φ1, rt1, i.e⟩ dom body g)
          · refine ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, ?_, ?_, ?_⟩,
              ⟨?_, ?_, hrep1', IGeom.trans' T hok.geo hgeo1, hka1, hext', Nat.le_trans hφ1' hok.φle, hpk', hroom1, ?_⟩,
              hfix, Nat.succ_pos _, hjn, ?_, hdl1, hbl1, hg48, hg56⟩
            · show s.regs.rbx.toBitVec.toNat = i.j + 1 - 1
              rw [hbx]; rfl
            · show s.regs.r12.toBitVec.toNat = (motPosOf (i.sls ++ [ClassSlot.minor c cn ihs])).length
              rw [motPosOf_snoc_minor]; exact h12
            · show s.regs.r13.toBitVec = a.rt + BitVec.ofNat 64 (24 * (i.j + 1 - 1))
              rw [Nat.add_sub_cancel]; exact h13
            · show (i.sls ++ [ClassSlot.minor c cn ihs]).length = i.j + 1
              rw [List.length_append, hlen]; rfl
            · show (i.Ps ++ [P]).length = i.j + 1
              rw [List.length_append, hok.plen]; rfl
            · show a.rt.toNat + 24 * a.a.n + round8 (4 * a.a.n) ≤ rt1.toNat
              lia
            · intro fv b22 σ2 σ3 h2 h3
              have h2' : (@internFVarEF2 RState T.I (a.a.p.nP + i.j) dom).run σ1 = .ok (fv, σ2) := by
                have e : a.a.p.nP + (i.j + 1 - 1) = a.a.p.nP + i.j := by rw [Nat.add_sub_cancel]
                rw [← e]; exact h2
              exact @ConLecheX86.F2.Prove.F11.Dread.SlotsModel.inv_step RState T.I _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinv hjn hlen hve' h1 h2' h3
          · simp only [MemI]
            refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
              (sepConj_mono_left (ConLecheX86.Prove.F11.Dread.SlotsProof.roomH_minor (A := sA T a) (M := sM T a) (n := a.a.n) (top := i.top)
                (rt' := rt1) (P := P) hPs hlen))))) ?_
            simp only [Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core]
            rw [KCells_arena, hB, ← hsp]
            xsep hm
          · show (a.a.n - (i.j + 1 - 1)) * ConLecheX86.Prove.F11.Dread.SlotsProof.wK + ConLecheX86.Prove.F11.Dread.SlotsProof.wW < (a.a.n - i.j) * ConLecheX86.Prove.F11.Dread.SlotsProof.wK + 6 * ConLecheX86.Prove.F11.Dread.SlotsProof.wW + h
            rw [Nat.add_sub_cancel]
            simp only [ConLecheX86.Prove.F11.Dread.SlotsProof.wK, ConLecheX86.Prove.F11.Dread.SlotsProof.wW]; lia

end ConLecheX86.F2.Prove.F11.Dread.SlotsProof
