import ConLecheX86.F2.Prove.F11.DreadSlotsCuts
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
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DreadSlotsMs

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

theorem sl_unit64 {us : List (BitVec 32)} {j a : Nat} (hf : us.getD j 0 = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    BitVec.setWidth 64 (us.getD j 0#32) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [ConLecheX86.Prove.Store.unit_val hf ha, BitVec.toNat_ofNat]; lia

variable (T : TierI) [XHost]

set_option maxHeartbeats 8000000 in
theorem r_lb {k : Nat} (hk : XInfixAt F2.Prove.F11.Code.IbClassReadSlots.code k) {nd : Nat} (hnd : 144 ≤ nd)
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (a : IArgs T SlotsArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i : It T) (dom body h : Handle) (g : ConLecheX86.Prove.F11.Dread.SlotsProof.VC) :
    (cuts T nd a R ra t).Region ((slotsC T nd).Outcome 0 a R ra t) (.lb i dom body h g) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13⟩, hok, hfix, ⟨hjn, hinv, hve, hg48, hg56⟩, hcx,
    ⟨u, hsort⟩, ⟨th, bh, hvh⟩, hlast⟩ := hpre
  have hB : a.B = s.regs.r15.toBitVec := by rw [h15]; exact hfix.B.symm
  have hS : a.S = s.regs.r14.toBitVec := by rw [h14]; exact hfix.S.symm
  have hrep := hok.rep
  have hwf : i.σ.store.WF := hrep.1.wf
  have hBw : RdOK s.regs.r15.toBitVec (4 * i.x.img.us.length) := hB ▸ hok.acc.1.2.1
  have hlh : LiveE i.σ.store h := by rw [LiveE, hvh]; rfl
  obtain ⟨hh0, hh3, hwl, -, hh32⟩ := sl_live hrep.1 hlh
  obtain ⟨hthl, hbhl, hth3, hbh3⟩ := echild2 hwf hvh (Or.inr (Or.inr rfl))
  obtain ⟨hft, hfb⟩ : i.x.img.us.getD (h + 1) 0 = BitVec.ofNat 32 th ∧ i.x.img.us.getD (h + 2) 0 = BitVec.ofNat 32 bh :=
    (ConLecheX86.Prove.Store.live_facts2 hrep.1 hvh).2.1
  have hth32 := ConLecheX86.Prove.F11.Dread.SlotsProof.ms_lt32 hth3 hh32
  have hbh32 := ConLecheX86.Prove.F11.Dread.SlotsProof.ms_lt32 hbh3 hh32
  have hneed := hfix.need
  have htl := t.regs.rsp.toBitVec.isLt
  obtain ⟨hsr0, hsw0⟩ := hfix.area.guard (slack := 144) (by lia)
  have e8 : s.regs.rsp.toBitVec - (t.regs.rsp.toBitVec - 144#64) = 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsr : RdOK s.regs.rsp.toBitVec 136 := hsr0.within (by rw [e8]; simp)
  have hsw : WrOK s.regs.rsp.toBitVec 136 := hsw0.within (by rw [e8]; simp)
  have hal := hfix.al
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 136 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  simp only [MemI, Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core]
  rw [KCells_arena, hB, ← hsp]
  xnormt
  have E0 := fun (_ : Unit) => (⟨⟨hnd, hsp, hdf, h14, h15, hbx, h12, h13, hjn⟩, ⟨hve, hg48, hg56, hsort, hlast, hvh,
      hB, hS, hh0⟩, ⟨hthl, hbhl, hth3, hbh3, hft, hfb, hth32, hbh32, hneed⟩, ⟨htl, e8, hal, hspN⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      ∧ (_ ∧ _ ∧ _ ∧ _))
  clear hnd hsp hdf h14 h15 hbx h12 h13 hjn hve hg48 hg56 hsort hlast hvh hB hS hh0 hthl hbhl hth3 hbh3 hft hfb hth32
    hbh32 hneed htl e8 hal hspN
  xrun hk
  all_goals obtain ⟨⟨hnd, hsp, hdf, h14, h15, hbx, h12, h13, hjn⟩, ⟨hve, hg48, hg56, hsort, hlast, hvh, hB, hS, hh0⟩,
              ⟨hthl, hbhl, hth3, hbh3, hft, hfb, hth32, hbh32, hneed⟩, ⟨htl, e8, hal, hspN⟩⟩ := E0 ()
  rw [hcx, sl_unit64 hft hth32, sl_unit64 hfb hbh32]
  have hbhN := ConLecheX86.Prove.F11.Dread.SlotsProof.ms_toNat32 hbh32
  have hthN := ConLecheX86.Prove.F11.Dread.SlotsProof.ms_toNat32 hth32
  have hbh3' : bh + 3 ≤ i.x.img.us.length := by simp only [Handle] at hbh3 hh3 ⊢; lia
  generalize hvb : BitVec.ofNat 64 bh = vb at hbhN ⊢
  have hvb3 : vb.toNat + 3 ≤ i.x.img.us.length := by rw [hbhN]; exact hbh3'
  have hvb32 : vb.toNat < 2 ^ 32 := by rw [hbhN]; exact hbh32
  have hbhh : @LT.lt Nat _ bh h := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hbh3
  have hthh : @LT.lt Nat _ th h := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hth3
  have hpih : piTysP i.σ.store h = th :: piTysP i.σ.store bh := piTysP_pi hvh hbhh
  xrun hk
  ·
    rename_i ht7
    obtain ⟨ev, hev⟩ := Option.isSome_iff_exists.1 hbhl
    rw [hbhN, sl_tag hrep.1.arena hev] at ht7
    obtain ⟨th', bh', rfl⟩ : ∃ a b, ev = .forallE a b := by
      cases ev <;> simp [ConLecheX86.Prove.Store.tagOf] at ht7 ⊢
    have hlive' : LiveE i.σ.store bh := hbhl
    obtain ⟨-, -, -, -, hbh32'⟩ := sl_live hrep.1 hlive'
    obtain ⟨-, -, hth'3, hbh'3⟩ := echild2 hwf hev (Or.inr (Or.inr rfl))
    have hbh'h : @LT.lt Nat _ bh' bh := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hbh'3
    xcut (.lb i dom body bh g)
    · refine ⟨⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13⟩, hok, hfix, ⟨hjn, hinv, hve, hg48, hg56⟩, hbhN,
        ⟨u, hsort⟩, ⟨th', bh', hev⟩, ?_⟩
      rw [hlast, hpih, piTysP_pi hev hbh'h]; rfl
    · simp only [MemI, Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core]
      rw [KCells_arena, hB, ← hsp]
      xnormt
      xsep hm
    · simp only [ConLecheX86.Prove.F11.Dread.SlotsProof.wK, ConLecheX86.Prove.F11.Dread.SlotsProof.wW]; lia
  ·
    rename_i ht7
    have hnpi : ∀ t b, i.σ.store.viewE? bh ≠ some (.forallE t b) := by
      intro t' b' hv'
      rw [hbhN, sl_tag hrep.1.arena hv'] at ht7
      simp [ConLecheX86.Prove.Store.tagOf] at ht7
    have hlast' : (piTysP i.σ.store dom).getLast? = some th := by
      rw [hlast, hpih, piTysP_not hnpi]; rfl
    have E2 := fun (_ : Unit) => (⟨⟨hnd, hsp, hdf, h14, h15, hbx, h12, h13, hjn⟩, ⟨hve, hg48, hg56, hcx, hsort, hlast,
        hvh, hB, hS⟩, ⟨hh0, hh3, hwl, hh32, hthl, hbhl, hth3, hbh3, hft⟩, ⟨hfb, hbh32, hneed, htl, e8, hal, hspN,
        hbh3', hvb⟩, ⟨hbhN, hvb3, hvb32, hbhh, hthh, hpih, ht7, hlast'⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
    clear hnd hsp hdf h14 h15 hbx h12 h13 hjn hve hg48 hg56 hcx hsort hlast hvh hB hS hh0 hh3 hwl hh32 hthl hbhl hth3
      hbh3 hft hfb hbh32 hneed htl e8 hal hspN hbh3' hvb hbhN hvb3 hvb32 hbhh hthh hpih ht7 hlast'
    xrun hk
    all_goals obtain ⟨⟨hnd, hsp, hdf, h14, h15, hbx, h12, h13, hjn⟩, ⟨hve, hg48, hg56, hcx, hsort, hlast, hvh, hB,
                hS⟩, ⟨hh0, hh3, hwl, hh32, hthl, hbhl, hth3, hbh3, hft⟩, ⟨hfb, hbh32, hneed, htl, e8, hal, hspN,
                hbh3', hvb⟩, ⟨hbhN, hvb3, hvb32, hbhh, hthh, hpih, ht7, hlast'⟩⟩ := E2 ()
    refine wpS_callSpineLen (V := T.V) (by xtgt) hsl
      (⟨a.S, a.B, a.fe, i.x, i.σ, i.φ, false, a.lo, a.lim, ()⟩ : KArgs T.V Unit) i.x i.σ i.φ emp th (F := ?F1)
      ?hmem (by exact hS.symm) (by exact hB.symm) (ConLecheX86.Prove.F11.Dread.SlotsProof.sl_zext32 hthN hth32) hthl hrep hok.acc ?harea
      (by show a.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat; lia)
      (by show s.regs.rsp.toBitVec.toNat % 16 = 0; lia) (by first | rfl | exact hdf) ?hret
    case hmem =>
      unfold ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      rw [KCells_arena, hB]
      xent
    case harea =>
      have := hfix.area.below (n := 144) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at this
    case hret =>
      intro s1 ⟨k1, hd, hnk, hfn, hrax1, hrdx1, hhl⟩
      rw [numArgsS_eq hwf th hthl 0] at hnk
      rw [appFnS_eq hwf th hthl] at hfn
      obtain rfl := (Option.some.inj hnk)
      obtain rfl := (Option.some.inj hfn)
      have hrax : s1.regs.rax.toBitVec.toNat = (appArgsP i.σ.store th).length + 0 := hrax1
      have hrdx : s1.regs.rdx.toBitVec.toNat = appFnP i.σ.store th := hrdx1
      obtain ⟨hd0, hd3, -, -, hd32⟩ := sl_live hrep.1 hhl
      have hd3' : s1.regs.rdx.toBitVec.toNat + 3 ≤ i.x.img.us.length := by rw [hrdx]; exact hd3
      have hpa : RdOK a.a.pa (8 * a.a.hdr.length) := hfix.xa1
      have hhl9 : a.a.hdr.length = 9 := hfix.hdr
      unfold ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      rw [KCells_arena, hB]
      have hlt := s1.regs.rax.toBitVec.isLt
      rw [hrax] at hlt
      have hraxv : s1.regs.rax.toBitVec = BitVec.ofNat 64 (appArgsP i.σ.store th).length := by
        apply BitVec.eq_of_toNat_eq; rw [hrax, BitVec.toNat_ofNat]; lia
      obtain ⟨evh, hvh'⟩ := Option.isSome_iff_exists.1 hhl
      obtain ⟨hdl, -, -, -⟩ := echild2 hwf hve (Or.inr (Or.inr rfl))
      obtain ⟨-, -, -, -, hdom32⟩ := sl_live hrep.1 hdl
      have E3 := fun (_ : Unit) => (⟨⟨hnd, hsp, hdf, h14, h15, hbx, h12, h13, hjn⟩, ⟨hve, hg48, hg56, hcx, hsort,
          hlast, hvh, hB, hS⟩, ⟨hh0, hh3, hh32, hthl, hbhl, hth3, hbh3, hft, hfb⟩, ⟨hth32, hbh32, hneed, htl, e8, hal,
          hspN, hthN, hbh3'⟩, ⟨hvb, hbhN, hvb3, hvb32, hbhh, hthh, hpih, ht7, hlast'⟩, ⟨hnk, hrax1, hfn, hhl, hd0,
          hlt, hraxv, hvh', hdl, hdom32⟩⟩ :
          (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
          ∧ _ ∧ _ ∧ _))
      clear hnd hsp hdf h14 h15 hbx h12 h13 hjn hve hg48 hg56 hcx hsort hlast hvh hB hS hh0 hh3 hh32 hthl hbhl hth3
        hbh3 hft hfb hth32 hbh32 hneed htl e8 hal hspN hthN hbh3' hvb hbhN hvb3 hvb32 hbhh hthh hpih ht7 hlast' hnk
        hrax1 hfn hhl hd0 hlt hraxv hvh' hdl hdom32
      xrun hk
      all_goals obtain ⟨⟨hnd, hsp, hdf, h14, h15, hbx, h12, h13, hjn⟩, ⟨hve, hg48, hg56, hcx, hsort, hlast, hvh, hB,
                  hS⟩, ⟨hh0, hh3, hh32, hthl, hbhl, hth3, hbh3, hft, hfb⟩, ⟨hth32, hbh32, hneed, htl, e8, hal, hspN,
                  hthN, hbh3'⟩, ⟨hvb, hbhN, hvb3, hvb32, hbhh, hthh, hpih, ht7, hlast'⟩, ⟨hnk, hrax1, hfn, hhl, hd0,
                  hlt, hraxv, hvh', hdl, hdom32⟩⟩ := E3 ()
      ·
        have hn4 : (BitVec.setWidth 32 (BitVec.setWidth 8 (i.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)) ==
            4#32) = false := by assumption
        rw [hrdx, sl_tag hrep.1.arena hvh'] at hn4
        have hnc : ∀ a b, evh ≠ .const a b := by
          rintro a b rfl; simp [ConLecheX86.Prove.Store.tagOf] at hn4
        have hwf' : (T.I.store i.σ).WF := by rw [ConLecheX86.F2.Prove.F11.TierI.store_eq]; exact hwf
        have hdl' : LiveX (T.I.store i.σ) dom := by rw [ConLecheX86.F2.Prove.F11.TierI.store_eq]; exact hdl
        have hres' : (T.I.store i.σ).viewE? (piResP (T.I.store i.σ) dom) = some (.sort u) := by
          rw [ConLecheX86.F2.Prove.F11.TierI.store_eq]; exact hsort
        have hlast'' : (piTysP (T.I.store i.σ) dom).getLast? = some th := by rw [ConLecheX86.F2.Prove.F11.TierI.store_eq]; exact hlast'
        have hml' : LiveX (T.I.store i.σ) th := by rw [ConLecheX86.F2.Prove.F11.TierI.store_eq]; exact hthl
        have hh' : (T.I.store i.σ).viewE? (appFnP (T.I.store i.σ) th) = some evh := by
          rw [ConLecheX86.F2.Prove.F11.TierI.store_eq]; exact hvh'
        have hve' : (T.I.store i.σ).viewE? i.e = some (.forallE dom body) := by rw [ConLecheX86.F2.Prove.F11.TierI.store_eq]; exact hve
        have hrun := @ConLecheX86.F2.Prove.F11.Dread.SlotsModel.inv_slot_none RState T.I _ _ _ _ _ _ _ _ _ _ _ _ _ hinv hjn hve'
          (@ConLecheX86.F2.Prove.F11.Dread.SlotsModel.slot_nohead RState T.I _ _ _ _ _ _ _ hwf' hdl' hdom32 _ hres' _ hlast'' hml' hth32 _ hh' hnc)
        have hn32 := hfix.n32
        have hrl := a.rl.isLt
        have hr2 := hfix.room2
        have hM : (sM T a).toNat = (sA T a).toNat + 24 * a.a.n := ConLecheX86.Prove.F11.Dread.SlotsProof.ofNat_toNat_add (by lia)
        have htop := hok.top
        have hsA : (sA T a).toNat = a.rt.toNat := rfl
        have hPs : i.Ps.length = i.sls.length := hok.plen.trans hok.len.symm
        xcut (.none i.σ i.x i.φ i.top ⟨g.c48, g.c56, BitVec.ofNat 64 th, s1.regs.rax.toBitVec, g.c80, g.c88, g.c96⟩)
        · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hfix, hrun, hok.rep, hok.geo, hok.acc, hok.ext,
            hok.φle, hok.ext_pk, hok.room, by lia⟩
        · have hm' := SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
            (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
            (sepConj_mono_left (ConLecheX86.Prove.F11.Dread.SlotsProof.roomS_region hPs hok.len (Nat.le_of_lt hjn) hM (by lia))))))))))) hm
          simp only [MemN, Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core]
          rw [KCells_arena, hB, ← hsp]
          xnormt
          xsep hm'
        · simp only [ConLecheX86.Prove.F11.Dread.SlotsProof.wK, ConLecheX86.Prove.F11.Dread.SlotsProof.wW]; lia
      ·
        have h4 : BitVec.setWidth 32 (BitVec.setWidth 8 (i.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32)) = 4#32 := by
          assumption
        rw [hrdx, sl_tag hrep.1.arena hvh'] at h4
        obtain ⟨nm, us, rfl⟩ : ∃ nm us, evh = .const nm us := by
          cases evh <;> simp [ConLecheX86.Prove.Store.tagOf] at h4 ⊢
        have hw1 : ConLecheX86.Prove.Store.u64At i.x.img.us (appFnP i.σ.store th + 2) = ConLecheX86.Prove.Store.pack nm us :=
          (ConLecheX86.Prove.Store.live_facts2 hrep.1 hvh').2.1
        have hnm : @LT.lt Nat _ nm (appFnP i.σ.store th) :=
          hwf.kids_lt (node_of_viewE hvh') nm (by simp [Node.kids])
        have hus : @LT.lt Nat _ us (appFnP i.σ.store th) :=
          hwf.kids_lt (node_of_viewE hvh') us (by simp [Node.kids])
        have hnm32 : @LT.lt Nat _ nm (2 ^ 32) := by lia
        have hus32 : @LT.lt Nat _ us (2 ^ 32) := by lia
        have hk32 : a.a.p.k < 2 ^ 32 := by rw [← hfix.shk]; exact BitVec.isLt _
        have hd4 : s1.regs.rdx.toBitVec.toNat + 4 ≤ i.x.img.us.length := by
          have := (ConLecheX86.Prove.Store.live_facts2 hrep.1 hvh').2.2.2.1
          simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at this
          rw [hrdx]; lia
        xrun hk
        xcut (.ms i dom body th nm us a.a.p.k
          ⟨g.c48, g.c56, BitVec.ofNat 64 th, BitVec.ofNat 64 (appArgsP i.σ.store th).length,
            ConLecheX86.Prove.Store.pack nm us, g.c88, g.c96⟩)
        · refine ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13⟩, hok, hfix,
            ⟨hjn, hinv, hve, hg48, hg56⟩, ⟨⟨u, hsort⟩, hlast', hthl, hvh', rfl, rfl, rfl⟩, ?_, ?_, Nat.le_refl _, ?_,
            fun t' ht' => absurd ht' (by lia)⟩
          · show (BitVec.setWidth 64 (BitVec.setWidth 32
              (ConLecheX86.Prove.Store.u64At i.x.img.us (s1.regs.rdx.toBitVec.toNat + 2)))).toNat = nm
            rw [hrdx, hw1]; exact ConLecheX86.Prove.F11.Dread.SlotsProof.ms_pack_lo_toNat hnm32 hus32
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0))).toNat = a.a.p.k
            have := hfix.shk
            simp only [ShK, lo32, BitVec.toNat_setWidth] at this
            simp only [BitVec.ushiftRight_zero, BitVec.toNat_setWidth]
            lia
          · show a.a.hdr.getD 6 0#64 = shMembers a.a.hdr + BitVec.ofNat 64 (40 * (a.a.p.k - a.a.p.k))
            simp [shMembers]
        · rw [hrdx, hw1, hraxv] at hm
          simp only [MemI, Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core]
          rw [KCells_arena, hB, ← hsp]
          xnormt
          xsep hm
        · simp only [ConLecheX86.Prove.F11.Dread.SlotsProof.wK, ConLecheX86.Prove.F11.Dread.SlotsProof.wW]; lia

set_option maxHeartbeats 8000000 in
theorem r_ms {k : Nat} (hk : XInfixAt F2.Prove.F11.Code.IbClassReadSlots.code k) {nd : Nat} (hnd : 144 ≤ nd)
    (L : F2.Prove.F11.Leaf.EnvLink T.V)
    (hef : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (a : IArgs T SlotsArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i : It T)
    (dom body mdom nm us : Handle) (q : Nat) (g : ConLecheX86.Prove.F11.Dread.SlotsProof.VC) :
    (cuts T nd a R ra t).Region ((slotsC T nd).Outcome 0 a R ra t) (.ms i dom body mdom nm us q g) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13⟩, hok, hfix, ⟨hjn, hinv, hve, hg48, hg56⟩,
    ⟨⟨u, hsort⟩, hlastm, hml, hhd, hg64, hg72, hg80⟩, hdi, hcx, hqk, hr8, hnot⟩ := hpre
  have hB : a.B = s.regs.r15.toBitVec := by rw [h15]; exact hfix.B.symm
  have hS : a.S = s.regs.r14.toBitVec := by rw [h14]; exact hfix.S.symm
  have hrep := hok.rep
  have hwf : i.σ.store.WF := hrep.1.wf
  have hBw : RdOK s.regs.r15.toBitVec (4 * i.x.img.us.length) := hB ▸ hok.acc.1.2.1
  have hneed := hfix.need
  have htl := t.regs.rsp.toBitVec.isLt
  obtain ⟨hsr0, hsw0⟩ := hfix.area.guard (slack := 144) (by lia)
  have e8 : s.regs.rsp.toBitVec - (t.regs.rsp.toBitVec - 144#64) = 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsr : RdOK s.regs.rsp.toBitVec 136 := hsr0.within (by rw [e8]; simp)
  have hsw : WrOK s.regs.rsp.toBitVec 136 := hsw0.within (by rw [e8]; simp)
  have hal := hfix.al
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 136 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hmsl : a.a.mws.length = 5 * a.a.p.k := hfix.ms.1
  have hk32 : a.a.p.k < 2 ^ 32 := by rw [← hfix.shk]; exact BitVec.isLt _
  have hxa2 : RdOK (shMembers a.a.hdr) (8 * a.a.mws.length) := hfix.xa2
  have hoff8 : (s.regs.r8.toBitVec - shMembers a.a.hdr).toNat = 40 * (a.a.p.k - q) := by
    rw [hr8, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; lia
  have hfl : LiveE i.σ.store (appFnP i.σ.store mdom) := by rw [LiveE, hhd]; rfl
  obtain ⟨-, -, -, -, hf32⟩ := sl_live hrep.1 hfl
  have hnm : @LT.lt Nat _ nm (appFnP i.σ.store mdom) := hwf.kids_lt (node_of_viewE hhd) nm (by simp [Node.kids])
  have hnm32 : @LT.lt Nat _ nm (2 ^ 32) := by lia
  have hkl : a.a.p.memberNames.length = a.a.p.k := by simp [BlockShape.memberNames, BlockShape.k]
  simp only [MemI, Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core]
  rw [KCells_arena, hB, ← hsp]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  ·
    have hcontF : a.a.p.memberNames.contains nm = false := by
      rw [Bool.eq_false_iff]; intro hc
      have hmem : nm ∈ a.a.p.memberNames := by simpa using hc
      obtain ⟨t', ht', he⟩ := List.getElem_of_mem hmem
      exact hnot t' (by lia) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht', Option.getD_some]; exact he)
    have hnmN : ∃ v, i.σ.store.node? nm = some (.n v) := by
      have hd := ConLecheX86.Link.decodeE_isSome_of_view hwf hhd
      rw [ConLecheX86.Link.decodeE_of_view hwf hhd] at hd
      have h1 := ((opt2_isSome_iff _ _ _).1 hd).1
      cases hvn : i.σ.store.viewN? nm with
      | none => rw [ConLecheX86.Model.Store.decodeN.eq_1, hvn] at h1; simp at h1
      | some v => exact ⟨v, ConLecheX86.Link.node?_of_viewN hvn⟩
    xnormt
    have E5 := fun (_ : Unit) => (⟨⟨hsp, hdf, h14, h15, hbx, h12, h13, hve, hg48⟩, ⟨hg56, hsort, hlastm, hhd, hg64,
        hg72, hg80, hdi, hB⟩, ⟨hS, e8, hal, hspN, hmsl, hkl, hcx, hr8, hoff8, hcontF⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
        ∧ _))
    clear hsp hdf h14 h15 hbx h12 h13 hve hg48 hg56 hsort hlastm hhd hg64 hg72 hg80 hdi hB hS e8 hal hspN hmsl hkl hcx
      hr8 hoff8 hcontF
    xrun hk
    all_goals obtain ⟨⟨hsp, hdf, h14, h15, hbx, h12, h13, hve, hg48⟩, ⟨hg56, hsort, hlastm, hhd, hg64, hg72, hg80,
                hdi, hB⟩, ⟨hS, e8, hal, hspN, hmsl, hkl, hcx, hr8, hoff8, hcontF⟩⟩ := E5 ()
    ·
      rename_i hz
      have h0 : s.regs.rcx.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hcx]; rfl)
      rw [h0] at hz; exact absurd hz (by decide)
    · refine wpS_callEnvFindL T L (by xtgt) hef a.S a.B a.lim a.lo a.fe i.x i.σ i.φ nm (F := ?F1) ?hmem
        (by exact hS.symm) (by exact hB.symm) hdi hnmN hrep ?hφ hok.acc ?harea
        (by show a.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat; lia)
        (by show s.regs.rsp.toBitVec.toNat % 16 = 0; lia) (by first | rfl | exact hdf) ?hret ?hend
      case hmem =>
        rw [KCells_arena, hB]
        xent
      case hφ =>
        have := hok.φle; have := hfix.top; unfold fuelTop at *; lia
      case harea =>
        have := hfix.area.below (n := 144) (by lia)
        rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          at this
      case hend =>
        intro ra' a' s' hg hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · exact ConLecheX86.Prove.F11.Dread.SlotsProof.sl_end hm' (by xent)
      case hret =>
        intro s1 φ' hφ' hres
        have hφa : φ' ≤ a.φ := Nat.le_trans hφ' hok.φle
        have hok' : ItOK T a { i with φ := φ' } :=
          ⟨hok.len, hok.plen, hok.rep, hok.geo, hok.acc, hok.ext, hφa, hok.ext_pk, hok.room, hok.top⟩
        have hnpc := @npc_outside RState T.I a.a.p a.fe nm i.σ hcontF
        rw [ConLecheX86.F2.Prove.F11.TierI.store_eq] at hnpc
        cases hf : a.fe.findV i.σ.store nm with
        | none =>
          rw [hf] at hres hnpc
          have hr0 : s1.regs.rax.toBitVec = 0#64 := hres.1
          rw [KCells_arena, hB]
          xrun hk
          xcut (.npc { i with φ := φ' } dom body mdom nm us 0 g)
          · exact ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13⟩, hok', hfix,
              ⟨hjn, hinv, hve, hg48, hg56⟩, ⟨⟨u, hsort⟩, hlastm, hml, hhd, hg64, hg72, hg80⟩, by first | rfl | trivial, hnpc⟩
          · simp only [MemI, Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core]
            rw [KCells_arena, hB, ← hsp]
            xnormt
            xsep hm
          · simp only [ConLecheX86.Prove.F11.Dread.SlotsProof.wK, ConLecheX86.Prove.F11.Dread.SlotsProof.wW]; lia
        | some c =>
          rw [hf] at hres hnpc
          have hER := L.ok _ _ _ _ hrep.2.2.1
          have hEA := L.acc _ _ _ hok.acc.2.2.1
          have hrnz : s1.regs.rax.toBitVec ≠ 0#64 := F2.Prove.Env.CRecAt.rax_ne_zero hER hres
          obtain ⟨o, ⟨hra, -, hc⟩ | ⟨hra, -, hc⟩⟩ := hres
          ·
            have hra' : s1.regs.rax.toBitVec = (L.img i.x.env).eb + BitVec.ofNat 64 (8 * o) := hra
            have hlim := hER.et_le
            have hgeo := hER.eb_geom
            have ho6 := hc.1
            have hoR : (s1.regs.rax.toBitVec - (L.img i.x.env).eb).toNat = 8 * o := by
              rw [hra', X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; lia
            have hoR24 : (s1.regs.rax.toBitVec + 24#64 - (L.img i.x.env).eb).toNat = 8 * o + 24 := by
              rw [hra', BitVec.add_assoc, X86WP.bv_add_sub_cancel_left]
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
            have hEw : WrOK (L.img i.x.env).eb (8 * (L.img i.x.env).ews.length) := hEA.1
            have hrdR : RdOK s1.regs.rax.toBitVec 8 := RdOK.of_wr (hEw.within (by rw [hoR]; lia))
            have hrdR24 : RdOK (s1.regs.rax.toBitVec + 24#64) 8 := RdOK.of_wr (hEw.within (by rw [hoR24]; lia))
            rw [KCells_arena, hB]
            simp only [KRestW, L.cells, ConLecheX86.Prove.Env.EnvCells]
            xrun hk
            ·
              rename_i hk4
              rw [hoR, show 8 * o / 8 = o by lia] at hk4
              obtain ⟨v, capsF2, rfl⟩ := ConLecheX86.Prove.F11.Dread.SlotsProof.ms_kind4 hc (ConLecheX86.Prove.F11.Dread.SlotsProof.ms_fld_of_byte (by decide) hk4)
              have hnp : ConLecheX86.Prove.Store.fld ((L.img i.x.env).ews.getD (o + 3) 0#64) 0 32 = capsF2.nparams := by
                have hka := hc.2.2.2.2
                simp only [ConLecheX86.Prove.Env.KindAt] at hka
                exact hka.2.2.2.2.1
              xcut (.npc { i with φ := φ' } dom body mdom nm us capsF2.nparams g)
              · refine ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13⟩, hok', hfix,
                  ⟨hjn, hinv, hve, hg48, hg56⟩, ⟨⟨u, hsort⟩, hlastm, hml, hhd, hg64, hg72, hg80⟩, ?_, hnpc⟩
                show (BitVec.setWidth 64 (BitVec.setWidth 32 ((L.img i.x.env).ews.getD
                  ((s1.regs.rax.toBitVec + 24#64 - (L.img i.x.env).eb).toNat / 8) 0#64))).toNat = capsF2.nparams
                rw [hoR24, show (8 * o + 24) / 8 = o + 3 by lia, ConLecheX86.Prove.F11.Dread.SlotsProof.ms_lo32_fld, hnp]
              · simp only [MemI, Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core]
                rw [KCells_arena, hB, ← hsp]
                simp only [KRestW, L.cells, ConLecheX86.Prove.Env.EnvCells]
                xnormt
                xsep hm
              · simp only [ConLecheX86.Prove.F11.Dread.SlotsProof.wK, ConLecheX86.Prove.F11.Dread.SlotsProof.wW]; lia
            ·
              have hn4 : (BitVec.setWidth 32 (BitVec.setWidth 8 ((L.img i.x.env).ews.getD
                  ((s1.regs.rax.toBitVec - (L.img i.x.env).eb).toNat / 8) 0#64)) == 4#32) = false := by
                assumption
              rw [hoR, show 8 * o / 8 = o by lia] at hn4
              have hn4' : ConLecheX86.Prove.Store.fld ((L.img i.x.env).ews.getD o 0#64) 0 8 ≠ 4 := by
                intro h4; rw [ConLecheX86.Prove.F11.Dread.SlotsProof.ms_byte h4] at hn4; exact absurd hn4 (by decide)
              rw [ConLecheX86.Prove.F11.Dread.SlotsProof.ms_npc0 hc hn4'] at hnpc
              xcut (.npc { i with φ := φ' } dom body mdom nm us 0 g)
              · exact ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13⟩, hok', hfix,
                  ⟨hjn, hinv, hve, hg48, hg56⟩, ⟨⟨u, hsort⟩, hlastm, hml, hhd, hg64, hg72, hg80⟩,
                  by first | rfl | trivial, hnpc⟩
              · simp only [MemI, Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core]
                rw [KCells_arena, hB, ← hsp]
                simp only [KRestW, L.cells, ConLecheX86.Prove.Env.EnvCells]
                xnormt
                xsep hm
              · simp only [ConLecheX86.Prove.F11.Dread.SlotsProof.wK, ConLecheX86.Prove.F11.Dread.SlotsProof.wW]; lia
          ·
            have hra' : s1.regs.rax.toBitVec = (L.img i.x.env).rb + BitVec.ofNat 64 (8 * o) := hra
            have hlim := hER.rt_le
            have hgeo := hER.rb_geom
            have ho6 := hc.1
            have hoR : (s1.regs.rax.toBitVec - (L.img i.x.env).rb).toNat = 8 * o := by
              rw [hra', X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; lia
            have hoR24 : (s1.regs.rax.toBitVec + 24#64 - (L.img i.x.env).rb).toNat = 8 * o + 24 := by
              rw [hra', BitVec.add_assoc, X86WP.bv_add_sub_cancel_left]
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
            have hEw : WrOK (L.img i.x.env).rb (8 * (L.img i.x.env).rws.length) := hEA.2.2.2
            have hrdR : RdOK s1.regs.rax.toBitVec 8 := RdOK.of_wr (hEw.within (by rw [hoR]; lia))
            have hrdR24 : RdOK (s1.regs.rax.toBitVec + 24#64) 8 := RdOK.of_wr (hEw.within (by rw [hoR24]; lia))
            rw [KCells_arena, hB]
            simp only [KRestW, L.cells, ConLecheX86.Prove.Env.EnvCells]
            have E8 := fun (_ : Unit) => (⟨⟨hnd, hsp, hdf, h14, h15, hbx, h12, h13, hjn⟩, ⟨hve, hg48, hg56, hsort,
                hlastm, hhd, hg64, hg72, hg80⟩, ⟨hdi, hB, hS, hneed, htl, e8, hal, hspN, hk32⟩, ⟨hf32, hnm, hnm32,
                hkl, hcx, hqk, hr8, hoff8, hcontF⟩, ⟨hφ', hφa, hnpc, hf, hra⟩⟩ :
                (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
                ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _))
            clear hnd hsp hdf h14 h15 hbx h12 h13 hjn hve hg48 hg56 hsort hlastm hhd hg64 hg72 hg80 hdi hB hS hneed
              htl e8 hal hspN hk32 hf32 hnm hnm32 hkl hcx hqk hr8 hoff8 hcontF hφ' hφa hnpc hf hra
            xrun hk
            all_goals obtain ⟨⟨hnd, hsp, hdf, h14, h15, hbx, h12, h13, hjn⟩, ⟨hve, hg48, hg56, hsort, hlastm, hhd,
                        hg64, hg72, hg80⟩, ⟨hdi, hB, hS, hneed, htl, e8, hal, hspN, hk32⟩, ⟨hf32, hnm, hnm32, hkl,
                        hcx, hqk, hr8, hoff8, hcontF⟩, ⟨hφ', hφa, hnpc, hf, hra⟩⟩ := E8 ()
            ·
              rename_i hk4
              rw [hoR, show 8 * o / 8 = o by lia] at hk4
              obtain ⟨v, capsF2, rfl⟩ := ConLecheX86.Prove.F11.Dread.SlotsProof.ms_kind4 hc (ConLecheX86.Prove.F11.Dread.SlotsProof.ms_fld_of_byte (by decide) hk4)
              have hnp : ConLecheX86.Prove.Store.fld ((L.img i.x.env).rws.getD (o + 3) 0#64) 0 32 = capsF2.nparams := by
                have hka := hc.2.2.2.2
                simp only [ConLecheX86.Prove.Env.KindAt] at hka
                exact hka.2.2.2.2.1
              xcut (.npc { i with φ := φ' } dom body mdom nm us capsF2.nparams g)
              · refine ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13⟩, hok', hfix,
                  ⟨hjn, hinv, hve, hg48, hg56⟩, ⟨⟨u, hsort⟩, hlastm, hml, hhd, hg64, hg72, hg80⟩, ?_, hnpc⟩
                show (BitVec.setWidth 64 (BitVec.setWidth 32 ((L.img i.x.env).rws.getD
                  ((s1.regs.rax.toBitVec + 24#64 - (L.img i.x.env).rb).toNat / 8) 0#64))).toNat = capsF2.nparams
                rw [hoR24, show (8 * o + 24) / 8 = o + 3 by lia, ConLecheX86.Prove.F11.Dread.SlotsProof.ms_lo32_fld, hnp]
              · simp only [MemI, Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core]
                rw [KCells_arena, hB, ← hsp]
                simp only [KRestW, L.cells, ConLecheX86.Prove.Env.EnvCells]
                xnormt
                xsep hm
              · simp only [ConLecheX86.Prove.F11.Dread.SlotsProof.wK, ConLecheX86.Prove.F11.Dread.SlotsProof.wW]; lia
            ·
              have hn4 : (BitVec.setWidth 32 (BitVec.setWidth 8 ((L.img i.x.env).rws.getD
                  ((s1.regs.rax.toBitVec - (L.img i.x.env).rb).toNat / 8) 0#64)) == 4#32) = false := by
                assumption
              rw [hoR, show 8 * o / 8 = o by lia] at hn4
              have hn4' : ConLecheX86.Prove.Store.fld ((L.img i.x.env).rws.getD o 0#64) 0 8 ≠ 4 := by
                intro h4; rw [ConLecheX86.Prove.F11.Dread.SlotsProof.ms_byte h4] at hn4; exact absurd hn4 (by decide)
              rw [ConLecheX86.Prove.F11.Dread.SlotsProof.ms_npc0 hc hn4'] at hnpc
              xcut (.npc { i with φ := φ' } dom body mdom nm us 0 g)
              · exact ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13⟩, hok', hfix,
                  ⟨hjn, hinv, hve, hg48, hg56⟩, ⟨⟨u, hsort⟩, hlastm, hml, hhd, hg64, hg72, hg80⟩,
                  by first | rfl | trivial, hnpc⟩
              · simp only [MemI, Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core]
                rw [KCells_arena, hB, ← hsp]
                simp only [KRestW, L.cells, ConLecheX86.Prove.Env.EnvCells]
                xnormt
                xsep hm
              · simp only [ConLecheX86.Prove.F11.Dread.SlotsProof.wK, ConLecheX86.Prove.F11.Dread.SlotsProof.wW]; lia
  ·
    have hidx : 5 * (a.a.p.k - q) < a.a.mws.length := by lia
    have hbase : shMembers a.a.hdr + BitVec.ofNat 64 (5 * (a.a.p.k - q)) * 8#64 = s.regs.r8.toBitVec := by
      rw [hr8]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
    rw [ConLecheX86.WordArrays.wordsRO_split (shMembers a.a.hdr) a.a.mws _ hidx, hbase]
    have hrd8 : RdOK s.regs.r8.toBitVec 8 := hxa2.within (by rw [hoff8]; lia)
    have hrdi32 : (BitVec.setWidth 32 s.regs.rdi.toBitVec).toNat = nm := by
      rw [BitVec.toNat_setWidth, hdi]; lia
    have hw32 : (BitVec.setWidth 32 (a.a.mws.getD (5 * (a.a.p.k - q)) 0#64)).toNat =
        a.a.p.memberNames.getD (a.a.p.k - q) 0 := hfix.ms.2 (a.a.p.k - q) (by lia)
    xnormt
    xrun hk
    ·
      rename_i hne
      have hne' : a.a.p.memberNames.getD (a.a.p.k - q) 0 ≠ nm := by
        intro he
        have : BitVec.setWidth 32 s.regs.rdi.toBitVec = BitVec.setWidth 32 (a.a.mws.getD (5 * (a.a.p.k - q)) 0#64) :=
          BitVec.eq_of_toNat_eq (by rw [hrdi32, hw32, he])
        rw [this] at hne; simp at hne
      xcut (.ms i dom body mdom nm us (q - 1) g)
      · refine ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13⟩, hok, hfix,
          ⟨hjn, hinv, hve, hg48, hg56⟩, ⟨⟨u, hsort⟩, hlastm, hml, hhd, hg64, hg72, hg80⟩, hdi, ?_, by lia, ?_, ?_⟩
        · show (s.regs.rcx.toBitVec - 1#64).toNat = q - 1
          rw [BitVec.toNat_sub, hcx]; simp only [BitVec.toNat_ofNat]; lia
        · show s.regs.r8.toBitVec + 40#64 = shMembers a.a.hdr + BitVec.ofNat 64 (40 * (a.a.p.k - (q - 1)))
          rw [hr8, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        · intro t' ht'
          rcases Nat.lt_or_ge t' (a.a.p.k - q) with h1 | h1
          · exact hnot t' h1
          · rw [show t' = a.a.p.k - q by lia]; exact hne'
      · rw [← hbase, ← ConLecheX86.WordArrays.wordsRO_split _ _ _ hidx] at hm
        simp only [MemI, Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core]
        rw [KCells_arena, hB, ← hsp]
        xnormt
        xsep hm
      · simp only [ConLecheX86.Prove.F11.Dread.SlotsProof.wK, ConLecheX86.Prove.F11.Dread.SlotsProof.wW]; lia
    ·
      rename_i hz
      have := congrArg BitVec.toNat hz
      rw [hcx] at this; simp at this; lia
    ·
      rename_i heq
      have he : a.a.p.memberNames.getD (a.a.p.k - q) 0 = nm := by rw [← hw32, ← heq, hrdi32]
      have hlt : a.a.p.k - q < a.a.p.memberNames.length := by lia
      have hmem : nm ∈ a.a.p.memberNames := by
        rw [← he, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem _
      have hcont : a.a.p.memberNames.contains nm = true := by simpa using hmem
      xcut (.npc i dom body mdom nm us a.a.p.nP g)
      · refine ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13⟩, hok, hfix,
          ⟨hjn, hinv, hve, hg48, hg56⟩, ⟨⟨u, hsort⟩, hlastm, hml, hhd, hg64, hg72, hg80⟩, ?_,
          @npc_member RState T.I a.a.p a.fe nm i.σ hcont⟩
        show (BitVec.ofNat 64 a.a.p.nP).toNat = a.a.p.nP
        have := hfix.npn
        rw [BitVec.toNat_ofNat]; lia
      · rw [← hbase, ← ConLecheX86.WordArrays.wordsRO_split _ _ _ hidx] at hm
        simp only [MemI, Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core]
        rw [KCells_arena, hB, ← hsp]
        xnormt
        xsep hm
      · simp only [ConLecheX86.Prove.F11.Dread.SlotsProof.wK, ConLecheX86.Prove.F11.Dread.SlotsProof.wW]; lia

end ConLecheX86.F2.Prove.F11.Dread.SlotsProof
