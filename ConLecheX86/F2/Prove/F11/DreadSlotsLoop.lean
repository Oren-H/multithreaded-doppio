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
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DreadSlotsLoop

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

variable (T : TierI) [XHost]

set_option maxHeartbeats 8000000 in
theorem r_loop {k : Nat} (hk : XInfixAt F2.Prove.F11.Code.IbClassReadSlots.code k) {nd : Nat}
    (hnd : 144 ≤ nd) (a : IArgs T SlotsArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i : It T) (g : ConLecheX86.Prove.F11.Dread.SlotsProof.VC) :
    (cuts T nd a R ra t).Region ((slotsC T nd).Outcome 0 a R ra t) (.loop i g) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13⟩, hbp, hok, hfix, hjn, hinv, hlive⟩ := hpre
  have hneed := hfix.need
  have ht136 : 144 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 136 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hS : a.S = s.regs.r14.toBitVec := by rw [h14, hfix.S]
  have hB : a.B = s.regs.r15.toBitVec := by rw [h15, hfix.B]
  obtain ⟨hfr, hfw⟩ : StackAt 136 t.regs.rsp.toBitVec := hfix.area.guard (by lia)
  rw [← hsp] at hfr hfw
  have hBw : RdOK s.regs.r15.toBitVec (4 * i.x.img.us.length) := hB ▸ hok.acc.1.2.1
  obtain ⟨he0, he3, -, hel, he32⟩ := sl_live hok.rep.1 hlive
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 136#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hn32 := hfix.n32
  have hrl := a.rl.isLt
  have hr2 := hfix.room2
  have hM : (sM T a).toNat = (sA T a).toNat + 24 * a.a.n := ConLecheX86.Prove.F11.Dread.SlotsProof.ofNat_toNat_add (by lia)
  have htop := hok.top
  have hsA : (sA T a).toNat = a.rt.toNat := rfl
  have hPs : i.Ps.length = i.sls.length := hok.plen.trans hok.len.symm
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.1 hlive
  have hv' : (T.I.store i.σ).viewE? i.e = some w := by rw [ConLecheX86.F2.Prove.F11.TierI.store_eq]; exact hv
  simp only [MemI, Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core]
  rw [KCells_arena, hB, ← hsp, ht]
  xnormt
  xrun hk
  ·
    rename_i hne0 hnt
    have hlt : i.j < a.a.n := by
      have h1 : s.regs.rbx.toBitVec ≠ BitVec.ofNat 64 a.a.n := by simpa using hne0
      have h2 : i.j ≠ a.a.n := fun h => h1 (BitVec.eq_of_toNat_eq (by rw [hbx, BitVec.toNat_ofNat]; lia))
      lia
    rw [hbp, sl_tag hok.rep.1.arena hv] at hnt
    have hne : ∀ x y, w ≠ .forallE x y := by
      rintro x y rfl; simp [ConLecheX86.Prove.Store.tagOf] at hnt
    xcut (.none i.σ i.x i.φ i.top g)
    · exact ⟨hsp, hdf, hkept, h14, h15, hfix, @ConLecheX86.F2.Prove.F11.Dread.SlotsModel.inv_notpi RState T.I _ _ _ _ _ _ _ _ _ _ hinv hlt _ hv' hne, hok.rep, hok.geo, hok.acc, hok.ext,
        hok.φle, hok.ext_pk, hok.room, by lia⟩
    · have hm' := SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left (ConLecheX86.Prove.F11.Dread.SlotsProof.roomS_region hPs hok.len hjn hM (by lia)))))) hm
      simp only [MemN, Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core]
      rw [KCells_arena, hB, ← hsp, ht]
      xnormt
      xsep hm'
    · simp only [ConLecheX86.Prove.F11.Dread.SlotsProof.wK, ConLecheX86.Prove.F11.Dread.SlotsProof.wW]; lia
  ·
    rename_i hne0 ht7
    have hlt : i.j < a.a.n := by
      have h1 : s.regs.rbx.toBitVec ≠ BitVec.ofNat 64 a.a.n := by simpa using hne0
      have h2 : i.j ≠ a.a.n := fun h => h1 (BitVec.eq_of_toNat_eq (by rw [hbx, BitVec.toNat_ofNat]; lia))
      lia
    rw [hbp, sl_tag hok.rep.1.arena hv] at ht7
    obtain ⟨dom, body, rfl⟩ : ∃ dom body, w = .forallE dom body := by
      cases w <;> simp [ConLecheX86.Prove.Store.tagOf] at ht7 ⊢
    obtain ⟨hfd, hfb⟩ : i.x.img.us.getD (i.e + 1) 0 = BitVec.ofNat 32 dom ∧
        i.x.img.us.getD (i.e + 2) 0 = BitVec.ofNat 32 body :=
      (ConLecheX86.Prove.Store.live_facts2 hok.rep.1 hv).2.1
    obtain ⟨hdl, hbl, hd3, hb3⟩ := echild2 hok.rep.1.wf hv (Or.inr (Or.inr rfl))
    have hd32 := ConLecheX86.Prove.F11.Dread.SlotsProof.sl_lt32 hd3 he32
    have hb32 := ConLecheX86.Prove.F11.Dread.SlotsProof.sl_lt32 hb3 he32
    have hdomv : BitVec.setWidth 64 (i.x.img.us.getD (s.regs.rbp.toBitVec.toNat + 1) 0#32) =
        BitVec.ofNat 64 dom := by
      apply BitVec.eq_of_toNat_eq
      rw [hbp, ConLecheX86.Prove.Store.unit_val hfd hd32, BitVec.toNat_ofNat]; lia
    have hbodyv : BitVec.setWidth 64 (i.x.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32) =
        BitVec.ofNat 64 body := by
      apply BitVec.eq_of_toNat_eq
      rw [hbp, ConLecheX86.Prove.Store.unit_val hfb hb32, BitVec.toNat_ofNat]; lia
    xcut (.pr i dom body dom ⟨BitVec.ofNat 64 dom, BitVec.ofNat 64 body, g.c64, g.c72, g.c80, g.c88, g.c96⟩)
    · refine ⟨⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13⟩, hok, hfix, ⟨hlt, hinv, hv, rfl, rfl⟩, ?_, ?_, hdl, rfl⟩
      · show (BitVec.setWidth 64 (i.x.img.us.getD (s.regs.rbp.toBitVec.toNat + 1) 0#32)).toNat = dom
        rw [hdomv, BitVec.toNat_ofNat]; lia
      · show (BitVec.setWidth 64 (i.x.img.us.getD (s.regs.rbp.toBitVec.toNat + 1) 0#32)).toNat = dom
        rw [hdomv, BitVec.toNat_ofNat]; lia
    · rw [hdomv, hbodyv] at hm
      simp only [MemI, Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core]
      rw [KCells_arena, hB, ← hsp, ht]
      xnormt
      xsep hm
    · simp only [ConLecheX86.Prove.F11.Dread.SlotsProof.wK, ConLecheX86.Prove.F11.Dread.SlotsProof.wW]; lia
  ·
    rename_i heq
    have hjn' : i.j = a.a.n := by
      have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, hbx] at this; lia
    have hinv' : @ConLecheX86.F2.Prove.F11.Dread.SlotsModel.Inv RState T.I a.a.p a.fe a.a.p.nP a.a.n a.a.e a.σ a.a.n i.sls i.e i.σ := by
      have h := hinv; simp only [InvI] at h; rw [hjn'] at h; exact h
    xend
    refine ConLecheX86.F2.Prove.F11.ibC.out_ret T (some i.sls) i.σ i.x i.φ i.top ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨@ConLecheX86.F2.Prove.F11.Dread.SlotsModel.inv_done RState T.I _ _ _ _ _ _ _ _ _ hinv', h12, hok.rep, hok.geo, hok.acc, hok.ext, hok.φle, hok.ext_pk, by lia, hok.room⟩ ?_
    · show s.regs.rsp.toBitVec + 144#64 = t.regs.rsp.toBitVec + 8#64
      rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · rw [hjn'] at hm
      have hm' := SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left (ConLecheX86.Prove.F11.Dread.SlotsProof.roomS_done (top := i.top) hPs (hok.len.trans hjn') hM (by lia) hn32))))) hm
      have h136 : a.lo.toNat + 136 ≤ t.regs.rsp.toBitVec.toNat := by lia
      simp only [slotsSig, slotsOut]
      rw [pure_sepConj_of_true trivial, ConLecheX86.Prove.F11.Dread.SlotsProof.frame136 h136, ← hsp, ht, KCells_arena, hB]
      xnormt
      xsep hm'
    done
  done

end ConLecheX86.F2.Prove.F11.Dread.SlotsProof
