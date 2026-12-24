import ConLecheX86.F2.Prove.Walk.WkOwnAt
import ConLecheX86.F2.Prove.F5.InstLiftGoEAsk
import ConLecheX86.F2.Prove.Walk.WkFullAsk

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Hand.Kept.WkTab (WkSt WkAcc)
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F5.InstLift.Go.E

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

theorem below32 (r : BitVec 64) {dd : Nat} (h : 32 ≤ dd) (hd : dd < 2 ^ 64) : memRegion (r - BitVec.ofNat 64 dd) dd =
    memRegion (r - 8#64) 8 ∗ memRegion (r - 32#64) 24 ∗ memRegion (r - BitVec.ofNat 64 dd) (dd - 32) := by
  have e : r - BitVec.ofNat 64 dd = r - 8#64 - BitVec.ofNat 64 (dd - 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  rw [memRegion_split_top (n := 8) (by lia) hd, e, memRegion_split_top (r := r - 8#64) (d := dd - 8) (n := 24) (by lia) (by lia), show dd - 8 - 24 = dd - 32 by lia,
    show r - 8#64 - BitVec.ofNat 64 24 = r - 32#64 by bv_omega]

theorem below32' (r : BitVec 64) {dd : Nat} (h : 32 ≤ dd) (hd : dd < 2 ^ 64) : memRegion (r + 8#64 - BitVec.ofNat 64 dd) dd =
    memRegion r 8 ∗ memRegion (r - 24#64) 24 ∗ memRegion (r + 8#64 - BitVec.ofNat 64 dd) (dd - 32) := by
  rw [below32 _ h hd, BitVec.add_sub_cancel, show r + 8#64 - 32#64 = r - 24#64 by bv_omega]

theorem eKey_withWk {V : Tables2} (x : GoArgs V) (v : WkSt) (t : MachineData) : eKey (GoArgs.withWk x v) t = eKey x t := rfl

variable [XHost]

seal eKey in
set_option maxHeartbeats 4000000 in
theorem over_runs (look : Walk.Wn.Key.KLookRuns) {k : Nat} (hk : XInfixAt (ConLecheX86.F2.Prove.F5.InstLiftCode.e15 ++ ConLecheX86.F2.Prove.F5.InstLiftCode.e16) k) {V : Tables2} {mk dd : Nat}
    {x : GoArgs V} {R : SepProp} {ra : Int64} {t s : MachineData} (hC : Call mk dd x t) (hT : Top0 t s) (hdx : s.regs.rdx.toBitVec = eKey x t) (hcx : PlOK s.regs.rcx.toBitVec)
    {v : NodeE} (hv : x.st.viewE? (hOf t) = some v) (hn1 : tagOf (.e v) ≠ 1) (hm : (cuts V mk dd x 0#64 R ra t).mem .miss s s.dmem)
    (hmiss : ∀ (w : WkSt) (pl : BitVec 64), PlOK pl → Call mk dd (GoArgs.withWk x w) t → ∀ s', (cuts V mk dd (GoArgs.withWk x w) pl R ra t).pre .miss s' →
      (cuts V mk dd (GoArgs.withWk x w) pl R ra t).mem .miss s' s'.dmem → Runs (Kraken.Labels.label! "inst_lift_go_e__miss") s' (OutE V mk dd (GoArgs.withWk x w) R ra t)) :
    Runs (Kraken.Labels.label! "inst_lift_go_e__over") s (OutE V mk dd x R ra t) := by
  obtain ⟨hrsp, hdi, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩ := hT
  obtain ⟨hal, hargs, hacc0, hstk, hdd⟩ := id hC
  obtain ⟨hok, hvok, hrdi, hdec, hcut, htop, hcs, hwl, hwb, hmo, hsl, hlim48, hlimr, h32⟩ := id hargs
  obtain ⟨hacc, hvacc, ⟨hwacc, hnacc⟩, hracc⟩ := id hacc0
  obtain ⟨i, hi, hci⟩ := hcx
  have hmem : s.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (LSCells x t (LS.ofArgs x) ∗ R) := hm
  have hr : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hrsp]
  obtain ⟨hrs, hws⟩ := il_stack_top hstk h32
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    have h := hws.sub 24 8 (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 + BitVec.ofNat 64 24 = s.regs.rsp.toBitVec - 8#64 by rw [hr]; bv_omega] at h
  have hr16 : RdOK (s.regs.rsp.toBitVec - 8#64) 16 := by
    have h := hrs.sub 24 16 (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 + BitVec.ofNat 64 24 = s.regs.rsp.toBitVec - 8#64 by rw [hr]; bv_omega] at h
  have hst2 : StackAt 16 (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    refine ⟨?_, ?_⟩
    · have h := hrs.sub 0 24 (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 + BitVec.ofNat 64 0 = s.regs.rsp.toBitVec - 8#64 - 8#64 - BitVec.ofNat 64 16 by rw [hr]; bv_omega] at h
    · have h := hws.sub 0 24 (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 + BitVec.ofNat 64 0 = s.regs.rsp.toBitVec - 8#64 - 8#64 - BitVec.ofNat 64 16 by rw [hr]; bv_omega] at h
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1
  have hwK : WkAcc s.regs.r14.toBitVec := by rw [h14]; exact hnacc.2.2
  simp only [LSCells, LS.ofArgs, ILCells, ILRange] at hmem
  rw [below32 _ h32 hdd, ← hr, ← h14, ← h15] at hmem
  refine region_enter (s := s) (m := s.dmem) (M := Satisfies _) hk (label_addr (j := 0) hk rfl) hmem ?_
  unfold ConLecheX86.F2.Prove.F5.InstLiftCode.e15 ConLecheX86.F2.Prove.F5.InstLiftCode.e16
  simp only [List.cons_append, List.nil_append]
  refine wpS_label ?_
  xstep 1
  have hkl : Walk.Wn.KeyLe x.gen.nst.num (eKey x t) := by unfold eKey; exact (Walk.Wn.keyP_of hrdi (by decide) hmo.1.pos hmo.1.lt).1
  refine Walk.Wn.Key.wpS_lookK look (i := i) (c := x.gen.nst) (k := eKey x t) (F := ?F) hmo.1 hkl hdx hi hci hwS hwK hdf hst2 ?hP ?_
  case hP =>
    rw [show s.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 24 by bv_omega]
    xent
  intro j hj s' w hM hmk h1 h2 h3 h4 h5 hres hm3
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
  have g0 : s.regs.rsp.toBitVec = s'.regs.rsp.toBitVec + 8#64 := by
    rw [h1]; exact (BitVec.sub_add_cancel _ _).symm
  have g14 : s'.regs.r14 = t.regs.r14 := b5.trans h14
  have g15 : s'.regs.r15 = t.regs.r15 := b6.trans h15
  have hrs' : RdOK s'.regs.rsp.toBitVec 8 := by
    have h := hr16.sub 0 8 (by decide)
    rwa [g0, show s'.regs.rsp.toBitVec + 8#64 - 8#64 + BitVec.ofNat 64 0 = s'.regs.rsp.toBitVec by bv_omega] at h
  have hrs8 : RdOK (s'.regs.rsp.toBitVec + 8#64) 8 := by
    have h := hr16.sub 8 8 (by decide)
    rwa [g0, show s'.regs.rsp.toBitVec + 8#64 - 8#64 + BitVec.ofNat 64 8 = s'.regs.rsp.toBitVec + 8#64 by bv_omega] at h
  have hC' := call_withWk hC hM
  dsimp only at hm3
  have e14 : s.regs.r14 = s'.regs.r14 := b5.symm
  have e15 : s.regs.r15 = s'.regs.r15 := b6.symm
  rw [e14, e15, g0] at hm3
  refine runs_of_wpS_cont (s := s') (m := s'.dmem) (M := Satisfies _) hj hm3 ?_
  xnormt
  xstep 3
  ·
    have h0 : s'.regs.rax.toBitVec = 0#64 := by
      obtain ⟨r, hr1, hr2, -⟩ | ⟨h, -⟩ := hres
      · have hb : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by assumption
        rw [hr1] at hb
        exact absurd (by bv_omega : r = 0#32) hr2
      · exact h
    obtain ⟨i', hi', hci'⟩ : ∃ i', Walk.Wn.IsPlace i' ∧ s'.regs.rcx.toBitVec = i'.off := by
      obtain ⟨r, hr1, hr2, -⟩ | ⟨-, h⟩ := hres
      · rw [h0] at hr1
        exact absurd (by bv_omega : r = 0#32) hr2
      · exact h
    refine exit_runs (fun m hm => ?_)
    have hk2 : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.e16 (k + 7) := XInfixAt.append_right (a := ConLecheX86.F2.Prove.F5.InstLiftCode.e15) hk
    have hw1 : s'.regs.rdi.toBitVec.toNat < x.img.us.length := by
      obtain ⟨-, hdiw, -⟩ := kid_facts2 hok hdec
      have : t.regs.rdi.toBitVec.toNat + 3 ≤ x.img.us.length := hdiw
      rw [h4]; show s.regs.rdi.toBitVec.toNat < _
      rw [hdi]; lia
    have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
    obtain ⟨-, hwB, -⟩ := id hacc
    rw [← g15] at hwB
    simp only [StoreCells2] at hm
    refine region_enter (M := Satisfies _) hk2 (label_addr (j := 0) hk2 rfl) hm ?_
    unfold ConLecheX86.F2.Prove.F5.InstLiftCode.e16
    refine wpS_label ?_
    refine Walk.Wn.wpS_fullAt (c := { x.gen.nst with wk := w }) (F := ?Fe) (S := s'.regs.r14.toBitVec) rfl (by rw [← e14]; exact hwS) ?hFe (fun f => ?_) (fun f => ?_)
    case hFe => xent
    ·
      refine own_out (x := x) (c := satLbr) (R := R) (ra := ra) ⟨x.st, x.img, x.vi, { x.gen with nst := { x.gen.nst with wk := w } }, x.ws⟩ (fun st h => Or.inr h)
        ⟨hok, hvok, hvacc, Grow2.refl _, Ext.refl _, hwl, ⟨hM, rfl, hmk⟩, hsl, fun k _ _ _ => LiveFrom.refl k x.gen.walk x.ws⟩ rfl g14 g15 h3 hkept ?_
      simp only [LSCells]
      rw [← hr, g0, below32' _ h32 hdd, ← g14, ← g15]
      simp only [StoreCells2, ILCells, ILRange]
      xent
    xstep 2
    refine exit_runs (fun m hm => Runs.mono (hmiss w i'.off ⟨i', hi', rfl⟩ hC' _ ⟨⟨?_, h4.trans hdi, b1.trans hbx, b2.trans hbp, b3.trans h12, b4.trans h13, g14, g15, h3, hkept⟩, hC',
      (congrArg UInt64.toBitVec h5).trans (hdx.trans (eKey_withWk x w t).symm), hci', v, hv, hn1⟩ ?_) (fun _ h => outcome_withWk hmk h))
    · apply UInt64.toBitVec_inj.mp
      show s'.regs.rsp.toBitVec + 8#64 = _
      rw [← g0, hr]
    · show Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
        (LSCells (GoArgs.withWk x w) t (LS.ofArgs (GoArgs.withWk x w)) ∗ R)) _
      simp only [LSCells, LS.ofArgs, ILCells, ILRange, GoArgs.withWk, StoreCells2]
      rw [← hr, g0, below32' _ h32 hdd, ← g14, ← g15]
      xsep hm
  ·
    obtain ⟨r, hr1, hr2, hsays⟩ : ∃ r : BitVec 32, s'.regs.rax.toBitVec = r.setWidth 64 ∧ r ≠ 0#32 ∧ Walk.Wn.Key.Says (2 ^ 32) 65535 x.gen.nst.num (ILiftP x.vs x.st) (eKey x t) r := by
      obtain h | ⟨h, -⟩ := hres
      · exact h
      · have hb : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
        rw [h] at hb
        exact absurd hb (by decide)
    have hls : LS.OK x t.regs.r14.toBitVec ⟨x.st, x.img, x.vi, { x.gen with nst := { x.gen.nst with wk := w } }, x.ws⟩ :=
      ⟨hok, hvok, hvacc, Grow2.refl _, Ext.refl _, hwl, ⟨hM, rfl, hmk⟩, hsl, fun k _ _ _ => LiveFrom.refl k x.gen.walk x.ws⟩
    xstep 1
    refine exit_runs (fun m hm => Runs.done ?_)
    refine go_ret (by show s'.regs.rsp.toBitVec + 16#64 = _; rw [← hr, g0]; bv_omega) h3 ⟨b1.trans hbx, b2.trans hbp, b3.trans h12, b4.trans h13, g14, g15⟩ hkept (by lia) ?_
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (post_of (ls := ⟨x.st, x.img, x.vi, { x.gen with nst := { x.gen.nst with wk := w } }, x.ws⟩) (by
        show _ = some (s'.regs.rax.toBitVec.toNat, _)
        rw [hr1, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans r.isLt (by decide))]
        exact e_hit hrdi hsays) hls)))) ?_
    simp only [LSCells, ILCells, ILRange]
    rw [← hr, g0, below32' _ h32 hdd, ← g14, ← g15]
    xsep hm

end ConLecheX86.F2.Prove.F5.InstLift.Go.E
