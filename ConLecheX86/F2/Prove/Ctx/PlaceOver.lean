import ConLecheX86.F2.Prove.Ctx.PlaceMiss
import ConLecheX86.F2.Prove.Ctx.PlaceEntry
import ConLecheX86.F2.Prove.Walk.WkOver
import ConLecheX86.F2.Prove.Walk.ClMemo
import ConLecheX86.F2.Prove.Walk.WkFull
import ConLecheX86.F2.Prove.Walk.WkMark

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Lvl.Nf (Proc KeepB)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells numW numW_toNat key_reg)
open ConLecheX86.F2.Prove.Walk.Wn.Look (setWk wpS_call_any sat_open_out)
open ConLecheX86.F2.Prove.Walk.Wn (keyP keyP_of)
open ConLecheX86.F2.Prove.Walk.Wn.Key (KArgs KOut lookKC KLookRuns)
open ConLecheX86.Hand.Kept.WkTab (WkSt WkOK WkAcc WkPlace wkOff wkFront oWk1 oWk)

namespace ConLecheX86.F2.Prove.Ctx.Place

/-- The stack area with its top 24 bytes apart. -/
theorem area24' {lo T : BitVec 64} (h : lo.toNat + 24 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - BitVec.ofNat 64 24) 24 ∗ memRegion lo ((T - 24#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 24) h, show (T - 24#64).toNat = T.toNat - 24 by have := T.isLt; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega]

variable [XHost]

theorem look_call {rest : Program} {Q : MachineData → Prop} {T : MachineState → Prop} {s : MachineData} {P F : SepProp} (look : KLookRuns) (x : KArgs)
    (hP : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗ (NumCells s.regs.r14.toBitVec x.c ∗ F)) (hargs : lookKC.args x s.noMem) (hacc : lookKC.acc x s.noMem)
    (hdf : s.df = false) (hst : StackAt 16 (s.regs.rsp.toBitVec - 8#64))
    (h : ∀ j, XInfixAt rest j → ∀ (s' : MachineData) (v : WkSt), KOut x s s' v → s'.regs.rsp = s.regs.rsp → Kraken.X64.SysV.SavedRegs s s' → s'.df = false →
      s'.regs.rdi = s.regs.rdi → (s'.dmem ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗ (NumCells s.regs.r14.toBitVec (setWk x.c v) ∗ F)) → Runs (Host.addrOf j) s' T) :
    wpS (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label "wk_look") .after_current_instruction)))) :: rest) Q (fun a s => Runs a s T) s (Satisfies P) := by
  have hspl := memRegion_split_top (d := 24) (n := 8) (r := s.regs.rsp.toBitVec) (by decide) (by decide)
  have e16 : s.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 16 := by bv_omega
  refine wpS_call_any (F := memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 16 ∗ (NumCells s.regs.r14.toBitVec x.c ∗ F))
    (entails_trans hP (Entails.of_eq (by rw [hspl, sepConj_assoc]))) (StackAt.ret_below hst) fun j hj m hm' => ?_
  have hrs : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := callEntry_rsp s 0
  refine runs_trans (look.1 x F (Host.addrOf j) { callEntry s 0 with dmem := m } hargs hacc hdf
    (by show StackAt 16 (callEntry s 0).regs.rsp.toBitVec; rw [hrs]; exact hst)
    (by show m ⊨ ((callEntry s 0).regs.rsp.toBitVec ↦₆₄ _) ∗ memRegion ((callEntry s 0).regs.rsp.toBitVec - _) 16 ∗ _; rw [hrs, ← e16]; exact hm')) fun st hst => ?_
  obtain ⟨s', pc⟩ := st
  obtain ⟨hpc, ⟨h1, h2, h3, h4⟩, -, h5, h6⟩ | ⟨h1, -⟩ := hst
  · have hpc : pc = Host.addrOf j := hpc
    rw [hpc]
    have h7 := sat_join_owned (by decide) (Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ hm1 => sat_join_owned (n := 16) (by decide) hm1) h4)
    rw [hrs, ← e16, ← sepConj_assoc, ← hspl] at h7
    obtain ⟨v, ho, h9⟩ := sat_open_out h7
    refine h j hj s' v ⟨ho.ok, ho.inv, ho.hit, ho.mark, ho.place⟩ ?_ h3 h2 h5 h9
    apply UInt64.toBitVec_inj.mp
    rw [h1]
    show (callEntry s 0).regs.rsp.toBitVec + 8 = _
    rw [hrs]; bv_omega
  · exact h1.elim

set_option maxHeartbeats 4000000 in
theorem r_num {k kK : Nat} (hk : XInfixAt PlaceCode.code k) (hkK : XInfixAt PlaceCode.codeK kK) (x : PlaceArgs) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x lo R ra t).Region (ctxPlaceP.Out x lo R ra t) .num := by
  xenter hkK
  obtain ⟨E, K, hsp, hdi, i, T, hv⟩ := hpre
  have hok := E.ok
  have h14 : s.regs.r14.toBitVec = x.S := by rw [K.keep.2.2.1]; exact E.r14
  have h15 : s.regs.r15.toBitVec = x.B := by rw [K.keep.2.2.2]; exact E.r15
  have hrdi : s.regs.rdi.toBitVec.toNat = x.e := by rw [hdi]; exact E.rdi
  obtain ⟨-, hfo, hspan, -⟩ := ConLecheX86.F2.Prove.Walk.AbsGo.node_words hok hv
  have hu6 : x.e + 6 ≤ x.img.us.length := by simpa [Node.units, Node.small, Node.words] using hspan
  have hj2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by omega
  have hlo : lo.toNat ≤ t.regs.rsp.toBitVec.toNat := E.area.1
  have hrr := (E.area.guard (slack := 0) (by omega)).1
  simp only [BitVec.sub_zero, Nat.zero_add] at hrr
  rw [← hsp] at hrr
  have hrB := E.rdB
  rw [← h15] at hrB
  have hi32 := ConLecheX86.Prove.Walk.AbsGo.rFvar_idx_lt hok.wf hv
  have hi2 : (x.img.us.getD (x.e + 2) 0#32).toNat = i := by
    have h := u64At_low x.img.us (x.e + 2)
    rw [show u64At x.img.us (x.e + 2) = pack i T from hfo] at h
    simp only [pack, BitVec.toNat_ofNat] at h
    rw [show (0#32 : BitVec 32) = 0 from rfl, ← h]
    omega
  have hnum : ∀ {b : Bool}, (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32).ult 65536#32 = b → (b = true ↔ i < 65536) := by
    intro b h
    rw [hrdi, BitVec.ult_eq_decide, hi2] at h
    rw [← h, decide_eq_true_eq]
    exact Iff.rfl
  simp only [Cells, PlaceArgs.res0, CtxCells, PlaceFl]
  rw [← h14, ← h15]
  xrun hkK
  · xrun hk
    xend
    exact out_none (y := PlaceArgs.res0 x) E ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩ (by rw [hsp]) rfl (cells_back hsp h14 h15 hm)
  ·
    have hb : (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32).ult 65536#32 = true := by with_reducible assumption
    have hi := (hnum hb).mp rfl
    xend
    exact out_some (y := PlaceArgs.res0 x) (q := 0) E ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩ (by rw [hsp]) rfl (by decide) (Part.num hok.wf hv hi 0) (cells_back hsp h14 h15 hm)

omit [XHost] in
theorem look_none {x : KArgs} {t s : MachineData} {w : WkSt} (ho : KOut x t s w) (hb : BitVec.setWidth 32 s.regs.rax.toBitVec = 0#32) : s.regs.rax.toBitVec = 0#64 := by
  by_cases hz : s.regs.rax.toBitVec = 0#64
  · exact hz
  · obtain ⟨r, hr, -⟩ := ho.hit hz
    rw [hr] at hb ⊢
    rw [show r = 0#32 by bv_omega]; rfl

omit [XHost] in
theorem look_slot {x : KArgs} {t s : MachineData} {w : WkSt} {e : Nat} (ho : KOut x t s w) (h0 : s.regs.rax.toBitVec = 0#64) (hcx : t.regs.rcx.toBitVec = offP e) : SlotW e s.regs.rcx.toBitVec := by
  rcases ho.place h0 with h | h
  · exact Or.inl (by rw [show s.regs.rcx = t.regs.rcx from h]; exact hcx)
  · exact Or.inr h

omit [XHost] in
theorem numCells_held (S : BitVec 64) (c : NumSt) (w : WkSt) : ∃ Z, ∀ e k : BitVec 32, NumCells S (setWk c { w with ents := e, kept := k }) =
    ((S + 3640#64) ↦₃₂ numW c.num) ∗ ((S + 96#64) ↦₆₄ w.mark) ∗ ((S + 3908#64) ↦₃₂ e) ∗ ((S + 3912#64) ↦₃₂ k) ∗ Z := by
  refine ⟨((S + 3644#64) ↦₃₂ numW c.old) ∗ ((S + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗ ((S + ConLecheX86.F2.Prove.Walk.Wn.oWn) ↦₆₄* c.wn) ∗
    ((S + 3896#64) ↦₃₂ w.tree) ∗ ((S + 3900#64) ↦₃₂ w.turn) ∗ ((S + 3936#64) ↦₆₄ w.acct) ∗ ((S + 3944#64) ↦₆₄ w.took) ∗ ((S + 3904#64) ↦₃₂ w.ser) ∗
    ((S + ConLecheX86.Hand.Kept.WkTab.oNd) ↦₆₄* w.nodes) ∗ ((S + oWk1) ↦₆₄* w.tab.take (2 * wkFront)) ∗ ((S + oWk) ↦₆₄* w.tab.drop (2 * wkFront)), fun e k => ?_⟩
  simp only [NumCells, setWk, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints]
  ac_rfl

set_option maxHeartbeats 4000000 in
theorem r_over {k kK : Nat} (hk : XInfixAt PlaceCode.code k) (hkK : XInfixAt PlaceCode.codeK kK) (look : KLookRuns) (x : PlaceArgs) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x lo R ra t).Region (ctxPlaceP.Out x lo R ra t) .over := by
  xenter hkK
  obtain ⟨E, K, hsp, hdi, hcx, hax, hnf⟩ := hpre
  have hok := E.ok
  have he32 := E.e32
  have h14 : s.regs.r14.toBitVec = x.S := by rw [K.keep.2.2.1]; exact E.r14
  have h15 : s.regs.r15.toBitVec = x.B := by rw [K.keep.2.2.2]; exact E.r15
  have hrdi : s.regs.rdi.toBitVec.toNat = x.e := by rw [hdi]; exact E.rdi
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat := by rw [hsp]
  have hlo24 : lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by have := E.need; have := E.r24; omega
  obtain ⟨hrd24, hwr24⟩ := E.area.guard (slack := 24) (by omega)
  rw [← hsp] at hrd24 hwr24
  have hwS := E.wrS
  have hw16 := E.acc.2
  have o4 := slot_off4 s.regs.r14.toBitVec x.e
  have hil := slotOf_lt x.e
  rw [← hcx] at o4
  rw [← h14] at hwS hw16
  have hTl : x.tab.length = 131072 := K.tab.tab.lenT
  have r4 : RdOK (s.regs.r14.toBitVec + s.regs.rcx.toBitVec + 56098820#64) 4 := RdOK.within_wr hw16 (by rw [o4]; omega)
  have rN : RdOK (s.regs.r14.toBitVec + 3640#64) 4 := RdOK.of_wr (hwS.sub 3640 4 (by decide))
  have hj : s.regs.rdi.toBitVec.toNat < x.img.us.length := by
    obtain ⟨v, hv⟩ := ConLecheX86.Prove.Walk.view_of_isSome E.live
    obtain ⟨-, -, hspan, -⟩ := ConLecheX86.F2.Prove.Walk.AbsGo.node_words hok hv
    have hupos := Node.units_pos (Node.e v)
    replace hspan : @HAdd.hAdd Nat Nat Nat instHAdd x.e (Node.e v).units ≤ x.img.us.length := hspan
    rw [hrdi]; omega
  have hrB := E.rdB
  rw [← h15] at hrB
  have hrr := (E.area.guard (slack := 0) (by have := E.area.1; omega)).1
  simp only [BitVec.sub_zero, Nat.zero_add] at hrr
  rw [← hsp] at hrr
  have hrM : RdOK (s.regs.r14.toBitVec + 96#64) 8 := RdOK.of_wr (hwS.sub 96 8 (by decide))
  have rE0 : RdOK (s.regs.r14.toBitVec + 3908#64) 4 := RdOK.of_wr (hwS.sub 3908 4 (by decide))
  have wK0 : WrOK (s.regs.r14.toBitVec + 3912#64) 4 := hwS.sub 3912 4 (by decide)
  obtain ⟨NR, hNA⟩ := numCells_held s.regs.r14.toBitVec x.c x.c.wk
  have hNR : NumCells s.regs.r14.toBitVec (setWk x.c x.c.wk) = _ := hNA x.c.wk.ents x.c.wk.kept
  simp only [Cells, PlaceArgs.res0, CtxCells, PlaceFl]
  rw [← h14, ← h15, hNR, area24' hlo24]
  have wA : WrOK (s.regs.r14.toBitVec + 3976#64) 8 := hwS.sub 3976 8 (by decide)
  have rA := RdOK.of_wr wA
  refine wpS_spent (S := s.regs.r14.toBitVec) (by xent : _ ⊢ placeSpent s.regs.r14.toBitVec ∗ _) fun cv => ?_
  have spent : ∀ (m : DataMem) (c : BitVec 64) (A : SepProp), (m ⊨ ((s.regs.r14.toBitVec + 3976#64) ↦₆₄ c) ∗ A) → (m ⊨ placeSpent s.regs.r14.toBitVec ∗ A) :=
    fun _ _ _ h => Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) h
  xrun hkK
  ·
    xcut (.miss (offP x.e) (PlaceArgs.res0 x))
    · exact ⟨E, ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩, hsp, hdi, hcx, Or.inl rfl, hax, hnf⟩
    · refine cells_mem h14 h15 ?_
      simp only [CtxCells, PlaceFl, PlaceArgs.res0]
      rw [hNR, area24' hlo24]
      have hm := spent _ _ _ hm
      xsep hm
  ·
    xcut (.miss (offP x.e) (PlaceArgs.res0 x))
    · exact ⟨E, ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩, hsp, hdi, hcx, Or.inl rfl, hax, hnf⟩
    · refine cells_mem h14 h15 ?_
      simp only [CtxCells, PlaceFl, PlaceArgs.res0]
      rw [hNR, area24' hlo24]
      have hm := spent _ _ _ hm
      xsep hm
  ·
    have hkey := (BitVec.add_comm _ _).trans (key_reg (c := 65534) (e := x.e) (r := 65534#64) (rdi := s.regs.rdi.toBitVec) E.pos E.num.num (Nat.le_refl _) he32 rfl hrdi)
    refine wpS_spent_in (S := s.regs.r14.toBitVec) (v := cv + 2#64) (by xent : _ ⊢ _ ∗ _) ?_
    refine look_call look (⟨x.Q, keyP x.e 65534 x.c.num, setWk x.c { x.c.wk with ents := x.c.wk.ents, kept := x.c.wk.ents }⟩ : KArgs) (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion lo ((s.regs.rsp.toBitVec - 24#64).toNat - lo.toNat) ∗
        ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ CtxCells s.regs.r14.toBitVec x.top x.low x.ws ∗
          PlaceFl s.regs.r14.toBitVec x.lim x.first x.left x.ser x.sers x.tab) ∗ R)) ?_ ⟨⟨E.num.num, E.num.old, E.num.len, E.num.fresh, E.num.wk.hint _ _ _ E.num.wk.nlen _ _ _ _⟩, E.pos, K.tab.inv, (keyP_of he32 (by decide) E.pos E.num.num).1, hkey⟩ ⟨hwS, by
          show WkAcc s.regs.r14.toBitVec
          rw [h14]; exact E.wacc⟩ K.df ?_ fun j hjj s' v ho hsp' hsv hdf' hdi' hm' => ?_
    · show _ ⊢ _ ∗ (NumCells s.regs.r14.toBitVec (setWk x.c { x.c.wk with ents := x.c.wk.ents, kept := x.c.wk.ents }) ∗ _)
      rw [hNA]
      simp only [CtxCells, PlaceFl]
      xent
    · have e : s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - BitVec.ofNat 64 24 := by bv_omega
      exact ⟨by rw [e]; exact hrd24.within (by rw [BitVec.sub_self]; decide), by rw [e]; exact hwr24.within (by rw [BitVec.sub_self]; decide)⟩
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := id hsv
    have K' : ∀ w : WkSt, Tabs x ⟨x.ser, x.sers, x.tab, w⟩ → ∀ st : MachineData, st.regs.rbx = s'.regs.rbx → st.regs.rbp = s'.regs.rbp → st.regs.r12 = s'.regs.r12 → st.regs.r13 = s'.regs.r13 → st.regs.r14 = s'.regs.r14 →
        st.regs.r15 = s'.regs.r15 → st.df = false → Kp x ⟨x.ser, x.sers, x.tab, w⟩ t st := fun w hT st a b c d e f g =>
      ⟨⟨(a.trans g1).trans K.keep.1, (b.trans g2).trans K.keep.2.1, (e.trans g5).trans K.keep.2.2.1, (f.trans g6).trans K.keep.2.2.2⟩, (c.trans g3).trans K.r12, (d.trans g4).trans K.r13, g, hT⟩
    have hT : Tabs x ⟨x.ser, x.sers, x.tab, v⟩ := ⟨K.tab.tab, ho.ok, ho.inv, ho.mark⟩
    have hT' : Tabs x ⟨x.ser, x.sers, x.tab, { v with ents := v.kept, kept := v.kept }⟩ := ⟨K.tab.tab, ho.ok.hint _ _ _ ho.ok.nlen _ _ _ _, ho.inv, ho.mark⟩
    have e15 : s.regs.r15.toBitVec = s'.regs.r15.toBitVec := by rw [g6]
    have esp : s.regs.rsp.toBitVec = s'.regs.rsp.toBitVec := by rw [hsp']
    have hrdi' : s'.regs.rdi.toBitVec.toNat = x.e := by rw [hdi']; exact hrdi
    have hj' : s'.regs.rdi.toBitVec.toNat < x.img.us.length := by rw [hdi']; exact hj
    have hrB' : RdOK s'.regs.r15.toBitVec (4 * x.img.us.length) := by rw [← e15]; exact hrB
    have hrr' : RdOK s'.regs.rsp.toBitVec 8 := by rw [← esp]; exact hrr
    have back : ∀ (w : WkSt) (m : DataMem), m ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗ (NumCells s.regs.r14.toBitVec (setWk x.c w) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion lo ((s.regs.rsp.toBitVec - 24#64).toNat - lo.toNat) ∗
        ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ CtxCells s.regs.r14.toBitVec x.top x.low x.ws ∗
          PlaceFl s.regs.r14.toBitVec x.lim x.first x.left x.ser x.sers x.tab) ∗ R)) →
        m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (Cells x ⟨x.ser, x.sers, x.tab, w⟩ ∗ R)) := fun w m h => by
      refine cells_mem h14 h15 ?_
      rw [area24' hlo24]
      exact Satisfies.mono (Entails.of_eq (by ac_rfl)) h
    have e14 : s.regs.r14.toBitVec = s'.regs.r14.toBitVec := by rw [g5]
    have rE : RdOK (s'.regs.r14.toBitVec + 3908#64) 4 := by rw [← e14]; exact RdOK.of_wr (hwS.sub 3908 4 (by decide))
    have wE : WrOK (s'.regs.r14.toBitVec + 3908#64) 4 := by rw [← e14]; exact hwS.sub 3908 4 (by decide)
    have rK : RdOK (s'.regs.r14.toBitVec + 3912#64) 4 := by rw [← e14]; exact RdOK.of_wr (hwS.sub 3912 4 (by decide))
    obtain ⟨ZE, hZA⟩ := numCells_held s'.regs.r14.toBitVec x.c v
    have hZE : NumCells s'.regs.r14.toBitVec (setWk x.c v) = _ := hZA v.ents v.kept
    have hcc : setWk (setWk x.c { x.c.wk with ents := x.c.wk.ents, kept := x.c.wk.ents }) v = setWk x.c v := rfl
    rw [hcc, e14, e15, esp, hZE] at hm'
    rw [e14, e15, esp] at back
    have F := fun (_ : Unit) => And.intro E (And.intro ho (And.intro (And.intro (K' v hT) (K' _ hT')) (And.intro hnf (And.intro (back v) (back { v with ents := v.kept, kept := v.kept })))))
    clear hmem E ho K' hT hT' hnf back hrd24 hwr24 hkey hNR hNA hcc
    refine runs_of_wpS_cont (s := s') (m := s'.dmem) (M := Satisfies _) hjj hm' ?_
    xrun hkK
    ·
      have hb : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by with_reducible assumption
      obtain ⟨E, ho, ⟨K', -⟩, hnf, back, -⟩ := F ()
      have hz : s'.regs.rax.toBitVec ≠ 0#64 := fun h => by rw [h] at hb; exact absurd hb (by decide)
      obtain ⟨r, hr, hP⟩ := ho.hit hz
      obtain ⟨q, hq1, hq2, hq3⟩ := (E.says x.e r he32).mp hP
      xend
      refine out_some (y := ⟨x.ser, x.sers, x.tab, v⟩) (q := q) E (K' _ rfl rfl rfl rfl rfl rfl hdf') (by show s'.regs.rsp.toBitVec + 8#64 = _; rw [hsp', hsp]) ?_ hq2 hq3 ?_
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec - 1#32)).toNat = q
        rw [hr]
        have := r.isLt
        simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
        lia
      · have h := back _ (by rw [hZE]; exact hm)
        rw [← esp, hsp] at h
        exact h
    ·
      have hb : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by with_reducible assumption
      obtain ⟨E, ho, ⟨K', -⟩, hnf, back, -⟩ := F ()
      have h0 := look_none ho hb
      xcut (.miss s'.regs.rcx.toBitVec ⟨x.ser, x.sers, x.tab, v⟩)
      · exact ⟨E, K' _ rfl rfl rfl rfl rfl rfl hdf', hsp'.trans hsp, hdi'.trans hdi, rfl, look_slot ho h0 hcx, by rw [hrdi'], hnf⟩
      · exact back _ (by rw [hZE]; exact hm)
    ·
      have hb : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by with_reducible assumption
      obtain ⟨E, ho, ⟨-, K'⟩, hnf, -, back⟩ := F ()
      have h0 := look_none ho hb
      xcut (.miss s'.regs.rcx.toBitVec ⟨x.ser, x.sers, x.tab, { v with ents := v.kept, kept := v.kept }⟩)
      · exact ⟨E, K' _ rfl rfl rfl rfl rfl rfl hdf', hsp'.trans hsp, hdi'.trans hdi, rfl, look_slot ho h0 hcx, by rw [hrdi'], hnf⟩
      · exact back _ (by rw [hZA]; xsep hm)

end ConLecheX86.F2.Prove.Ctx.Place
