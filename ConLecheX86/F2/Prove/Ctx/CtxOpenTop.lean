import ConLecheX86.F2.Prove.Ctx.CtxOpenF
import ConLecheX86.F2.Store.GivenReads
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.GenHit2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Ctx
open ConLecheX86.F2.Prove.Walk.CtxCode
open ConLecheX86.F2.Store

variable [XHost]

/-- A maker's answer, opened under a WP judgement. -/
theorem open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop}
    {C : α → β → γ → SepProp} (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hp
  obtain ⟨a, b, c, hp⟩ := hp
  simp only [] at hp
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hp
  exact h a b c hp.1 m ⟨hh, hp.2, hk⟩

omit [XHost] in
theorem to_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- A give-up. -/
theorem open_end {V : Tables2} {mk : Nat} {x : OpenArgs V} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} (h : GiveUpAt t a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (ctxOpenC V).Outcome (mk + 32) x R ra t ⟨st, a⟩ := Or.inr ⟨h, hm⟩

theorem open_endF {V : Tables2} {mk : Nat} {x : FrontArgs V} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} (h : GiveUpAt t a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (ctxOpenF V).Outcome (mk + 32) x R ra t ⟨st, a⟩ := Or.inr ⟨h, hm⟩

/-- The top `n` bytes of a stack grant, the return cell included. -/
theorem stack_low {dd n : Nat} {r : BitVec 64} (h : StackAt dd r) (hn : n ≤ dd) :
    RdOK (r - BitVec.ofNat 64 n) (n + 8) ∧ WrOK (r - BitVec.ofNat 64 n) (n + 8) := by
  have key : ∀ j, j < n + 8 → ((r - BitVec.ofNat 64 dd).toNat + (dd - n + j)) % 2 ^ 64 =
      ((r - BitVec.ofNat 64 n).toNat + j) % 2 ^ 64 := by
    intro j _
    have := r.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := h.1 (dd - n + j) (by lia); rwa [key j hj] at this
  · have := h.2 (dd - n + j) (by lia); rwa [key j hj] at this

/-- The grant below `n` bytes. -/
theorem stack_sub {D n e : Nat} {r : BitVec 64} (h : StackAt D r) (he : e + n ≤ D) :
    StackAt e (r - BitVec.ofNat 64 n) := by
  have hr := r.isLt
  have key : ∀ j, j < e + 8 → ((r - BitVec.ofNat 64 D).toNat + (D - n - e + j)) % 2 ^ 64 =
      ((r - BitVec.ofNat 64 n - BitVec.ofNat 64 e).toNat + j) % 2 ^ 64 := by
    intro j _
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := h.1 (D - n - e + j) (by lia); rwa [key j hj] at this
  · have := h.2 (D - n - e + j) (by lia); rwa [key j hj] at this

omit [XHost] in
theorem kept_tr {a b c : MachineData} (h : Kept a b) (h' : Kept b c) : Kept a c :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩

theorem place_in {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {T : Handle} (hT : (st.decodeE T).isSome) {fv : List (BitVec 32)} (hf : FvOK st fv) (j : Nat) :
    (fv.getD j 0#32).toNat + 3 < img.us.length := by
  by_cases h0 : fv.getD j 0#32 = 0#32
  · obtain ⟨w, hw⟩ := ConLecheX86.Prove.Walk.view_of_isSome hT
    obtain ⟨-, -, h2, h3, -⟩ := live_facts2 hok hw
    have h4 := Node.units_pos (.e w)
    rw [h0, BitVec.toNat_zero]
    have h5 : 2 ≤ (Node.e w).units := by
      unfold Node.units at h4 ⊢
      split at h4 <;> lia
    lia
  · obtain ⟨i, T', hw⟩ := hf.node j h0
    have h3 := (live_facts2 hok hw).2.2.2.1
    have h4 : (Node.e (.fvar i T')).units = 6 := rfl
    lia

theorem fvKey {T : BitVec 64} (h : T.toNat < 2 ^ 32) : T <<< 32 ||| 1073741824#64 = pack nameBase T.toNat := by
  apply BitVec.eq_of_toNat_eq
  have h1 : T.toNat * 2 ^ 32 % 2 ^ 64 = 2 ^ 32 * T.toNat := by lia
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, h1, BitVec.toNat_ofNat, show 1073741824 % 2 ^ 64 = 1073741824 by decide,
    ← Nat.two_pow_add_eq_or_of_lt (show 1073741824 < 2 ^ 32 by decide)]
  unfold pack nameBase
  rw [BitVec.toNat_ofNat]
  lia

theorem Made.rfl' {st : Store} {img : StoreImg2} (h : StoreImgOK2 st img) : Made st img st img :=
  ⟨h, Grow2.refl _, Store.Ext.refl _, fun h => h, fun _ _ h1 h2 => absurd (h2.symm.trans h1) (by simp)⟩

section Regions

variable {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk : Nat) (x : FrontArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
  (hmk : (ConLecheX86.F2.Prove.Store.mkFVarNVC V).Meets mk (Kraken.Labels.label! "st_mk_fvar_n"))

set_option maxHeartbeats 1000000 in
include hk in
theorem r_top (ws : List (BitVec 32)) (sers : List (BitVec 64)) (fv : List (BitVec 32)) :
    (frontCuts V mk x R ra t).Region ((ctxOpenF V).Outcome (mk + 32) x R ra t) (.old (.top ws sers) fv) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, hd, hTab, hSr⟩, hFv, -, hFA⟩ := hpre
  obtain ⟨rfl, hfv⟩ : fv = x.fv ∧ FvOK x.st x.fv := hFv
  obtain ⟨⟨hiok, hvok, hdec, hT0, hP0, hPT, hj⟩, ⟨hacc, hvacc, hwC, hwP⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc
  rw [← h14] at hwS
  rw [← h15] at hwB
  have hcap : x.img.us.length ≤ 2 ^ 32 := by rw [hiok.arena.len]; exact hiok.wf2.cap_le
  obtain ⟨hr24, hw24⟩ := stack_low hstk (n := 24) (by lia)
  rw [← hsp] at hr24 hw24
  simp only [OpenMem, CtxCells, FvCells, StoreCells2]
  rw [open_split _ hd64, ← h14, ← h15, ← hsp]
  xstep 11
  have hpl := okFv (S := s.regs.r14.toBitVec) (T := s.regs.rsi.toBitVec) (by rw [h14]; exact hFA)
  have hplR := RdOK.of_wr hpl
  refine rd_in (rdFv (T := s.regs.rsi.toBitVec) (by xent) hfv.len) fun hrd => ?_
  xstep 1
  obtain ⟨a, ha⟩ : ∃ a, a = x.fv.getD (fvPlace s.regs.rsi.toBitVec) 0#32 := ⟨_, rfl⟩
  have hA : (BitVec.setWidth 64 a).toNat = a.toNat := by rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (by decide))
  have hq : (BitVec.setWidth 64 a).toNat + 3 < x.img.us.length := by
    rw [hA, ha]
    exact place_in hiok hdec hfv _
  rw [← ha]
  clear hrd hplR hpl
  have hk1 := Given.acc_unit (i := BitVec.setWidth 64 a) 8 8 hwB (by lia) (by lia)
  have hk2 := Given.acc_unit0 (i := BitVec.setWidth 64 a) 1 hwB (by lia) (by lia)
  refine Given.wpS_rd (Given.rd_pair (i := BitVec.setWidth 64 a) 8 2 (us := x.img.us) (by xent) rfl (by lia)) fun hrd1 => ?_
  refine Given.wpS_rd (Given.rd_tag (i := BitVec.setWidth 64 a) (us := x.img.us) (by xent) (by lia)) fun hrd2 => ?_
  have hregs : FvRegs t { s with regs := { s.regs with rsp := ⟨s.regs.rsp.toBitVec - 24#64⟩ } } :=
    ⟨by show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp], hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩
  xstep 2
  ·
    xcut (.fv ws sers)
    · exact ⟨⟨hregs.rsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hsi, hE, hd, hTab, hSr, hfv, hFA⟩
    · simp only [OpenMem3, CtxCells, FvCells, StoreCells2]
      rw [← h14, ← h15, ← hsp, ← hsi, ← hdx, ← hdi]
      xsep hm
  rename_i he
  have HE := fun (_ : Unit) => he
  clear he
  xstep 2
  ·
    rename_i ht
    have hT32 : t.regs.rsi.toBitVec.toNat < 2 ^ 32 := by
      obtain ⟨w, hw⟩ := ConLecheX86.Prove.Walk.view_of_isSome hdec
      exact (live_facts2 hiok hw).2.2.2.2
    have hview : x.st.viewE? a.toNat = some (.fvar nameBase t.regs.rsi.toBitVec.toNat) := by
      have hf := hfv.find hiok.arena hiok.wf (j := fvPlace s.regs.rsi.toBitVec) (n := nameBase) (T := t.regs.rsi.toBitVec.toNat) (by unfold nameBase; decide) hT32
      rw [← ha] at hf
      refine hf ?_ ?_
      · rw [hA] at ht
        have := congrArg BitVec.toNat ht
        rw [BitVec.toNat_setWidth] at this
        exact this
      · have h1 := HE ()
        rw [hA] at h1
        rw [h1, hsi]
        exact fvKey hT32
    have hrun : x.st.internE2 (.fvar nameBase t.regs.rsi.toBitVec.toNat) = some (a.toNat, x.st) := intern2_hit hiok.wf (ConLecheX86.Link.node?_of_viewE hview)
    xcut (.fvd x.st x.img x.vi ws a.toNat sers x.fv)
    · exact ⟨⟨hregs.rsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hE, hd, hTab, ⟨Made.rfl' hiok, hvok, hvacc, hrun, hview⟩, hA, hSr, fvEnd_of hE hd hrun hfv, hFA⟩
    · simp only [OpenMem3, CtxCells, FvCells, StoreCells2]
      rw [← h14, ← h15, ← hsp, ← hsi, ← hdx, ← hdi]
      xsep hm
  ·
    xrun hk
    xcut (.fv ws sers)
    · exact ⟨⟨hregs.rsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hsi, hE, hd, hTab, hSr, hfv, hFA⟩
    · simp only [OpenMem3, CtxCells, FvCells, StoreCells2]
      rw [← h14, ← h15, ← hsp, ← hsi, ← hdx, ← hdi]
      xsep hm

set_option maxHeartbeats 1000000 in
include hk hmk in
theorem r_fv (ws : List (BitVec 32)) (sers : List (BitVec 64)) : (frontCuts V mk x R ra t).Region ((ctxOpenF V).Outcome (mk + 32) x R ra t) (.fv ws sers) := by
  xenter hk
  obtain ⟨hR, hsi, hE, hd, hTab, hSr, hfv, hFA⟩ := hpre
  obtain ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩ := id hR
  obtain ⟨⟨hiok, hvok, hdec, -, -, -, -⟩, ⟨hacc, hvacc, -, -⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hr24, -⟩ := stack_low hstk (n := 24) (by lia)
  have e32 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 32#64 := by rw [hsp]; bv_omega
  have e8 : s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec - 8#64 := by rw [hsp]; bv_omega
  have hr8 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := by
    rw [e8]
    exact hr24.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  simp only [OpenMem3, CtxCells, FvCells]
  rw [← h14, ← h15]
  xstep 2
  xcallHe hmk with (⟨x.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
  case F =>
    exact ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ (X86WP.Heap.pointsToWords32 (s.regs.r14.toBitVec + 2637824#64) x.fv) ∗
      ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rdx.toBitVec) ∗
      ((s.regs.r14.toBitVec + 3672#64) ↦₆₄ (t.regs.rdi.toBitVec + 1#64)) ∗
      (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.r14.toBitVec + 3680#64) ↦₃₂ x.low) ∗ X86WP.Heap.pointsToWords32 (s.regs.r14.toBitVec + 277872640#64) ws ∗
      PlaceCells s.regs.r14.toBitVec x.first x.left x.ser sers x.tab ∗ ((s.regs.r14.toBitVec + 3744#64) ↦₃₂ x.mq) ∗ R
  case hd => lia
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkFVarNVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 32#64 from e32]
    xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsp]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Store.mkFVarNVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hiok, hvok, by rw [BitVec.toNat_ofNat]; lia, by rw [hsi]; exact hdec⟩
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Store.mkFVarNVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]
    exact ⟨hacc, hvacc, trivial⟩
  case hstk =>
    show StackAt mk (s.regs.rsp.toBitVec - 8)
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 from e32]
    exact stack_sub hstk (by lia)
  case hend =>
    intro ra' a' s' hends hm'
    simp only [ConLecheX86.F2.Prove.Store.mkFVarNVC, mkVC2, Kept, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hends
    obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
    exact X86WP.Runs.done (Or.inl (open_endF ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf', kept_tr hkept hk'⟩ (to_any hm' (by xent))))
  case hret =>
    intro s' _
    simp only [ConLecheX86.F2.Prove.Store.mkFVarNVC, mkVC2]
    refine open3 fun st img vi hφ => ?_
    obtain ⟨hrun, hok1, hvok1, hva1, hgr, hfr, hpads⟩ := hφ
    simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hva1 hfr
    rw [show (1073741824#64 : BitVec 64).toNat = nameBase by rw [BitVec.toNat_ofNat]; unfold nameBase; lia, hsi] at hrun
    obtain ⟨hmade, hview⟩ := Made.one hiok hdec hrun hok1 hgr (hfr 2 (by simp)) hpads
    have hr32 := (live_facts2 hok1 hview).2.2.2.2
    have hrax : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = s'.regs.rax.toBitVec.toNat := by rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt hr32
    have hone : One x.toOpenArgs t st img vi s'.regs.rax.toBitVec.toNat := ⟨hmade, hvok1, by rw [← h14]; exact hva1, hrun, hview⟩
    have hfv' : FvOK st (x.fv.set (fvPlace t.regs.rsi.toBitVec) (BitVec.setWidth 32 s'.regs.rax.toBitVec)) := (hfv.ext hmade.ext).set _ (by rw [hrax]; exact hview)
    simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64]
    have hpl := okFv (S := s.regs.r14.toBitVec) (T := t.regs.rsi.toBitVec) (by rw [h14]; exact hFA)
    rw [← e8]
    xstep 2
    refine wr_in (wrFv (T := t.regs.rsi.toBitVec) (v := BitVec.setWidth 32 s'.regs.rax.toBitVec) (by xent) hfv.len) fun hwr => ?_
    xrun hk
    xcut (.fvd st img vi ws s'.regs.rax.toBitVec.toNat sers (x.fv.set (fvPlace t.regs.rsi.toBitVec) (BitVec.setWidth 32 s'.regs.rax.toBitVec)))
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, rfl, hkept⟩, hE, hd, hTab, hone, rfl, hSr, fvEnd_of hE hd hrun hfv', hFA⟩
    · simp only [OpenMem3, CtxCells, FvCells]
      rw [← h14, ← h15, ← e8, ← e32]
      xsep hm

set_option maxHeartbeats 1000000 in
include hk in
theorem r_fvd (st : Store) (img : StoreImg2) (vi : V.Img) (ws : List (BitVec 32)) (v₀ : Nat) (sers : List (BitVec 64)) (fv : List (BitVec 32)) :
    (frontCuts V mk x R ra t).Region ((ctxOpenF V).Outcome (mk + 32) x R ra t) (.fvd st img vi ws v₀ sers fv) := by
  xenter hk
  obtain ⟨hR, hE, hd, hTab, hone, rfl, hSr, hFe, hFA⟩ := hpre
  obtain ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩ := id hR
  obtain ⟨⟨hiok, hvok, hdec, hT0, hP0, hPT, hj⟩, ⟨hacc, hvacc, hwC, hwP⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc
  rw [← h14] at hwS
  obtain ⟨hr24, -⟩ := stack_low hstk (n := 24) (by lia)
  have hrP : RdOK s.regs.rsp.toBitVec 8 := by
    rw [hsp]
    exact hr24.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia)
  have e16 : s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec - 16#64 := by rw [hsp]; bv_omega
  have hFat : ∀ c : OpenCut V, c.late = true → FvAt x t c fv := fun c h => by unfold FvAt; rw [if_pos h]; exact hFe
  obtain ⟨hmade, hvok1, hva1, hrun, hview⟩ := id hone
  have hok1 := hmade.ok
  have hgr := hmade.grow
  have hspan : s.regs.rax.toBitVec.toNat + 6 ≤ img.us.length := (live_facts2 hok1 hview).2.2.2.1
  have hr32 := (live_facts2 hok1 hview).2.2.2.2
  have hcap : img.us.length ≤ 2 ^ 32 := by rw [hok1.arena.len]; exact hok1.wf2.cap_le
  have hB1 : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [hgr.len, h15]; exact hwB
  have hix : s.regs.rax.toBitVec.toNat + 5 < img.us.length := by lia
  simp only [OpenMem3, CtxCells, FvCells, StoreCells2]
  rw [← h14, ← h15, ← hsp]
  obtain ⟨tp, hT⟩ := id hTab
  have hT1 := hT.ext hmade.ext
  have hP1 := (hP0.padTo t.regs.rdi.toBitVec.toNat).grow hT hiok hgr
  have hLen : (padTo x.opened t.regs.rdi.toBitVec.toNat).length = t.regs.rdi.toBitVec.toNat := padTo_length _ _
  have hC : (BitVec.setWidth 64 (img.us.getD (s.regs.rax.toBitVec.toNat + 5) 0#32)).toNat = (img.us.getD (s.regs.rax.toBitVec.toNat + 5) 0#32).toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (img.us.getD (s.regs.rax.toBitVec.toNat + 5) 0#32).isLt (by decide))
  have hwl := hT.len
  have K := fun (_ : Unit) => And.intro hC (And.intro hLen hwl)
  clear hC hLen hwl
  xrun hk stops ["ctx_open__first", "ctx_open__again"]
  ·
    rename_i hlt
    obtain ⟨hC, hLen, -⟩ := K ()
    have hnc : ¬ (img.us.getD (s.regs.rax.toBitVec.toNat + 5) 0#32).toNat < t.regs.rdi.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hlt
      rwa [hC] at hlt
    xcut (.old (.first st img vi ws s.regs.rax.toBitVec.toNat sers) fv)
    · refine ⟨⟨⟨e16, hbx, hbp, h12, h13, h14, h15, hdf, hkept, rfl⟩, hE, hd, hTab, hone, rfl, ?_, hSr⟩, hFat _ rfl, hE, hFA⟩
      exact hT1.not_found hok1.wf hP1 hview (by rw [hLen]; exact fun h => hnc h.1)
    · simp only [frontCuts, openCuts, OpenMem2, CtxCells, FvCells, StoreCells2]
      rw [← h14, ← h15, ← hsp]
      xsep hm
  ·
    rename_i hlt _ _
    obtain ⟨hC, hLen, hwl⟩ := K ()
    have hc : (img.us.getD (s.regs.rax.toBitVec.toNat + 5) 0#32).toNat < t.regs.rdi.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt
      rwa [hC] at hlt
    have a0 : AtC s.regs.r14.toBitVec _ _ := AtC.word (k := 0) (c := 277872640) hC (by lia) (by decide) (by lia)
    rw [← h14] at hwC
    have r0 := a0.rd hwC
    have b0 : 4 * (img.us.getD (s.regs.rax.toBitVec.toNat + 5) 0#32).toNat + 0 < ws.length := by lia
    have K' := fun (_ : Unit) => And.intro hC (And.intro hLen hwl)
    clear hC hLen hwl hlt
    refine rd_in (rdC rfl a0 (by xent) b0) fun hrd => ?_
    xrun hk stops ["ctx_open__first", "ctx_open__again"]
    all_goals
      obtain ⟨hC, hLen, hwl⟩ := K' ()
      have h32 : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = s.regs.rax.toBitVec.toNat := by rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt hr32
    ·
      rename_i he
      have he' : cwd ws (img.us.getD (s.regs.rax.toBitVec.toNat + 5) 0#32).toNat 0 = s.regs.rax.toBitVec.toNat := (congrArg BitVec.toNat he).trans h32
      have h0 : s.regs.rax.toBitVec.toNat ≠ 0 := by
        have := (live_facts2 hok1 hview).2.2.1
        lia
      obtain ⟨hf, hff⟩ := hT1.found hview h0 (by rw [hLen]; exact hc) he'
      xcut (.old (.again st img vi ws s.regs.rax.toBitVec.toNat (img.us.getD (s.regs.rax.toBitVec.toNat + 5) 0#32).toNat sers) fv)
      · exact ⟨⟨⟨e16, hbx, hbp, h12, h13, h14, h15, hdf, hkept, rfl⟩, hE, hd, hTab, hone, hC, rfl, hf, hff, hSr⟩, hFat _ rfl, hE, hFA⟩
      · simp only [frontCuts, openCuts, OpenMem2, CtxCells, FvCells, StoreCells2]
        rw [← h14, ← h15, ← hsp]
        xsep hm
    ·
      rename_i he
      have he' : ¬ cwd ws (img.us.getD (s.regs.rax.toBitVec.toNat + 5) 0#32).toNat 0 = s.regs.rax.toBitVec.toNat := by
        intro e
        have : ws.getD (4 * (img.us.getD (s.regs.rax.toBitVec.toNat + 5) 0#32).toNat) 0#32 = BitVec.setWidth 32 s.regs.rax.toBitVec :=
          BitVec.eq_of_toNat_eq (e.trans h32.symm)
        rw [this] at he
        simp at he
      xcut (.old (.first st img vi ws s.regs.rax.toBitVec.toNat sers) fv)
      · refine ⟨⟨⟨e16, hbx, hbp, h12, h13, h14, h15, hdf, hkept, rfl⟩, hE, hd, hTab, hone, rfl, ?_, hSr⟩, hFat _ rfl, hE, hFA⟩
        exact hT1.not_found hok1.wf hP1 hview fun h => he' h.2
      · simp only [frontCuts, openCuts, OpenMem2, CtxCells, FvCells, StoreCells2]
        rw [← h14, ← h15, ← hsp]
        xsep hm

end Regions

end ConLecheX86.F2.Prove.Ctx
