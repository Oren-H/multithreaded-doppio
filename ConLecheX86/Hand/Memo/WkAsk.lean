import ConLecheX86.Hand.Memo.WkLookBase
import ConLecheX86.F2.Prove.Walk.WkDeepCode
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Hand.Kept.SlotTab ConLecheX86.Hand.Kept.WkTab
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Wn.Look.Ask
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.Wn.Key (KArgs KOut Second lookKC askKC KLookOnly KAskRuns wkOK_take)

variable [XHost]

/-! ## The cuts -/

inductive ACut | entry | look (m k : Nat) | down (e k : Nat) | found (e : Nat) | none

def acuts (x : KArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts ACut where
  lab
    | .entry => "wk_ask"
    | .look _ _ => "wk_ask__at"
    | .down _ _ => "wk_ask__down"
    | .found _ => "wk_ask__found"
    | .none => "wk_ask__none"
  pre
    | .entry => fun s => s = t
    | .look m k => fun s => LRegs 16#64 x t s ∧ Ents t s ∧ Bits k s ∧ m < 2 * wkNodes ∧ s.regs.rdi.toBitVec = ndA t.regs.r14.toBitVec m
    | .down e k => fun s => LRegs 16#64 x t s ∧ Ents t s ∧ Bits k s ∧ e < 8388608 ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 (16 * e)
    | .found e => fun s => LRegs 16#64 x t s ∧ Ents t s ∧ e < 8388608 ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 (16 * e) ∧ Hit x x.c.wk (16384 + e)
    | .none => fun s => LRegs 16#64 x t s ∧ Ents t s
  mem
    | .entry => fun _ => Satisfies (LMem x R ra t x.c.wk)
    | _ => fun _ => Satisfies (FMem x R ra t x.c.wk)
  meas
    | .entry => fun _ => 1000
    | .look _ k => fun _ => 10 * k + 20
    | .down _ k => fun _ => 10 * k + 15
    | .found _ => fun _ => 5
    | .none => fun _ => 3

variable {x : KArgs} {R : SepProp} {ra : Int64} {t : MachineData}

theorem a_ret {st : MachineData} (hdf : st.df = false) (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hsv : Kraken.X64.SysV.SavedRegs t st)
    (hcx : st.regs.rcx = t.regs.rcx) (hdi : st.regs.rdi = t.regs.rdi) (hdx : st.regs.rdx = t.regs.rdx)
    (ho : st.regs.rax.toBitVec ≠ 0#64 → ∃ r : BitVec 32, st.regs.rax.toBitVec = r.setWidth 64 ∧ x.Q x.key r)
    (hm : st.dmem ⊨ LMem x R ra t x.c.wk) : askKC.Outcome 16 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsv, ?_⟩, Kept.intro, ⟨ho, hcx, hdi, hdx⟩⟩
  refine sysv_ret_mem (by decide) (Satisfies.mono ?_ hm)
  exact sepConj_mono_left (pointsTo64_memRegion _ _)

/-! ## The regions -/

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem a_entry {k : Nat} (hk : XInfixAt WkDeepCode.code_wk_ask k) (hargs : askKC.args x t.noMem) (hacc : askKC.acc x t.noMem) (hdf : t.df = false) (hstk : StackOK 16 t) :
    (acuts x R ra t).Region (askKC.Outcome 16 x R ra t) .entry := by
  xenter hk
  subst hpre
  obtain ⟨hok, hN, hinv, -⟩ := id hargs
  have hF : Fit x x.c.wk := ⟨hok.wk, hinv, rfl, rfl⟩
  obtain ⟨hS, hA⟩ := id hacc
  obtain ⟨hsr, hsw⟩ := id hstk
  replace hS : WrOK s.regs.r14.toBitVec 4096 := hS
  replace hA : WkAcc s.regs.r14.toBitVec := hA
  simp only [LMem, NumCells, WkCells, wkHints, setWk]
  rw [split16]
  xrun hk
  obtain ⟨i, hi, hr, hr4⟩ := root_addr s.regs.r14.toBitVec (15485907386659405203#64 * s.regs.rdx.toBitVec)
  rw [hr]
  have hnl : ∀ m, m < 131072 → m < 2 * x.c.wk.nodes.length := fun m hm => by rw [hF.ok.nlen]; unfold wkNodes; omega
  have hmn : ∀ m, m < 131072 → m < 2 * wkNodes := fun m hm => by unfold wkNodes; omega
  refine wpS_conseq (M' := Satisfies (((s.regs.r14.toBitVec + oNd) ↦₆₄* x.c.wk.nodes) ∗ FRest x R ra s x.c.wk)) (fun m hm => ?_) ?_
  · simp only [FRest]
    xsep hm
  have hL' : ∀ st : MachineData, st.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 16#64 → Kraken.X64.SysV.SavedRegs s st → st.df = s.df → st.regs.rdx = s.regs.rdx → st.regs.r10.toBitVec = x.c.wk.turn.setWidth 64 →
      LRegs 16#64 x s st := fun st h1 h2 h3 h4 h5 => ⟨h1, h2, h3.trans hdf, h4, h5⟩
  obtain ⟨v, m0⟩ := nd_read (Entails.of_eq (rfl : ((s.regs.r14.toBitVec + oNd) ↦₆₄* x.c.wk.nodes) ∗ FRest x R ra s x.c.wk = _)) (hnl (2 * i + 1) (by omega))
  have k1 := nd_ok hA (hmn (2 * i + 1) (by omega))
  have k0 := nd_ok hA (hmn (2 * i) (by omega))
  rw [← hr4] at m0 k1
  refine X86WP.wpS_cmp (X86WP.RdM.mem X86WP.AddrEq.base_disp m0 (RdOK.of_wr k1)) (X86WP.OpRdM.rm X86WP.RdM.reg32) ?_
  xnorm
  xrun hk
  ·
    xcut .none
    · exact ⟨hL' _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, by rfl⟩
    · show _ ⊨ FMem x R ra s x.c.wk
      rw [fmem_nodes]; exact hm
  · xcut (.look (2 * i) 24)
    · exact ⟨hL' _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, by rfl, ⟨Nat.le_refl _, by show BitVec.setWidth 32 46#64 = BitVec.ofNat 32 (2 * 24) - 2#32; decide⟩, hmn _ (by omega), by rfl⟩
    · show _ ⊨ FMem x R ra s x.c.wk
      rw [fmem_nodes]; exact hm

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem a_look {k : Nat} (hk : XInfixAt WkDeepCode.code_wk_ask k) (hargs : askKC.args x t.noMem) (hacc : askKC.acc x t.noMem) (mi k' : Nat) :
    (acuts x R ra t).Region (askKC.Outcome 16 x R ra t) (.look mi k') := by
  xenter hk
  obtain ⟨hL, hE, hB, hmm, hdi⟩ := hpre
  obtain ⟨hS, hA⟩ := id hacc
  obtain ⟨hok, hN, hinv, hkl, hdx⟩ := id hargs
  have hF : Fit x x.c.wk := ⟨hok.wk, hinv, rfl, rfl⟩
  replace hA : WkAcc t.regs.r14.toBitVec := hA
  replace hdx : t.regs.rdx.toBitVec = x.key := hdx
  have hnl : mi < 2 * x.c.wk.nodes.length := by rw [hF.ok.nlen]; exact hmm
  obtain ⟨v, m0⟩ := nd_read (Entails.of_eq (fmem_nodes (x := x) (R := R) (ra := ra) (t := t) x.c.wk)) hnl
  have k0 := RdOK.of_wr (nd_ok hA hmm)
  rw [← hdi, ← BitVec.add_zero s.regs.rdi.toBitVec] at m0 k0
  xstep 1
  refine X86WP.wpS_mov (X86WP.OpRdM.rm (X86WP.RdM.mem X86WP.AddrEq.base_disp m0 k0)) X86WP.WrM.reg32 ?_
  xnorm
  xstep 2
  ·
    xcut .none
    · exact ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, hE⟩
    · exact hm
    · show 3 < 10 * k' + 20; omega
  obtain ⟨e, he', hax⟩ := mask_entry v
  obtain ⟨hpl, hAd, -⟩ := place_entry he'
  have hAd := hAd t.regs.r14.toBitVec
  rw [← hE] at hAd
  obtain ⟨k1, k2, k3, k4⟩ := slot_oks hA hpl hAd
  obtain ⟨G, hGG⟩ : ∃ G, FMem x R ra t x.c.wk ⊢ WkCells t.regs.r14.toBitVec x.c.wk ∗ G := by
    simp only [FMem, NumCells, setWk]; exact ⟨_, by xent⟩
  obtain ⟨m1, m2, m3, m4⟩ := slot_reads hGG (hpl.slot hF.ok) hAd
  rw [← BitVec.add_zero (s.regs.r11.toBitVec + BitVec.ofNat 64 (16 * e))] at k1 m2
  xstep 1
  rw [hax]
  refine X86WP.wpS_cmp (X86WP.RdM.mem addr_one m2 k1) (X86WP.OpRdM.rm X86WP.RdM.reg64) ?_
  xnorm
  xstep 1
  ·
    xcut (.down e k')
    · exact ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, hE, hB, he', by rfl⟩
    · exact hm
    · show 10 * k' + 15 < 10 * k' + 20; omega
  rename_i hkey
  refine X86WP.wpS_cmp (X86WP.RdM.mem addr_one m1 k4) (X86WP.OpRdM.rm X86WP.RdM.reg32) ?_
  xnorm
  xrun hk
  · rename_i ht
    xcut (.found e)
    · refine ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, hE, he', by rfl, ?_, ?_⟩
      · rw [ht, hL.r10]; simp
      · rw [hkey, hL.rdx]; exact hdx
    · exact hm
    · show 5 < 10 * k' + 20; omega
  · xcut (.down e k')
    · exact ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, hE, hB, he', by rfl⟩
    · exact hm
    · show 10 * k' + 15 < 10 * k' + 20; omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem a_down {k : Nat} (hk : XInfixAt WkDeepCode.code_wk_ask k) (e k' : Nat) : (acuts x R ra t).Region (askKC.Outcome 16 x R ra t) (.down e k') := by
  xenter hk
  obtain ⟨hL, hE, hB, he, hax⟩ := hpre
  xrun hk
  · xcut .none
    · exact ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, hE⟩
    · exact hm
    · show 3 < 10 * k' + 15; omega
  have hms : (BitVec.setWidth 32 s.regs.rcx.toBitVec).msb = false := by assumption
  obtain ⟨k1, rfl⟩ : ∃ k1, k' = k1 + 1 := by
    cases k' with
    | zero => rw [hB.2] at hms; exact absurd hms (by decide)
    | succ n => exact ⟨n, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : BitVec 32, BitVec.setWidth 32 (s.regs.r8.toBitVec >>> ((BitVec.extractLsb' 0 8 s.regs.rcx.toBitVec).toNat &&& 63)) &&& 3#32 = b := ⟨_, rfl⟩
  have hb4 : b.toNat < 4 := by rw [← hb, BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  obtain ⟨hmm, hA⟩ := child_addr t.regs.r14.toBitVec he b hb4
  rw [hb]
  xcut (.look (131072 + 4 * e + b.toNat) k1)
  · refine ⟨hL.next hL.rsp ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, hE, ⟨by have := hB.1; omega, ?_⟩, hmm, ?_⟩
    · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec - 2#32)) = _
      rw [hB.2, show 2 * (k1 + 1) = 2 * k1 + 2 by omega, ← BitVec.ofNat_add_ofNat]
      generalize BitVec.ofNat 32 (2 * k1) = a
      rw [show a + BitVec.ofNat 32 2 - 2#32 = a by bv_omega]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
      have := (a - 2#32).isLt
      omega
    · rw [← hA, ← hE, ← hax]
      show s.regs.r11.toBitVec + (s.regs.rax.toBitVec + BitVec.setWidth 64 b * 4#64) - 134219776#64 = _
      generalize s.regs.r11.toBitVec + (s.regs.rax.toBitVec + BitVec.setWidth 64 b * 4#64) = a
      bv_omega
  · exact hm
  · show 10 * k1 + 20 < 10 * (k1 + 1) + 15; omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem a_found {k : Nat} (hk : XInfixAt WkDeepCode.code_wk_ask k) (hargs : askKC.args x t.noMem) (hacc : askKC.acc x t.noMem) (hstk : StackOK 16 t) (e : Nat) :
    (acuts x R ra t).Region (askKC.Outcome 16 x R ra t) (.found e) := by
  xenter hk
  obtain ⟨hL, hE, he, hax, hturn, hkey⟩ := hpre
  obtain ⟨hok, hN, hinv, hkl, hdx⟩ := id hargs
  obtain ⟨hS, hA⟩ := id hacc
  obtain ⟨hsr, hsw⟩ := id hstk
  have hF : Fit x x.c.wk := ⟨hok.wk, hinv, rfl, rfl⟩
  replace hA : WkAcc t.regs.r14.toBitVec := hA
  obtain ⟨hpl, hAd, -⟩ := place_entry he
  have hAd := hAd t.regs.r14.toBitVec
  rw [← hE, ← hax] at hAd
  obtain ⟨k1, k2, k3, k4⟩ := slot_oks hA hpl hAd
  obtain ⟨G, hGG⟩ : ∃ G, FMem x R ra t x.c.wk ⊢ WkCells t.regs.r14.toBitVec x.c.wk ∗ G := by
    simp only [FMem, NumCells, setWk]; exact ⟨_, by xent⟩
  obtain ⟨-, -, -, m4⟩ := slot_reads hGG (hpl.slot hF.ok) hAd
  obtain ⟨e16, e8, e0⟩ := popped hL
  have hr0 : RdOK s.regs.rsp.toBitVec 24 := by
    rw [hL.rsp]
    exact hsr
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = FMem x R ra t x.c.wk := ⟨_, rfl⟩
  have hback : FMem x R ra t x.c.wk ⊢ Q := Entails.of_eq hQ.symm
  have e24 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64 := by rw [e0, BitVec.sub_zero]
  clear k1 k2 k4 hGG
  xstep 1
  refine X86WP.wpS_mov (X86WP.OpRdM.rm (X86WP.RdM.mem addr_one m4 k3)) X86WP.WrM.reg32 ?_
  xnorm
  simp only [FMem] at hback ⊢
  generalize NumCells t.regs.r14.toBitVec (setWk x.c x.c.wk) = Z at hback ⊢
  rw [e16, e8, e24] at hback ⊢
  xrun hk
  xend
  have hrsp : s.regs.rsp.toBitVec + 24#64 = t.regs.rsp.toBitVec + 8#64 := by rw [e24, BitVec.add_assoc]; rfl
  refine a_ret hL.df hrsp hL.saved rfl rfl hL.rdx (fun h => ⟨_, rfl, ?_⟩) ?_
  · refine second_hit hF.inv (hpl.slot hF.ok) hkey (by rw [hturn, hF.turn]) (fun e' => h ?_)
    show BitVec.setWidth 64 (aRes (aW x.c.wk.tab (16384 + e))) = 0#64
    rw [e']; rfl
  · refine Satisfies.mono unframe ?_
    rw [← hQ]; exact Satisfies.mono hback hm

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem a_none {k : Nat} (hk : XInfixAt WkDeepCode.code_wk_ask k) (hstk : StackOK 16 t) : (acuts x R ra t).Region (askKC.Outcome 16 x R ra t) (.none) := by
  xenter hk
  obtain ⟨hL, -⟩ : LRegs 16#64 x t s ∧ Ents t s := hpre
  obtain ⟨hsr, hsw⟩ := id hstk
  obtain ⟨e16, e8, e0⟩ := popped hL
  have hr0 : RdOK s.regs.rsp.toBitVec 24 := by
    rw [hL.rsp]
    exact hsr
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = FMem x R ra t x.c.wk := ⟨_, rfl⟩
  have hback : FMem x R ra t x.c.wk ⊢ Q := Entails.of_eq hQ.symm
  have e24 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64 := by rw [e0, BitVec.sub_zero]
  simp only [FMem] at hback ⊢
  generalize NumCells t.regs.r14.toBitVec (setWk x.c x.c.wk) = Z at hback ⊢
  rw [e16, e8, e24] at hback ⊢
  xrun hk
  xend
  have hrsp : s.regs.rsp.toBitVec + 24#64 = t.regs.rsp.toBitVec + 8#64 := by rw [e24, BitVec.add_assoc]; rfl
  refine a_ret hL.df hrsp hL.saved rfl rfl hL.rdx (fun h => absurd rfl h) ?_
  refine Satisfies.mono unframe ?_
  rw [← hQ]; exact Satisfies.mono hback hm

theorem ask_runsK {k : Nat} (hk : XInfixAt WkDeepCode.code_wk_ask k) : KAskRuns := by
  intro x R ra t hargs hacc hdf hstk hmem
  exact (acuts x R ra t).runs_label
    (fun
      | .entry => a_entry hk hargs hacc hdf hstk
      | .look m k' => a_look hk hargs hacc m k'
      | .down e k' => a_down hk e k'
      | .found e => a_found hk hargs hacc hstk e
      | .none => a_none hk hstk)
    .entry rfl rfl hmem

theorem ask_runsP {k : Nat} (hk : XInfixAt WkDeepCode.code_wk_ask k) : PAskRuns := pAskRuns_of (ask_runsK hk)

theorem ask_looks {k : Nat} (hk : XInfixAt WkDeepCode.code_wk_ask k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (hargs : lookC.args x t.noMem) (hacc : lookC.acc x t.noMem)
    (hdf : t.df = false) (hstk : StackOK 16 t)
    (hmem : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 16 ∗ (NumCells t.regs.r14.toBitVec x.c ∗ R)) :
    Runs (Kraken.Labels.label! "wk_ask") t (lookC.Outcome 16 x R ra t) := by
  obtain ⟨hok, -, hinv, -⟩ := id hargs
  refine Runs.mono (ask_runsP hk x.free R ra t hargs hacc hdf hstk hmem) (fun st ho => ?_)
  rcases ho with ⟨h1, ⟨h2, h3, h4, h5⟩, h6, ⟨g1, g2, g3, g4⟩⟩ | ⟨h1, -⟩
  · refine Or.inl ⟨h1, ⟨h2, h3, h4, ?_⟩, h6, ⟨g3, g4⟩⟩
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Satisfies.mono (sepConj_mono_left ?_) h) h) h5
    have ho' : Out x t.noMem st.data.noMem x.c.wk := ⟨hok.wk, hinv, g1, rfl, fun _ => .inl g2⟩
    refine entails_trans (SepProp.pure_intro ho') ?_
    exact sepExists_intro (P := fun w' => ⌜Out x t.noMem st.data.noMem w'⌝ ∗ NumCells t.regs.r14.toBitVec (setWk x.c w')) x.c.wk
  · exact h1.elim

end ConLecheX86.F2.Prove.Walk.Wn.Look.Ask
