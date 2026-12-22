import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.F10.UnfoldWhnfC2
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.UnfoldCode2
import ConLecheX86.Prove.F7.InstSpine
import ConLecheX86.M1.LinkBase
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7 (KView KArgs KImg KCells KRep KGeom KAcc rmC whnfCoreC Geom)
open ConLecheX86.Prove.F7 (HD HFD LiveE KnotWords resH fuelTop cStackSlack)

namespace ConLecheX86.F2.Prove.F7.UnfoldWhnf

/-! ## The frame -/
/-- The frame of `unfold_whnf_c` at its tail, relative to the stack pointer `b` (`b = t.rsp - 40`, `t` the entry):
the return cell, the four callee-saved registers of `t` (pushed at the entry), and `d` (`pushq %rdx` at the entry)
at `b`. -/
def TailFr (ra : Int64) (t : MachineData) (b : BitVec 64) : SepProp :=
  ((b + 40#64) ↦₆₄ ra.toBitVec) ∗ ((b + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (b ↦₆₄ t.regs.rdx.toBitVec)

theorem tail_ent {b lo ra v1 v2 v3 v4 v5 : BitVec 64} {A B R : SepProp}
    (h40 : lo.toNat + 40 ≤ (b + 40#64).toNat) :
    (((b + 40#64) ↦₆₄ ra) ∗ ((b + 32#64) ↦₆₄ v1) ∗ ((b + 24#64) ↦₆₄ v2) ∗ ((b + 16#64) ↦₆₄ v3) ∗
      ((b + 8#64) ↦₆₄ v4) ∗ (b ↦₆₄ v5)) ∗ ((A ∗ B ∗ memRegion lo (b.toNat - lo.toNat)) ∗ R) ⊢
    ((b + 40#64) ↦₆₄ ra) ∗ memRegion (b + 40#64 - BitVec.ofNat 64 0) 0 ∗
      ((A ∗ B ∗ emp ∗ memRegion lo ((b + 40#64).toNat - lo.toNat)) ∗ R) := by
  have e1 : b + 40#64 - 8#64 = b + 32#64 := by bv_omega
  have e2 : b + 40#64 - 16#64 = b + 24#64 := by bv_omega
  have e3 : b + 40#64 - 24#64 = b + 16#64 := by bv_omega
  have e4 : b + 40#64 - 32#64 = b + 8#64 := by bv_omega
  have e5 : b + 40#64 - 40#64 = b := by bv_omega
  rw [ConLecheX86.Prove.F7.Whnf.frame5 h40, e1, e2, e3, e4, e5, memRegion_zero, emp_sepConj]
  refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _))))))) ?_
  xent

/-- The load of `d` from the frame (`popq %rdx`; the address in the stepper's form `b + 0`). -/
theorem rd_d0 {b ra v1 v2 v3 v4 v5 : BitVec 64} {Q : SepProp} :
    MemRd (SepProp.Satisfies ((((b + 40#64) ↦₆₄ ra) ∗ ((b + 32#64) ↦₆₄ v1) ∗ ((b + 24#64) ↦₆₄ v2) ∗
      ((b + 16#64) ↦₆₄ v3) ∗ ((b + 8#64) ↦₆₄ v4) ∗ (b ↦₆₄ v5)) ∗ Q)) (b + 0#64) .W64 v5 := by
  rw [show b + 0#64 = b by bv_omega]
  refine MemRd.of_pts64 (F := ((b + 40#64) ↦₆₄ ra) ∗ ((b + 32#64) ↦₆₄ v1) ∗ ((b + 24#64) ↦₆₄ v2) ∗
      ((b + 16#64) ↦₆₄ v3) ∗ ((b + 8#64) ↦₆₄ v4) ∗ Q) ?_
  xent

section Tail

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The memory at `unfold_whnf_c__tail_v` (`b` its stack pointer): the frame, the knot's cells at the image `x1`,
`S_FUEL` = `φ1`, the stack area below the frame, the caller's frame `R`. -/
def TailMem (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (x1 : KImg V) (φ1 : Nat)
    (b : BitVec 64) : SepProp :=
  TailFr ra t b ∗ ((KCells V x.S x.B x1 ∗ KnotWords x.S x.lim φ1 x.e ∗ memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)

/-- What holds at `unfold_whnf_c__tail_v` besides the memory, in a call of `unfold_whnf_c` entered at `t` with the
ghost `x`: the stack pointer 40 bytes below the entry's, DF clear, `Kept`, `r14` `r15` as at the entry, `rax` the
handle `a`; the entry's alignment, arguments and access facts (`uwcC2`'s); the model state `σ1` that
the image `x1` stands for (`KRep`), reached from the entry's by knot calls (`KGeom`, `Store.Ext`, the fuel not
risen), `a` live there, and the model fact: `whnfCore`'s answer on `a` at `σ1` is `unfoldWhnfCHF2`'s at the entry. -/
def TailPre (n nu : Nat) (x : KArgs V HD) (t : MachineData) (σ1 : RState) (x1 : KImg V) (φ1 : Nat) (a : Handle)
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.rax.toBitVec.toNat = a ∧
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  (uwcC2 V K n nu).args x t.noMem ∧ (uwcC2 V K n nu).acc x t.noMem ∧
  KRep V x.fe x1 σ1 ∧ KGeom V x.x x1 ∧ x.σ.store.Ext σ1.store ∧ φ1 ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ1.store x.x.img x1.img ∧ LiveE σ1.store a ∧
  (∀ r σ', (K x.fe n x.e).whnfCore true x.a.d a σ1 = .ok (r, σ') →
    M3c.unfoldWhnfCHF2 (K x.fe n x.e) x.fe x.a.d x.a.i x.σ = .ok (some r, σ'))

/-- The ghost of the tail call `whnf_core(a, 1, d)`: the entry's but for the image, the model state, the fuel, and
the arguments. -/
def tailArg (x : KArgs V HD) (σ1 : RState) (x1 : KImg V) (φ1 : Nat) (a : Handle) : KArgs V HFD :=
  ⟨x.S, x.B, x.fe, x1, σ1, φ1, x.e, x.lo, x.lim, ⟨a, true, x.a.d⟩⟩

theorem tail_out {n nu : Nat} {x : KArgs V HD} {R : SepProp} {ra : Int64} {t s : MachineData}
    {st : MachineState} {σ1 : RState} {x1 : KImg V} {φ1 : Nat} {a : Handle}
    (h : (whnfCoreC V K n).Outcome 0 (tailArg V x σ1 x1 φ1 a) R ra s st)
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hsv : Kraken.X64.SysV.SavedRegs t s) (hk : Kept t s)
    (hgeo1 : KGeom V x.x x1) (hext1 : x.σ.store.Ext σ1.store) (hφ1 : φ1 ≤ x.φ) (hext1_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ1.store x.x.img x1.img)
    (hmdl : ∀ r σ', (K x.fe n x.e).whnfCore true x.a.d a σ1 = .ok (r, σ') →
      M3c.unfoldWhnfCHF2 (K x.fe n x.e) x.fe x.a.d x.a.i x.σ = .ok (some r, σ')) :
    (uwcC2 V K n nu).Outcome 0 x R ra t st := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsv
  have hent : ∀ mm : DataMem,
      Satisfies ((whnfCoreC V K n).post (tailArg V x σ1 x1 φ1 a) s.noMem st.data.noMem ∗ R) mm →
      Satisfies ((uwcC2 V K n nu).post x t.noMem st.data.noMem ∗ R) mm := by
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [whnfCoreC, rmC, sepExists_sepConj_left] at hh1
    obtain ⟨v, σ', x', φ', hh1⟩ := hh1
    simp only [sepConj_assoc] at hh1
    rw [pure_sepConj] at hh1
    obtain ⟨⟨hrun, hres', hrep, hgeo, hext, hle, hext_pk⟩, hh1⟩ := hh1
    refine ⟨hh, ?_, hh2⟩
    simp only [tailArg, MachineData.noMem] at hh1 hrun hres' hgeo hext hle hext_pk
    rw [hsp] at hh1
    have hassoc : (KCells V x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ emp ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ R) ⊢
        ((KCells V x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ emp ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := by xent
    simp only [uwcC2, rmC, MachineData.noMem]
    exact (sepConj_mono_left (Entails.sepExists_right (some v) (Entails.sepExists_right σ'
      (Entails.sepExists_right x' (Entails.sepExists_right φ'
        (SepProp.pure_intro ⟨hmdl _ _ hrun, hres', hrep, ConLecheX86.F2.Prove.F7.KGeom.trans hgeo1 hgeo, hext1.trans hext,
          Nat.le_trans hle hφ1, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext hext1_pk hext_pk)⟩)))))) hh (hassoc hh hh1)
  rcases h with ⟨hpc, ⟨hrsp, hdf, ⟨hbx', hbp', h12', h13', h14', h15'⟩, hm⟩, hk', hres⟩ | ⟨hend, hm⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf, ⟨hbx'.trans hbx, hbp'.trans hbp, h12'.trans h12, h13'.trans h13,
      h14'.trans h14, h15'.trans h15⟩, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hk hk', trivial⟩
    · rw [hrsp, hsp]
    · rw [hsp] at hm
      exact Std.ExtHashMap.sep_mono (fun _ hh => hh)
        (fun _ hh => Std.ExtHashMap.sep_mono (fun _ hh' => hh') hent hh) hm
  · exact Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hend h14 h15 hk, hm⟩

inductive TCut | tail

/-- The one cut: the block's head. -/
def cutsT (n nu : Nat) (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (σ1 : RState) (x1 : KImg V)
    (φ1 : Nat) (a : Handle) : Cuts TCut where
  lab | .tail => "unfold_whnf_c__tail_v"
  pre | .tail => fun s => TailPre V K n nu x t σ1 x1 φ1 a s
  mem | .tail => fun s => SepProp.Satisfies (TailMem V x R ra t x1 φ1 s.regs.rsp.toBitVec)
  meas | .tail => fun _ => 0

set_option maxHeartbeats 4000000 in
theorem r_tail {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w7 k) {n nu : Nat} (hnu : 40 ≤ nu)
    (hwc : (whnfCoreC V K n).Meets 0 (Kraken.Labels.label! "whnf_core"))
    (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (σ1 : RState) (x1 : KImg V) (φ1 : Nat)
    (a : Handle) :
    (cutsT V K n nu x R ra t σ1 x1 φ1 a).Region ((uwcC2 V K n nu).Outcome 0 x R ra t) .tail := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hdi, hal, ⟨hS, hB, ⟨hdi0, hdx0, hlive0⟩, hrep, hφn, hφt, hlim, hneed⟩,
    ⟨hacc, -, harea⟩, hrep1, hgeo1, hext1, hφ1, hext1_pk, hlive, hmdl⟩ := hpre
  simp only [TailMem, TailFr]
  have hrd0 := rd_d0 (b := s.regs.rsp.toBitVec) (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec)
    (v2 := t.regs.rbp.toBitVec) (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec)
    (v5 := t.regs.rdx.toBitVec)
    (Q := (KCells V x.S x.B x1 ∗ KnotWords x.S x.lim φ1 x.e ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)
  have hneed' : x.lo.toNat + nu ≤ t.regs.rsp.toBitVec.toNat := hneed
  have harea' : StackArea x.lo t.regs.rsp.toBitVec := harea
  have hb : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := ConLecheX86.Prove.F7.Whnf.t_of_s hsp
  obtain ⟨hsr, hsw⟩ : StackAt 40 t.regs.rsp.toBitVec := harea'.guard (by omega)
  rw [hb] at hsr hsw
  have hlo : x.lo.toNat ≤ t.regs.rsp.toBitVec.toNat := harea'.1
  have ha32 : a < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hlive
  xrun hk
  refine ConLecheX86.Prove.F7.IotaB.ISpine.exitS_tail hwc (x := tailArg V x σ1 x1 φ1 a) (R := R) (ra := ra)
    (by decide) ?_ ?_ hdf ?_ ?_ ?_ ?_
  · exact tail_ent (by rw [← hb]; omega)
  · show (s.regs.rsp.toBitVec + 40#64).toNat % 16 = 8
    rw [← hb]; exact hal
  · refine ⟨?_, ?_, ⟨?rdi, rfl, ?_, hlive⟩, hrep1, Nat.le_trans hφ1 hφn, Nat.le_trans hφ1 hφt, hlim, ?_⟩
    · show s.regs.r14.toBitVec = x.S
      rw [h14]; exact hS
    · show s.regs.r15.toBitVec = x.B
      rw [h15]; exact hB
    case rdi =>
      first
        | (show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = a
           rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi, Nat.mod_eq_of_lt ha32]
           exact Nat.mod_eq_of_lt (Nat.lt_trans ha32 (by decide)))
        | (simp only [BitVec.toNat_setWidth, tailArg]; rw [hdi]; have h32 := ha32; omega)
    · show t.regs.rdx.toBitVec.toNat = x.a.d
      exact hdx0
    · show x.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec + 40#64).toNat
      rw [← hb]; omega
  · refine ⟨ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc hgeo1, trivial, ?_⟩
    show StackArea x.lo (s.regs.rsp.toBitVec + 40#64)
    rw [← hb]; exact harea'
  · show StackAt 0 (s.regs.rsp.toBitVec + 40#64)
    rw [← hb]; exact harea'.guard (by omega)
  · intro m st _ ho
    refine Or.inl (tail_out V K (nu := nu) ho ?_ ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept hgeo1 hext1 hφ1 hext1_pk hmdl)
    show s.regs.rsp.toBitVec + 40#64 = t.regs.rsp.toBitVec
    rw [hb]

/-- **The tail at its block**: every run from `unfold_whnf_c__tail_v` that `TailPre` and `TailMem` admit
reaches `uwcC2`'s outcome for the call entered at `t`. -/
theorem tail_runs_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w7 k) {n nu : Nat}
    (hnu : 40 ≤ nu) (hwc : (whnfCoreC V K n).Meets 0 (Kraken.Labels.label! "whnf_core"))
    (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (σ1 : RState) (x1 : KImg V) (φ1 : Nat)
    (a : Handle) {s : MachineData} (hpre : TailPre V K n nu x t σ1 x1 φ1 a s)
    (hmem : SepProp.Satisfies (TailMem V x R ra t x1 φ1 s.regs.rsp.toBitVec) s.dmem) :
    Runs (Kraken.Labels.label! "unfold_whnf_c__tail_v") s ((uwcC2 V K n nu).Outcome 0 x R ra t) :=
  (cutsT V K n nu x R ra t σ1 x1 φ1 a).runs_label
    (fun i => match i with | .tail => r_tail V K hk hnu hwc x R ra t σ1 x1 φ1 a) .tail rfl hpre hmem

theorem w7_infix {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.unfold_def k) :
    ∃ k', XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w7 k' := by
  rw [ConLecheX86.F2.Prove.F7.UnfoldCode.code_eq_text] at hk
  have h1 := hk.append_right
  simp only [ConLecheX86.F2.Prove.F7.UnfoldCode.codeUWC] at h1
  exact ⟨_, h1.append_left.append_right⟩

theorem tail_runs {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.unfold_def k) {n nu : Nat} (hnu : 40 ≤ nu)
    (hwc : (whnfCoreC V K n).Meets 0 (Kraken.Labels.label! "whnf_core"))
    (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (σ1 : RState) (x1 : KImg V) (φ1 : Nat)
    (a : Handle) {s : MachineData} (hpre : TailPre V K n nu x t σ1 x1 φ1 a s)
    (hmem : SepProp.Satisfies (TailMem V x R ra t x1 φ1 s.regs.rsp.toBitVec) s.dmem) :
    Runs (Kraken.Labels.label! "unfold_whnf_c__tail_v") s ((uwcC2 V K n nu).Outcome 0 x R ra t) :=
  tail_runs_code V K (w7_infix hk).choose_spec hnu hwc x R ra t σ1 x1 φ1 a hpre hmem

end Tail

end ConLecheX86.F2.Prove.F7.UnfoldWhnf
