import ConLecheX86.F2.Prove.F9.LpCode2
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.F9.LpSpec
import ConLecheX86.Prove.F9.LpOut
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F9.Lp (andA LpKind allA stepA LpSpec PsOK names lpKind LpP)

namespace ConLecheX86.F2.Prove.F9.Lp

variable [XHost]

abbrev lpGoSetQ (ans : Handle → Option Bool) (Q : LArgs → Prop) : Contract LArgs :=
  lpGoQ ans fun x _ => x.st.hasLP x.h = true ∧ Q x

/-- What both entries hold at `lp_go__t1`: the guard passed (`lim ≤ rsp`), `rax` the header unit, `hasLP` set. -/
def AtT1 (x : LArgs) (t : MachineData) : Prop :=
  x.st.hasLP x.h = true ∧ t.regs.rax.toBitVec = (x.us.getD x.h 0#32).setWidth 64 ∧
    x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat

abbrev t1Q (ans : Handle → Option Bool) (Q : LArgs → Prop) : Contract LArgs :=
  lpGoQ ans fun x t => AtT1 x t ∧ Q x

abbrev c3Q (ans : Handle → Option Bool) (Q : LArgs → Prop) : Contract LArgs :=
  lpGoQ ans fun x t => AtT1 x t ∧
    (BitVec.setWidth 8 t.regs.rax.toBitVec = 5#8 ∨ BitVec.setWidth 8 t.regs.rax.toBitVec = 6#8 ∨
      BitVec.setWidth 8 t.regs.rax.toBitVec = 7#8) ∧ Q x

/-! ## The tail jump: an outcome at the jump state is an outcome at the entry -/

/-- An outcome of a walk contract entered at the jump state `s` is an outcome of one entered at `t`, when `s`
keeps `t`'s stack pointer, callee-saved registers and machine constants. -/
theorem tail_out {ans : Handle → Option Bool} {Rq Rq' : LArgs → MachineData → Prop} {x : LArgs} {R : SepProp}
    {ra : Int64} {t s : MachineData} {st : MachineState}
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (h : (lpGoQ ans Rq).Outcome 0 x R ra s st) : (lpGoQ ans Rq').Outcome 0 x R ra t st := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rcases h with ⟨hpc, ⟨hrsp, hdf, hsv, hm⟩, hk, hres⟩ | ⟨⟨hg, ha⟩, hm⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf, ?_, ?_⟩, ?_, hres⟩
    · rw [hrsp, hsp]
    · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsv
      exact ⟨b1.trans hbx, b2.trans hbp, b3.trans h12, b4.trans h13, b5.trans h14, b6.trans h15⟩
    · simp only [lpGoQ, MachineData.noMem] at hm ⊢
      rw [hsp] at hm
      exact hm
    · obtain ⟨k1, k2, k3, k4⟩ := hk
      obtain ⟨j1, j2, j3, j4⟩ := hkept
      exact ⟨k1.trans j1, k2.trans j2, k3.trans j3, k4.trans j4⟩
  · exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h14 h15 hkept, ha⟩, hm⟩

omit [XHost] in
/-- A tail jump's entry state is a call state of the callee with no reservation. -/
theorem call0_of_sat {P : SepProp} {ra : Int64} {s : MachineData} (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (hdf : s.df = false) (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ P) :
    Kraken.X64.SysV.Call 0 (SepProp.Satisfies P) ra s := by
  refine ⟨hal, hdf, ?_⟩
  refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m' hm' => ?_) (sat_split_retCell hm)
  have h0 : m' ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ P := by
    rw [memRegion_zero, emp_sepConj]; exact hm'
  exact sat_split_region (by decide) h0

/-- A give-up at `cl_exhausted` with `r14`, `r15`, `df` and the machine constants as at the entry. -/
theorem lp_exh {ans : Handle → Option Bool} {Rq : LArgs → MachineData → Prop} {x : LArgs} {R : SepProp}
    {ra : Int64} {t st : MachineData} {P : SepProp} (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ P ∗ R) :
    (lpGoQ ans Rq).Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, rfl⟩,
    SepProp.Satisfies.mono (SepProp.sepConj_mono_left (X86WP.Heap.SepProp.entails_anyHeap _)) hm⟩

/-! ## The region of `lp_go_set` -/

inductive Cut | entry

/-- The one cut of `lp_go_set`: its entry. -/
def cuts (ans : Handle → Option Bool) (Q : LArgs → Prop) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts Cut where
  lab | .entry => "lp_go_set"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (lpGoSetQ ans Q).args x s ∧ (lpGoSetQ ans Q).acc x s ∧ StackOK 0 s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((lpGoSetQ ans Q).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

theorem r_set {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.LpCode.codeWalk k) (ans : Handle → Option Bool)
    (Q : LArgs → Prop)
    (ht1 : (t1Q ans Q).Meets 0 (Kraken.Labels.label! "lp_go__t1"))
    (hc3 : (c3Q ans Q).Meets 0 (Kraken.Labels.label! "lp_go__c3"))
    (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts ans Q x R ra t).Region ((lpGoSetQ ans Q).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hbase, hlp, hQ⟩, hacc, hstk⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  obtain ⟨e14, e15, ebx, e12, edi, hwf, har, ⟨v, hv, hkd⟩, hps, hspec, hal', hmo, hstp, hlo, hA⟩ := hbase
  obtain ⟨hrB, hrP, hrL, hwG, hwA, hsa⟩ := hacc
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  rw [show (lpGoSetQ ans Q).pre x t.noMem = LpCells x x.aws t.regs.rsp.toBitVec from rfl]
  simp only [LpCells]
  rw [← hsp']
  rw [← e14, ← e15]
  have hacc0 : (lpGoSetQ ans Q).acc x s := ⟨hrB, hrP, hrL, hwG, hwA, hsa⟩
  rw [← e14] at hrL
  rw [← e15] at hrB
  have hlen : x.h < x.us.length := by
    obtain ⟨ent, hent, hev⟩ := node?_eq_some hv
    have h1 := hwf.span x.h ent hent
    have h2 := Node.units_pos ent.node
    have h3 := hwf.top_le
    have h4 := hwf.cap_le
    have h5 := har.len
    simp only [Handle] at h1 h2 h3 h4 h5 ⊢
    omega
  have hdi : s.regs.rdi.toBitVec.toNat < x.us.length := by rw [edi]; exact hlen
  have hret : RdOK s.regs.rsp.toBitVec 8 := hstk.ret (by decide)
  xrun hk stops ["lp_go__c3", "lp_go__t1"]
  · refine exit_runs (fun m hm => ?_)
    refine Contract.Meets.use hc3 (x := x) (R := R) (ra := ra) ?_ ?_ ?_ ?_ ?_
    · refine call0_of_sat (by simpa using hal) (by simpa using hdf) ?_
      simp only [lpGoQ, LpCells, MachineData.noMem]
      rw [← e14, ← e15]
      exact hm
    · refine ⟨⟨e14, e15, ebx, e12, edi, hwf, har, ⟨v, hv, hkd⟩, hps, hspec, hal', hmo, hstp, hlo, hA⟩,
        ⟨hlp, ?_, ?_⟩, ?_, hQ⟩
      · show BitVec.setWidth 64 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32) = _
        rw [edi]
      · show x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat
        have := ‹s.regs.rsp.toBitVec.ult x.lim = false›
        simpa [BitVec.ult] using this
      · left
        show BitVec.setWidth 8 (BitVec.setWidth 64 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = 5#8
        rw [BitVec.setWidth_setWidth_of_le _ (by decide)]
        exact ‹BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 5#8›
    · exact hacc0
    · exact hstk
    · intro st hst
      exact Eventually.done _ (Or.inl (tail_out (Rq := fun x t => AtT1 x t ∧
        (BitVec.setWidth 8 t.regs.rax.toBitVec = 5#8 ∨ BitVec.setWidth 8 t.regs.rax.toBitVec = 6#8 ∨
          BitVec.setWidth 8 t.regs.rax.toBitVec = 7#8) ∧ Q x) hsp hsaved hkept hst))
  · refine exit_runs (fun m hm => ?_)
    refine Contract.Meets.use ht1 (x := x) (R := R) (ra := ra) ?_ ?_ ?_ ?_ ?_
    · refine call0_of_sat (by simpa using hal) (by simpa using hdf) ?_
      simp only [lpGoQ, LpCells, MachineData.noMem]
      rw [← e14, ← e15]
      exact hm
    · refine ⟨⟨e14, e15, ebx, e12, edi, hwf, har, ⟨v, hv, hkd⟩, hps, hspec, hal', hmo, hstp, hlo, hA⟩,
        ⟨hlp, ?_, ?_⟩, hQ⟩
      · show BitVec.setWidth 64 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32) = _
        rw [edi]
      · show x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat
        have := ‹s.regs.rsp.toBitVec.ult x.lim = false›
        simpa [BitVec.ult] using this
    · exact hacc0
    · exact hstk
    · intro st hst
      exact Eventually.done _ (Or.inl (tail_out (Rq := fun x t => AtT1 x t ∧ Q x) hsp hsaved hkept hst))
  · xend
    refine Or.inl ⟨rfl, ⟨congrArg (· + 8#64) hsp', hdf, hsaved, ?_⟩, hkept, .inr ⟨rfl, rfl⟩⟩
    apply sysv_ret_mem (by omega)
    refine SepProp.Satisfies.mono ?_ hm
    rw [← hsp']
    refine SepProp.sepConj_mono (pointsTo64_memRegion _ _) ?_
    rw [memRegion_zero, emp_sepConj]
    refine SepProp.sepConj_mono_left ?_
    refine SepProp.entails_trans (Q := LpCells x x.aws t.regs.rsp.toBitVec) (by simp only [LpCells]; rw [← hsp', ← e14, ← e15]; exact SepProp.entails_refl _) ?_
    exact X86WP.Heap.Entails.sepExists_right x.aws (SepProp.pure_intro (show x.aws.length = aWords ∧ MemoOK (LpP ans) lpKind x.gen x.aws ∧ StampsLe x.gen x.aws ∧
      ∀ k, k < 16 → k ≠ lpKind → LiveFrom k x.gen x.aws x.gen x.aws from ⟨hal', hmo, hstp, fun k _ _ => LiveFrom.refl k x.gen x.aws⟩))

theorem lp_go_set_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.LpCode.codeWalk k)
    (ans : Handle → Option Bool) (Q : LArgs → Prop)
    (ht1 : (t1Q ans Q).Meets 0 (Kraken.Labels.label! "lp_go__t1"))
    (hc3 : (c3Q ans Q).Meets 0 (Kraken.Labels.label! "lp_go__c3")) :
    (lpGoSetQ ans Q).Meets 0 (Kraken.Labels.label! "lp_go_set") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts ans Q x R ra t).runs_label (fun | .entry => r_set hk ans Q ht1 hc3 x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.F2.Prove.F9.Lp
