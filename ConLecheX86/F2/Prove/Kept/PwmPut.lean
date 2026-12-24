import ConLecheX86.F2.Prove.Kept.PwmPutProbe
import ConLecheX86.F2.Prove.Kept.PutLemmas
import ConLecheX86.F2.Prove.Kept.SideViewPut

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept (SX sidePut sideWord nres guard_eq)

namespace ConLecheX86.F2.Prove.Kept.PwmPut

/-- `pwm_put:` (7 instructions): the key's `F_NRES` bit, the home slot's byte offset and the slots' base. -/
def b0 : Program := ⸨prog|
pwm_put:
  testl $1024, 0(%r15,%rdi,4)
  jne pwm_put__done
  movabsq $11400714819323198485, %rcx
  imulq %rdi, %rcx
  shrq $40, %rcx
  andq $-8, %rcx
  movq 1576(%r14), %r8⸩

def code : Program := b0 ++ b2 ++ b3 ++ b4 ++ b5

theorem code_eq : code = b0 ++ pcode := by simp only [code, pcode, List.append_assoc]

/-- The contract's ghost: the arena units, the key, the value, PWM's image. -/
structure Args where
  us : List (BitVec 32)
  h : Nat
  v : Nat
  m : SideImg

/-- PWM's image after the call: unchanged when the key's `F_NRES` bit is set, else the put. -/
def mAfter (x : Args) : SideImg := if nres x.us x.h then x.m else sidePut x.m x.h x.v

open ConLecheX86.F2.Prove.Kept.SideViewPut (slot_set occ_fill_new occ_fill_hit word_ne word_key) in
/-- **A put keeps PWM's facts**: the side table's facts, the capacity and the limit hold after `sidePut` of a key
`0 < h < 2 ^ 32` and a value `v < 2 ^ 32`. -/
theorem PwmOK.put {m : SideImg} (hok : PwmOK m) {h v : Nat} (h0 : h ≠ 0) (hh : h < 2 ^ 32) (hv : v < 2 ^ 32) :
    PwmOK (sidePut m h v) := by
  have ho := hok.side
  have hjn : (SX m).stop h < m.n := XImg.stop_lt (SX m) h
  have hjl : (SX m).stop h < m.slots.length := by rw [ho.len]; exact hjn
  have hw0 := word_ne h0 hh hv
  have hfill : ∀ c, c = ({ m with slots := m.slots.set ((SX m).stop h) (sideWord h v), count := c, bits := setBit m.bits h } : SideImg).occ →
      c ≤ m.limit →
      SideOK ({ m with slots := m.slots.set ((SX m).stop h) (sideWord h v), count := c, bits := setBit m.bits h } : SideImg) := by
    intro c hc hcl
    refine ⟨ho.lg_pos, ho.lg_le, ?_, hc, hcl, ho.limit_lt, ?_, ?_⟩
    · show (m.slots.set ((SX m).stop h) (sideWord h v)).length = m.n
      rw [List.length_set]; exact ho.len
    · intro i hi hsi
      show (({ m with slots := m.slots.set ((SX m).stop h) (sideWord h v), count := c, bits := setBit m.bits h } : SideImg).slot i).toNat %
        2 ^ 32 ≠ 0
      rw [slot_set m ((SX m).stop h) (sideWord h v) c i hjl] at hsi ⊢
      split
      · rw [word_key hh hv]; exact h0
      · rename_i hij
        simp only [hij, ↓reduceIte] at hsi
        exact ho.key_pos i hi hsi
    · show m.base.toNat + 8 * (m.slots.set ((SX m).stop h) (sideWord h v)).length < 2 ^ 64
      rw [List.length_set]; exact ho.wrap
  by_cases hz : m.slot ((SX m).stop h) = 0#64
  · by_cases hcl : m.count < m.limit
    · rw [SP.sidePut_new m hz hcl]
      have hocc := occ_fill_new m (m.count + 1) (setBit m.bits h) hjn hjl hz hw0
      exact ⟨hfill (m.count + 1) (by rw [hocc, ho.count]) (by omega), hok.lg, hok.limit, hok.sh⟩
    · rw [SP.sidePut_full m hz hcl]; exact hok
  · rw [SP.sidePut_hit m hz]
    have hocc := occ_fill_hit m m.count (setBit m.bits h) hjl hz hw0
    exact ⟨hfill m.count (by rw [hocc, ho.count]) ho.limit, hok.lg, hok.limit, hok.sh⟩

variable [XHost]

/-- **The contract of `pwm_put`** (reservation 0). -/
def pwmPutC : Contract Args where
  pre x t := X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.us ∗ PwmCells t.regs.r14.toBitVec x.m
  args x t := t.regs.rdi.toBitVec.toNat = x.h ∧ x.h < x.us.length ∧ x.us.length ≤ 2 ^ 32 ∧
    t.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.v ∧ PwmOK x.m
  post x t _ := X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.us ∗ PwmCells t.regs.r14.toBitVec (mAfter x)
  res _ t s := s.regs.rax = t.regs.rax
  acc x t := WrOK t.regs.r14.toBitVec 4096 ∧ RdOK t.regs.r15.toBitVec (4 * x.us.length) ∧
    WrOK x.m.base (8 * x.m.slots.length)

theorem pwmPutC_pre (x : Args) (t : MachineData) :
    pwmPutC.pre x t = (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.us ∗ PwmCells t.regs.r14.toBitVec x.m) := rfl

inductive Cut | entry

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pwm_put"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rax = t.regs.rax ∧ pwmPutC.args x s ∧ pwmPutC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (pwmPutC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

/-- A return: what the contract's outcome asks, from the memory after. -/
theorem pp_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hax : st.regs.rax = t.regs.rax)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.us ∗ PwmCells t.regs.r14.toBitVec (mAfter x)) ∗ R)) :
    pwmPutC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hax⟩
  apply sysv_ret_mem (by omega)
  simp only [pwmPutC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

/-- The exit to `pwm_put__probe` with the key's bit clear: the probe piece (`probe_runs`), then
the return. -/
theorem probe_exit {k : Nat} (hk : XInfixAt code k) {ι : Type} {C : Cuts ι} {n : Nat} {x : Args} {R : SepProp}
    {ra : Int64} {t s0 : MachineData} {m : DataMem}
    (hsp : s0.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s0) (hdf : s0.df = false)
    (hax : s0.regs.rax = t.regs.rax) (hok : PwmOK x.m)
    (hdi : s0.regs.rdi.toBitVec.toNat = x.h) (hh : x.h < 2 ^ 32) (hsi : s0.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.v)
    (hS : WrOK s0.regs.r14.toBitVec 4096) (hM : WrOK x.m.base (8 * x.m.slots.length))
    (hrs : RdOK s0.regs.rsp.toBitVec 8) (hn : nres x.us x.h = false)
    (hr8 : s0.regs.r8.toBitVec = x.m.base)
    (hrcx : s0.regs.rcx.toBitVec.toNat = 8 * (SX x.m).place x.h 0)
    (hm : m ⊨ (s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (PwmCells s0.regs.r14.toBitVec x.m ∗
      (X86WP.Heap.pointsToWords32 s0.regs.r15.toBitVec x.us ∗ R))) :
    Runs (Kraken.Labels.label! "pwm_put__probe") { s0 with dmem := m }
      (C.Tgt (pwmPutC.Outcome 0 x R ra t) n) := by
  have hk' : XInfixAt (b0 ++ pcode) k := code_eq ▸ hk
  refine runs_trans (probe_runs hk'.append_right hok hdi hh hsi hS hM hrs hr8 hrcx hm) (fun st hst => ?_)
  obtain ⟨hpc, hrsp, hsv, hdf', _, hax', hm'⟩ := hst
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv
  rw [hpc]
  refine Runs.done (Or.inl (pp_ret (by rw [hrsp, hsp]) (hdf'.trans hdf)
    ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13, g5.trans h14, g6.trans h15⟩ Kept.intro
    (hax'.trans hax) ?_))
  have em : mAfter x = sidePut x.m x.h x.v := by simp only [mAfter, hn, Bool.false_eq_true, ↓reduceIte]
  rw [em, ← hsp, ← h14, ← h15]
  refine SepProp.Satisfies.mono ?_ hm'
  exact X86WP.Heap.Entails.of_eq (by ac_rfl)

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (pwmPutC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hax, ⟨hdi, hlen, hcap, hsi, hok⟩, ⟨hS, hB, hM⟩, hrs⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hSr : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hS
  rw [pwmPutC_pre]
  simp only [PwmCells]
  rw [← h14, ← h15]
  have hh : x.h < 2 ^ 32 := by omega
  have hj : s.regs.rdi.toBitVec.toNat < x.us.length := by omega
  have hr0 := rcx0 x.m hok.sh hdi hok.lg
  xrun hk stops ["pwm_put__probe"]
  ·
    have hg : x.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32 = 0#32 := by assumption
    rw [hdi] at hg
    have hn : nres x.us x.h = false := by
      have := guard_eq x.us x.h; rw [hg] at this; simpa using this
    refine exit_runs (fun m hm => ?_)
    refine probe_exit hk hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hdf hax hok hdi hh hsi hS hM hrs hn rfl hr0 ?_
    simp only [PwmCells]
    xsep hm
  ·
    have hg : (x.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32 == 0#32) = false := by assumption
    rw [hdi] at hg
    have hn : nres x.us x.h = true := by
      have := guard_eq x.us x.h; rw [hg] at this; simpa using this
    xend
    refine pp_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      hax ?_
    have em : mAfter x = x.m := by simp only [mAfter, hn, ↓reduceIte]
    rw [em, ← hsp, ← h14, ← h15]
    simp only [PwmCells]
    xsep hm

theorem pwmPut_meets_code {k : Nat} (hk : XInfixAt code k) :
    pwmPutC.Meets 0 (Kraken.Labels.label! "pwm_put") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

end ConLecheX86.F2.Prove.Kept.PwmPut
