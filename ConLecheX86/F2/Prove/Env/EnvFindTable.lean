import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.TableLemmas
import ConLecheX86Text.F2
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env.TblWord ConLecheX86.F2.Prove.Env.TblWord

namespace ConLecheX86.F2.Prove.Env.FindTable
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env

/-- `env_find_table:` (12 instructions). -/
def b0 : Program := ⸨prog|
env_find_table:
  movl 16(%r15,%rdi,4), %eax
  testl %eax, %eax
  je env_find_table__none
  movq 1248(%r14), %rcx
  leaq (%rcx,%rax,8), %rdx
  cmpb $4, 0(%rdx)
  jne env_find_table__none
  movl 40(%rdx), %eax
  testl %eax, %eax
  je env_find_table__none
  leaq (%rcx,%rax,8), %rax
  retq⸩

/-- `env_find_table__none:` (4 instructions). -/
def b1 : Program := ⸨prog|
env_find_table__none:
  xorl %eax, %eax
  xorl %edx, %edx
  xorl %ecx, %ecx
  retq⸩

def code : Program := b0 ++ b1

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.env_find_table := by rfl

inductive Cut | entry

variable [XHost]

theorem cpre (x : FindArgs) (t : MachineData) :
    envFindTableC.pre x t = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      EnvCells t.regs.r14.toBitVec x.e) := rfl

/-- The result `none`: all three registers 0. -/
theorem res_none {x : FindArgs} {t s : MachineData} (h : x.V.findTableV x.st x.n = none)
    (ha : s.regs.rax.toBitVec = 0#64) (hd : s.regs.rdx.toBitVec = 0#64) (hc : s.regs.rcx.toBitVec = 0#64) :
    envFindTableC.res x t s := by
  simp only [envFindTableC, h]; exact ⟨ha, hd, hc⟩

/-- The result `some`: where the table lies. -/
theorem res_some {x : FindArgs} {t s : MachineData} {tb : ProjTableH} (h : x.V.findTableV x.st x.n = some tb)
    (hT : TableAt x.e tb s.regs.rax.toBitVec s.regs.rdx.toBitVec s.regs.rcx.toBitVec)
    (hF : ∃ o c, s.regs.rdx.toBitVec = x.e.eb + BitVec.ofNat 64 (8 * o) ∧ CRecOK x.e.ews x.e.et o c ∧
      x.V.findV x.st x.n = some c) :
    envFindTableC.res x t s := by
  simp only [envFindTableC, h]; exact ⟨hT, hF⟩

/-- A return of `env_find_table`: the contract's outcome, from the result and the memory (unchanged). -/
theorem ft_ret {x : FindArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : envFindTableC.res x t.noMem st.noMem)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ EnvCells t.regs.r14.toBitVec x.e) ∗ R)) :
    envFindTableC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [envFindTableC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

def cuts (x : FindArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "env_find_table"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        envFindTableC.args x s ∧ envFindTableC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (envFindTableC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : FindArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (envFindTableC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hrep, ⟨v, hT⟩, hdi⟩, ⟨hacc, hwE⟩, hrS⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  obtain ⟨hwE0, hwE1, hwE2, hwE3⟩ := hwE
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hdi' : s.regs.rdi.toBitVec.toNat + 5 < x.img.us.length := by rw [hdi]; exact name_word_lt hok hT
  have hL : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  rw [cpre]
  simp only [StoreCells2, HotCellsApp2, HotCells, EnvCells]
  rw [← h14, ← h15]
  xrun hk
  ·
    have hnz : (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32 == 0#32) = false := by assumption
    rw [hdi] at hnz
    have hne : nw x.img.us x.n ≠ 0 := by rw [nw_eqU]; exact u32_neU hnz
    obtain ⟨kk, c, hc, hoff, hfind, -, htab⟩ := findTableV_of_nw hrep hT rfl hne
    have hcrec := hrep.crec kk c _ hc hoff
    have hetl := hrep.et_le
    have hcap := hrep.ews_cap
    have hb : nw x.img.us x.n + 6 ≤ x.e.ews.length := by have := hcrec.1; omega
    have ho32 := nw_ltU x.img.us x.n
    have hoN : (BitVec.ofNat 64 (nw x.img.us x.n)).toNat = nw x.img.us x.n := ofNat_toNat32 ho32
    rw [hdi, sw_nwU]
    xrun hk
    ·
      have hk4 : BitVec.setWidth 8 (x.e.ews.getD (BitVec.toNat (BitVec.ofNat 64 (nw x.img.us x.n) * 8#64) / 8)
          0#64) = 4#8 := by assumption
      have hc5 : (BitVec.setWidth 32 (x.e.ews.getD ((BitVec.ofNat 64 (nw x.img.us x.n) * 8#64 + 40#64).toNat / 8)
          0#64) == 0#32) = false := by assumption
      rw [idx_o ho32] at hk4
      rw [idx_o5 ho32] at hc5
      have hkind : kindOf x.e.ews (nw x.img.us x.n) = 4 := sw8_eq hk4
      have hc5' : c5Of x.e.ews (nw x.img.us x.n) ≠ 0 := sw32_ne hc5
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hkind, hc5'⟩)] at htab
      xend
      rw [hsp, h14, h15] at hm
      refine ft_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
        (res_some htab ?_ ?_) hm
      · show TableAt x.e _ (x.e.eb + BitVec.setWidth 64 (BitVec.setWidth 32
            (x.e.ews.getD ((BitVec.ofNat 64 (nw x.img.us x.n) * 8#64 + 40#64).toNat / 8) 0#64)) * 8#64)
          (x.e.eb + BitVec.ofNat 64 (nw x.img.us x.n) * 8#64) x.e.eb
        rw [idx_o5 ho32, sw_c5, mul8, mul8]
        exact tableAt_of_found hrep hc hoff hkind hc5'
      ·
        refine ⟨nw x.img.us x.n, c, ?_, hcrec, hfind⟩
        show x.e.eb + BitVec.ofNat 64 (nw x.img.us x.n) * 8#64 = _
        rw [mul8]
    ·
      have hk4 : (BitVec.setWidth 8 (x.e.ews.getD (BitVec.toNat (BitVec.ofNat 64 (nw x.img.us x.n) * 8#64) / 8)
          0#64) == 4#8) = false := by assumption
      rw [idx_o ho32] at hk4
      have hkind : kindOf x.e.ews (nw x.img.us x.n) ≠ 4 := sw8_ne hk4
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hkind h.1))] at htab
      xend
      rw [hsp, h14, h15] at hm
      exact ft_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
        (res_none htab rfl rfl rfl) hm
    ·
      have hc5 : BitVec.setWidth 32 (x.e.ews.getD ((BitVec.ofNat 64 (nw x.img.us x.n) * 8#64 + 40#64).toNat / 8)
          0#64) = 0#32 := by assumption
      rw [idx_o5 ho32] at hc5
      have hc5' : c5Of x.e.ews (nw x.img.us x.n) = 0 := sw32_eq hc5
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h.2 hc5'))] at htab
      xend
      rw [hsp, h14, h15] at hm
      exact ft_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
        (res_none htab rfl rfl rfl) hm
  ·
    have hz : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32 = 0#32 := by assumption
    rw [hdi] at hz
    have h0 : nw x.img.us x.n = 0 := by rw [nw_eqU]; exact u32_eqU hz
    xend
    rw [hsp, h14, h15] at hm
    exact ft_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      (res_none (findTableV_of_nw_zero hrep h0) rfl rfl rfl) hm

/-- **`env_find_table` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem findTable_meets_code {k : Nat} (hk : XInfixAt code k) :
    envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

theorem env_find_table_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_find_table k) :
    envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table") :=
  findTable_meets_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Env.FindTable
