import ConLecheX86.Hand.F2.Prove.Kept.ResMark.Arms

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.F2.Prove.Kept.Fresh

namespace ConLecheX86.Hand.F2.Prove.Kept.ResMark
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept ConLecheX86.Prove.Kept.Fresh

variable [XHost]

/-- **The entry.** -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (resMarkX.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hr, hdf, hargs, hacc⟩ := hpre
  obtain ⟨hdi, hwf, har, hname, hl0, hl1, hdec, hlim, hn⟩ := hargs
  obtain ⟨hwB, hrS, hstk, hkw⟩ := hacc
  simp only at hdi hn hwB hrS hstk hkw
  have hmk : Marks x x.vis x.us := ⟨har, FreshW.refl _ _⟩
  have hb := bit_of hmk hdec
  have hlen : x.us.length = x.st.cap := har.len
  have hcap := hwf.cap_le
  have hrm : x.h + 3 ≤ x.us.length := by
    obtain ⟨v, hv⟩ := viewE_of_decodeE hdec
    obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
    obtain ⟨hs1, hs2⟩ := hwf.span x.h ent hent
    have htop := hwf.top_le
    have hw3 : 3 ≤ ent.node.units := by
      unfold Node.units; split
      · omega
      · have := ConLecheX86.Prove.Store.two_le_words ent.node; omega
    simp only [Handle] at *
    omega
  have hB : RdOK s.regs.r15.toBitVec (4 * x.us.length) := by rw [hr]; exact hwB
  have hS : RdOK s.regs.r14.toBitVec 4096 := by rw [hr]; exact hrS
  have hdi' : s.regs.rdi.toBitVec.toNat = x.h := by rw [hr]; exact hdi
  try simp only [Handle] at hrm hdi'
  have hix : s.regs.rdi.toBitVec.toNat < x.us.length := by omega
  have hR : RdOK s.regs.rsp.toBitVec 8 := by
    rw [hr]
    have := hstk.guard (slack := 0) (by have := hstk.1; omega)
    simpa using this.1
  unfold rwCells
  rw [← hr]
  xstep 5
  ·
    xend
    exact m_end (by rw [hr]) (by rw [hr]) hdf ⟨rfl, rfl, rfl, rfl⟩ (by simp only [← sepConj_assoc] at hm; exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm)
  ·
    rename_i hz
    rw [hdi'] at hz
    have hin := hb.mp hz
    xrun hk
    xend
    refine m_ret true x.vis x.us (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hr]) hdf ⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr]⟩ ⟨rfl, rfl, rfl, rfl⟩
      ⟨crGo_vis hin, rfl, har, FreshW.refl _ _⟩ ?_
    unfold rwCells
    rw [← hr]
    xsep hm
  ·
    rename_i hlimf _ hz
    rw [hdi'] at hz
    have hnew := unmarked hb (beq_eq_false_iff_ne.mp hz)
    have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hlimf; exact hlimf
    have hst : Stat x t := ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hwB, hrS, hstk, hnew, hdi, hkw⟩
    have hlo : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
    have e8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      have := s.regs.rsp.toBitVec.isLt
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hW8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hst.wr (by omega) (by rw [← hr]; omega)
    rw [free_split hlo]
    xrun hk
    xcut (.node x.vis x.us [] (s.regs.rsp.toBitVec - 8#64) x.h)
    · refine ⟨⟨rfl, ?_, by omega, by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], hdf⟩, hst, hdi', Inv.start hnew (by rw [dec0]; exact hdec), hnew, .inl rfl, hmk⟩
      rw [← hr, List.length_nil]; omega
    · unfold WMem
      rw [← hr]
      show _ ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (_ ∗ (_ ∗ (_ ∗ (_ ∗ (emp ∗ (_ ∗ R))))))
      rw [emp_sepConj]
      xsep hm
    · show turns _ _ _ < turns _ _ _ + _; omega

/-- **`res_mark` meets its contract**, over its code blocks. -/
theorem res_mark_meets_code {k : Nat} (hk : XInfixAt code k) : resMarkX.Meets 0 (Kraken.Labels.label! "res_mark") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  rw [memRegion_zero, emp_sepConj] at hmem
  have hreg : ∀ i : Cut, (cuts x R ra t).Region (resMarkX.Outcome 0 x R ra t) i := fun i =>
    match i with
    | .entry => r_entry hk x R ra t
    | .node M us W p c => r_node hk x R ra t M us W p c
    | .kind M us W p c v => r_kind hk x R ra t M us W p c v
    | .arm .two M us W p c v => r_two hk x R ra t M us W p c v
    | .arm .const M us W p c v => r_const hk x R ra t M us W p c v
    | .arm .proj M us W p c v => r_proj hk x R ra t M us W p c v
    | .arm .lett M us W p c v => r_let hk x R ra t M us W p c v
    | .arm .nat M us W p c v => r_nat hk x R ra t M us W p c v
    | .arm .str M us W p c v => r_str hk x R ra t M us W p c v
    | .both M us W p k1 k2 => r_both hk x R ra t M us W p k1 k2
    | .second M us W p k1 k2 => r_second hk x R ra t M us W p k1 k2
    | .one M us W p k1 => r_one hk x R ra t M us W p k1
    | .pop M us W p => r_pop hk x R ra t M us W p
    | .no M us W p => r_no hk x R ra t M us W p
  exact (cuts x R ra t).runs_label hreg .entry rfl ⟨rfl, hdf, hargs, hacc⟩ hmem

end ConLecheX86.Hand.F2.Prove.Kept.ResMark
