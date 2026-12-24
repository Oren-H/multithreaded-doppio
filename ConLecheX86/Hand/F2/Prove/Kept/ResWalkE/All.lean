import ConLecheX86.Hand.F2.Prove.Kept.ResWalkE.Set
import ConLecheX86.Hand.F2.Prove.Kept.ResWalkE.Ends

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.Kept.Fresh.E
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept ConLecheX86.Prove.Kept.Fresh

variable [XHost]

/-- **Every run of `res_walk_set` ends in `SetOut`**, at every height. -/
theorem setRuns {k : Nat} (hk : XInfixAt code k) : ∀ n, SetRuns n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n hih =>
    intro x R ra t hp
    have hreg : ∀ i : Cut, (cuts n x R ra t).Region (SetOut x R ra t) i := fun i =>
      match i with
      | .set => r_set hk n x R ra t
      | .two f a => r_two hk n hih x R ra t f a
      | .lt ty w b => r_lt hk n hih x R ra t ty w b
      | .one c => r_one hk n hih x R ra t c
      | .proj sn i e => r_proj hk n x R ra t sn i e
      | .const c us => r_const hk n x R ra t c us
      | .nat w => r_nat hk n x R ra t w
      | .str w => r_str hk n x R ra t w
      | .leaf vis us => r_leaf hk n x R ra t vis us
      | .k1 f a vis us => r_k1 hk n hih x R ra t f a vis us
      | .l1 ty w b vis us => r_l1 hk n hih x R ra t ty w b vis us
      | .l2 ty w b vis0 vis us => r_l2 hk n hih x R ra t ty w b vis0 vis us
      | .mark vis us => r_mark hk n x R ra t vis us
      | .no vis us => r_no n x R ra t vis us
    exact (cuts n x R ra t).runs_label hreg .set rfl ⟨rfl, hp, hp.df⟩ hp.mem

/-! ## The first entry -/

inductive WCut
  | entry
  | set
  | no (vis : HSet) (us : List (BitVec 32))

/-- The registers that `res_walk` hands on. -/
structure WalkR (t s : MachineData) : Prop where
  rsp : s.regs.rsp = t.regs.rsp
  rbx : s.regs.rbx = t.regs.rbx
  rbp : s.regs.rbp = t.regs.rbp
  r12 : s.regs.r12 = t.regs.r12
  r13 : s.regs.r13 = t.regs.r13
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  rdi : s.regs.rdi = t.regs.rdi
  df : s.df = false
  rdx : s.regs.rdx = t.regs.rsp
  rax : s.regs.rax.toBitVec = 1#64

def wcuts (n : Nat) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts WCut where
  lab
    | .entry => "res_walk" | .set => "res_walk_set" | .no .. => "res_walk_set__no"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (resWalkXB n).args x t.noMem ∧ (resWalkXB n).acc x t.noMem
    | .set => fun s => WalkR t s ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (resWalkXB n).args x t.noMem ∧ (resWalkXB n).acc x t.noMem ∧ x.vis.contains x.h = false
    | .no vis us => fun s => Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ s.regs.rdx = t.regs.rsp ∧ (resWalkXB n).acc x t.noMem ∧ RwRes x false vis ∧ Marks x vis us
  mem
    | .entry | .set => fun _ => Satisfies (OutMem x R ra t x.us)
    | .no _ us => fun _ => Satisfies (OutMem x R ra t us)
  meas
    | .entry => fun _ => 2
    | .set => fun _ => 1
    | .no .. => fun _ => 0

/-- **The node is not resolved**: the stack pointer of the first entry is taken back, and the walk answers 0. -/
theorem w_no {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (vis : HSet) (us : List (BitVec 32)) :
    (wcuts n x R ra t).Region ((resWalkXB n).Outcome 0 x R ra t) (.no vis us) := by
  xenter hk
  obtain ⟨hsv, hdf, hdx, ⟨-, -, hstk, -⟩, hres, hmk⟩ := hpre
  simp only [MachineData.noMem] at hstk
  have hR : RdOK s.regs.rdx.toBitVec 8 := by
    rw [hdx]
    have := hstk.guard (slack := 0) (by have := hstk.1; omega)
    simpa using this.1
  show wpS _ _ _ _ (Satisfies (OutMem x R ra t us))
  unfold OutMem
  rw [← hdx]
  xrun hk
  xend
  refine rw_ret false vis us ?_ hdf hsv ⟨rfl, rfl, rfl, rfl⟩ ⟨hres, rfl, hmk.1, hmk.2⟩ ?_
  · show s.regs.rdx.toBitVec + 8#64 = _
    rw [hdx]
  · rw [← hdx]; exact hm

/-- **The walk itself.** -/
theorem w_set {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (wcuts n x R ra t).Region ((resWalkXB n).Outcome 0 x R ra t) .set := by
  intro s hpre m hm
  obtain ⟨hw, hal, ⟨hdi, h2, h3, h4, h5, h6, h7, h8, hn⟩, ⟨hwB, hrS, hstk, hkw⟩, hnew⟩ := hpre
  simp only at hdi hn hwB hrS hstk
  have e : (OutMem x R ra t x.us) = (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (rwCells s.regs.r15.toBitVec s.regs.r14.toBitVec x x.us s.regs.rsp.toBitVec ∗ R) := by
    unfold OutMem; rw [hw.rsp, hw.r14, hw.r15]
  have hrun := setRuns hk n x R ra { s with dmem := m } ⟨⟨by show s.regs.rdi.toBitVec.toNat = _; rw [hw.rdi]; exact hdi, h2, h3, h4, h5, h6, h7, h8, by show s.regs.rsp.toBitVec.toNat < n; rw [hw.rsp]; exact hn⟩,
    hnew, ⟨by show RdOK s.regs.r15.toBitVec _; rw [hw.r15]; exact hwB, by show RdOK s.regs.r14.toBitVec _; rw [hw.r14]; exact hrS, by show StackArea _ s.regs.rsp.toBitVec; rw [hw.rsp]; exact hstk, by show ConLecheX86.Prove.Store.KeptWr s.regs.r15.toBitVec x.st; rw [hw.r15]; exact hkw⟩,
    by show s.regs.rsp.toBitVec.toNat % 16 = 8; rw [hw.rsp]; exact hal, hw.df, hw.rax, by rw [← e]; exact hm⟩
  have hgot : ∀ {b : Bool} {d : MachineData}, Got x b R ra { s with dmem := m } d → ∃ vis' us', RwRes x b vis' ∧ Marks x vis' us' ∧ d.dmem ⊨ OutMem x R ra t us' := by
    rintro b d ⟨vis', us', g1, g2, g3, g4⟩
    refine ⟨vis', us', g1, ⟨g2, g3⟩, ?_⟩
    unfold OutMem
    rw [← hw.rsp, ← hw.r14, ← hw.r15]
    exact g4
  have hsave : ∀ {d : MachineData}, Kraken.X64.SysV.SavedRegs { s with dmem := m } d → Kraken.X64.SysV.SavedRegs t d := by
    rintro d ⟨a1, a2, a3, a4, a5, a6⟩
    exact ⟨a1.trans hw.rbx, a2.trans hw.rbp, a3.trans hw.r12, a4.trans hw.r13, a5.trans hw.r14, a6.trans hw.r15⟩
  refine Runs.mono hrun fun st hst => ?_
  rcases hst with ⟨hpc, hsp, hsv, hdf, hdx, hax, hg⟩ | ⟨hpc, hsv, hdf, hdx, hg⟩ | ⟨hg, hpc, hany⟩
  · obtain ⟨vis', us', g1, g2, g3⟩ := hgot hg
    have h := rw_ret (n := n) (x := x) (R := R) (ra := ra) (t := t) (st := st.data) true vis' us' (hsp.trans (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hw.rsp])) hdf (hsave hsv) ⟨rfl, rfl, rfl, rfl⟩ ⟨g1, hax, g2.1, g2.2⟩ g3
    have e2 : st = ⟨st.data, ra⟩ := by cases st; cases hpc; rfl
    rw [e2]
    exact .inl h
  · obtain ⟨vis', us', g1, g2, g3⟩ := hgot hg
    exact .inr ⟨.no vis' us', hpc, ⟨⟨hsave hsv, hdf, hdx.trans hw.rdx, ⟨hwB, hrS, hstk, hkw⟩, g1, g2⟩, g3⟩, Nat.zero_lt_one⟩
  · have h := rw_end (n := n) (x := x) (R := R) (ra := ra) (t := t) (st := st.data) (a := st.pc) hg.1 hpc (hg.2.1.trans hw.r14) (hg.2.2.1.trans hw.r15) hg.2.2.2.1 ⟨rfl, rfl, rfl, rfl⟩ hany
    exact .inl h

set_option maxHeartbeats 1000000 in
/-- **The first entry**: the guard, and the node's own bit. -/
theorem w_entry {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (wcuts n x R ra t).Region ((resWalkXB n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hr, hdf, hal, hargs, hacc⟩ := hpre
  have hargs0 := hargs
  have hacc0 := hacc
  obtain ⟨hdi, hwf, har, hname, hl0, hl1, hdec, hlim, hn⟩ := hargs
  obtain ⟨hwB, hrS, hstk, -⟩ := hacc
  simp only [MachineData.noMem] at hdi hn hwB hrS hstk
  obtain ⟨v, hv⟩ := viewE_of_decodeE hdec
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  obtain ⟨hhdr, hfld⟩ := har.node x.h ent hent
  have hhdr' : HdrOK (hdrAt x.us s.regs.rdi.toBitVec.toNat) ent.node ent.hdr (x.vis.contains x.h) := by rw [hr, hdi]; exact hhdr
  obtain ⟨hs1, hs2⟩ := hwf.span x.h ent hent
  have hlen : x.us.length = x.st.cap := har.len
  have htop := hwf.top_le
  have hcap := hwf.cap_le
  have hw3 : 3 ≤ ent.node.units := by
    unfold Node.units; split
    · omega
    · have := ConLecheX86.Prove.Store.two_le_words ent.node; omega
  have hB : RdOK s.regs.r15.toBitVec (4 * x.us.length) := by rw [hr]; exact hwB
  have hS : RdOK s.regs.r14.toBitVec 4096 := by rw [hr]; exact hrS
  have hcap32 : x.us.length ≤ 2 ^ 32 := by omega
  have hdi' : s.regs.rdi.toBitVec.toNat = x.h := by rw [hr]; exact hdi
  have hR : RdOK s.regs.rsp.toBitVec 8 := by
    rw [hr]
    have := hstk.guard (slack := 0) (by have := hstk.1; omega)
    simpa using this.1
  try simp only [Handle] at hdi hdi' hs1 hs2
  have hix : s.regs.rdi.toBitVec.toNat < x.us.length := by omega
  show wpS _ _ _ _ (Satisfies (OutMem x R ra t x.us))
  unfold OutMem rwCells
  rw [← hr]
  xrun hk
  ·
    xend
    exact rw_end GiveUp.exhausted rfl (by rw [hr]) (by rw [hr]) hdf ⟨rfl, rfl, rfl, rfl⟩ (any_front (Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm))
  ·
    rename_i hbit
    have hnew : x.vis.contains x.h = false := by
      cases hc : x.vis.contains x.h
      · rfl
      · exact absurd ((nres_clear2 hhdr').mpr hc) (beq_eq_false_iff_ne.mp hbit)
    xcut (.set)
    · exact ⟨⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], hdf, by rw [hr], rfl⟩, hal, hargs0, hacc0, hnew⟩
    · unfold OutMem rwCells; rw [← hr]; xsep hm
  ·
    rename_i hbit
    have hin : x.vis.contains x.h = true := (nres_clear2 hhdr').mp hbit
    xend
    refine rw_ret true x.vis x.us (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hr]) hdf ⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr]⟩ ⟨rfl, rfl, rfl, rfl⟩
      ⟨crGo_vis hin, rfl, har, FreshW.refl _ _⟩ ?_
    unfold rwCells
    rw [← hr]
    xsep hm

/-- **`res_walk` meets its contract**, over its code blocks. -/
theorem resWalk_meets_code {k : Nat} (hk : XInfixAt code k) (n : Nat) : (resWalkXB n).Meets 0 (Kraken.Labels.label! "res_walk") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  rw [memRegion_zero, emp_sepConj] at hmem
  have hreg : ∀ i : WCut, (wcuts n x R ra t).Region ((resWalkXB n).Outcome 0 x R ra t) i := fun i =>
    match i with
    | .entry => w_entry hk n x R ra t
    | .set => w_set hk n x R ra t
    | .no vis us => w_no hk n x R ra t vis us
  exact (wcuts n x R ra t).runs_label hreg .entry rfl ⟨rfl, hdf, hal, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.Kept.Fresh.E
