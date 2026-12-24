import ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.Child
import ConLecheX86.Hand.Prove.Lpu.SubsetC
import ConLecheX86.Hand.Prove.Lpu.TopSpec

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Hand.Lp (UsedSpec LpInvU DictOK Claim)
open ConLecheX86.Hand.Prove.Lpu (UArgs UCells RCells tOff tOff8 tWords uidx uslot)
open ConLecheX86.F2.Prove.Kept.Fresh (RArgs rwCells RwRes FreshW NameOK)
open ConLecheX86.F2.Prove.Kept.Fresh.E (Kid any_front SetRuns wpS_call_runs)
open ConLecheX86.Prove.Kept.Fresh (nodes_of_viewE viewE_of_decodeE)
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F9.Lp (PsOK names)

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesConsts

variable [XHost]

/-- **Where a call of the walk stops** whose `r13` is its own stack pointer. -/
def TOut (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  (st.pc = ra ∧ st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧ Kraken.X64.SysV.SavedRegs t st.data ∧ st.data.df = false ∧
      ∃ v, Good x v ∧ st.data.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ (NCells t.regs.r15.toBitVec t.regs.r14.toBitVec x v t.regs.rsp.toBitVec ∗ R) ∧
        ((RwRes x.r true v.vis ∧ Claim v.D (x.U x.r.h) st.data.regs.rax.toBitVec) ∨ (RwRes x.r false v.vis ∧ st.data.regs.rax.toBitVec = 0#64))) ∨
  (GiveUpAt t.noMem st.pc st.data.noMem ∧ st.pc = Kraken.Labels.label! "cl_exhausted" ∧ st.data.dmem ⊨ anyHeap ∗ R)

inductive MCut
  | no (v : NSt)
  | miss (v : NSt)

/-- The two places where a run stands when a constant is missing. -/
def mcuts (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts MCut where
  lab
    | .no .. => "res_walk_set__no" | .miss .. => "names_consts_go__missing"
  pre
    | .no v => fun s => s.regs.rdx.toBitVec = t.regs.rsp.toBitVec ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ StackArea x.r.lo t.regs.rsp.toBitVec ∧ RwRes x.r false v.vis ∧ Good x v
    | .miss v => fun s => s.regs.r13.toBitVec = t.regs.rsp.toBitVec ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ StackArea x.r.lo t.regs.rsp.toBitVec ∧ RwRes x.r false v.vis ∧ Good x v
  mem
    | .no v | .miss v => fun _ => Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (NCells t.regs.r15.toBitVec t.regs.r14.toBitVec x v t.regs.rsp.toBitVec ∗ R))
  meas _ := fun _ => 0

/-- The way out with the answer 0. -/
theorem tout_no {x : NArgs} {R : SepProp} {ra : Int64} {t s' : MachineData} {v : NSt} (h1 : s'.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (h2 : Kraken.X64.SysV.SavedRegs t s') (h3 : s'.df = false)
    (h4 : s'.regs.rax.toBitVec = 0#64) (h5 : RwRes x.r false v.vis) (h6 : Good x v)
    (hm : s'.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (NCells t.regs.r15.toBitVec t.regs.r14.toBitVec x v t.regs.rsp.toBitVec ∗ R)) : TOut x R ra t ⟨s', ra⟩ :=
  .inl ⟨rfl, h1, h2, h3, v, h6, Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) hm, .inr ⟨h5, h4⟩⟩

theorem m_no {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Kept.Fresh.E.code k) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (v : NSt) : (mcuts x R ra t).Region (TOut x R ra t) (.no v) := by
  xenter hk
  obtain ⟨hdx, hsv, hdf, hstk, hres, hG⟩ := hpre
  have hR : RdOK s.regs.rdx.toBitVec 8 := by
    rw [hdx]
    have := hstk.guard (slack := 0) (by have := hstk.1; lia)
    simpa using this.1
  show wpS _ _ _ _ (Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (NCells t.regs.r15.toBitVec t.regs.r14.toBitVec x v t.regs.rsp.toBitVec ∗ R)))
  rw [← hdx]
  xrun hk
  xend
  refine tout_no (v := v) (by show s.regs.rdx.toBitVec + 8#64 = _; rw [hdx]) hsv hdf rfl hres hG ?_
  rw [← hdx]; exact hm

theorem m_miss {k : Nat} (hk : XInfixAt goCode k) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (v : NSt) : (mcuts x R ra t).Region (TOut x R ra t) (.miss v) := by
  xenter hk
  obtain ⟨hdx, hsv, hdf, hstk, hres, hG⟩ := hpre
  have hR : RdOK s.regs.r13.toBitVec 8 := by
    rw [hdx]
    have := hstk.guard (slack := 0) (by have := hstk.1; lia)
    simpa using this.1
  show wpS _ _ _ _ (Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (NCells t.regs.r15.toBitVec t.regs.r14.toBitVec x v t.regs.rsp.toBitVec ∗ R)))
  rw [← hdx]
  xrun hk
  xend
  refine tout_no (v := v) (by show s.regs.r13.toBitVec + 8#64 = _; rw [hdx]) hsv hdf rfl hres hG ?_
  rw [← hdx]; exact hm

/-- **A call of the walk with its own stack pointer in `r13` comes back.** -/
theorem child_out {k k' kw : Nat} (hk : XInfixAt goCode k) (hk' : XInfixAt childCode k') (hkw : XInfixAt ConLecheX86.F2.Prove.Kept.Fresh.E.code kw) (hc : Callees) {x : NArgs} {R : SepProp} {ra : Int64}
    {t : MachineData} (hp : NPre x R ra t) (h13 : t.regs.r13.toBitVec = t.regs.rsp.toBitVec) : Runs (Kraken.Labels.label! "names_consts_child") t (TOut x R ra t) := by
  refine eventually_trans _ _ _ _ (child_runs hk hk' hc hp) fun st h => ?_
  have hreg : ∀ i : MCut, (mcuts x R ra t).Region (TOut x R ra t) i := fun i =>
    match i with
    | .no v => m_no hkw x R ra t v
    | .miss v => m_miss hk x R ra t v
  obtain ⟨s, a⟩ := st
  rcases h with ⟨h1, h2, h3, h4, v, h5, h6, h7, h8⟩ | ⟨h1, h2, h3, v, h4, h5, h6⟩ | h
  · exact Runs.done (.inl ⟨h1, h2, h3, h4, v, h7, h8, .inl ⟨h6, h5⟩⟩)
  · rcases h1 with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · cases g1
      exact (mcuts x R ra t).runs_label hreg (.no v) rfl ⟨by rw [← h13]; exact g2, h2, h3, hp.area, h4, h5⟩ h6
    · cases g1
      exact (mcuts x R ra t).runs_label hreg (.miss v) rfl ⟨by rw [← h13]; exact g2, h2, h3, hp.area, h4, h5⟩ h6
  · exact Runs.done (.inr h)

/-- **The call of the walk**: `r13` holds what will be its stack pointer. -/
theorem wpS_nchild {k k' kw : Nat} (hk : XInfixAt goCode k) (hk' : XInfixAt childCode k') (hkw : XInfixAt ConLecheX86.F2.Prove.Kept.Fresh.E.code kw) (hcs : Callees) {aw : Width} {tgt : RelRegOrMem}
    {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {x : NArgs} (hc : AtWalk x x.st0 x.r.h s)
    (h13 : s.regs.r13.toBitVec = s.regs.rsp.toBitVec - 8#64) (hdc : (x.r.st.decodeE x.r.h).isSome = true)
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "names_consts_child").toBitVec)
    (hmem : P ⊢ NCells s.regs.r15.toBitVec s.regs.r14.toBitVec x x.st0 s.regs.rsp.toBitVec ∗ F)
    (hret : ∀ (s' : MachineData) (v' : NSt), Good x v' → ((RwRes x.r true v'.vis ∧ Claim v'.D (x.U x.r.h) s'.regs.rax.toBitVec) ∨ (RwRes x.r false v'.vis ∧ s'.regs.rax.toBitVec = 0#64)) →
      wpS rest Q E (afterCall s s') (Satisfies (NCells s.regs.r15.toBitVec s.regs.r14.toBitVec x v' s.regs.rsp.toBitVec ∗ F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), GiveUpAt (callEntry s ra).noMem a' s'.noMem → a' = Kraken.Labels.label! "cl_exhausted" → (s'.dmem ⊨ anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  have hroom := hc.deep
  have hsub := sub8_toNat (p := s.regs.rsp.toBitVec) (lo := x.r.lo.toNat) (by lia)
  have hback0 : ∀ v' : NSt, memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (NCells s.regs.r15.toBitVec s.regs.r14.toBitVec x v' (s.regs.rsp.toBitVec - 8#64) ∗ F) ⊢
      NCells s.regs.r15.toBitVec s.regs.r14.toBitVec x v' s.regs.rsp.toBitVec ∗ F := by
    intro v'
    rw [ncells_push (x := x) (v := v') (p := s.regs.rsp.toBitVec) (by lia), sepConj_assoc]
    exact entails_refl _
  refine wpS_call_runs (a := (Kraken.Labels.label! "names_consts_child").toBitVec) (T := fun ra st => ∃ m, TOut x F ra (callEntry { s with dmem := m } ra) st) htgt ?_ hc.wr ?_ ?_
  · intro m hm
    refine ⟨_, sat_split_region (F := NCells s.regs.r15.toBitVec s.regs.r14.toBitVec x x.st0 (s.regs.rsp.toBitVec - 8#64) ∗ F) (by decide) ?_⟩
    have h := Satisfies.mono hmem hm
    rw [ncells_push (x := x) (v := x.st0) (p := s.regs.rsp.toBitVec) (by lia), sepConj_assoc] at h
    exact h
  · intro m hm ra
    rw [Int64.ofBitVec_toBitVec]
    have hm0 : m ⊨ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 0) 0 ∗
        (NCells s.regs.r15.toBitVec s.regs.r14.toBitVec x x.st0 (s.regs.rsp.toBitVec - 8#64) ∗ F) := by
      rw [memRegion_zero, emp_sepConj]
      have h := Satisfies.mono hmem hm
      rw [ncells_push (x := x) (v := x.st0) (p := s.regs.rsp.toBitVec) (by lia), sepConj_assoc] at h
      exact h
    have hcall := callEntry_call (s := { s with dmem := m }) (ra := ra) (d := 0) (sysv_ret_mem (by decide) hm0) hc.al hc.df
    have hh := sysv_call_heap (by decide) hcall
    rw [memRegion_zero, emp_sepConj] at hh
    have e : (callEntry { s with dmem := m } ra).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := callEntry_rsp _ _
    refine Runs.mono (child_out hk hk' hkw hcs (t := callEntry { s with dmem := m } ra) ⟨hc.fix, hc.good, hc.rbx, hc.rdi, hdc, ?_, ?_, hcall.1, hc.df, ?_⟩ ?_) fun st h => ⟨m, h⟩
    · rw [e]; exact hc.area
    · rw [e, hsub]
      show x.r.lo.toNat + 48 ≤ _
      lia
    · rw [e] at hh ⊢
      exact hh
    · rw [e]; exact h13
  · intro ra st hst
    obtain ⟨m, hst⟩ := hst
    have e : (callEntry { s with dmem := m } ra).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := callEntry_rsp _ _
    rcases hst with ⟨hpc, hsp, ⟨hbx, hbp, h12, h13', h14, h15⟩, hdf', v', h1, h3, h2⟩ | ⟨hg, hpc, hany⟩
    · refine .inl ⟨hpc, ?_⟩
      have hsp' : st.data.regs.rsp = s.regs.rsp := by
        apply UInt64.toBitVec_inj.mp
        rw [hsp, e]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have hst' : { afterCall s st.data with dmem := st.data.dmem } = st.data := by
        obtain ⟨⟨regs, zmms, status, df, dmem⟩, pc⟩ := st
        cases regs
        simp only [callEntry, Reg64s.set64] at hbx hbp h12 h13' h14 h15 hdf' hsp'
        simp only [afterCall, hbx, hbp, h12, h13', h14, h15, hdf', hsp']
      rw [e] at h3
      have h := hret st.data v' h1 h2 st.data.dmem (Satisfies.mono (hback0 v') h3)
      rwa [hst'] at h
    · exact .inr (hend ra st.pc st.data hg hpc hany)

/-! ## The routine -/

/-- The ghost of a call: the walk's, the list of names, the word that says whether an overlay is open. -/
structure TArgs where
  a : NArgs
  pv : List (BitVec 32)
  ovl : BitVec 64

/-- **What the answer `b` says** where the walk's cells are at the state `v`. -/
structure NTop (x : TArgs) (b : Bool) (v : NSt) : Prop where
  good : Good x.a v
  yes : b = true → RwRes x.a.r true v.vis ∧ x.ovl = 0#64 ∧ ∃ N, x.a.U x.a.r.h = some N ∧ ∀ n ∈ N, n ∈ names x.pv
  no : b = false → v = x.a.st0 ∨ (x.ovl = 0#64 ∧ ∃ r, RwRes x.a.r r v.vis)

/-- The cells of a call. -/
def TCells (B S L : BitVec 64) (x : TArgs) (v : NSt) (p : BitVec 64) : SepProp :=
  NCells B S x.a v p ∗ (((S + 536#64) ↦₆₄ x.ovl) ∗ pointsToWords32RO L x.pv)

/-- **The contract of `names_consts`** over the walk's cells. -/
def namesConstsC : Contract TArgs where
  pre x t := TCells t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rdi.toBitVec x x.a.st0 t.regs.rsp.toBitVec
  args x t := t.regs.rsi.toBitVec.toNat = x.a.r.h ∧ Fix x.a t.regs.r14.toBitVec t.regs.r15.toBitVec ∧ Good x.a x.a.st0 ∧ (x.a.r.st.decodeE x.a.r.h).isSome = true ∧ PsOK x.pv ∧
    x.a.R = t.regs.r14.toBitVec + ConLecheX86.Hand.Prove.Lpu.Top.rOff ∧ x.a.r.lo.toNat + 80 ≤ t.regs.rsp.toBitVec.toNat
  post x t s := ∃∗ b : Bool, ∃∗ v : NSt, ⌜NTop x b v ∧ s.regs.rax.toBitVec.toNat = b.toNat⌝ ∗ TCells t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rdi.toBitVec x v t.regs.rsp.toBitVec
  ends _ t a s := GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted"
  acc x t := StackArea x.a.r.lo t.regs.rsp.toBitVec ∧ RdOK t.regs.rdi.toBitVec (4 * x.pv.length)

inductive TCut
  | entry

def tcuts (x : TArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts TCut where
  lab _ := "names_consts"
  pre _ := fun s => s.regs = t.regs ∧ s.df = false ∧ namesConstsC.args x t ∧ namesConstsC.acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8
  mem _ := fun _ => Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (TCells t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rdi.toBitVec x x.a.st0 t.regs.rsp.toBitVec ∗ R))
  meas _ := fun _ => 0

/-- **A return of `names_consts`.** -/
theorem nc_ret {x : TArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {b : Bool} {v : NSt} (h1 : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (h2 : s.df = false)
    (h3 : Kraken.X64.SysV.SavedRegs t s) (h4 : NTop x b v) (h5 : s.regs.rax.toBitVec.toNat = b.toNat)
    (hm : s.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ (TCells t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rdi.toBitVec x v t.regs.rsp.toBitVec ∗ R)) :
    namesConstsC.Outcome 0 x R ra t ⟨s, ra⟩ := by
  refine .inl ⟨rfl, ⟨h1, h2, h3, ?_⟩, Kept.intro, trivial⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left ?_)) hm
  exact fun h hp => ⟨b, v, (pure_intro ⟨h4, h5⟩) h hp⟩

omit [XHost] in
/-- Both bits are set. -/
theorem two_bits {w : BitVec 32} (h : w &&& 1536#32 = 1536#32) : (w &&& 512#32 == 0#32) = false ∧ (w &&& 1024#32 == 0#32) = false := by
  constructor
  · rw [beq_eq_false_iff_ne]
    intro h0
    have : (w &&& 1536#32) &&& 512#32 = 1536#32 &&& 512#32 := by rw [h]
    rw [BitVec.and_assoc, show (1536#32 &&& 512#32 : BitVec 32) = 512#32 by decide, h0] at this
    exact absurd this (by decide)
  · rw [beq_eq_false_iff_ne]
    intro h0
    have : (w &&& 1536#32) &&& 1024#32 = 1536#32 &&& 1024#32 := by rw [h]
    rw [BitVec.and_assoc, show (1536#32 &&& 1024#32 : BitVec 32) = 1024#32 by decide, h0] at this
    exact absurd this (by decide)

/-- **The call of `lpu_subset`** at a state whose registers hold its arguments. -/
theorem wpS_nsubset (hsub : ConLecheX86.Hand.Prove.Lpu.Sub.lpuSubsetC.Meets 0 (Kraken.Labels.label! "lpu_subset")) {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {Rg : BitVec 64} {D : List Nat} {dw : List (BitVec 32)} {pv : List (BitVec 32)}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "lpu_subset").toBitVec)
    (hbx : s.regs.rbx.toBitVec = Rg) (hD : ConLecheX86.Hand.Prove.Lpu.Sub.DictAt D dw) (hps : PsOK pv) (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hr1 : RdOK Rg 260) (hr2 : RdOK s.regs.rdi.toBitVec (4 * pv.length)) (hstk : StackAt 0 (s.regs.rsp.toBitVec - 8#64))
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (((X86WP.Heap.pointsToWords32 Rg dw) ∗ ((Rg + 256#64) ↦₃₂ BitVec.ofNat 32 D.length)) ∗ pointsToWords32RO s.regs.rdi.toBitVec pv) ∗ F)
    (hret : ∀ (s' : MachineData) (b : Bool), (b = true ↔ ConLecheX86.Hand.Prove.Lpu.Sub.MaskIn D (names pv) s.regs.rsi.toBitVec) → s'.regs.rax.toBitVec.toNat = b.toNat →
      wpS rest Q E (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        (((X86WP.Heap.pointsToWords32 Rg dw) ∗ ((Rg + 256#64) ↦₃₂ BitVec.ofNat 32 D.length)) ∗ pointsToWords32RO s.regs.rdi.toBitVec pv) ∗ F))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  refine wpS_callR' htgt hsub (x := ⟨Rg, dw, D, pv, s.regs.rsi.toBitVec⟩) (D := 8) (F := F) (by decide) (by decide) hmem hal hdf ⟨hbx, rfl, hD, hps⟩ ?_ (fun _ _ _ h => h.elim) ⟨hr1, hr2⟩ hstk
  intro s' hres
  obtain ⟨⟨b, hb, hrax⟩, -⟩ := hres
  exact hret s' b hb hrax

set_option maxHeartbeats 2000000 in
theorem t_entry {kt k k' kw : Nat} (hkt : XInfixAt topCode kt) (hk : XInfixAt goCode k) (hk' : XInfixAt childCode k') (hkw : XInfixAt ConLecheX86.F2.Prove.Kept.Fresh.E.code kw) (hcs : Callees)
    (hsub : ConLecheX86.Hand.Prove.Lpu.Sub.lpuSubsetC.Meets 0 (Kraken.Labels.label! "lpu_subset")) (x : TArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (tcuts x R ra t).Region (namesConstsC.Outcome 0 x R ra t) .entry := by
  xenter hkt
  obtain ⟨hr, hdf, ⟨hsi, hfix, hG, hdc, hps, hR, hroom⟩, ⟨harea, hrP⟩, hal⟩ := hpre
  have hrs : s.regs.rsp = t.regs.rsp := by rw [hr]
  obtain ⟨w, hw⟩ := viewE_of_decodeE hdc
  obtain ⟨hr1, hr2⟩ := unit_room hfix.wf hG.ar hw
  have hrB : RdOK s.regs.r15.toBitVec (4 * x.a.r.us.length) := by rw [hr]; exact hfix.wrB
  have hrS : RdOK s.regs.r14.toBitVec 4096 := by rw [hr]; exact hfix.rdS
  have hl32 : x.a.r.us.length ≤ 2 ^ 32 := by have h1 : x.a.r.us.length = x.a.r.st.cap := hG.ar.len; have := hfix.wf.cap_le; lia
  have hdi : s.regs.rsi.toBitVec.toNat = x.a.r.h := by rw [hr]; exact hsi
  have hlp := kid_lp hG hdc
  have hrb := kid_res hG hdc
  rw [← hdi] at hlp hrb
  simp only [NArgs.st0] at hlp hrb
  try simp only [Handle] at hr1 hr2 hdi
  have hix : s.regs.rsi.toBitVec.toNat < x.a.r.us.length := by lia
  have hsi32 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) = s.regs.rsi.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    lia
  have hl := s.regs.rsp.toBitVec.isLt
  have hwS : ∀ k : Nat, k ≤ 64 → WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 k) 8 := by
    intro k hk
    rw [← hrs] at harea hroom
    refine (harea.guard (slack := 64) (by lia)).2.within ?_
    rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 k - (s.regs.rsp.toBitVec - BitVec.ofNat 64 64) = BitVec.ofNat 64 (64 - k) by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia, BitVec.toNat_ofNat]
    lia
  have hW8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwS 8 (by lia)
  have hW16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hwS 16 (by lia)
  have h24x : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := hwS 24 (by lia)
  have hR0 : RdOK s.regs.rsp.toBitVec 8 := by have := hwS 0 (by lia); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at this; exact RdOK.of_wr this
  have hR8 := RdOK.of_wr hW8
  have hR16 := RdOK.of_wr hW16
  have hR24 := RdOK.of_wr h24x
  show wpS _ _ _ _ (Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (TCells t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rdi.toBitVec x x.a.st0 t.regs.rsp.toBitVec ∗ R)))
  unfold TCells NCells rwCells
  rw [← hr]
  simp only [NArgs.st0]
  xstep 2
  rw [hsi32]
  have hsvt : Kraken.X64.SysV.SavedRegs t s := ⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr]⟩
  have hnothing : NTop x false x.a.st0 := ⟨hG, fun h => (by cases h), fun _ => .inl rfl⟩
  have hsplit : memRegion x.a.r.lo (s.regs.rsp.toBitVec.toNat - x.a.r.lo.toNat) = memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
      (memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ memRegion x.a.r.lo ((s.regs.rsp.toBitVec - 24#64).toNat - x.a.r.lo.toNat))) := by
    rw [← hrs] at hroom
    have h8 := sub8_toNat (p := s.regs.rsp.toBitVec) (lo := x.a.r.lo.toNat) (by lia)
    rw [area8 (by lia), area16 (p := s.regs.rsp.toBitVec - 8#64) (by lia), show s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec - 8#64 - 16#64 = s.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  have hgR : s.regs.r14.toBitVec + 276824064#64 = x.a.R := by rw [hr, hR]
  xrun hkt
  ·
    obtain ⟨hb1, hb2⟩ := two_bits (by assumption)
    have hovl : x.ovl = 0#64 := by assumption
    have hl1 := bit_true hlp hb1
    have hnc := bit_false hrb hb2
    rw [hdi] at hnc
    rw [hsplit]
    xrun hkt
    have hN24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by rw [← hrs] at hroom; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have hN32 : (s.regs.rsp.toBitVec - 32#64).toNat = s.regs.rsp.toBitVec.toNat - 32 := by rw [← hrs] at hroom; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have harea32 : StackArea x.a.r.lo (s.regs.rsp.toBitVec - 32#64) := by
      have := harea.below (n := 32) (by lia)
      rw [hrs]; exact this
    have hwalk : ∀ s1 : MachineData, s1.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64 → s1.regs.r14 = s.regs.r14 → s1.regs.r15 = s.regs.r15 → s1.regs.rbx.toBitVec = x.a.R → s1.regs.rdi = s.regs.rsi →
        s1.df = false → AtWalk x.a x.a.st0 x.a.r.h s1 := by
      intro s1 g1 g2 g3 g4 g5 g6
      rw [← hrs] at hroom hal
      refine ⟨⟨by rw [g2, g3, hr]; exact hfix, hG, g4, by rw [g5]; exact hdi, ?_, by rw [g1, hN24]; lia, by rw [g1, hN24]; lia, g6⟩, by rw [g1, hN24]; lia⟩
      rw [g1, show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact harea32
    refine wpS_nchild hk hk' hkw hcs (x := x.a) (F := ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r13.toBitVec) ∗ (((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.r12.toBitVec) ∗
        (((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((s.regs.r14.toBitVec + 536#64) ↦₆₄ x.ovl) ∗ (pointsToWords32RO s.regs.rdi.toBitVec x.pv ∗ R))))))
      (hwalk _ rfl rfl rfl hgR rfl hdf) (by show s.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec - 24#64 - 8#64; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdc (by xtgt) ?_ ?_ ?_
    · unfold NCells rwCells
      simp only [NArgs.st0]
      xent
    · intro s1 v1 g1 hans
      unfold NCells rwCells
      have hback : ∀ (b : Bool) (s2 : MachineData), s2.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 → Kraken.X64.SysV.SavedRegs s s2 → s2.df = false → NTop x b v1 → s2.regs.rax.toBitVec.toNat = b.toNat →
          s2.dmem ⊨ ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r13.toBitVec) ∗ (((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.r12.toBitVec) ∗ (((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
            ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((s.regs.r14.toBitVec + 536#64) ↦₆₄ x.ovl) ∗ (pointsToWords32RO s.regs.rdi.toBitVec x.pv ∗ (R ∗ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec v1.us) ∗
              (((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.a.r.lim) ∗ (((s.regs.r14.toBitVec + 704#64) ↦₆₄ x.a.r.lit) ∗ (memRegion x.a.r.lo ((s.regs.rsp.toBitVec - 24#64).toNat - x.a.r.lo.toNat) ∗
                RCells x.a.R v1.D v1.dw v1.ws)))))))))) → namesConstsC.Outcome 0 x R ra t ⟨s2, ra⟩ := by
        intro b s2 g1 g2 g3 g4 g5 hm
        refine nc_ret (b := b) (v := v1) (by rw [g1, hrs]) g3 (by obtain ⟨a1, a2, a3, a4, a5, a6⟩ := g2; rw [hr] at a1 a2 a3 a4 a5 a6; exact ⟨a1, a2, a3, a4, a5, a6⟩) g4 g5 ?_
        unfold TCells NCells rwCells
        rw [← hr, hsplit]
        have e : ∀ {A A' B B' C C' D D' W : SepProp}, (A ⊢ A') → (B ⊢ B') → (C ⊢ C') → (D ⊢ D') → A ∗ (B ∗ (C ∗ (D ∗ W))) ⊢ A' ∗ (B' ∗ (C' ∗ (D' ∗ W))) := fun h1 h2 h3 h4 =>
          sepConj_mono h1 (sepConj_mono h2 (sepConj_mono h3 (sepConj_mono_left h4)))
        have hm2 := Satisfies.mono (e (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)) hm
        xsep hm2
      have hfin : ∀ r, RwRes x.a.r r v1.vis → NTop x false v1 := fun r h => ⟨g1, fun h => (by cases h), fun _ => .inr ⟨hovl, r, h⟩⟩
      xrun hkt
      ·
        rename_i hrax
        rw [Bool.or_eq_false_iff] at hrax
        obtain ⟨hmsb, hne⟩ := hrax
        obtain ⟨hres, hcl⟩ : RwRes x.a.r true v1.vis ∧ Claim v1.D (x.a.U x.a.r.h) s1.regs.rax.toBitVec := by
          rcases hans with h | ⟨-, h0⟩
          · exact h
          · exact absurd h0 (beq_eq_false_iff_ne.mp hne)
        obtain ⟨N, hN, hmN, hND⟩ := hcl (by rw [← BitVec.msb_eq_getMsbD_zero]; exact hmsb)
        have h32 : memRegion x.a.r.lo ((s.regs.rsp.toBitVec - 24#64).toNat - x.a.r.lo.toNat) = memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
            memRegion x.a.r.lo ((s.regs.rsp.toBitVec - 32#64).toNat - x.a.r.lo.toNat) := by
          rw [← hrs] at hroom
          rw [area8 (by lia), show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        have hget' : s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have hal24 : (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0 := by rw [← hrs] at hal hroom; rw [hN24]; lia
        have hstk32 : StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8#64) := by rw [hget']; exact harea32.guard (by rw [← hrs] at hroom; rw [hN32]; lia)
        have hrP' : RdOK s.regs.rdi.toBitVec (4 * x.pv.length) := by rw [hr]; exact hrP
        refine wpS_nsubset hsub (Rg := x.a.R) (D := v1.D) (dw := v1.dw) (pv := x.pv)
          (F := ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r13.toBitVec) ∗ (((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.r12.toBitVec) ∗ (((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
            ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((s.regs.r14.toBitVec + 536#64) ↦₆₄ x.ovl) ∗ (R ∗ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec v1.us) ∗
              (((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.a.r.lim) ∗ (((s.regs.r14.toBitVec + 704#64) ↦₆₄ x.a.r.lit) ∗ (memRegion x.a.r.lo ((s.regs.rsp.toBitVec - 32#64).toNat - x.a.r.lo.toNat) ∗
                ((x.a.R + tOff) ↦₆₄* v1.ws)))))))))))
          (by xtgt) hgR ⟨g1.inv.length_le, g1.inv.nodup, g1.dict⟩ hps hal24 rfl (RdOK.of_wr hfix.wrR) hrP' hstk32 ?_ ?_
        · rw [h32]
          unfold RCells
          simp only [hget']
          xent
        · intro s2 b hb hraxb
          have hb' : b = true ↔ ∀ n ∈ N, n ∈ names x.pv := hb.trans (ConLecheX86.Hand.Prove.Lpu.Sub.maskIn_iff_subset hmN hND)
          simp only [hget']
          xrun hkt
          xend
          refine hback b _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨g1, fun hbt => ⟨hres, hovl, N, hN, hb'.1 hbt⟩, fun _ => .inr ⟨hovl, true, hres⟩⟩ hraxb ?_
          rw [h32]
          unfold RCells
          xsep hm
      ·
        xend
        refine hback false _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ?_ rfl (by xsep hm)
        rcases hans with ⟨h, -⟩ | ⟨h, -⟩
        · exact hfin _ h
        · exact hfin _ h
    · intro ra' a' s' hg ha hm
      refine Runs.done (.inl (.inr ⟨⟨⟨hg.1, hg.2.1.trans hsvt.2.2.2.2.1, hg.2.2.1.trans hsvt.2.2.2.2.2, hg.2.2.2.1, ⟨rfl, rfl, rfl, rfl⟩⟩, ha⟩, any_front (any_front (any_front (any_front (any_front (any_front hm)))))⟩))
  · xend
    refine nc_ret (b := false) (v := x.a.st0) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hrs]) hdf hsvt hnothing rfl ?_
    unfold TCells NCells rwCells
    rw [← hr]
    simp only [NArgs.st0]
    refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
    xsep hm
  · xend
    refine nc_ret (b := false) (v := x.a.st0) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hrs]) hdf hsvt hnothing rfl ?_
    unfold TCells NCells rwCells
    rw [← hr]
    simp only [NArgs.st0]
    refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
    xsep hm

/-- **`names_consts` meets its contract**, over its code blocks and its callees. -/
theorem names_consts_meets_code {kt k k' kw : Nat} (hkt : XInfixAt topCode kt) (hk : XInfixAt goCode k) (hk' : XInfixAt childCode k') (hkw : XInfixAt ConLecheX86.F2.Prove.Kept.Fresh.E.code kw)
    (hcs : Callees) (hsub : ConLecheX86.Hand.Prove.Lpu.Sub.lpuSubsetC.Meets 0 (Kraken.Labels.label! "lpu_subset")) : namesConstsC.Meets 0 (Kraken.Labels.label! "names_consts") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  rw [memRegion_zero, emp_sepConj] at hmem
  exact (tcuts x R ra t).runs_label (fun i => by cases i; exact t_entry hkt hk hk' hkw hcs hsub x R ra t) .entry rfl ⟨rfl, hdf, hargs, hacc, hal⟩ hmem

end ConLecheX86.Hand.F2.Prove.Kept.NamesConsts
