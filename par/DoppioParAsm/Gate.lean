import ConLecheX86.F2.Prove.F9.Sg.DeclGate
import DoppioParAsm.Counter

/-!
# `rg_decl_gate` with the counter

`rg_decl_gate` is the release's `decl_gate` with the names of the worker's copy. Its callee `rg_decl_kind` is new, and the
release proves `decl_gate` for the check by kind of its own model only. Here is that proof
(`ConLecheX86/F2/Prove/F9/Sg/DeclGate.lean`) once more, for the interface with the counter: the cell of the counter lies in
the frame of every call but the one of `rg_decl_kind`, which counts it down. Nothing is asked of the recording function
`rec`.
-/

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclRd DeclCells RecAt)
open ConLecheX86.Prove.F9.Decl (KArgs RecArgs Cells StackCells AccD room gateC kindC Gated DeclShape giveUpAt_of any_absorb
  any_frame)
open ConLecheX86.Prove.F9.ArmX (withTbl gateXC kindXC)
open ConLecheX86.Prove.F9.PinsC (NatOpTblCells TblAcc)
open ConLecheX86.Prove.F9.Pin (gH)
open ConLecheX86.Model.StrGate
open ConLecheX86.F2.Prove.F9 ConLecheX86.F2.Prove.F9.Sg ConLecheX86.F2.Prove.F9.Sg.DeclGate
open ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

namespace Doppio.Par

namespace GateR

/-! ## The code: the release's `decl_gate` with the names of the worker's copy -/

def b0 : Program := ⸨prog|
rg_decl_gate:
  pushq %rbx
  movq %rdi, %rbx
  movl %edi, %edi
  callq decl_stores_string
  testl %eax, %eax
  jne rg_decl_gate__str
  movq %rbx, %rdi
  popq %rbx
  jmp rg_decl_kind⸩

def b1 : Program := ⸨prog|
rg_decl_gate__str:
  callq str_cert_pin
  movq %rbx, %rdi
  callq rg_decl_kind
  callq str_table_ok
  testl %eax, %eax
  je cl_decline
  testb $4, 704(%r14)
  je cl_decline
  movl 8256(%r14), %edi
  callq env_find
  testq %rax, %rax
  je cl_decline
  movl 8592(%r14), %edi
  callq env_find
  testq %rax, %rax
  je cl_decline
  popq %rbx
  retq⸩

/-- The function's directives. -/
def code : Program := b0 ++ b1

end GateR

noncomputable section

variable [XHost] {A : ArmsIR} {rec : DeclH → AM A.C Unit} {hb : BasisStable A.toIface rec}

/-- The cells with the counter, in the words of the arms' view. -/
theorem acells_cnt (S B : BitVec 64) (d : DeclImg) (s : DS A.C × BitVec 64) (g : A.G) :
    Cells (cntI A.toIface rec hb) S B d s g = ACellsR A S B d s.1 g ∗ CntCell S s.2 :=
  cells_cnt A.toIface rec hb S B d s g

/-- The memory at the entry of `rg_decl_kind`. -/
theorem kindCnt_pre (x : KArgs (cntI A.toIface rec hb)) (t : MachineData) :
    (kindXC (cntI A.toIface rec hb) none).pre x t =
      (((ACellsR A x.S x.B x.d x.σ.1 x.g ∗ CntCell x.S x.σ.2) ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ NatOpTblCells) := by
  show ((Cells (cntI A.toIface rec hb) x.S x.B x.d x.σ x.g ∗ _) ∗ _) = _
  rw [acells_cnt x.S x.B x.d x.σ x.g]; rfl

/-- What a call of `rg_decl_kind` gives back, with the frame `R`. -/
theorem kindCnt_post (x : KArgs (cntI A.toIface rec hb)) (t v : MachineData) (R : SepProp) :
    (kindXC (cntI A.toIface rec hb) none).post x t v ∗ R =
      ((∃∗ p : (DS A.C × BitVec 64) × A.G,
        ⌜(cntP A.P rec).kind x.r x.σ = .ok ((), p.1) ∧ A.Grows x.σ.1 x.g p.1.1 p.2⌝ ∗
        ((ACellsR A x.S x.B x.d p.1.1 p.2 ∗ CntCell x.S p.1.2) ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))) ∗ (NatOpTblCells ∗ R)) := by
  rw [← sepConj_assoc]
  refine congrArg (· ∗ R) (congrArg (· ∗ NatOpTblCells) ?_)
  refine congrArg sepExists (funext fun p => ?_)
  rw [← acells_cnt (hb := hb) x.S x.B x.d p.1 p.2]; rfl

/-- **A return** of `rg_decl_gate` with the states `p`. -/
theorem gateCnt_ret {x : KArgs (cntI A.toIface rec hb)} {R : SepProp} {ra : Int64} {t st : MachineData}
    {p : ((DS A.C × BitVec 64) × A.G) × ((DS A.C × BitVec 64) × A.G)}
    (hp : Gated (cntI A.toIface rec hb) x.S x.B x.r x.σ x.g p)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ACellsR A x.S x.B x.d p.2.1.1 p.2.2 ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ NatOpTblCells ∗ (CntCell x.S p.2.1.2 ∗ R)) :
    (gateXC (cntI A.toIface rec hb)).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  refine Satisfies.mono ?_ hm
  refine sepConj_mono (pointsTo64_memRegion _ _) ?_
  rw [show memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 = emp from memRegion_zero _, emp_sepConj]
  show ACellsR A x.S x.B x.d p.2.1.1 p.2.2 ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗
      NatOpTblCells ∗ (CntCell x.S p.2.1.2 ∗ R) ⊢
    ((∃∗ p : ((DS A.C × BitVec 64) × A.G) × ((DS A.C × BitVec 64) × A.G),
      ⌜Gated (cntI A.toIface rec hb) x.S x.B x.r x.σ x.g p⌝ ∗
      (Cells (cntI A.toIface rec hb) x.S x.B x.d p.2.1 p.2.2 ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))) ∗ NatOpTblCells) ∗ R
  refine entails_trans ?_ (sepConj_mono_left (sepConj_mono_left (entails_trans (pure_intro hp)
    (sepExists_intro (P := fun p => ⌜Gated (cntI A.toIface rec hb) x.S x.B x.r x.σ x.g p⌝ ∗
      (Cells (cntI A.toIface rec hb) x.S x.B x.d p.2.1 p.2.2 ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))) p))))
  rw [acells_cnt x.S x.B x.d p.2.1 p.2.2]
  exact Entails.of_eq (by ac_rfl)

/-- The outcomes of `rg_decl_kind`, entered by the tail jump, are outcomes of `rg_decl_gate`. -/
theorem gateCnt_tail {x : KArgs (cntI A.toIface rec hb)} {g1 : A.G} {R : SepProp} {ra : Int64} {t s : MachineData}
    {st : MachineState}
    (h : (kindXC (cntI A.toIface rec hb) none).Outcome 0 (⟨x.S, x.B, x.d, x.σ, g1, x.k, x.r, x.lo⟩ :
      KArgs (cntI A.toIface rec hb)) R ra s st)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (hG : ∀ p : (DS A.C × BitVec 64) × A.G, (cntP A.P rec).kind x.r x.σ = .ok ((), p.1) → A.Grows x.σ.1 g1 p.1.1 p.2 →
      VHeldR A x.S x.B p.1.1 p.2 → Gated (cntI A.toIface rec hb) x.S x.B x.r x.σ x.g ((x.σ, g1), p)) :
    (gateXC (cntI A.toIface rec hb)).Outcome 0 x R ra t st := by
  rcases h with ⟨hpc, ⟨hr1, hr2, hr3, hr4⟩, hk, -⟩ | ⟨he, hany⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsaved
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hr3
    refine Or.inl ⟨hpc, ⟨by rw [hr1, hsp], hr2, ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4,
      b5.trans a5, b6.trans a6⟩, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hkept hk, trivial⟩
    rw [← hsp]
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun _ h => Satisfies.mono (sepConj_mono_left ?_) h) h) hr4
    show (∃∗ p : (DS A.C × BitVec 64) × A.G,
          ⌜(cntP A.P rec).kind x.r x.σ = .ok ((), p.1) ∧ A.Grows x.σ.1 g1 p.1.1 p.2⌝ ∗
          (Cells (cntI A.toIface rec hb) x.S x.B x.d p.1 p.2 ∗
            memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat))) ∗ NatOpTblCells ⊢
      (∃∗ p : ((DS A.C × BitVec 64) × A.G) × ((DS A.C × BitVec 64) × A.G),
        ⌜Gated (cntI A.toIface rec hb) x.S x.B x.r x.σ x.g p⌝ ∗
        (Cells (cntI A.toIface rec hb) x.S x.B x.d p.2.1 p.2.2 ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))) ∗ NatOpTblCells
    refine sepConj_mono_left (sepExists_elim fun p => pure_elim fun hp => ?_)
    rw [acells_cnt x.S x.B x.d p.1 p.2]
    refine entails_held (S := x.S) (B := x.B) (σ := p.1.1) (g := p.2) (Rest := _)
      (entails_trans (sepConj_mono_left (sepConj_mono_left (acells_v _ _ _ _ _)))
        (Entails.of_eq (by rw [sepConj_assoc, sepConj_assoc]))) (fun hH => ?_)
    refine entails_trans ?_ (sepExists_intro (P := fun p =>
      ⌜Gated (cntI A.toIface rec hb) x.S x.B x.r x.σ x.g p⌝ ∗
        (Cells (cntI A.toIface rec hb) x.S x.B x.d p.2.1 p.2.2 ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))) ((x.σ, g1), p))
    refine entails_trans ?_ (pure_intro (hG p hp.1 hp.2 hH))
    rw [hsp]
    exact Entails.of_eq (by rw [← acells_cnt (hb := hb) x.S x.B x.d p.1 p.2])
  · exact Or.inr ⟨GiveUpAt.trans he hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept, hany⟩

inductive GCut | entry

def gcuts (x : KArgs (cntI A.toIface rec hb)) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts GCut where
  lab | .entry => "rg_decl_gate"
  pre | .entry => fun s => s = t ∧ s.df = false
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ACellsR A x.S x.B x.d x.σ.1 x.g ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ NatOpTblCells ∗
          (CntCell x.S x.σ.2 ∗ R))
  meas | .entry => fun _ => 2 ^ 64

section Region

variable {T : Tables2} {k : Nat} (hk : XInfixAt GateR.code k) (hP : PinsCIR A T) (hfv : AtDeclR A)
  (hGE : DivModPin.GrowsExt A) (hTop : TopKeep A) (hByte : LitByteLaw A) (hM : GateModel A)
  (hN16 : gN gH 16 = some stringName) (hN100 : gN gH 100 = some stringOfByteArrayName)
  (hS : (storesA A).Meets 0 (Kraken.Labels.label! "decl_stores_string"))
  (hC : (strCertPinA A).Meets 0 (Kraken.Labels.label! "str_cert_pin"))
  (hK : (kindXC (cntI A.toIface rec hb) none).Meets 0 (Kraken.Labels.label! "rg_decl_kind"))
  (hT : (envTestA A strTableOk).Meets 0 (Kraken.Labels.label! "str_table_ok"))
  (hF : (findA A).Meets 0 (Kraken.Labels.label! "env_find"))
  (x : KArgs (cntI A.toIface rec hb)) (R : SepProp) (ra : Int64) (t : MachineData)
  (hargs : (gateXC (cntI A.toIface rec hb)).args x t.noMem) (hacc : (gateXC (cntI A.toIface rec hb)).acc x t.noMem)
  (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)

include hk hP hfv hGE hTop hByte hM hN16 hN100 hS hC hK hT hF hargs hacc hal in
set_option maxHeartbeats 8000000 in
theorem gateCnt_entry : (gcuts x R ra t).Region ((gateXC (cntI A.toIface rec hb)).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨rfl, hdf⟩ := hpre
  obtain ⟨h14t, h15t, hdi, hkn, hk32, hsh, hat, hl, hlo, hneed, hcur⟩ := hargs
  obtain ⟨⟨⟨hA, hD⟩, hsa⟩, htb⟩ := hacc
  change s.regs.r14.toBitVec = x.S at h14t
  change s.regs.r15.toBitVec = x.B at h15t
  change s.regs.rdi.toBitVec = BitVec.ofNat 64 (x.k + 2 ^ 32 * x.σ.1.cur) at hdi
  change StackArea x.lo s.regs.rsp.toBitVec at hsa
  change x.lo.toNat + (4096 + 16) ≤ s.regs.rsp.toBitVec.toNat at hneed
  change A.RL x.σ.1 x.g x.r at hl
  change A.CurOK x.σ.1 x.g at hcur
  change A.LoOK x.g x.lo at hlo
  change RecAt x.d.dw x.d.bw x.d.top x.k x.r ∧ Decl.OwnAt A.toIface x.d x.k x.σ.1 x.r at hat
  have hst : GStk x.lo s 8 (s.regs.rsp.toBitVec - 8#64) := g_stk rfl hal (by decide) hsa (by lia)
  have hrd := hst.rd
  have hwr := hst.wr
  obtain ⟨c, hc⟩ : ∃ c, x.σ.2 = c := ⟨_, rfl⟩
  have hup0 : Ups s R ((gcuts x R ra s).Tgt ((gateXC (cntI A.toIface rec hb)).Outcome 0 x R ra s) (2 ^ 64)) :=
    fun a' s' h1 h2 => Or.inl (Or.inr ⟨h1, h2⟩)
  have hup : ∀ c', Ups s (CntCell x.S c' ∗ R)
      ((gcuts x R ra s).Tgt ((gateXC (cntI A.toIface rec hb)).Outcome 0 x R ra s) (2 ^ 64)) :=
    fun c' a' s' h1 h2 => hup0 a' s' h1 (any_absorb h2)
  have harea : memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) =
      memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 :=
    area_call (by lia)
  rw [harea]
  refine wpS_facts hP hlo (S := x.S) (B := x.B) (d := x.d) (σ := x.σ.1) (g := x.g) (by xent)
    (fun hI0 _ hw0 hV0 => ?_)
  obtain ⟨env0, hV0⟩ := hV0
  have hdiz : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) = BitVec.ofNat 64 x.k := ConLecheX86.Prove.F9.Decl.rdi_low hdi hk32
  xrun hk
  refine dg_call hS (hup x.σ.2) X86WP.tgt_label x.S x.B x.d x.lo ⟨x.k, x.r⟩ (σ := x.σ.1) (g := x.g) (ra0 := ra)
    (by unfold Fr; xent) hst rfl hdf rfl rfl h14t h15t
    ⟨hdiz, hk32, hkn, hsh, hat.1, rl_liveR A hl⟩ hlo (by show x.lo.toNat + (0 + 16) ≤ s.regs.rsp.toBitVec.toNat; lia) ⟨hA, hD⟩ ?_
  intro s1 v σ1 g1 hm1 hr1 hg1 hlo1
  injection hm1 with hm1
  injection hm1 with hv1 hs1
  subst hv1; subst hs1
  unfold Fr
  refine wpS_facts hP hlo1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ.1) (g := g1) (by xent)
    (fun hI1 _ _ hV1 => ?_)
  obtain ⟨env1, hV1⟩ := hV1
  have htop1 : A.top x.S x.B g1 = A.top x.S x.B x.g := hTop _ _ _ _ _ _ hg1 rfl hI0 hI1
  have hV0' : EnvOKV (stOR A x.σ.1) (view x.σ.1) env0 := by rw [← hfv x.σ.1 x.g]; exact hV0
  have hdec : ((stOR A x.σ.1).decD x.r).isSome := A.rl_dec hl
  have hl1 := rl_grows hl hg1
  have hcur1 := A.cur_grows hcur hg1 rfl
  xrun hk
  ·
    rename_i hz
    have hno : storesStringH (view x.σ.1).wk x.r = false := by
      have := resZ_false (τ := DS A.C) (σ := x.σ.1) hr1 hz
      rw [← hfv x.σ.1 x.g]; exact this
    refine ConLecheX86.Prove.F9.Decl.exit_tail hK (x := (⟨x.S, x.B, x.d, x.σ, g1, x.k, x.r, x.lo⟩ :
        KArgs (cntI A.toIface rec hb)))
      (R := R) (ra := ra) (by lia) (fun m hm => ?_) hal rfl
      ⟨⟨h14t, h15t, hdi, hkn, hk32, hsh, ⟨hat.1, hat.2.grows A.toIface hl hg1⟩, hl1, hlo1,
        by show x.lo.toNat + 4096 ≤ s.regs.rsp.toBitVec.toNat; lia, hcur1⟩, fun _ hb => by cases hb⟩
      ⟨⟨⟨hA, hD⟩, hsa⟩, htb⟩ (hsa.guard (by have := hsa.1; lia)) (fun m st _ ho => Or.inl (gateCnt_tail ho rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ (fun p hk1 hg2 hH => ?_)))
    · show m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((Cells (cntI A.toIface rec hb) x.S x.B x.d x.σ g1 ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ NatOpTblCells) ∗ R)
      rw [memRegion_zero, emp_sepConj, harea, acells_cnt x.S x.B x.d x.σ g1]
      have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left (pointsTo64_memRegion _ _)))) hm
      exact Satisfies.mono (Entails.of_eq (by ac_rfl)) hm'
    · obtain ⟨hw2, env2, hV2⟩ := held_facts hP (A.lo_grows _ _ _ _ _ hg2 hlo1) hH
      have hl2 : A.RL p.1.1 p.2 x.r := rl_grows hl1 hg2
      have hV2' : EnvOKV (stOR A p.1.1) (view p.1.1) env2 := by rw [← hfv p.1.1 p.2]; exact hV2
      exact ⟨withCnt_ok.mpr ⟨hM.before_no x.σ.1 x.r env0 hw0 hV0' hdec hno, rfl⟩, hk1,
        hM.after_no p.1.1 x.r env2 hw2 hV2' (A.rl_dec hl2)
          ((stores_grows hfv hGE hg2 hw2 hV1 hV2 x.r).trans hno),
        hg1, hg2, A.grows_trans hg1 hg2, htop1, hI1⟩
  ·
    rename_i hnz
    have hyes : storesStringH (view x.σ.1).wk x.r = true := by
      have := resZ_true (τ := DS A.C) (σ := x.σ.1) hr1 hnz
      rw [← hfv x.σ.1 x.g]; exact this
    refine dg_call hC (hup x.σ.2) X86WP.tgt_label x.S x.B x.d x.lo () (σ := x.σ.1) (g := g1) (ra0 := ra)
      (by unfold Fr; xent) hst rfl rfl rfl rfl h14t h15t trivial hlo1
      (by show x.lo.toNat + (1792 + 16) ≤ s.regs.rsp.toBitVec.toNat; lia) ⟨hA, hD⟩ ?_
    intro s2 v2 σ2 g2 hm2 _ hg2 hlo2
    have henv2 : σ2.env = x.σ.1.env := pinC_env hm2
    have hgb : A.P.gateBefore x.r x.σ.1 = .ok ((), σ2) := by
      refine (hM.before_yes x.σ.1 x.r env0 hw0 hV0' hdec hyes).trans ?_
      have h := hm2
      dsimp only [fvxR] at h
      rw [hfv x.σ.1 g1] at h
      exact h
    unfold Fr
    refine wpS_facts hP hlo2 (S := x.S) (B := x.B) (d := x.d) (σ := σ2) (g := g2) (by xent)
      (fun hI2 _ _ _ => ?_)
    have htop2 : A.top x.S x.B g2 = A.top x.S x.B x.g := (hTop _ _ _ _ _ _ hg2 henv2 hI1 hI2).trans htop1
    have hl2 := rl_grows hl1 hg2
    have hc2 : σ2.cur = x.σ.1.cur := pinC_cur hm2
    have hcur2 := A.cur_grows hcur1 hg2 hc2
    xrun hk
    have hsp16 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 16#64) := hsa.below (n := 16) (by lia)
    have hnC : (s.regs.rsp.toBitVec - 16#64).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
      have := s.regs.rsp.toBitVec.isLt
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
    have harea2 : memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) =
        memRegion x.lo ((s.regs.rsp.toBitVec - 16#64).toNat - x.lo.toNat) ∗
          memRegion (s.regs.rsp.toBitVec - 16#64) 8 := by
      rw [← hsp16]; exact area_call (by have := hst.nat; lia)
    rw [harea2]
    xcallHe hK with (⟨x.S, x.B, x.d, (σ2, x.σ.2), g2, x.k, x.r, x.lo⟩ : KArgs (cntI A.toIface rec hb)) (frame := FK)
    case hd => decide
    case hmem =>
      rw [kindCnt_pre]
      simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, hsp16]; xnormt; xent
    case hal => exact hst.al
    case hdf => rfl
    case hargs =>
      refine ⟨⟨h14t, h15t, ?_, hkn, hk32, hsh,
        ⟨hat.1, (hat.2.grows A.toIface hl hg1).grows A.toIface hl1 hg2⟩, hl2, hlo2, ?_, hcur2⟩, fun _ hb => by cases hb⟩
      · show s.regs.rdi.toBitVec = BitVec.ofNat 64 (x.k + 2 ^ 32 * σ2.cur)
        rw [hc2]; exact hdi
      · have := hst.nat
        show x.lo.toNat + 4096 ≤ (s.regs.rsp.toBitVec - 8#64 - 8).toNat
        lia
    case hacc => exact ⟨⟨⟨hA, hD⟩, (show StackArea x.lo (s.regs.rsp.toBitVec - 8#64 - 8) from hsp16 ▸ hareaC)⟩, htb⟩
    case hstk => exact (show StackArea x.lo (s.regs.rsp.toBitVec - 8#64 - 8) from hsp16 ▸ hareaC).guard (by have := hareaC.1; rw [hsp16]; lia)
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (hup0 a' s' (hends.trans rfl rfl ⟨rfl, rfl, rfl, rfl⟩) (by xdrop hm'))
    case hret =>
    intro s3 _
    rw [kindCnt_post]
    refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun p hp => ?_)
    obtain ⟨⟨σ3, c3⟩, g3⟩ := p
    obtain ⟨hm3, hg3⟩ := hp
    change A.Grows σ2 g2 σ3 g3 at hg3
    dsimp only
    dsimp only [StackCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp16, show s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec - 16#64 from BitVec.sub_zero _,
      memRegion_zero]
    have hlo3 := A.lo_grows _ _ _ _ _ hg3 hlo2
    have hl3 := rl_grows hl2 hg3
    refine wpS_facts hP hlo3 (S := x.S) (B := x.B) (d := x.d) (σ := σ3) (g := g3) (by xent)
      (fun _ _ hw3 hV3 => ?_)
    obtain ⟨env3, hV3⟩ := hV3
    have hVa : ∀ g', EnvOKV (stOR A σ3) (A.fv σ3 g') env3 := fun g' => by rw [hfv σ3 g', ← hfv σ3 g3]; exact hV3
    have hV3' : EnvOKV (stOR A σ3) (view σ3) env3 := by rw [← hfv σ3 g3]; exact hV3
    xrun hk
    refine dg_call hT (hup c3) X86WP.tgt_label x.S x.B x.d x.lo () (σ := σ3) (g := g3) (ra0 := ra)
      (by unfold Fr; rw [harea2]; xent) hst rfl rfl rfl rfl h14t h15t trivial hlo3
      (by show x.lo.toNat + (256 + 16) ≤ s.regs.rsp.toBitVec.toNat; lia) ⟨hA, hD⟩ ?_
    intro s4 v4 σ4 g4 hm4 hr4 hg4 hlo4
    rw [show coreM A (envTestH A.C (fvxR A ⟨x.S, x.B, x.d, σ3, g3, x.lo, ()⟩) strTableOk) σ3 =
      .ok (strTableOk env3, σ3) from liftC_of (envTestH_eq hV3)] at hm4
    injection hm4 with hm4
    injection hm4 with hv4 hs4
    subst hv4; subst hs4
    unfold Fr
    refine wpS_facts hP hlo4 (S := x.S) (B := x.B) (d := x.d) (σ := σ3) (g := g4) (by xent)
      (fun _ hH4 _ _ => ?_)
    obtain ⟨w, Fb, hVb, hbit⟩ := hByte _ _ _ _ hH4
    have hrdb : RdOK (s.regs.r14.toBitVec + 704#64) 1 := by
      rw [h14t]; exact RdOK.of_wr (hD.1.sub 704 1 (by lia))
    simp only [ACellsR]
    rw [hVb, ← h14t]
    xrun hk
    ·
      xend
      exact Or.inr ⟨giveUpAt_of GiveUp.decline rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by xdrop hm⟩
    ·
      xend
      exact Or.inr ⟨giveUpAt_of GiveUp.decline rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by xdrop hm⟩
    rename_i hz4 _ hz5
    have htab : strTableOk env3 = true := resZ_true (τ := DS A.C) (σ := σ3) hr4 hz4
    have hbyte : byteLitStored env3 = true := hbit (bit2_of hz5) env3 (hVa g4)
    refine rd_slotN hP hlo4 hA (S := x.S) (B := x.B) (d := x.d) (σ := σ3) (g := g4)
      (by unfold ACellsR; rw [hVb, ← h14t]; xent) h14t 16 8256 (by decide) (by decide) hN16
      (fun w1 hw1 hl1 ha1 hd1 => ?_)
    xrun hk
    refine dg_call hF (hup c3) X86WP.tgt_label x.S x.B x.d x.lo w1.toNat (σ := σ3) (g := g4) (ra0 := ra)
      (by unfold ACellsR Fr; rw [hVb, ← h14t]; xent) hst rfl rfl rfl rfl h14t h15t ⟨zext_w w1, hl1⟩ hlo4
      (by show x.lo.toNat + (32 + 16) ≤ s.regs.rsp.toBitVec.toNat; lia) ⟨hA, hD⟩ ?_
    clear hd1 ha1
    intro s5 v5 σ5 g5 hm5 hr5 hg5 hlo5
    injection hm5 with hm5
    injection hm5 with hv5 hs5
    subst hs5
    have hfn5 : v5 = (env3.find? stringName).isSome := hv5.symm.trans (findV_has (hVa g4) hw1)
    subst hfn5
    unfold Fr
    refine rd_slotN hP hlo5 hA (S := x.S) (B := x.B) (d := x.d) (σ := σ3) (g := g5) (by xent) h14t 100 8592
      (by decide) (by decide) hN100 (fun w2 hw2 hl2 ha2 hd2 => ?_)
    xrun hk
    ·
      xend
      exact Or.inr ⟨giveUpAt_of GiveUp.decline rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by xdrop hm⟩
    rename_i hz6
    have hstr : (env3.find? stringName).isSome = true := resNZ_true (τ := DS A.C) (σ := σ3) hr5 hz6
    refine dg_call hF (hup c3) X86WP.tgt_label x.S x.B x.d x.lo w2.toNat (σ := σ3) (g := g5) (ra0 := ra)
      (by unfold Fr; xent) hst rfl rfl rfl rfl h14t h15t ⟨zext_w w2, hl2⟩ hlo5
      (by show x.lo.toNat + (32 + 16) ≤ s.regs.rsp.toBitVec.toNat; lia) ⟨hA, hD⟩ ?_
    clear hd2 ha2
    intro s6 v6 σ6 g6 hm6 hr6 hg6 hlo6
    injection hm6 with hm6
    injection hm6 with hv6 hs6
    subst hs6
    have hfn6 : v6 = (env3.find? stringOfByteArrayName).isSome := hv6.symm.trans (findV_has (hVa g5) hw2)
    subst hfn6
    unfold Fr
    xrun hk
    ·
      xend
      exact Or.inr ⟨giveUpAt_of GiveUp.decline rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by xdrop hm⟩
    rename_i hz7
    have hof : (env3.find? stringOfByteArrayName).isSome = true := resNZ_true (τ := DS A.C) (σ := σ3) hr6 hz7
    have hg36 : A.Grows σ2 g2 σ3 g6 := A.grows_trans hg3 (A.grows_trans hg4 (A.grows_trans hg5 hg6))
    have hg02 : A.Grows x.σ.1 x.g σ2 g2 := A.grows_trans hg1 hg2
    xend
    refine gateCnt_ret (p := (((σ2, x.σ.2), g2), ((σ3, c3), g6))) ⟨withCnt_ok.mpr ⟨hgb, rfl⟩, hm3,
      hM.after_yes σ3 x.r env3 hw3 hV3' (A.rl_dec hl3) htab hbyte hstr hof, hg02, hg36, A.grows_trans hg02 hg36,
      htop2, hI2⟩ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ?_
    rw [harea]
    have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (pointsTo64_memRegion _ _)))) hm
    exact Satisfies.mono (Entails.of_eq (by ac_rfl)) hm'

end Region

/-- **`rg_decl_gate` meets its contract with the counter**, on every host that holds its code, given the contracts of its
callees: the one of `rg_decl_kind` with the counter, the others as in the release. -/
theorem declGate_cnt {A : ArmsIR} {rec : DeclH → AM A.C Unit} {hb : BasisStable A.toIface rec} {T : Tables2} {k : Nat}
    (hk : XInfixAt GateR.code k)
    (hP : PinsCIR A T) (hfv : AtDeclR A) (hGE : DivModPin.GrowsExt A) (hTop : TopKeep A) (hByte : LitByteLaw A)
    (hM : GateModel A) (hN16 : gN gH 16 = some stringName) (hN100 : gN gH 100 = some stringOfByteArrayName)
    (hS : (storesA A).Meets 0 (Kraken.Labels.label! "decl_stores_string"))
    (hC : (strCertPinA A).Meets 0 (Kraken.Labels.label! "str_cert_pin"))
    (hK : (kindXC (cntI A.toIface rec hb) none).Meets 0 (Kraken.Labels.label! "rg_decl_kind"))
    (hT : (envTestA A strTableOk).Meets 0 (Kraken.Labels.label! "str_table_ok"))
    (hF : (findA A).Meets 0 (Kraken.Labels.label! "env_find")) :
    (gateXC (cntI A.toIface rec hb)).Meets 0 (Kraken.Labels.label! "rg_decl_gate") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  rw [show memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 = emp from memRegion_zero _, emp_sepConj] at hmem
  have hmem' : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ACellsR A x.S x.B x.d x.σ.1 x.g ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ NatOpTblCells ∗ (CntCell x.S x.σ.2 ∗ R) := by
    refine Satisfies.mono ?_ hmem
    show (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((Cells (cntI A.toIface rec hb) x.S x.B x.d x.σ x.g ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ NatOpTblCells) ∗ R ⊢ _
    rw [acells_cnt x.S x.B x.d x.σ x.g]
    exact Entails.of_eq (by ac_rfl)
  exact (gcuts x R ra t).runs_label
    (fun | .entry => gateCnt_entry hk hP hfv hGE hTop hByte hM hN16 hN100 hS hC hK hT hF x R ra t hargs hacc hal) .entry
    rfl ⟨rfl, hdf⟩ hmem'

end

end Doppio.Par
