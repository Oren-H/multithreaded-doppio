import ConLecheX86.F2.Prove.F9.Sg.DeclGateLaws
import ConLecheX86.F2.Prove.F9.Sg.DeclStores
import ConLecheX86.F2.Prove.F9.Sg.GatesLib
import ConLecheX86.F2.Prove.F9.Sg.GatesIface
import ConLecheX86.Prove.F9.ArmX193
import ConLecheX86.Prove.F9.DeclIface

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclRd DeclCells RecAt)
open ConLecheX86.Prove.F9.Decl (KArgs RecArgs Cells StackCells AccD room gateC kindC Gated DeclShape giveUpAt_of)
open ConLecheX86.Prove.F9.ArmX (withTbl gateXC kindXC)
open ConLecheX86.Prove.F9.PinsC (NatOpTblCells TblAcc)
open ConLecheX86.Prove.F9.Pin (gH)
open ConLecheX86.Model.StrGate

namespace ConLecheX86.F2.Prove.F9.Sg

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

/-! ## What the proof takes of the model -/

section Laws
variable [XHost] (A : ArmsIR)

structure GateModel : Prop where
  before_no : ∀ (σ : DS A.C) (r : DeclH) (env : Env), (stOR A σ).WF → EnvOKV (stOR A σ) (view σ) env →
    ((stOR A σ).decD r).isSome → storesStringH (view σ).wk r = false → A.P.gateBefore r σ = .ok ((), σ)
  before_yes : ∀ (σ : DS A.C) (r : DeclH) (env : Env), (stOR A σ).WF → EnvOKV (stOR A σ) (view σ) env →
    ((stOR A σ).decD r).isSome → storesStringH (view σ).wk r = true →
    A.P.gateBefore r σ = pinC A.C (strCertPinHF2 A.C σ.pins σ.pst σ.inl (view σ)) σ
  after_no : ∀ (σ : DS A.C) (r : DeclH) (env : Env), (stOR A σ).WF → EnvOKV (stOR A σ) (view σ) env →
    ((stOR A σ).decD r).isSome → storesStringH (view σ).wk r = false → A.P.gateAfter σ r = none
  after_yes : ∀ (σ : DS A.C) (r : DeclH) (env : Env), (stOR A σ).WF → EnvOKV (stOR A σ) (view σ) env →
    ((stOR A σ).decD r).isSome → strTableOk env = true → byteLitStored env = true →
    (env.find? stringName).isSome = true → (env.find? stringOfByteArrayName).isSome = true →
    A.P.gateAfter σ r = none

end Laws

namespace DeclGate

/-! ## The code -/

def b0 : Program := ⸨prog|
decl_gate:
  pushq %rbx
  movq %rdi, %rbx
  movl %edi, %edi
  callq decl_stores_string
  testl %eax, %eax
  jne decl_gate__str
  movq %rbx, %rdi
  popq %rbx
  jmp decl_kind⸩

def b1 : Program := ⸨prog|
decl_gate__str:
  callq str_cert_pin
  movq %rbx, %rdi
  callq decl_kind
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

variable [XHost] {A : ArmsIR}

/-! ## The states between the calls -/

/-- What the cells of a state say of it: the store is well formed, the view stands for an environment, and the
invariant holds. -/
theorem held_facts {T : Tables2} (hP : PinsCIR A T) {S B : BitVec 64} {σ : DS A.C} {g : A.G} {lo : BitVec 64}
    (hlo : A.LoOK g lo) (hH : VHeldR A S B σ g) : (stOR A σ).WF ∧ ∃ env, EnvOKV (stOR A σ) (A.fv σ g) env := by
  obtain ⟨y, -, -, -, -, h1, h2, -, h3, -⟩ := hP.split S B σ g lo hlo hH
  exact ⟨h1 ▸ h3.img.wf, y.env, by rw [← h1, ← h2]; exact h3.okv⟩

/-- The invariant and the facts of a state whose cells are held, under a WP judgement. -/
theorem wpS_facts {T : Tables2} (hP : PinsCIR A T) {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P Rest : SepProp} {S B : BitVec 64} {d : DeclImg}
    {σ : DS A.C} {g : A.G} {lo : BitVec 64} (hlo : A.LoOK g lo) (hE : P ⊢ ACellsR A S B d σ g ∗ Rest)
    (k : A.Inv σ g → VHeldR A S B σ g → (stOR A σ).WF → (∃ env, EnvOKV (stOR A σ) (A.fv σ g) env) →
      wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := by
  have h1 : P ⊢ A.V S B σ g ∗ (DeclCells S d ∗ Rest) :=
    entails_trans hE (entails_trans (sepConj_mono_left (acells_v S B d σ g)) (Entails.of_eq (sepConj_assoc _ _ _)))
  intro m hm
  have hH : VHeldR A S B σ g := vheld_ofR A hm h1
  obtain ⟨hw, hV⟩ := held_facts hP hlo hH
  exact k (A.inv_of S B σ g m _ (Satisfies.mono h1 hm)) hH hw hV m hm

omit [XHost] in
/-- The handle test of a record depends on the well-known table only through the handle of `String`. -/
theorem storesStringH_congr {wk wk' : Wk} (h : wk.get .stringName = wk'.get .stringName) (r : DeclH) :
    storesStringH wk r = storesStringH wk' r := by
  cases r <;> simp only [storesStringH, nameIs, h]

/-- The test is the same in a grown layout: the handle of `String` is the same (names are hash-consed). -/
theorem stores_grows (hfv : AtDeclR A) (hGE : DivModPin.GrowsExt A) {σ σ' : DS A.C} {g g' : A.G}
    (hg : A.Grows σ g σ' g') {env env' : Env} (hw' : (stOR A σ').WF) (hV : EnvOKV (stOR A σ) (A.fv σ g) env)
    (hV' : EnvOKV (stOR A σ') (A.fv σ' g') env') (r : DeclH) :
    storesStringH (view σ').wk r = storesStringH (view σ).wk r := by
  rw [hfv] at hV hV'
  exact storesStringH_congr (decodeN_inj hw' (hV'.wk .stringName)
    ((WkOK.ext (hGE _ _ _ _ hg) hV.wk) .stringName)) r

omit [XHost] in
theorem pinC_env {C : CoreI} {m : WM C.CS Pins.PinSt} {σ σ' : DS C} {v : Unit} (h : pinC C m σ = .ok (v, σ')) :
    σ'.env = σ.env := by
  unfold pinC at h
  split at h
  · injection h with h
    injection h with _ h
    rw [← h]
  · exact nomatch h

/-- A record live in a state is live in a grown layout. -/
theorem rl_grows {σ σ' : DS A.C} {g g' : A.G} {r : DeclH} (h : A.RL σ g r) (hg : A.Grows σ g σ' g') : A.RL σ' g' r :=
  A.rl_kind _ _ _ _ _ h hg

omit [XHost] in
/-- `testb $4` found bit 2 set. -/
theorem bit2_of {w : BitVec 64} (h : (BitVec.setWidth 8 w &&& 4#8 == 0#8) = false) : w.toNat / 4 % 2 = 1 := by
  rw [beq_eq_false_iff_ne] at h
  have h1 : w.toNat.testBit 2 = true := by
    cases hb : w.toNat.testBit 2 with
    | true => rfl
    | false =>
      refine absurd ?_ h
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have h8 : i < 8 := hi
      have hc : (4#8 : BitVec 8).getLsbD i = decide (i = 2) := by
        revert i; decide
      rw [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hc, BitVec.getLsbD_zero]
      by_cases e : i = 2
      · subst e
        rw [show w.getLsbD 2 = false from hb]; rfl
      · simp only [e, decide_false, Bool.and_false]
  rw [Nat.testBit_eq_decide_div_mod_eq] at h1
  simpa using h1

/-! ## The calls -/

/-- The frame of the calls: the saved `rbx`, the return cell, the table of `nat_op_certify`, the caller's frame. -/
def Fr (ra : Int64) (t : MachineData) (R : SepProp) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ NatOpTblCells ∗ R

/-- A target that holds the give-up ends of the entry `t` with the frame `R`. -/
def Ups (t : MachineData) (R : SepProp) (Tg : MachineState → Prop) : Prop :=
  ∀ (a' : Int64) (s' : MachineData), GiveUpAt t.noMem a' s'.noMem → (s'.dmem ⊨ anyHeap ∗ R) → Tg ⟨s', a'⟩

/-- A call from the frame. -/
theorem dg_call {α β : Type} {sig : ASigR A α β} {m : AArgsR A α → Except Exit (β × DS A.C)} {e : Int64}
    (hc : (amCR A sig m).Meets 0 e) {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {s t : MachineData} {P R : SepProp} {ra0 : Int64} {Tg : MachineState → Prop} (hup : Ups t R Tg)
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    (S B : BitVec 64) (d : DeclImg) (lo : BitVec 64) (a : α) {σ : DS A.C} {g : A.G}
    (hmem : P ⊢ ACellsR A S B d σ g ∗ memRegion lo ((t.regs.rsp.toBitVec - 8#64).toNat - lo.toNat) ∗ Fr ra0 t R)
    (hst : GStk lo t 8 (t.regs.rsp.toBitVec - 8#64)) (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64)
    (hdf : s.df = false) (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (h14t : t.regs.r14.toBitVec = S) (h15t : t.regs.r15.toBitVec = B)
    (hregs : sig.regs ⟨S, B, d, σ, g, lo, a⟩ (callEntry s 0).noMem) (hlo : A.LoOK g lo)
    (hneed : lo.toNat + (sig.need + 16) ≤ t.regs.rsp.toBitVec.toNat) (hacc : A.Acc S B ∧ DeclRd S d)
    (hret : ∀ (s' : MachineData) (v : β) (σ' : DS A.C) (g' : A.G), m ⟨S, B, d, σ, g, lo, a⟩ = .ok (v, σ') →
      sig.res v σ' (afterCall s s').noMem → A.Grows σ g σ' g' → A.LoOK g' lo →
      wpS rest Q (fun a' s'' => X86WP.Runs a' s'' Tg) (afterCall s s')
        (Satisfies (ACellsR A S B d σ' g' ∗ memRegion lo ((t.regs.rsp.toBitVec - 8#64).toNat - lo.toNat) ∗
          Fr ra0 t R))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q (fun a' s'' => X86WP.Runs a' s'' Tg) s (Satisfies P) := by
  rw [← hsp] at hmem hret hst
  refine wpS_callA A hc htgt ⟨S, B, d, σ, g, lo, a⟩ (Fr ra0 t R) hmem hst.al hdf (by rw [h14]; exact h14t)
    (by rw [h15]; exact h15t) hregs hlo ?_ hacc hst.area ?_ ?_
  · have := hst.nat
    show lo.toNat + (sig.need + 8) ≤ _
    omega
  · intro ra' a' s' hends hm'
    unfold Fr at hm'
    exact Runs.done (hup a' s' (hends.trans h14 h15 ⟨rfl, rfl, rfl, rfl⟩) (by xdrop hm'))
  · intro s' v σ' g' h1 h2 h3 h4
    exact hret s' v σ' g' h1 h2 h3 h4

/-! ## `decl_kind` in the arms' form, and the outcomes of `decl_gate` -/

def kindSig (A : ArmsIR) : ASigR A RecK Unit :=
  { regs := fun x t => t.regs.rdi.toBitVec = BitVec.ofNat 64 (x.a.k + 2 ^ 32 * x.σ.cur) ∧ x.a.k < x.d.n ∧ x.a.k < 2 ^ 32 ∧ DeclShape x.d ∧
      (RecAt x.d.dw x.d.bw x.d.top x.a.k x.a.r ∧ ConLecheX86.Prove.F9.Decl.OwnAt A.toIface x.d x.a.k x.σ x.a.r) ∧ A.RL x.σ x.g x.a.r ∧ A.CurOK x.σ x.g
    res := resU, need := room }

def kindM (A : ArmsIR) (x : AArgsR A RecK) : Except Exit (Unit × DS A.C) := A.P.kind x.a.r x.σ

/-- `decl_kind`'s contract, with the table lent, in the form `amXCR`. -/
theorem kind_am {e : Int64} (h : (kindXC A.toIface none).Meets 0 e) :
    (amXCR A (kindSig A) (fun _ => NatOpTblCells) (fun a => TblAcc a) (kindM A)).Meets 0 e := by
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨h14, h15, ⟨hdi, hkn, hk32, hsh, hat, hl, hcur⟩, hlo, hneed⟩ := hargs
  refine eventually_weaken _ _ _ _ ?_
    (h (⟨x.S, x.B, x.d, x.σ, x.g, x.a.k, x.a.r, x.lo⟩ : KArgs A.toIface) R ra t ?_
      ⟨⟨h14, h15, hdi, hkn, hk32, hsh, hat, hl, hlo, hneed, hcur⟩, fun _ hb => by cases hb⟩
      ⟨⟨hacc.1, hacc.2.2⟩, hacc.2.1⟩ hstk)
  · intro st hs
    rcases hs with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, -⟩ | ⟨he, hany⟩
    · refine Or.inl ⟨hpc, ⟨h1, h2, h3, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono
        (fun _ h => h) (fun _ h => Satisfies.mono ?_ h) h) hmem⟩, hk, trivial⟩
      refine sepConj_mono_left ?_
      show (∃∗ p : DS A.C × A.G, ⌜A.P.kind x.a.r x.σ = .ok ((), p.1) ∧ A.Grows x.σ x.g p.1 p.2⌝ ∗
          (ACellsR A x.S x.B x.d p.1 p.2 ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))) ∗ NatOpTblCells ⊢
        ∃∗ v : Unit, ∃∗ p : DS A.C × A.G,
          ⌜kindM A x = .ok (v, p.1) ∧ (kindSig A).res v p.1 st.data.noMem ∧ A.Grows x.σ x.g p.1 p.2⌝ ∗
          ((ACellsR A x.S x.B x.d p.1 p.2 ∗ NatOpTblCells) ∗
            memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
      simp only [sepExists_sepConj]
      refine sepExists_elim fun p => ?_
      refine entails_trans ?_ (sepExists_intro ())
      refine entails_trans ?_ (sepExists_intro p)
      rw [sepConj_assoc]
      refine pure_elim fun hp => ?_
      refine entails_trans (Entails.of_eq (by ac_rfl)) (pure_intro ⟨hp.1, trivial, hp.2⟩)
    · exact Or.inr ⟨he, hany⟩
  · obtain ⟨hal, hdf, hm⟩ := hcall
    refine ⟨hal, hdf, ?_⟩
    have e1 : (kindXC A.toIface none).pre (⟨x.S, x.B, x.d, x.σ, x.g, x.a.k, x.a.r, x.lo⟩ : KArgs A.toIface) t.noMem =
        (amXCR A (kindSig A) (fun _ => NatOpTblCells) (fun a => TblAcc a) (kindM A)).pre x t.noMem := by
      show (ACellsR A x.S x.B x.d x.σ x.g ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ NatOpTblCells =
        (ACellsR A x.S x.B x.d x.σ x.g ∗ NatOpTblCells) ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
      ac_rfl
    rw [e1]; exact hm

/-- **A return** of `decl_gate` with the states `p`. -/
theorem gate_ret {x : KArgs A.toIface} {R : SepProp} {ra : Int64} {t st : MachineData}
    {p : (DS A.C × A.G) × (DS A.C × A.G)} (hp : Gated A.toIface x.S x.B x.r x.σ x.g p)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ACellsR A x.S x.B x.d p.2.1 p.2.2 ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ NatOpTblCells ∗ R) :
    (gateXC A.toIface).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  refine Satisfies.mono ?_ hm
  refine sepConj_mono (pointsTo64_memRegion _ _) ?_
  rw [show memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 = emp from memRegion_zero _, emp_sepConj]
  show ACellsR A x.S x.B x.d p.2.1 p.2.2 ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗
      NatOpTblCells ∗ R ⊢
    ((∃∗ p : (DS A.C × A.G) × (DS A.C × A.G), ⌜Gated A.toIface x.S x.B x.r x.σ x.g p⌝ ∗
      (ACellsR A x.S x.B x.d p.2.1 p.2.2 ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))) ∗
      NatOpTblCells) ∗ R
  refine entails_trans (Entails.of_eq (by ac_rfl)) (sepConj_mono_left (sepConj_mono_left
    (entails_trans (pure_intro hp) (sepExists_intro (P := fun p => ⌜Gated A.toIface x.S x.B x.r x.σ x.g p⌝ ∗
      (ACellsR A x.S x.B x.d p.2.1 p.2.2 ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))) p))))

/-- What an assertion that holds the view may assume: the view holds. -/
theorem entails_held {S B : BitVec 64} {σ : DS A.C} {g : A.G} {P Q Rest : SepProp} (hP : P ⊢ A.V S B σ g ∗ Rest)
    (k : VHeldR A S B σ g → P ⊢ Q) : P ⊢ Q := by
  intro h hh
  obtain ⟨h1, _, _, _, hv, _⟩ := hP h hh
  exact k ⟨h1, hv⟩ h hh

theorem tail_out {x : KArgs A.toIface} {g1 : A.G} {R : SepProp} {ra : Int64} {t s : MachineData} {st : MachineState}
    (h : (amXCR A (kindSig A) (fun _ => NatOpTblCells) (fun a => TblAcc a) (kindM A)).Outcome 0
      ⟨x.S, x.B, x.d, x.σ, g1, x.lo, ⟨x.k, x.r⟩⟩ R ra s st)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (hG : ∀ p : DS A.C × A.G, A.P.kind x.r x.σ = .ok ((), p.1) → A.Grows x.σ g1 p.1 p.2 →
      VHeldR A x.S x.B p.1 p.2 → Gated A.toIface x.S x.B x.r x.σ x.g ((x.σ, g1), p)) : (gateXC A.toIface).Outcome 0 x R ra t st := by
  rcases h with ⟨hpc, ⟨hr1, hr2, hr3, hr4⟩, hk, -⟩ | ⟨he, hany⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsaved
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hr3
    refine Or.inl ⟨hpc, ⟨by rw [hr1, hsp], hr2, ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4,
      b5.trans a5, b6.trans a6⟩, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hkept hk, trivial⟩
    rw [← hsp]
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun _ h => Satisfies.mono (sepConj_mono_left ?_) h) h) hr4
    show (∃∗ v : Unit, ∃∗ p : DS A.C × A.G,
          ⌜A.P.kind x.r x.σ = .ok (v, p.1) ∧ True ∧ A.Grows x.σ g1 p.1 p.2⌝ ∗
          ((ACellsR A x.S x.B x.d p.1 p.2 ∗ NatOpTblCells) ∗
            memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat))) ⊢
      (∃∗ p : (DS A.C × A.G) × (DS A.C × A.G), ⌜Gated A.toIface x.S x.B x.r x.σ x.g p⌝ ∗
        (ACellsR A x.S x.B x.d p.2.1 p.2.2 ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))) ∗ NatOpTblCells
    refine sepExists_elim fun v => sepExists_elim fun p => pure_elim fun hp => ?_
    refine entails_held (S := x.S) (B := x.B) (σ := p.1) (g := p.2) (Rest := _)
      (entails_trans (sepConj_mono_left (sepConj_mono_left (acells_v _ _ _ _ _)))
        (Entails.of_eq (by rw [sepConj_assoc, sepConj_assoc]))) (fun hH => ?_)
    refine entails_trans ?_ (sepConj_mono_left (entails_trans (pure_intro (hG p hp.1 hp.2.2 hH))
      (sepExists_intro (P := fun p => ⌜Gated A.toIface x.S x.B x.r x.σ x.g p⌝ ∗
        (ACellsR A x.S x.B x.d p.2.1 p.2.2 ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)))
        ((x.σ, g1), p))))
    rw [hsp]
    exact Entails.of_eq (by ac_rfl)
  · exact Or.inr ⟨GiveUpAt.trans he hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept, hany⟩

/-! ## The region -/

inductive Cut | entry

def cuts (x : KArgs A.toIface) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "decl_gate"
  pre | .entry => fun s => s = t ∧ s.df = false
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ACellsR A x.S x.B x.d x.σ x.g ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ NatOpTblCells ∗ R)
  meas | .entry => fun _ => 2 ^ 64

section Region

variable {T : Tables2} {k : Nat} (hk : XInfixAt code k) (hP : PinsCIR A T) (hfv : AtDeclR A)
  (hGE : DivModPin.GrowsExt A) (hTop : TopKeep A) (hByte : LitByteLaw A) (hM : GateModel A)
  (hN16 : gN gH 16 = some stringName) (hN100 : gN gH 100 = some stringOfByteArrayName)
  (hS : (storesA A).Meets 0 (Kraken.Labels.label! "decl_stores_string"))
  (hC : (strCertPinA A).Meets 0 (Kraken.Labels.label! "str_cert_pin"))
  (hK : (kindXC A.toIface none).Meets 0 (Kraken.Labels.label! "decl_kind"))
  (hT : (envTestA A strTableOk).Meets 0 (Kraken.Labels.label! "str_table_ok"))
  (hF : (findA A).Meets 0 (Kraken.Labels.label! "env_find"))
  (x : KArgs A.toIface) (R : SepProp) (ra : Int64) (t : MachineData)
  (hargs : (gateXC A.toIface).args x t.noMem) (hacc : (gateXC A.toIface).acc x t.noMem)
  (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)

include hk hP hfv hGE hTop hByte hM hN16 hN100 hS hC hK hT hF hargs hacc hal in
set_option maxHeartbeats 4000000 in
theorem r_entry : (cuts x R ra t).Region ((gateXC A.toIface).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨rfl, hdf⟩ := hpre
  obtain ⟨h14t, h15t, hdi, hkn, hk32, hsh, hat, hl, hlo, hneed, hcur⟩ := hargs
  obtain ⟨⟨⟨hA, hD⟩, hsa⟩, htb⟩ := hacc
  change s.regs.r14.toBitVec = x.S at h14t
  change s.regs.r15.toBitVec = x.B at h15t
  change s.regs.rdi.toBitVec = BitVec.ofNat 64 (x.k + 2 ^ 32 * x.σ.cur) at hdi
  change StackArea x.lo s.regs.rsp.toBitVec at hsa
  change x.lo.toNat + (4096 + 16) ≤ s.regs.rsp.toBitVec.toNat at hneed
  have hst : GStk x.lo s 8 (s.regs.rsp.toBitVec - 8#64) := g_stk rfl hal (by decide) hsa (by omega)
  have hrd := hst.rd
  have hwr := hst.wr
  have hup : Ups s R ((cuts x R ra s).Tgt ((gateXC A.toIface).Outcome 0 x R ra s) (2 ^ 64)) :=
    fun a' s' h1 h2 => Or.inl (Or.inr ⟨h1, h2⟩)
  have harea : memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) =
      memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 :=
    area_call (by omega)
  rw [harea]
  refine wpS_facts hP hlo (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := x.g) (by xent)
    (fun hI0 _ hw0 hV0 => ?_)
  obtain ⟨env0, hV0⟩ := hV0
  have hdiz : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) = BitVec.ofNat 64 x.k := ConLecheX86.Prove.F9.Decl.rdi_low hdi hk32
  xrun hk
  refine dg_call hS hup X86WP.tgt_label x.S x.B x.d x.lo ⟨x.k, x.r⟩ (σ := x.σ) (g := x.g) (ra0 := ra)
    (by unfold Fr; xent) hst rfl hdf rfl rfl h14t h15t
    ⟨hdiz, hk32, hkn, hsh, hat.1, rl_liveR A hl⟩ hlo (by show x.lo.toNat + (0 + 16) ≤ s.regs.rsp.toBitVec.toNat; omega) ⟨hA, hD⟩ ?_
  intro s1 v σ1 g1 hm1 hr1 hg1 hlo1
  injection hm1 with hm1
  injection hm1 with hv1 hs1
  subst hv1; subst hs1
  unfold Fr
  refine wpS_facts hP hlo1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g1) (by xent)
    (fun hI1 _ _ hV1 => ?_)
  obtain ⟨env1, hV1⟩ := hV1
  have htop1 : A.top x.S x.B g1 = A.top x.S x.B x.g := hTop _ _ _ _ _ _ hg1 rfl hI0 hI1
  have hV0' : EnvOKV (stOR A x.σ) (view x.σ) env0 := by rw [← hfv x.σ x.g]; exact hV0
  have hdec : ((stOR A x.σ).decD x.r).isSome := A.rl_dec hl
  have hl1 := rl_grows hl hg1
  have hcur1 := A.cur_grows hcur hg1 rfl
  xrun hk
  ·
    rename_i hz
    have hno : storesStringH (view x.σ).wk x.r = false := by
      have := resZ_false (τ := DS A.C) (σ := x.σ) hr1 hz
      rw [← hfv x.σ x.g]; exact this
    refine ConLecheX86.Prove.F9.Decl.exit_tail (kind_am hK) (x := ⟨x.S, x.B, x.d, x.σ, g1, x.lo, ⟨x.k, x.r⟩⟩)
      (R := R) (ra := ra) (by omega) (fun m hm => ?_) hal rfl
      ⟨h14t, h15t, ⟨hdi, hkn, hk32, hsh, ⟨hat.1, hat.2.grows A.toIface hl hg1⟩, hl1, hcur1⟩, hlo1, by show x.lo.toNat + 4096 ≤ s.regs.rsp.toBitVec.toNat; omega⟩
      ⟨⟨hA, hD⟩, htb, hsa⟩ (hsa.guard (by have := hsa.1; omega)) (fun m st _ ho => Or.inl (tail_out ho rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ (fun p hk1 hg2 hH => ?_)))
    · show m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((ACellsR A x.S x.B x.d x.σ g1 ∗ NatOpTblCells) ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)
      rw [memRegion_zero, emp_sepConj, harea]
      have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left (pointsTo64_memRegion _ _)))) hm
      exact Satisfies.mono (Entails.of_eq (by ac_rfl)) hm'
    · obtain ⟨hw2, env2, hV2⟩ := held_facts hP (A.lo_grows _ _ _ _ _ hg2 hlo1) hH
      have hl2 : A.RL p.1 p.2 x.r := rl_grows hl1 hg2
      have hV2' : EnvOKV (stOR A p.1) (view p.1) env2 := by rw [← hfv p.1 p.2]; exact hV2
      exact ⟨hM.before_no x.σ x.r env0 hw0 hV0' hdec hno, hk1,
        hM.after_no p.1 x.r env2 hw2 hV2' (A.rl_dec hl2)
          ((stores_grows hfv hGE hg2 hw2 hV1 hV2 x.r).trans hno),
        hg1, hg2, A.grows_trans hg1 hg2, htop1, hI1⟩
  ·
    rename_i hnz
    have hyes : storesStringH (view x.σ).wk x.r = true := by
      have := resZ_true (τ := DS A.C) (σ := x.σ) hr1 hnz
      rw [← hfv x.σ x.g]; exact this
    refine dg_call hC hup X86WP.tgt_label x.S x.B x.d x.lo () (σ := x.σ) (g := g1) (ra0 := ra)
      (by unfold Fr; xent) hst rfl rfl rfl rfl h14t h15t trivial hlo1
      (by show x.lo.toNat + (1792 + 16) ≤ s.regs.rsp.toBitVec.toNat; omega) ⟨hA, hD⟩ ?_
    intro s2 v2 σ2 g2 hm2 _ hg2 hlo2
    have henv2 : σ2.env = x.σ.env := pinC_env hm2
    have hgb : A.P.gateBefore x.r x.σ = .ok ((), σ2) := by
      refine (hM.before_yes x.σ x.r env0 hw0 hV0' hdec hyes).trans ?_
      have h := hm2
      dsimp only [fvxR] at h
      rw [hfv x.σ g1] at h
      exact h
    unfold Fr
    refine wpS_facts hP hlo2 (S := x.S) (B := x.B) (d := x.d) (σ := σ2) (g := g2) (by xent)
      (fun hI2 _ _ _ => ?_)
    have htop2 : A.top x.S x.B g2 = A.top x.S x.B x.g := (hTop _ _ _ _ _ _ hg2 henv2 hI1 hI2).trans htop1
    have hl2 := rl_grows hl1 hg2
    have hc2 : σ2.cur = x.σ.cur := pinC_cur hm2
    have hcur2 := A.cur_grows hcur1 hg2 hc2
    xrun hk
    refine wpS_callX A (kind_am hK) X86WP.tgt_label ⟨x.S, x.B, x.d, σ2, g2, x.lo, ⟨x.k, x.r⟩⟩
      (((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)
      (by xent) hst.al rfl h14t h15t ⟨by rw [hc2]; exact hdi, hkn, hk32, hsh, ⟨hat.1, (hat.2.grows A.toIface hl hg1).grows A.toIface hl1 hg2⟩, hl2, hcur2⟩ hlo2 ?_ ⟨hA, hD⟩ htb hst.area ?_ ?_
    · have := hst.nat
      show x.lo.toNat + (4096 + 8) ≤ (s.regs.rsp.toBitVec - 8#64).toNat
      omega
    · intro ra' a' s' hends hm'
      exact Runs.done (hup a' s' (hends.trans rfl rfl ⟨rfl, rfl, rfl, rfl⟩) (by xdrop hm'))
    intro s3 v3 σ3 g3 hm3 _ hg3 hlo3
    have hl3 := rl_grows hl2 hg3
    refine wpS_facts hP hlo3 (S := x.S) (B := x.B) (d := x.d) (σ := σ3) (g := g3) (by xent)
      (fun _ _ hw3 hV3 => ?_)
    obtain ⟨env3, hV3⟩ := hV3
    have hVa : ∀ g', EnvOKV (stOR A σ3) (A.fv σ3 g') env3 := fun g' => by rw [hfv σ3 g', ← hfv σ3 g3]; exact hV3
    have hV3' : EnvOKV (stOR A σ3) (view σ3) env3 := by rw [← hfv σ3 g3]; exact hV3
    xrun hk
    refine dg_call hT hup X86WP.tgt_label x.S x.B x.d x.lo () (σ := σ3) (g := g3) (ra0 := ra)
      (by unfold Fr; xent) hst rfl rfl rfl rfl h14t h15t trivial hlo3
      (by show x.lo.toNat + (256 + 16) ≤ s.regs.rsp.toBitVec.toNat; omega) ⟨hA, hD⟩ ?_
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
      rw [h14t]; exact RdOK.of_wr (hD.1.sub 704 1 (by omega))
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
    refine dg_call hF hup X86WP.tgt_label x.S x.B x.d x.lo w1.toNat (σ := σ3) (g := g4) (ra0 := ra)
      (by unfold ACellsR Fr; rw [hVb, ← h14t]; xent) hst rfl rfl rfl rfl h14t h15t ⟨zext_w w1, hl1⟩ hlo4
      (by show x.lo.toNat + (32 + 16) ≤ s.regs.rsp.toBitVec.toNat; omega) ⟨hA, hD⟩ ?_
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
    refine dg_call hF hup X86WP.tgt_label x.S x.B x.d x.lo w2.toNat (σ := σ3) (g := g5) (ra0 := ra)
      (by unfold Fr; xent) hst rfl rfl rfl rfl h14t h15t ⟨zext_w w2, hl2⟩ hlo5
      (by show x.lo.toNat + (32 + 16) ≤ s.regs.rsp.toBitVec.toNat; omega) ⟨hA, hD⟩ ?_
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
    have hg02 : A.Grows x.σ x.g σ2 g2 := A.grows_trans hg1 hg2
    xend
    refine gate_ret (p := ((σ2, g2), (σ3, g6))) ⟨hgb, hm3,
      hM.after_yes σ3 x.r env3 hw3 hV3' (A.rl_dec hl3) htab hbyte hstr hof, hg02, hg36, A.grows_trans hg02 hg36,
      htop2, hI2⟩ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ?_
    rw [harea]
    have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (pointsTo64_memRegion _ _)))) hm
    exact Satisfies.mono (Entails.of_eq (by ac_rfl)) hm'

end Region

end DeclGate

open DeclGate in
/-- **`decl_gate` meets its contract** (`gateC`, with the table of `nat_op_certify` lent), on every host that holds its
code, given the contracts of its callees, the two facts of the view and the model's two gates. -/
theorem declGate_meets [XHost] {A : ArmsIR} {T : Tables2} {k : Nat} (hk : XInfixAt DeclGate.code k)
    (hP : PinsCIR A T) (hfv : AtDeclR A) (hGE : DivModPin.GrowsExt A) (hTop : TopKeep A) (hByte : LitByteLaw A)
    (hM : GateModel A) (hN16 : gN gH 16 = some stringName) (hN100 : gN gH 100 = some stringOfByteArrayName)
    (hS : (storesA A).Meets 0 (Kraken.Labels.label! "decl_stores_string"))
    (hC : (strCertPinA A).Meets 0 (Kraken.Labels.label! "str_cert_pin"))
    (hK : (kindXC A.toIface none).Meets 0 (Kraken.Labels.label! "decl_kind"))
    (hT : (envTestA A strTableOk).Meets 0 (Kraken.Labels.label! "str_table_ok"))
    (hF : (findA A).Meets 0 (Kraken.Labels.label! "env_find")) :
    (gateXC A.toIface).Meets 0 (Kraken.Labels.label! "decl_gate") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  rw [show memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 = emp from memRegion_zero _, emp_sepConj] at hmem
  have hmem' : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ACellsR A x.S x.B x.d x.σ x.g ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ NatOpTblCells ∗ R := by
    refine Satisfies.mono ?_ hmem
    show (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((ACellsR A x.S x.B x.d x.σ x.g ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ NatOpTblCells) ∗ R ⊢ _
    exact Entails.of_eq (by ac_rfl)
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk hP hfv hGE hTop hByte hM hN16 hN100 hS hC hK hT hF x R ra t hargs hacc hal) .entry rfl
    ⟨rfl, hdf⟩ hmem'

end

end ConLecheX86.F2.Prove.F9.Sg
