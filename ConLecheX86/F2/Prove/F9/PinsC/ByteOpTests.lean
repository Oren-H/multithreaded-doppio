import ConLecheX86.F2.Prove.F9.PinsC.ByteEnvIface
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.M4a.NamesLink

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.F1.Decl (DeclCells DeclRd)

namespace ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC

variable [XHost]

/-- A contract from another one with the same entry, where the memory step of the return may use the inner contract's
fact on the return registers. -/
theorem meets_refine_res {α β : Type} {c1 : Contract α} {c2 : Contract β} {d : Nat} {entry : Int64}
    (h : c1.Meets d entry)
    (hpre : ∀ (y : β) (t : MachineData) (m : Mem 64) (R : SepProp), c2.args y t.noMem →
      c2.acc y t.noMem → m ⊨ c2.pre y t.noMem ∗ R →
      ∃ (x : α) (F : SepProp), (c2.pre y t.noMem ⊢ c1.pre x t.noMem ∗ F) ∧ c1.args x t.noMem ∧
        c1.acc x t.noMem ∧
        (∀ s, c1.res x t.noMem s → c1.post x t.noMem s ∗ F ⊢ c2.post y t.noMem s) ∧
        (∀ s, c1.res x t.noMem s → c2.res y t.noMem s) ∧
        (∀ a s, c1.ends x t.noMem a s → c2.ends y t.noMem a s)) :
    c2.Meets d entry := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hsat : t.dmem ⊨ c2.pre y t.noMem ∗ R := satisfies_of_sep_right (Std.ExtHashMap.sep_mono (fun _ h => h)
    (fun _ h => satisfies_of_sep_right h) hm)
  obtain ⟨x, F, hpe, hxa, hxacc, hpo, hres, hends⟩ := hpre y t t.dmem R hargs hacc hsat
  have e1 : c2.pre y t.noMem ∗ R ⊢ c1.pre x t.noMem ∗ (F ∗ R) := by
    rw [← sepConj_assoc]; exact sepConj_mono_left hpe
  refine h.use (x := x) (R := F ∗ R) ⟨hal, hdf, Std.ExtHashMap.sep_mono (fun _ h => h)
    (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => SepProp.Satisfies.mono e1 h) h) hm⟩ hxa hxacc hstk ?_
  intro st ho
  apply Eventually.done
  rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono
      (fun _ h => h) (fun _ h => SepProp.Satisfies.mono ?_ h) h) hmem⟩, hk, hres _ hr⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (hpo _ hr)
  · refine Or.inr ⟨hends _ _ he, SepProp.Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

variable (A : ArmsIR)

/-- The model of a test: `f` at the environment that the view stands for, the state kept. -/
def envTM {α : Type} (f : α → Env → Bool) (x : AArgsR A α) : Except Exit (Bool × DS A.C) :=
  match (A.fv x.σ x.g).decode (stOR A x.σ) with
  | some env => .ok (f x.a env, x.σ)
  | none => .error .exhausted

/-- **A test of the environment in the arms' callee form.** -/
def envTC {α : Type} (nd : Nat) (regs : AArgsR A α → MachineData → Prop) (res : Bool → DS A.C → MachineData → Prop)
    (f : α → Env → Bool) : Contract (AArgsR A α) :=
  amCR A { regs := regs, res := res, need := nd } (envTM A f)

variable {A}

theorem envTM_ok {α : Type} {f : α → Env → Bool} {x : AArgsR A α} {b : Bool} {σ' : DS A.C}
    (h : envTM A f x = .ok (b, σ')) :
    ∃ env, (A.fv x.σ x.g).decode (stOR A x.σ) = some env ∧ b = f x.a env ∧ σ' = x.σ := by
  unfold envTM at h
  split at h
  · rename_i env he
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨env, he, h.1.symm, h.2.symm⟩
  · exact absurd h (by simp)

theorem envTC_post {α : Type} {nd : Nat} {regs : AArgsR A α → MachineData → Prop}
    {res : Bool → DS A.C → MachineData → Prop} {f : α → Env → Bool} {y : AArgsR A α} {t s : MachineData} {env : Env}
    (g' : A.G) (hd : (A.fv y.σ y.g).decode (stOR A y.σ) = some env) (hr : res (f y.a env) y.σ s)
    (hg : A.Grows y.σ y.g y.σ g') :
    (ACellsR A y.S y.B y.d y.σ g' ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
      (envTC A nd regs res f).post y t s :=
  fun hh hp => ⟨f y.a env, (y.σ, g'), pure_intro ⟨by simp only [envTM, hd], hr, hg⟩ hh hp⟩

/-- **A check of the concrete cells is a test over the arms' view**: `m` is `f` at the ghost's environment. -/
theorem envTC_of_q {T : Tables2} (hP : PinsCIR A T) {α β : Type} {sig : QSig T β} {m : QX T → β → Option Bool}
    {l : Int64} (h : (qC sig m).Meets 0 l) {nd : Nat} (hn : sig.need ≤ nd)
    {regs : AArgsR A α → MachineData → Prop} {f : α → Env → Bool} (ga : α → β)
    (hxc : ∀ b, sig.xcells b = emp) (hxa : ∀ b, sig.xacc b)
    (hreg : ∀ (x : AArgsR A α) (t : MachineData) (x1 : QX T), x1.st = stOR A x.σ → QRep x1 → regs x t →
      sig.regs x1 (ga x.a) t ∧ ∀ b, m x1 (ga x.a) = some b → b = f x.a x1.env) :
    (envTC A nd regs resZ f).Meets 0 l := by
  refine meets_refine_res h ?_
  intro y t mm R hargs hacc hsat
  obtain ⟨h14, h15, hr, hlo, hneed⟩ := hargs
  obtain ⟨⟨hA, hD⟩, hsa⟩ := hacc
  have hH : VHeldR A y.S y.B y.σ y.g := by
    have h := hsat
    simp only [envTC, amCR, ACellsR] at h
    exact vheld_ofR A h (by xent)
  obtain ⟨x1, F1, hV1, hS1, hB1, hst1, hfv1, hlo1, hrep1, hacc1, hchk1, -⟩ := hP.split y.S y.B y.σ y.g y.lo hlo hH
  obtain ⟨hr1, hmf⟩ := hreg y t.noMem x1 hst1 hrep1 hr
  have hdec : (A.fv y.σ y.g).decode (stOR A y.σ) = some x1.env := by
    rw [← hst1, ← hfv1]; exact hrep1.okv.decode
  refine ⟨⟨x1, ga y.a⟩, DeclCells y.S y.d ∗ F1, ?_, ⟨by rw [hS1]; exact h14, by rw [hB1]; exact h15, hr1, hrep1, ?_⟩,
    ⟨hacc1 hA, hxa _, by rw [hlo1]; exact hsa⟩, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  · simp only [envTC, amCR, qC, ACellsR, hxc, emp_sepConj]
    rw [hlo1]
    refine entails_trans (sepConj_mono_left (sepConj_mono_right hV1)) ?_
    exact Entails.of_eq (by ac_rfl)
  · show x1.lo.toNat + sig.need ≤ _
    rw [hlo1]; exact Nat.le_trans (Nat.add_le_add_left hn _) hneed
  · intro s hres
    obtain ⟨b, hb, hrb⟩ := hres
    simp only [qC, hxc, emp_sepConj, sepExists_sepConj]
    refine sepExists_elim fun x' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun ⟨hcs, hrep'⟩ => ?_
    obtain ⟨g', hcl, hgr, -, -⟩ := hchk1 x' hcs hrep'
    refine entails_trans ?_ (envTC_post (nd := nd) (regs := regs) (res := resZ) (f := f) (y := y) (t := t.noMem)
      (s := s) (env := x1.env) g' hdec ?_ hgr)
    · simp only [ACellsR]
      rw [hlo1]
      refine entails_trans (Entails.of_eq (show _ = (QCells x' ∗ F1) ∗ (DeclCells y.S y.d ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) by ac_rfl)) ?_
      refine entails_trans (sepConj_mono_left hcl) ?_
      exact Entails.of_eq (by ac_rfl)
    · rw [← hmf b hb]
      unfold resZ
      have h1 : s.regs.rax.toBitVec = if b then 1#64 else 0#64 := hrb
      rw [h1]
      cases b <;> simp

/-- **`env_find` is a test over the arms' view**: its answer is nonzero exactly where the environment holds the
constant. The argument is a name node's handle with the name it stands for. -/
theorem envTC_of_find {T : Tables2} (hP : PinsCIR A T) {l : Int64}
    (h : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 l) {nd : Nat} :
    (envTC A nd (fun (x : AArgsR A (Handle × Name)) t => t.regs.rdi.toBitVec.toNat = x.a.1 ∧
        (∃ v, (stOR A x.σ).node? x.a.1 = some (.n v)) ∧ (stOR A x.σ).decodeN x.a.1 = some x.a.2) resNZ
      (fun a env => (env.find? a.2).isSome)).Meets 0 l := by
  refine meets_refine_res h ?_
  intro y t mm R hargs hacc hsat
  obtain ⟨h14, h15, ⟨hdi, hnode, hdN⟩, hlo, hneed⟩ := hargs
  obtain ⟨⟨hA, hD⟩, hsa⟩ := hacc
  have hH : VHeldR A y.S y.B y.σ y.g := by
    have h := hsat
    simp only [envTC, amCR, ACellsR] at h
    exact vheld_ofR A h (by xent)
  obtain ⟨x1, F1, hV1, hS1, hB1, hst1, hfv1, hlo1, hrep1, hacc1, hchk1, -⟩ := hP.split y.S y.B y.σ y.g y.lo hlo hH
  have hdec : (A.fv y.σ y.g).decode (stOR A y.σ) = some x1.env := by
    rw [← hst1, ← hfv1]; exact hrep1.okv.decode
  have hQA := hacc1 hA
  refine ⟨⟨x1.st, x1.V, x1.img, x1.e, y.a.1, 0, x1.f⟩, (T.cells x1.S x1.tv ∗
      ConLecheX86.Prove.F9.PinsC.LimitCell x1.S x1.lim ∗ ConLecheX86.Prove.F9.PinsB.HCells x1.S x1.hs ∗
      ConLecheX86.Prove.F9.PinsC.WalkArea x1.S x1.gen x1.wb x1.ws ∗ ConLecheX86.Prove.Store.LitCell x1.S x1.lr ∗ ConLecheX86.F2.Prove.F9.PinsC.MemoCells x1.S x1.num) ∗ (F1 ∗ DeclCells y.S y.d ∗
      memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)), ?_,
    ⟨⟨hrep1.img, hrep1.env, by rw [hst1]; exact hnode, hdi⟩, hrep1.fuel⟩, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  · simp only [envTC, amCR, ACellsR, ConLecheX86.F2.Prove.Env.envFindC]
    refine entails_trans (sepConj_mono_left (sepConj_mono_right hV1)) ?_
    rw [h14, h15, ← hS1, ← hB1]
    simp only [QCells]
    exact Entails.of_eq (by ac_rfl)
  · simp only [ConLecheX86.F2.Prove.Env.envFindC]
    rw [h14, h15, ← hS1, ← hB1]
    exact ⟨hQA.1, hQA.2.2.1⟩
  · intro s hres
    simp only [ConLecheX86.F2.Prove.Env.envFindC, sepExists_sepConj] at hres ⊢
    refine sepExists_elim fun f' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun hf' => ?_
    have hcs : CheckStep x1 { x1 with f := f' } := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hf', rfl, rfl, rfl, rfl⟩
    have hrep' : QRep { x1 with f := f' } :=
      { hrep1 with fuel := Nat.lt_of_le_of_lt hf' hrep1.fuel }
    obtain ⟨g', hcl, hgr, -, -⟩ := hchk1 _ hcs hrep'
    refine entails_trans ?_ (envTC_post (nd := nd) (res := resNZ)
      (regs := fun (x : AArgsR A (Handle × Name)) t => t.regs.rdi.toBitVec.toNat = x.a.1 ∧
        (∃ v, (stOR A x.σ).node? x.a.1 = some (.n v)) ∧ (stOR A x.σ).decodeN x.a.1 = some x.a.2)
      (f := fun a env => (env.find? a.2).isSome) (y := y) (t := t.noMem) (s := s) (env := x1.env) g' hdec ?_ hgr)
    · simp only [ACellsR]
      refine entails_trans (Entails.of_eq (show _ = (QCells { x1 with f := f' } ∗ F1) ∗ (DeclCells y.S y.d ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) from ?_)) ?_
      · rw [h14, h15, ← hS1, ← hB1]
        simp only [QCells]
        ac_rfl
      refine entails_trans (sepConj_mono_left hcl) ?_
      exact Entails.of_eq (by ac_rfl)
    · have hiff := ConLecheX86.Link.findV_isSome_iff hrep1.okv (h := y.a.1) (N := y.a.2) (by rw [hst1]; exact hdN)
      show (s.regs.rax.toBitVec ≠ 0#64) ↔ (x1.env.find? y.a.2).isSome = true
      rw [← hiff]
      obtain ⟨hr, -⟩ := hres
      cases hfv : x1.V.findV x1.st y.a.1 with
      | none =>
        simp only [hfv] at hr
        simp [hr.1]
      | some c =>
        simp only [hfv] at hr
        simp [ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero hrep1.env hr]

end ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify
