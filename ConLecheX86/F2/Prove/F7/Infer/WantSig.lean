import ConLecheX86.F2.Prove.F7.Infer.WantModel
import ConLecheX86.F2.Prove.F7.Infer.BodyRet
import X86WP.Loop.Tactic
import X86WP.Heap.Narrow
import ConLecheX86.F2.Prove.F7.Infer.Frame
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLeche.Cached (peelFuel)

namespace ConLecheX86.F2.Prove.F7.Infer.Body
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

/-! ## The contract -/

/-- The registers of `infer_body` at a lambda with the wanted type `P` (`0`: none) in the upper half of `rsi`. -/
def lamRegs (P : Handle) (σ : RState) (x : HFD) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.i ∧ t.regs.rsi.toBitVec.toNat = P * 2 ^ 32 ∧ t.regs.rdx.toBitVec.toNat = x.d ∧
    x.f = false ∧ LiveE σ.store x.i ∧ (P = 0 ∨ LiveE σ.store P) ∧
    ∃ ty b, σ.store.viewE? x.i = some (.lam ty b)

/-- The answer: the handle in the lower half of `rax`, the flag in bit 32. -/
def resW (v : Handle × Bool) (σ' : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v.1 + v.2.toNat * 2 ^ 32 ∧ LiveE σ'.store v.1

section
variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **`infer_body` at a lambda with the wanted type `P`**, at rank `n`. -/
def lamWC (P : Handle) (n : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) :=
  rmC (ConLecheX86.F2.Prove.F7.KView.withEnv W) { regs := lamRegs P, res := resW }
    (fun x fe e => inferLamWHF2 (probeU fe e .infer) (K fe n e) x.d P x.i) n

/-- The binder arm's model: the arrow's is `infer_body`'s with the flag `false`, the lambda's has the wanted type. -/
def armM (pi : Bool) (P : Handle) (n : Nat) (x : HFD) (fe : EnvV) (e : Bool) : RM (Handle × Bool) :=
  if pi then Bind.flagF (bodyM L K n x fe e) else inferLamWHF2 (probeU fe e .infer) (K fe n e) x.d P x.i

/-- The form whose outcome the binder arm reaches. -/
def armC (pi : Bool) (P : Handle) (n : Nat) : Contract (KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) :=
  rmC (ConLecheX86.F2.Prove.F7.KView.withEnv W) { regs := lamRegs P, res := resW } (armM L K pi P n) n

/-! ## The outcomes compared -/

/-- An outcome of the arm for an answer with the flag `false` is `bodyC`'s, when the models agree. -/
theorem armC_out_body {pi : Bool} {P : Handle} {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD}
    {R : SepProp} {ra : Int64} {t : MachineData}
    (hM : armM L K pi P n y.a y.fe y.e y.σ = Bind.flagF (bodyM L K n y.a y.fe y.e) y.σ) {st : MachineState}
    (h : (armC L W K pi P n).Outcome 0 y R ra t st) : (bodyC L W K n).Outcome 0 y R ra t st := by
  rcases h with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, -⟩ | h
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono
      (fun _ h => h) (fun _ h => SepProp.Satisfies.mono (sepConj_mono_left ?_) h) h) hmem⟩, hk, trivial⟩
    refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' => sepExists_elim fun φ' =>
      SepProp.pure_elim ?_
    rintro ⟨hm, ⟨hax, hl⟩, hrest⟩
    have hm' : armM L K pi P n y.a y.fe y.e y.σ = .ok (v, σ') := hm
    rw [hM] at hm'
    obtain ⟨hb, hfl⟩ := Bind.flagF_ok hm'
    refine X86WP.Heap.Entails.sepExists_right v.1 (X86WP.Heap.Entails.sepExists_right σ'
      (X86WP.Heap.Entails.sepExists_right x' (X86WP.Heap.Entails.sepExists_right φ'
        (SepProp.pure_intro ⟨hb, ⟨?_, hl⟩, hrest⟩))))
    have hax' : st.data.regs.rax.toBitVec.toNat = v.1 + v.2.toNat * 2 ^ 32 := hax
    rw [hfl] at hax'
    simpa using hax'
  · exact Or.inr h

/-- **What the λ arm proves at `io = 0`** with the wanted type `P`: from `infer_body__lam` in the state the dispatch leaves,
the wanted type still in the upper half of `rsi`. -/
def LamGoal (P : Handle) (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp)
    (ra : Int64) (t : MachineData) (ty b : Handle) : Prop :=
  ∀ s, ArmPre W n y t (.lam ty b) s → s.regs.rsi.toBitVec.toNat = P * 2 ^ 32 → ∀ m, m ⊨ ArmMem W y R ra t →
    Runs (Kraken.Labels.label! "infer_body__lam") { s with dmem := m } ((armC L W K false P n).Outcome 0 y R ra t)

/-- What the λ arm proves for `infer_body` itself (no wanted type: `rsi` is `io`), both values of `io`. -/
def LamGoalB (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp)
    (ra : Int64) (t : MachineData) (ty b : Handle) : Prop :=
  ∀ s, ArmPre W n y t (.lam ty b) s → s.regs.rsi.toBitVec.toNat = y.a.f.toNat → ∀ m, m ⊨ ArmMem W y R ra t →
    Runs (Kraken.Labels.label! "infer_body__lam") { s with dmem := m } ((bodyC L W K n).Outcome 0 y R ra t)

/-! ## The return with a flag -/

/-- **The registers at `infer_body__ret`** with an answer `v` of the arm. -/
def RetPreW (pi : Bool) (P : Handle) (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD)
    (t : MachineData) (v : Handle × Bool) (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat)
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88#64 ∧ s.df = false ∧ Kept t s ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.rax.toBitVec.toNat = v.1 + v.2.toNat * 2 ^ 32 ∧
    EntryOK W n y t ∧ armM L K pi P n y.a y.fe y.e y.σ = .ok (v, σ') ∧ LiveE σ'.store v.1 ∧
    KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x' σ' ∧
    KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x' ∧ y.σ.store.Ext σ'.store ∧ φ' ≤ y.φ ∧
    ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img

/-- What `infer_body__ret` proves for the arm. -/
def RetGoalW (pi : Bool) (P : Handle) (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp)
    (ra : Int64) (t : MachineData) : Prop :=
  ∀ v σ' x' φ' s, RetPreW L W K pi P n y t v σ' x' φ' s → ∀ m, m ⊨ RetMem W y R ra t x' φ' →
    Runs (Kraken.Labels.label! "infer_body__ret") { s with dmem := m } ((armC L W K pi P n).Outcome 0 y R ra t)

def bretW_cuts (pi : Bool) (P : Handle) (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp)
    (ra : Int64) (t : MachineData) (v : Handle × Bool) (σ' : RState)
    (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat) : Cuts Unit where
  lab | () => "infer_body__ret"
  pre | () => RetPreW L W K pi P n y t v σ' x' φ'
  mem | () => fun _ => SepProp.Satisfies (RetMem W y R ra t x' φ')
  meas | () => fun _ => 0

theorem bretW_region {k : Nat} (hk : XInfixAt InferBody.code k) (pi : Bool) (P : Handle) (n : Nat)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (v : Handle × Bool) (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat) :
    (bretW_cuts L W K pi P n y R ra t v σ' x' φ').Region ((armC L W K pi P n).Outcome 0 y R ra t) () := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hax, hentry, hmod, hlive, hrep, hgeo, hext, hφ, hext_pk⟩ := hpre
  obtain ⟨hS14, hB15, hal, hlim, harea, hlo, -, -, -, -⟩ := hentry
  have hb := bret_t_of_s hsp
  have ht88 : 88 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 88 := by rw [hsp]; exact bret_sub88 ht88
  have h88' : y.lo.toNat + 88 ≤ (s.regs.rsp.toBitVec + 88#64).toNat := by
    rw [← hb]; unfold cStackSlack at hlo; lia
  have hb88 : s.regs.rsp.toBitVec.toNat + 88 < 2 ^ 64 := by have := harea.2.1; lia
  refine bret_wpS_ent (P' := bret_FrameS ra t s.regs.rsp.toBitVec ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x' ∗
      KnotWords y.S y.lim φ' y.e ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)) ?_ ?_
  · simp only [RetMem]
    rw [bret_frame_rel hb, ← hsp]
    exact SepProp.entails_refl _
  simp only [bret_FrameS]
  obtain ⟨hsr, hsw⟩ : StackAt 88 t.regs.rsp.toBitVec := harea.guard (by unfold cStackSlack at hlo; lia)
  rw [hb] at hsr hsw
  xrun hk
  xend
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret (ConLecheX86.F2.Prove.F7.KView.withEnv W) v σ' x' φ' ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨hmod, ⟨hax, hlive⟩, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  · show _ = t.regs.rsp.toBitVec + 8#64
    rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · rw [hb]
    refine bret_mem (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
      (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec)
      (A := KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x') (B := KnotWords y.S y.lim φ' y.e)
      (C := { regs := lamRegs P, res := resW : KSig HFD (Handle × Bool) }.xcells y.a)
      h88' hb88
      (SepProp.Satisfies.mono ?_ hm)
    xent

theorem body_retW {k : Nat} (hk : XInfixAt InferBody.code k) (pi : Bool) (P : Handle) (n : Nat)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) :
    RetGoalW L W K pi P n y R ra t := by
  intro v σ' x' φ' s hpre m hm
  exact (bretW_cuts L W K pi P n y R ra t v σ' x' φ').runs_label
    (fun _ => bretW_region L W K hk pi P n y R ra t v σ' x' φ') () rfl (s := { s with dmem := m }) hpre hm

end

/-! ## The telescope of both binder kinds -/

namespace Bind

/-- The telescope with the wanted type: an arrow's is `inferPisHF2` with the flag `false`. -/
def teleWH (pi : Bool) (k : KnotH) (d : Nat) (P : Handle) (fuel : Nat) (t : Handle) (n : Nat) (fvs : Array Handle)
    (stk : List Handle) : RM (Handle × Bool) :=
  if pi then flagF (inferPisHF2 k d fuel t n fvs stk) else inferLamsWHF2 k d P fuel t n fvs stk

/-- The leaf. -/
def leafWH (pi : Bool) (k : KnotH) (d : Nat) (P : Handle) (t : Handle) (n : Nat) (fvs : Array Handle)
    (stk : List Handle) : RM (Handle × Bool) :=
  if pi then flagF (inferPisLeafHF2 k d t n fvs stk) else inferLamsLeafWHF2 k d P t n fvs stk

theorem flagF_congr {m m' : RM Handle} {σ σ' : RState} (h : m σ = m' σ') : flagF m σ = flagF m' σ' := by
  cases hm : m σ with
  | error e =>
    rw [hm] at h
    show (m >>= _) σ = (m' >>= _) σ'
    rw [RM.bind_err hm, RM.bind_err h.symm]
  | ok p =>
    obtain ⟨v, σ₁⟩ := p
    rw [hm] at h
    rw [flagF_of hm, flagF_of h.symm]

section Steps
variable {k : KnotH} {d : Nat} {P : Handle}

theorem armW_open {L : Lim2} {K : EnvV → Nat → Bool → KnotH} {m : Nat} {x : HFD} {fe : EnvV} {el pi : Bool}
    {ty b tty w u fv : Handle} {σ σ1 σ2 σ3 : RState} (hf : x.f = false)
    (hv : σ.store.viewE? x.i = some (mkB pi ty b)) (h1 : (K fe m el).infer x.d ty σ = .ok (tty, σ1))
    (h2 : (K fe m el).whnf x.d tty σ1 = .ok (w, σ2)) (h3 : σ2.store.viewE? w = some (.sort u))
    (hs : σ2.strict = false) (hw : σ2.store.WF2) (hT : (σ2.store.viewE? ty).isSome)
    (h4 : openC opF2 x.d ty true σ2 = .ok (fv, σ3)) :
    armM L K pi P m x fe el σ =
      under σ2.store.ctx (nestLenH (probeU fe el .infer) pi peelFuel b 1 >>= fun c => teleWH pi (K fe m el) x.d P c b 1 [fv].toArray [if pi then u else ty]) (putCtx σ3 (ctxAt x.d fv σ2.store.ctx)) := by
  cases pi
  · have hv' : σ.store.viewE? x.i = some (.lam ty b) := hv
    have h := openW_run (pk := probeU fe el .infer) (P := P) hv' h1 h2 h3 hs hw hT h4
    simp only [armM, teleWH, Bool.false_eq_true, ↓reduceIte]
    exact h
  · refine ((flagF_congr ?_).trans (flagF_under _ _ _)).trans (by rw [flagF_bind]; rfl)
    rw [bodyM_false hf hv (by simp [mkB, tagOf]) (by simp [mkB, tagOf])]
    exact open_run hv h1 h2 h3 hs hw hT h4

theorem teleW_step {pi : Bool} {f n : Nat} {t ty b tyo tty w u fv : Handle} {fvs stk : List Handle}
    {σ σ1 σ2 σ3 σ4 : RState} (hv : σ.store.viewE? t = some (mkB pi ty b))
    (h1 : instListRevHF2 ty fvs.toArray 0 σ = .ok (tyo, σ1)) (h2 : k.infer (d + n) tyo σ1 = .ok (tty, σ2))
    (h3 : k.whnf (d + n) tty σ2 = .ok (w, σ3)) (h4 : σ3.store.viewE? w = some (.sort u))
    (hs : σ3.strict = false) (hw : σ3.store.WF2) (hT : (σ3.store.viewE? tyo).isSome)
    (h5 : openC opF2 (d + n) tyo false σ3 = .ok (fv, σ4)) :
    teleWH pi k d P (f + 1) t n fvs.toArray stk σ =
      under σ3.store.ctx (teleWH pi k d P f b (n + 1) (fvs ++ [fv]).toArray ((if pi then u else ty) :: stk)) (putCtx σ4 (ctxAt (d + n) fv σ3.store.ctx)) := by
  cases pi
  · exact lamsW_step hv h1 h2 h3 h4 hs hw hT h5
  · exact (flagF_congr (tele_step hv h1 h2 h3 h4 hs hw hT h5)).trans (flagF_under _ _ _)

theorem teleW_leaf {pi : Bool} {n : Nat} {t : Handle} {fvs : Array Handle} {stk : List Handle} {σ : RState} :
    teleWH pi k d P 0 t n fvs stk σ = leafWH pi k d P t n fvs stk σ := by
  cases pi
  · exact lamsW_leaf
  · exact flagF_congr (tele_leaf (pi := true))

/-! ## The length of the nest, step by step -/

theorem nextH_run {pi : Bool} {t : Handle} {v : NodeE} {σ : RState} (hv : σ.store.viewE? t = some v) :
    nestNextH pi t σ = .ok ((match v with | .forallE _ b => if pi then some b else none | .lam _ b => if pi then none else some b | _ => none), σ) := by
  unfold nestNextH
  rw [bok (viewE_run hv)]
  cases v <;> rfl

variable {pk : Handle → RM (Option Handle)}

/-- The fuel is out. -/
theorem nest_out {pi : Bool} {t : Handle} {n : Nat} {σ : RState} : nestLenH pk pi 0 t n σ = .ok (n - 1, σ) := rfl

/-- The rest is no binder of the nest's kind. -/
theorem nest_kind {pi : Bool} {f : Nat} {t : Handle} {n : Nat} {v : NodeE} {σ : RState} (hv : σ.store.viewE? t = some v) (hne : ∀ ty b, v ≠ mkB pi ty b) :
    nestLenH pk pi (f + 1) t n σ = .ok (n - 1, σ) := by
  unfold nestLenH
  rw [bok (nextH_run hv)]
  cases pi <;> cases v <;> first | rfl | exact absurd rfl (hne _ _)

/-- One binder more, the nest goes on. -/
theorem nest_more {pi : Bool} {f : Nat} {t ty b : Handle} {n : Nat} {σ : RState} (hv : σ.store.viewE? t = some (mkB pi ty b))
    (he : nestEndH pk t n σ = .ok (false, σ)) : nestLenH pk pi (f + 1) t n σ = nestLenH pk pi f b (n + 1) σ := by
  conv => lhs; unfold nestLenH
  rw [bok (nextH_run hv)]
  cases pi <;>
    (show (nestEndH pk t n >>= fun e => if e = true then pure (n - 1) else nestLenH pk _ f b (n + 1)) σ = _
     rw [bok he]; rfl)

/-- The nest ends at a rest of its kind. -/
theorem nest_end {pi : Bool} {f : Nat} {t ty b : Handle} {n : Nat} {σ : RState} (hv : σ.store.viewE? t = some (mkB pi ty b))
    (he : nestEndH pk t n σ = .ok (true, σ)) : nestLenH pk pi (f + 1) t n σ = .ok (n - 1, σ) := by
  unfold nestLenH
  rw [bok (nextH_run hv)]
  cases pi <;>
    (show (nestEndH pk t n >>= fun e => if e = true then pure (n - 1) else nestLenH pk _ f b (n + 1)) σ = _
     rw [bok he]; rfl)

theorem end_near {t : Handle} {n : Nat} {σ : RState} (h : n ≤ 64) : nestEndH pk t n σ = .ok (false, σ) := by
  unfold nestEndH; rw [ite_eq_left h]; rfl

theorem end_open {t : Handle} {n : Nat} {σ : RState} (h : 64 < n) (hl : σ.store.lbr t ≠ 0) : nestEndH pk t n σ = .ok (false, σ) := by
  unfold nestEndH; rw [ite_eq_right (by lia)]
  show (if σ.store.lbr t ≠ 0 then (pure false : RM Bool) else (do let o ← pk t; pure o.isSome)) σ = _
  rw [ite_eq_left hl]; rfl

theorem end_kept {t : Handle} {n : Nat} {σ : RState} {o : Option Handle} (h : 64 < n) (hl : σ.store.lbr t = 0) (hp : pk t σ = .ok (o, σ)) :
    nestEndH pk t n σ = .ok (o.isSome, σ) := by
  unfold nestEndH; rw [ite_eq_right (by lia)]
  show (if σ.store.lbr t ≠ 0 then (pure false : RM Bool) else (do let o ← pk t; pure o.isSome)) σ = _
  rw [ite_eq_right (by simpa using hl), bok hp]; rfl

/-- The same rest, asked in two ways. -/
theorem bind_same {α β : Type} {m m' : RM α} {f : α → RM β} {σ : RState} (h : m σ = m' σ) : (m >>= f) σ = (m' >>= f) σ := by
  cases hm : m σ with
  | error e => rw [RM.bind_err hm, RM.bind_err (h.symm.trans hm)]
  | ok p => obtain ⟨v, σ₁⟩ := p; rw [bok hm, bok (h.symm.trans hm)]

end Steps

end Bind

end

end ConLecheX86.F2.Prove.F7.Infer.Body
