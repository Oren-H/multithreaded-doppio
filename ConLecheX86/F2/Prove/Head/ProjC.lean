import ConLecheX86.F2.Prove.Head.Cuts
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.ReduceProjC
import ConLecheX86.Hand.Prove.F7.ProjLazyC
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig LiveE resOH fuelTop)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

structure RunT extends RunA where
  t : Handle

/-- `wm_run(rdi t, rsi d, rdx want, rcx sn, r8 i)`: `sn` and `i` are read when a field is wanted. -/
def RunT.regs (σ : RState) (x : RunT) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.t ∧ t.regs.rsi.toBitVec.toNat = x.d ∧ t.regs.rdx.toBitVec.toNat = x.want.toNat ∧
    LiveE σ.store x.t ∧ σ.store.lbr x.t = 0 ∧
    (x.want = true → t.regs.rcx.toBitVec.toNat = x.sn ∧ t.regs.r8.toBitVec.toNat = x.i ∧ (σ.store.decodeN x.sn).isSome)

/-- The answer of `wm_run`. -/
def resRun (v : Option (Handle × Bool)) (σ' : RState) (s : MachineData) : Prop :=
  match v with
  | none => s.regs.rax.toBitVec.toNat = 0
  | some (h, f) => s.regs.rax.toBitVec.toNat = h ∧ s.regs.rdx.toBitVec.toNat = f.toNat ∧ LiveE σ'.store h

/-- The answer of `wm_run` beside its flag. -/
def resRunT (v : Option (Handle × Bool)) (σ' : RState) (s : MachineData) : Prop :=
  match v with
  | none => s.regs.rax.toBitVec.toNat = 0
  | some (h, _) => s.regs.rax.toBitVec.toNat = h ∧ LiveE σ'.store h

/-- The flag of `wm_run`'s answer in `rdx`. -/
def flagRun (v : Option (Handle × Bool)) (s : MachineData) : Prop := ∀ h f, v = some (h, f) → s.regs.rdx.toBitVec.toNat = f.toNat

/-- The arguments of `wm_proj`: the projected term, the structure's name, the field's number, the bound of the free variables; a ghost: the rank that the
caller's run has (no run without a frame reads it). -/
structure PjA where
  pe : Handle
  sn : Handle
  i : Nat
  d : Nat
  rank : Nat

def PjA.regs (σ : RState) (x : PjA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.pe ∧ t.regs.rsi.toBitVec.toNat = x.sn ∧ t.regs.rdx.toBitVec.toNat = x.i ∧
    t.regs.rcx.toBitVec.toNat = x.d ∧ (σ.store.decodeN x.sn).isSome ∧ LiveE σ.store x.pe

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns)

/-- What a run is given by its arguments. -/
def runPA (n : Nat) (fe : EnvV) (e : Bool) (a : RunA) : WmP :=
  { fe := fe, eager := e, k := K fe n e, C := C fe e (K fe n e), d := a.d, want := a.want, sn := a.sn, i := a.i, rank := a.rank }

/-- What `wm_proj` is given: a run without a wish. -/
def projP (n : Nat) (fe : EnvV) (e : Bool) (x : PjA) : WmP :=
  { fe := fe, eager := e, k := K fe n e, C := C fe e (K fe n e), d := x.d, rank := x.rank }

/-- **The contract of `wm_run`.** Its flag says something only where a field is wanted: a run in `whnf_core`'s mode ends in `whnf_core`, which leaves any word in `rdx`. -/
noncomputable def wmRunC (nr n m : Nat) : Contract (KArgs (KView.withEnv W) RunT) :=
  { rmC (KView.withEnv W) { regs := RunT.regs, res := resRunT, need := nr } (fun x fe e => wmRunHF2 L (runPA K C n fe e x.toRunA) x.t) m with
    post := fun a t s => ∃∗ v : Option (Handle × Bool), ∃∗ σ' : RState, ∃∗ x' : KImg (KView.withEnv W), ∃∗ φ' : Nat,
      ⌜(wmRunHF2 L (runPA K C n a.fe a.e a.a.toRunA) a.a.t a.σ = .ok (v, σ') ∧ resRunT v σ' s ∧ KRep (KView.withEnv W) a.fe x' σ' ∧ KGeom (KView.withEnv W) a.x x' ∧
        a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ KPadsKept a.σ.store σ'.store a.x.img x'.img) ∧ (a.a.want = true → flagRun v s)⌝ ∗
      (KCells (KView.withEnv W) a.S a.B x' ∗ ConLecheX86.Prove.F7.KnotWords a.S a.lim φ' a.e ∗ SepProp.emp ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) }

variable {L W K C} in
/-- A return of `wm_run`. -/
theorem wmRunC.out_ret {nr n m : Nat} {a : KArgs (KView.withEnv W) RunT} {F : SepProp} {ra : Int64} {t st : MachineData}
    (v : Option (Handle × Bool)) (σ' : RState) (x' : KImg (KView.withEnv W)) (φ' : Nat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : (wmRunHF2 L (runPA K C n a.fe a.e a.a.toRunA) a.a.t a.σ = .ok (v, σ') ∧ resRunT v σ' st.noMem ∧ KRep (KView.withEnv W) a.fe x' σ' ∧
      KGeom (KView.withEnv W) a.x x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ KPadsKept a.σ.store σ'.store a.x.img x'.img) ∧ (a.a.want = true → flagRun v st.noMem))
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells (KView.withEnv W) a.S a.B x' ∗ ConLecheX86.Prove.F7.KnotWords a.S a.lim φ' a.e ∗ SepProp.emp ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ F)) : (wmRunC L W K C nr n m).Outcome 0 a F ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x' (Entails.sepExists_right φ' (SepProp.pure_intro hres))))

variable {L W K C} in
/-- **`wm_run` where a field is wanted**: the knot form with the flag. -/
theorem wmRunC.wished {nr n m : Nat} {entry : Int64} (h : (wmRunC L W K C nr n m).Meets 0 entry) :
    (rmC (KView.withEnv W) { regs := fun σ (x : RunT) t => RunT.regs σ x t ∧ x.want = true, res := resRun, need := nr }
      (fun x fe e => wmRunHF2 L (runPA K C n fe e x.toRunA) x.t) m).Meets 0 entry := by
  refine Contract.Meets.refine h ?_
  intro a t _ _ hargs hacc _
  obtain ⟨h1, h2, ⟨h3, hw⟩, h4⟩ := hargs
  refine ⟨a, SepProp.emp, by rw [sepConj_emp]; exact SepProp.entails_refl _, ⟨h1, h2, h3, h4⟩, hacc, ?_, fun _ h => h, fun _ _ h => h⟩
  intro s
  rw [sepConj_emp]
  refine Entails.sepExists_elim fun v => Entails.sepExists_elim fun σ' => Entails.sepExists_elim fun x' => Entails.sepExists_elim fun φ' => ?_
  refine Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x' (Entails.sepExists_right φ' (sepConj_mono_left ?_))))
  intro hh hp
  obtain ⟨hz, ⟨g1, g2, g3⟩, g4⟩ := hp
  refine ⟨hz, g1, ?_, g3⟩
  rcases v with _ | ⟨r, b⟩
  · exact g2
  · exact ⟨g2.1, g4 hw r b rfl, g2.2⟩

/-- **The contract of `wm_proj`.** -/
noncomputable def wmProjC (np n m : Nat) : Contract (KArgs (KView.withEnv W) PjA) :=
  rmC (KView.withEnv W) { regs := PjA.regs, res := resOH, need := np } (fun x fe e => wmProjHF2 L (projP K C n fe e x) x.pe x.sn x.i) m

/-- **`kr_x_seen_by(rdi pe, rsi i)`** as the machine's `seenBy`: the mark, at most 2. -/
def seenK (ns n : Nat) : Contract (KArgs (KView.withEnv W) (Handle × Nat)) :=
  rmC (KView.withEnv W)
    { regs := fun σ a t => ConLecheX86.Prove.F7.Whnf.eRegs σ a.1 t ∧ t.regs.rsi.toBitVec.toNat = a.2,
      res := fun a _ s => s.regs.rax.toBitVec.toNat = a ∧ a ≤ 2, need := ns }
    (fun a fe e => (C fe e (K fe n e)).seenBy a.1 a.2) fuelTop

end ConLecheX86.F2.Prove.Head
