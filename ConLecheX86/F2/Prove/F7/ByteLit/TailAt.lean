import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove

namespace ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

variable [XHost] (V : KView)

/-- The ghost `a` at a later image, state and fuel, with the arguments `b` of a tail-jump target. -/
def atArg {α α' : Type} (a : KArgs V α) (x' : KImg V) (σ' : RState) (φ' : Nat) (b : α') : KArgs V α' :=
  ⟨a.S, a.B, a.fe, x', σ', φ', a.e, a.lo, a.lim, b⟩

/-- **A tail jump after calls**: the function `rmC V sig m n` (entered at `t` with the ghost `a`) jumps at `s` to a
function that meets `rmC V sig' m' n'` at `f`; the state in memory is `x'`, `σ'`, `φ'`, reached from the entry's by steps
that keep what a knot call keeps. A run of the target from `σ'` with the answer `v` is a run of the function from `a.σ` with
the answer `g v` (`hm`). -/
theorem tail_exit_at {α α' β β' : Type} {sig : KSig α β} {sig' : KSig α' β'}
    {m : α → EnvV → Bool → RM β} {m' : α' → EnvV → Bool → RM β'} {n n' : Nat} {f : Int64}
    (hc : (rmC V sig' m' n').Meets 0 f) (a : KArgs V α) (x' : KImg V) (σ' : RState) (φ' : Nat) (b : α') (g : β' → β)
    {R : SepProp} {ra : Int64} {t s : MachineData} {M : DataMem → Prop} {T : MachineState → Prop}
    (hgeo : KGeom V a.x x') (hext : a.σ.store.Ext σ'.store) (hφ : φ' ≤ a.φ)
    (hpads : KPadsKept a.σ.store σ'.store a.x.img x'.img)
    (hT : ∀ st, (rmC V sig m n).Outcome 0 a R ra t st → T st)
    (hM : ∀ mm, M mm → mm ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((KCells V a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R))
    (hrsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (hdf : s.df = false) (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (hargs : (rmC V sig' m' n').args (atArg V a x' σ' φ' b) s.noMem)
    (hacc : (rmC V sig' m' n').acc (atArg V a x' σ' φ' b) s.noMem)
    (hm : ∀ v σ2, m' b a.fe a.e σ' = .ok (v, σ2) → m a.a a.fe a.e a.σ = .ok (g v, σ2))
    (hx0 : sig'.xcells b = emp) (hx1 : sig.xcells a.a = emp) (hres : ∀ v σ2 st, sig'.res v σ2 st → sig.res (g v) σ2 st) :
    ExitS (fun a s' => Runs a s' T) f s M := by
  intro mm hmm
  have hmem := hM mm hmm
  show Eventually (step1C Host.exe) T ⟨{ s with dmem := mm }, f⟩
  refine Contract.Meets.use hc (x := atArg V a x' σ' φ' b) (R := R) (ra := ra) (t := { s with dmem := mm }) ?_ hargs hacc
    ?_ ?_
  · refine ⟨hal, hdf, ?_⟩
    have h2 := sat_split_retCell hmem
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m2 h => ?_) h2
    refine sat_split_region (n := 0) (by decide) ?_
    rw [memRegion_zero, emp_sepConj]
    show m2 ⊨ (KCells V a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗ sig'.xcells b ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R
    rw [hx0, emp_sepConj]
    exact h
  · have harea := hacc.2.2
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)
  · intro st ho
    refine Eventually.done _ (hT st ?_)
    have hpost : (rmC V sig' m' n').post (atArg V a x' σ' φ' b) ({ s with dmem := mm } : MachineData).noMem
          st.data.noMem ⊢ (rmC V sig m n).post a t.noMem st.data.noMem := by
      refine Entails.sepExists_elim fun v => Entails.sepExists_elim fun σ2 => Entails.sepExists_elim fun x2 =>
        Entails.sepExists_elim fun φ2 => Entails.pure_left fun h => ?_
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      have hfacts : m a.a a.fe a.e a.σ = .ok (g v, σ2) ∧ sig.res (g v) σ2 st.data.noMem ∧ KRep V a.fe x2 σ2 ∧
          KGeom V a.x x2 ∧ a.σ.store.Ext σ2.store ∧ φ2 ≤ a.φ ∧ KPadsKept a.σ.store σ2.store a.x.img x2.img :=
        ⟨hm _ _ h1, hres _ _ _ h2, h3, hgeo.trans h4, hext.trans h5,
          Nat.le_trans h6 hφ, KPadsKept.trans hext h5 hpads h7⟩
      refine Entails.sepExists_right (g v) (Entails.sepExists_right σ2 (Entails.sepExists_right x2
        (Entails.sepExists_right φ2 (entails_trans ?_ (SepProp.pure_intro hfacts)))))
      simp only [atArg, hx0, hx1]
      have e : ({ s with dmem := mm } : MachineData).noMem.regs.rsp = t.noMem.regs.rsp := hrsp
      rw [e]
      exact entails_refl _
    rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem'⟩, hk, -⟩ | ⟨he, hany⟩
    · refine Or.inl ⟨hpc, ⟨?_, h2, ?_, ?_⟩, Exit.kept_trans hkept hk, trivial⟩
      · rw [h1]; show s.regs.rsp.toBitVec + 8#64 = _; rw [hrsp]; rfl
      · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h3
        obtain ⟨c12, c22, c23, c24, c25, c26⟩ := hsaved
        exact ⟨b1.trans c12, b2.trans c22, b3.trans c23, b4.trans c24, b5.trans c25, b6.trans c26⟩
      · have e : ({ s with dmem := mm } : MachineData).regs.rsp.toBitVec = t.regs.rsp.toBitVec := by
          show s.regs.rsp.toBitVec = _; rw [hrsp]
        rw [← e]
        exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
          (fun _ h => Satisfies.mono (sepConj_mono_left hpost) h) h) hmem'
    · exact Or.inr ⟨Exit.GiveUpAt.trans he hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept, hany⟩

end ConLecheX86.F2.Prove.F7
