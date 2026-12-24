import ConLecheX86.F2.Prove.F9.PinsC.SubstAllEntry
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllPut
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllMiss
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllLet
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllProj
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllDefs
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllCode
import X86WP.Mech.Conseq
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Walk (MemoOK)

namespace ConLecheX86.F2.Prove.F9.PinsC.SCA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC
open_if_ns ConLecheX86.F2.Prove.F9.PinsC

variable [XHost]

/-- **The walk at every bound `N`** (strong induction on `N`; a call on `e < N` uses the walk below `e`). -/
theorem scaB_meets_code {k : Nat} (hk : XInfixAt code k) (T : Tables2) {dm : Nat} (hH : Hyps T dm) :
    ∀ N, (scaB T N).Meets 0 (Kraken.Labels.label! "subst_const_all") := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
    intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    have hrec : (scaB T x.a.e).Meets 0 (Kraken.Labels.label! "subst_const_all") := ih x.a.e hargs.2
    exact (cuts T N x R ra t).runs_label (fun
      | .entry => r_entry hk T hH N x R ra t
      | .comp => r_comp hk T hH N x R ra t
      | .miss => r_miss hk T hH N x R ra t hrec
      | .lett ty v b => r_let hk T hH N x R ra t hrec ty v b
      | .prj sn i y => r_proj hk T hH N x R ra t hrec sn i y
      | .put x' e' => r_put hk T hH N x R ra t x' e') .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **The walk with `T.acc` of the new image in the post.** -/
theorem scaC_meets_code {k : Nat} (hk : XInfixAt code k) (T : Tables2) {dm : Nat} (hH : Hyps T dm) :
    (scaC T).Meets 0 (Kraken.Labels.label! "subst_const_all") := by
  intro x R ra t hcall hargs hacc hstk
  exact scaB_meets_code hk T hH (x.a.e + 1) x R ra t hcall ⟨hargs, Nat.lt_succ_self _⟩ hacc hstk

/-- `scaC`'s post gives `substConstAllC`'s (the access facts dropped). -/
theorem post_weaken (T : Tables2) (c : QArgs T SC0Args) (t s : MachineData) :
    (scaC T).post c t s ∗ emp ⊢ (substConstAllC T).post c t s := by
  rw [sepConj_emp]
  show (∃∗ x' : QX T, _) ⊢ (∃∗ x' : QX T, _)
  refine sepExists_elim (fun x' => ?_)
  refine entails_trans ?_ (sepExists_intro x')
  refine pure_elim (fun hp => ?_)
  obtain ⟨a1, a2, -, a4, a5, a6⟩ := hp
  exact pure_intro ⟨a1, a2, a4, a5, a6⟩

/-- **`subst_const_all` meets `substConstAllC T`**, for every
view `T` of the store's other tables, under the callees' contracts and the store-step facts `Hyps T dm`. -/
theorem subst_const_all_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.subst_const_all k)
    (T : Tables2) {dm : Nat} (hH : Hyps T dm) :
    (substConstAllC T).Meets 0 (Kraken.Labels.label! "subst_const_all") := by
  refine Contract.Meets.refine (scaC_meets_code (code_eq_text ▸ hk) T hH) ?_
  intro y t m R hargs hacc _
  refine ⟨y, emp, ?_, hargs, hacc, fun s => post_weaken T y t.noMem s, fun _ h => h, fun _ _ h => h⟩
  show _ ⊢ _ ∗ emp
  rw [sepConj_emp]
  exact entails_refl _

end ConLecheX86.F2.Prove.F9.PinsC.SCA

/-! Axiom guards (the standard three). -/
