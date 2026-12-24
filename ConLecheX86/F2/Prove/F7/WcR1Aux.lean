import ConLecheX86.F2.Prove.F7.WhnfCoreLemmas
import ConLecheX86.Prove.F7.WcR1Aux
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore
namespace R1Aux

open_if_ns ConLecheX86.Prove.F7.WhnfCore.R1Aux
open_if_ns ConLecheX86.F2.Prove.F7

section Cuts

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

/-- **The cut table with one memory assertion per cut** (`cuts` with `∃∗`). -/
def cutsS (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut (ConLecheX86.F2.Prove.F7.KView.withEnv W)) where
  lab
    | .entry => "whnf_core" | .loop .. => "whnf_core__loop" | .app .. => "whnf_core__app"
    | .ns .. => "whnf_core__ns" | .peel .. => "whnf_core__peel" | .nl .. => "whnf_core__nl"
    | .peel_l .. => "whnf_core__peel_l" | .pend .. => "whnf_core__peel_end"
    | .contk .. => "whnf_core__cont_key" | .donek .. => "whnf_core__done_key"
    | .donep .. => "whnf_core__done_push" | .proj .. => "whnf_core__proj" | .lett .. => "whnf_core__let"
    | .finish .. => "whnf_core__finish" | .store .. => "whnf_core__store"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (whnfCoreC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).args y s ∧
        (whnfCoreC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).acc y s ∧ RdOK s.regs.rsp.toBitVec 8
    | .loop σ x φ m P cur => fun s => ∃ f, Com W K n f y t σ x φ P (pk t P) (ML W K L f y m P cur) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ LiveE σ.store cur ∧ φ ≤ m
    | .app σ x φ m P cur => fun s => ∃ f, Com W K n f y t σ x φ P (pk t P) (ML W K L f y (m + 1) P cur) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ φ ≤ m ∧ ∃ a b, σ.store.viewE? cur = some (.app a b)
    | .ns σ x φ m P cur k h => fun s => ∃ f, Com W K n f y t σ x φ P (pk t P) (ML W K L f y (m + 1) P cur) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ φ ≤ m ∧ (∃ a b, σ.store.viewE? cur = some (.app a b)) ∧
        Red.appFnS σ.store cur = some h ∧ Red.numArgsS σ.store cur 0 = some k ∧
        ∃ hv, σ.store.viewE? h = some hv ∧ Red.isStuckHeadN hv = false
    | .peel σ x φ m P cur ws tb i => fun s => ∃ f,
        Com W K n f y t σ x φ P (pk t P - BitVec.ofNat 64 (bufSz ws.length))
          (peelRest L y.fe y.e (K y.fe f y.e) y.a.d y.a.f m P cur tb (hs ws) i) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ ConLecheX86.F2.Prove.F7.KeyE σ.store cur ∧ φ ≤ m ∧
        s.regs.rdi.toBitVec.toNat = tb ∧ s.regs.rsi.toBitVec.toNat = i ∧ s.regs.rcx.toBitVec.toNat = ws.length ∧
        s.regs.r13.toBitVec = pk t P - BitVec.ofNat 64 (bufSz ws.length) ∧ 1 ≤ i ∧ i ≤ ws.length ∧
        LiveE σ.store tb ∧ (∀ v ∈ ws, LiveE σ.store v.toNat) ∧ ShutL σ.store cur ws
    | .peel_l σ x φ m P cur ws tb i => fun s => ∃ f,
        Com W K n f y t σ x φ P (pk t P - BitVec.ofNat 64 (bufSz ws.length))
          (peelRest L y.fe y.e (K y.fe f y.e) y.a.d y.a.f m P cur tb (hs ws) i) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ ConLecheX86.F2.Prove.F7.KeyE σ.store cur ∧ φ ≤ m ∧
        s.regs.rdi.toBitVec.toNat = tb ∧ s.regs.rsi.toBitVec.toNat = i ∧ s.regs.rcx.toBitVec.toNat = ws.length ∧
        s.regs.r13.toBitVec = pk t P - BitVec.ofNat 64 (bufSz ws.length) ∧ 1 ≤ i ∧ i < ws.length ∧
        LiveE σ.store tb ∧ (∀ v ∈ ws, LiveE σ.store v.toNat) ∧ ShutL σ.store cur ws ∧ ∃ ty bd, σ.store.viewE? tb = some (.lam ty bd)
    | .pend σ x φ m P cur ws tb i => fun s => ∃ f,
        Com W K n f y t σ x φ P (pk t P - BitVec.ofNat 64 (bufSz ws.length))
          (peelRest L y.fe y.e (K y.fe f y.e) y.a.d y.a.f m P cur tb (hs ws) i) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ ConLecheX86.F2.Prove.F7.KeyE σ.store cur ∧ φ ≤ m ∧
        s.regs.rdi.toBitVec.toNat = tb ∧ s.regs.rsi.toBitVec.toNat = i ∧ s.regs.rcx.toBitVec.toNat = ws.length ∧
        s.regs.r13.toBitVec = pk t P - BitVec.ofNat 64 (bufSz ws.length) ∧ 1 ≤ i ∧ i ≤ ws.length ∧
        LiveE σ.store tb ∧ (∀ v ∈ ws, LiveE σ.store v.toNat) ∧ ShutL σ.store cur ws ∧
        (i = ws.length ∨ (i < ws.length ∧ ∃ tv, σ.store.viewE? tb = some tv ∧ (∀ ty bd, tv ≠ .lam ty bd)))
    | .nl σ x φ m P cur ws v => fun s => ∃ f,
        Com W K n f y t σ x φ P (pk t P - BitVec.ofNat 64 (bufSz ws.length))
          (nlRest L y.fe y.e (K y.fe f y.e) y.a.d y.a.f m P cur v (hs ws)) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ ConLecheX86.F2.Prove.F7.KeyE σ.store cur ∧ φ ≤ m ∧
        s.regs.rdi.toBitVec.toNat = v ∧ s.regs.r13.toBitVec = pk t P - BitVec.ofNat 64 (bufSz ws.length) ∧
        1 ≤ ws.length ∧ LiveE σ.store v ∧ (∀ v ∈ ws, LiveE σ.store v.toNat) ∧
        ∃ vv, σ.store.viewE? v = some vv ∧ (∀ ty bd, vv ≠ .lam ty bd)
    | .contk σ x φ m P cur r => fun s => ∃ f,
        Com W K n f y t σ x φ P (pk t P) (NL W K L f y m (pushKey (!y.a.f) cur P) r) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ s.regs.rax.toBitVec.toNat = r ∧ ConLecheX86.F2.Prove.F7.KeyE σ.store cur ∧ LiveE σ.store r ∧
        φ ≤ m
    | .donek σ x φ P cur r => fun s => ∃ f,
        Com W K n f y t σ x φ P (pk t P) (finH L y.fe y.e y.a.f (pushKey (!y.a.f && !(r == cur)) cur P) r) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ s.regs.rax.toBitVec.toNat = r ∧ ConLecheX86.F2.Prove.F7.KeyE σ.store cur ∧ LiveE σ.store r
    | .donep σ x φ P cur r => fun s => ∃ f,
        Com W K n f y t σ x φ P (pk t P) (finH L y.fe y.e y.a.f (cur :: P) r) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ s.regs.r13.toBitVec.toNat = r ∧ ConLecheX86.F2.Prove.F7.KeyE σ.store cur ∧ LiveE σ.store r ∧
        y.a.f = false
    | .proj σ x φ m P cur => fun s => ∃ f, Com W K n f y t σ x φ P (pk t P) (ML W K L f y (m + 1) P cur) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ φ ≤ m ∧ ∃ sn i pe, σ.store.viewE? cur = some (.proj sn i pe)
    | .lett σ x φ m P cur => fun s => ∃ f, Com W K n f y t σ x φ P (pk t P) (ML W K L f y (m + 1) P cur) s ∧
        s.regs.rbx.toBitVec.toNat = cur ∧ φ ≤ m ∧ ∃ ty v b, σ.store.viewE? cur = some (.letE ty v b)
    | .finish σ x φ P r => fun s => ∃ f, Com W K n f y t σ x φ P (pk t P) (finH L y.fe y.e y.a.f P r) s ∧
        s.regs.r13.toBitVec.toNat = r ∧ LiveE σ.store r
    | .store σ x φ P r => fun s => ∃ f, Com W K n f y t σ x φ P (pk t P) (finH L y.fe y.e y.a.f P r) s ∧
        s.regs.r13.toBitVec.toNat = r ∧ LiveE σ.store r ∧ P ≠ [] ∧ y.a.f = false
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((whnfCoreC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).pre y t.noMem ∗ R))
    | .peel _ x φ _ P _ ws _ _ | .peel_l _ x φ _ P _ ws _ _ | .pend _ x φ _ P _ ws _ _ =>
      fun _ => SepProp.Satisfies (∃∗ l : Loc,
        ⌜l.w16.toNat = ws.length ∧ l.w24.toNat = bufSz ws.length⌝ ∗
        (Fr L.r ra t y.a.d y.a.f l P ∗ Buf (pk t P - BitVec.ofNat 64 (bufSz ws.length)) ws (bufSz ws.length) ∗
          (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
            memRegion y.lo ((pk t P - BitVec.ofNat 64 (bufSz ws.length)).toNat - y.lo.toNat)) ∗ R))
    | .nl _ x φ _ P _ ws v => fun _ => SepProp.Satisfies (∃∗ l : Loc,
        ⌜l.w16.toNat = ws.length ∧ l.w24.toNat = bufSz ws.length ∧ l.w32.toNat = v⌝ ∗
        (Fr L.r ra t y.a.d y.a.f l P ∗ Buf (pk t P - BitVec.ofNat 64 (bufSz ws.length)) ws (bufSz ws.length) ∗
          (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
            memRegion y.lo ((pk t P - BitVec.ofNat 64 (bufSz ws.length)).toNat - y.lo.toNat)) ∗ R))
    | .ns _ x φ _ P _ k h => fun _ => SepProp.Satisfies (∃∗ l : Loc, ⌜l.w16.toNat = k ∧ l.w32.toNat = h⌝ ∗
        (Fr L.r ra t y.a.d y.a.f l P ∗ (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
          memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R))
    | .loop _ x φ _ P _ | .app _ x φ _ P _ | .contk _ x φ _ P _ _ | .donek _ x φ P _ _ | .donep _ x φ P _ _
    | .proj _ x φ _ P _ | .lett _ x φ _ P _ | .finish _ x φ P _ | .store _ x φ P _ => fun _ =>
        SepProp.Satisfies (∃∗ l : Loc,
          Fr L.r ra t y.a.d y.a.f l P ∗ (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
            memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R)
  meas
    | .entry => fun _ => 2 ^ 200
    | j => fun _ => fuelOf j * 2 ^ 66 + rank j

/-- The two tables are one. -/
theorem cuts_eq_S (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) :
    cuts W K L n y R ra t = cutsS W K L n y R ra t := by
  unfold cuts cutsS
  congr 1
  funext j s m
  cases j <;> simp only [sat_sepExists, sat_pure_sepConj] <;> (apply propext; constructor) <;>
    (try exact id) <;>
    first
    | (rintro ⟨l, h1, h2, h3⟩; exact ⟨l, ⟨h1, h2⟩, h3⟩)
    | (rintro ⟨l, ⟨h1, h2⟩, h3⟩; exact ⟨l, h1, h2, h3⟩)
    | (rintro ⟨l, h1, h2, h3, h4⟩; exact ⟨l, ⟨h1, h2, h3⟩, h4⟩)
    | (rintro ⟨l, ⟨h1, h2, h3⟩, h4⟩; exact ⟨l, h1, h2, h3, h4⟩)

/-- A region of `cutsS` is a region of `cuts`. -/
theorem reg_of_S {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {R : SepProp} {ra : Int64} {t : MachineData}
    {j : Cut (ConLecheX86.F2.Prove.F7.KView.withEnv W)}
    (h : (cutsS W K L n y R ra t).Region ((whnfCoreC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 y R ra t) j) :
    Reg W K L n y R ra t j := by
  show (cuts W K L n y R ra t).Region _ j
  rw [cuts_eq_S]; exact h

end Cuts

end R1Aux
end ConLecheX86.F2.Prove.F7.WhnfCore
