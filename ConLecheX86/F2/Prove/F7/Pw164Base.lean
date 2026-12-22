import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.F7.PropPwM
import ConLecheX86.F2.Prove.F7.G7aText
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.PropPwLsubSpec
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Gen.OpenIf
import X86WP.Loop.Tactic

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F7.PropPw

namespace ConLecheX86.F2.Prove.F7.Pw164

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-! ## The model value the registers `r8` and `r9` stand for -/

/-- A const node of the store whose name the view finds, with as many level arguments as the found record
has level parameters: what the text keeps in `r8` (the OUTER substitution) and in `r9` (the INNER one). -/
def ConstOK (fe : EnvV) (σ : RState) (lps : List Handle) (us : Handle) (h : Handle) : Prop :=
  ∃ (c : Handle) (ci : CInfoH), 0 < h ∧ h < 2 ^ 32 ∧ σ.store.viewE? h = some (.const c us) ∧
    (∃ v, σ.store.node? c = some (.n v)) ∧ fe.findV σ.store c = some ci ∧ ci.cv.lps = lps ∧
    (∃ vs, σ.store.viewLs? us = some vs ∧ lps.length = vs.length)

def OutOK (fe : EnvV) (σ : RState) (e : Handle) (md : Mode) (r8 : BitVec 64) : Prop :=
  match md with
  | .plain => r8 = 0#64
  | .proj => r8 = BitVec.ofNat 64 4294967296
  | .outer lps us => ∃ h : Handle, r8.toNat = h ∧ ConstOK fe σ lps us h ∧
      M3c.proofPWLHF2 fe h σ = M3c.proofPWLHF2 fe e σ

/-- The register `r9` and the inner substitution of `headTypePWLH`'s const arm. -/
def InOK (fe : EnvV) (σ : RState) (inn : Option (List Handle × Handle)) (r9 : BitVec 64) : Prop :=
  match inn with
  | none => r9 = 0#64
  | some (lps, us) => ∃ h : Handle, r9.toNat = h ∧ ConstOK fe σ lps us h

/-- `HK md` on a `never` datum answers `some never` whenever the mode's level list reads (`PropPwM.HK_never`
asks exactly this). -/
theorem OutOK.lsView {fe : EnvV} {σ : RState} {e : Handle} {md : Mode} {r8 : BitVec 64}
    (h : OutOK fe σ e md r8) :
    ∀ lps us, md = .outer lps us → (σ.store.viewLs? us).isSome := by
  cases md with
  | plain => intro _ _ he; exact absurd he (by simp)
  | proj => intro _ _ he; exact absurd he (by simp)
  | outer lps us =>
    intro lps' us' he
    cases he
    obtain ⟨_, _, ⟨_, _, _, _, _, _, _, _, vs, hv, -⟩, -⟩ := h
    exact Option.isSome_iff_exists.mpr ⟨vs, hv⟩

/-- The key `r8` hands to `prop_pw__out`, its low half: `0`, or a const node of the store whose model run is the
run at `e`. -/
def OutKey (fe : EnvV) (σ : RState) (e : Handle) (r8 : BitVec 64) : Prop :=
  r8.toNat % 2 ^ 32 ≠ 0 →
    (∃ c us, σ.store.viewE? (r8.toNat % 2 ^ 32) = some (.const c us)) ∧
      M3c.proofPWLHF2 fe (r8.toNat % 2 ^ 32) σ = M3c.proofPWLHF2 fe e σ

/-- The mode's register gives the key: `0` in the fvar and proj modes, the const node in the const mode. -/
theorem OutOK.key {fe : EnvV} {σ : RState} {e : Handle} {md : Mode} {r8 : BitVec 64}
    (h : OutOK fe σ e md r8) : OutKey fe σ e r8 := by
  cases md with
  | plain =>
    intro hk
    exfalso
    apply hk
    rw [show r8 = 0#64 from h]
    rfl
  | proj =>
    intro hk
    exfalso
    apply hk
    rw [show r8 = BitVec.ofNat 64 4294967296 from h]
    rfl
  | outer lps us =>
    obtain ⟨h0, hr, ⟨c, _, _, hlt, hv, -⟩, hrun⟩ := h
    have hm : r8.toNat % 2 ^ 32 = h0 := by rw [hr]; exact Nat.mod_eq_of_lt hlt
    intro _
    rw [hm]
    exact ⟨⟨c, us, hv⟩, hrun⟩

theorem key_of_run {fe : EnvV} {σ : RState} {e : Handle} {r : BitVec 64} {h c us : Handle} (hr : r.toNat = h)
    (hh : h < 2 ^ 32) (hv : σ.store.viewE? h = some (.const c us))
    (hrun : M3c.proofPWLHF2 fe h σ = M3c.proofPWLHF2 fe e σ) : OutKey fe σ e r := by
  intro _
  have hm : r.toNat % 2 ^ 32 = h := by rw [hr]; exact Nat.mod_eq_of_lt hh
  rw [hm]
  exact ⟨⟨c, us, hv⟩, hrun⟩

/-- The model run at a const node is its head's run: the walk stops there at once. -/
theorem run_const {fe : EnvV} {σ : RState} {h c us : Handle} (hv : σ.store.viewE? h = some (.const c us)) :
    M3c.proofPWLHF2 fe h σ = (headProofPWLH fe h >>= tailP) σ := by
  rw [ConLecheX86.F2.Prove.F7.PropPw.proofPWLH_eq]
  exact ConLecheX86.F2.Prove.F7.PropPw.bind_congr (ConLecheX86.F2.Prove.F7.PropPw.go_head hv
    (fun _ _ he => by cases he) (fun _ _ _ he => by cases he) (fun _ _ he => by cases he))

/-! ## The substitution list of the class-2 path -/

/-- **The substitution list the class-2 path runs**: the INNER substitution of `inn` first, then the OUTER one
of `md` — exactly the two `prop_pw_lsub` calls of the text, in that order. A named definition, because a
hand-written `match md with ...` in a `have` is a different term from the one Lean compiles inside a `Pre`
(every hypothesis whose type mentions `md` is generalised into the match). -/
def subsOf (σ : RState) (inn : Option (List Handle × Handle)) (md : Mode) :
    List (List Handle × List Handle) :=
  (match inn with
    | none => []
    | some (lps, us) => [(lps, (σ.store.viewLs? us).getD [])]) ++
  (match md with
    | .outer lps us => [(lps, (σ.store.viewLs? us).getD [])]
    | _ => [])

/-! ## The answer the text returns -/

/-- The model's run of `prop_pw`, at the call's state. -/
noncomputable abbrev Goal (V : KView) (x : KArgs V HE) : Except Stop (Option PropWhen × RState) :=
  M3c.proofPWLHF2 x.fe x.a.e x.σ

/-- What the spine-counting cuts hand to `headTypePWLH`: `appFn` and `numArgs` of the node the loop reached
are those of the node the loop started at (`RedBase`'s one-step lemmas, `F5.Spine`). -/
def AppInv (V : KView) (x : KArgs V HE) (root : Handle) (d : Nat) (md : Mode) (h : Handle) (n : Nat) : Prop :=
  ∀ hd m, Red.appFnS x.σ.store h = some hd → Red.numArgsS x.σ.store h n = some m →
    Goal V x = (headTypePWLH x.fe root d hd m >>= HK md) x.σ

section Table

variable [XHost] (W : KView)

/-! ## What holds at every cut besides the memory -/

/-- The part of a cut's `pre` that is the same at every cut of the hot path: the entry's stack pointer (the
hot path pushes nothing), the flags, the callee-saved registers and the kept tables as at the call, `r14`
and `r15`, the alignment, the stack area, the limit, the image standing for the entry state, the access
facts, and `S_FUEL` not risen. -/
def Hot (nd : Nat) (x : KArgs (KView.withEnv W) HE) (t : MachineData) (φc : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.df = false ∧ Kept t s ∧ Kraken.X64.SysV.SavedRegs t s ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  x.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ fuelTop ∧
  KRep (KView.withEnv W) x.fe x.x x.σ ∧ KAcc (KView.withEnv W) x.S x.B x.x ∧ φc ≤ x.φ

/-- The memory at every cut of the hot path: the entry's, at the cut's value of `S_FUEL`. -/
def HotMem (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData) (φc : Nat) :
    SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((KCells (KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim φc x.e ∗ emp ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)

/-- What `prop_pw__out` knows of the image `x'` the answer stands on (rmC's post asks the same of it). -/
def OutX (x : KArgs (KView.withEnv W) HE) (σ' : RState) (x' : KImg (KView.withEnv W)) : Prop :=
  KRep (KView.withEnv W) x.fe x' σ' ∧ KAcc (KView.withEnv W) x.S x.B x' ∧ KGeom (KView.withEnv W) x.x x' ∧
    KPadsKept x.σ.store σ'.store x.x.img x'.img

/-- The memory at `prop_pw__out`: the entry's frame, the image `x'`, the value `φ'` of `S_FUEL`. -/
def OutMem (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (x' : KImg (KView.withEnv W)) (φ' : Nat) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((KCells (KView.withEnv W) x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ emp ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)

/-! ## The cuts -/

inductive Cut where
  /-- `prop_pw` (the empty block `b0`; falls into the walk) -/
  | entry
  /-- `prop_pw__walk`: `rdi = h`, the walk of `proofPWGoLH` is at `h` -/
  | walk (h : Handle) (φc : Nat)
  /-- `prop_pw__app`: as `walk`, and `h` is an application node -/
  | app (h : Handle) (φc : Nat)
  /-- `prop_pw__head`: `eax` is the tag of `h`, which is not an application -/
  | head (h : Handle) (v : NodeE) (φc : Nat)
  /-- `prop_pw__const`: the head is `const c us` (the inline find and `prop_pw__const_slow`) -/
  | constE (h c us : Handle) (φc : Nat)
  /-- `prop_pw__proj`: the head is `proj S i y` (the `env_find_table` call) -/
  | projE (h S y : Handle) (i : Nat) (φc : Nat)
  /-- `prop_pw__tsp`: the type `T` whose sort is read, the mode in `r8` -/
  | tsp (T : Handle) (md : Mode) (φc : Nat)
  /-- `prop_pw__tsp_pi`: the ∀ walk, `rsi = root`, `r11 = d` -/
  | tspPi (root h : Handle) (d : Nat) (md : Mode) (φc : Nat)
  /-- `prop_pw__tsp_npi`: the node is not a ∀, `eax` its tag -/
  | tspNpi (root h : Handle) (d : Nat) (v : NodeE) (md : Mode) (φc : Nat)
  | tspApp (root h : Handle) (d n : Nat) (md : Mode) (φc : Nat)
  /-- `prop_pw__htp`: `headTypePWLH root d hd n`, `eax` the tag of `hd` -/
  | htp (root hd : Handle) (d n : Nat) (v : NodeE) (md : Mode) (φc : Nat)
  /-- `prop_pw__bd`: `binderDomH kk ee`, `rsi = ee`, `rcx = kk`, `r10 = n` -/
  | bd (ee : Handle) (kk n : Nat) (md : Mode) (φc : Nat)
  /-- `prop_pw__peel`: `peelPisWH k ee`, `rsi = ee`, `r10 = k`, `r9` the inner substitution -/
  | peel (ee : Handle) (k : Nat) (inn : Option (List Handle × Handle)) (md : Mode) (φc : Nat)
  /-- `prop_pw__peel_k`: as `peel`, with `k ≠ 0` -/
  | peelK (ee : Handle) (k : Nat) (inn : Option (List Handle × Handle)) (md : Mode) (φc : Nat)
  /-- `prop_pw__peel0`: as `peel` with `k = 0` -/
  | peel0 (ee : Handle) (inn : Option (List Handle × Handle)) (md : Mode) (φc : Nat)
  /-- `prop_pw__uw0`: the unwrap at fresh fuel 4 -/
  | uw0 (ee : Handle) (k : Nat) (inn : Option (List Handle × Handle)) (md : Mode) (φc : Nat)
  /-- `prop_pw__uw`: the unwrap at fuel `f`, `1 ≤ f ≤ 4` -/
  | uw (ee : Handle) (f k : Nat) (inn : Option (List Handle × Handle)) (md : Mode) (φc : Nat)
  /-- `prop_pw__uw_done`: the unwrapped term `ee`, the peel's `aUW` left -/
  | uwDone (ee : Handle) (k : Nat) (inn : Option (List Handle × Handle)) (md : Mode) (φc : Nat)
  /-- `prop_pw__res`: the residual of `ee` -/
  | res (ee : Handle) (inn : Option (List Handle × Handle)) (md : Mode) (φc : Nat)
  /-- `prop_pw__res_sort`: `rsi` is a `sort u` node -/
  | resSort (ee u : Handle) (inn : Option (List Handle × Handle)) (md : Mode) (φc : Nat)
  /-- `prop_pw__c1`: the datum's class is 1 (`ifAllZero []`, which every substitution fixes) -/
  | c1 (pw : PropWhen) (md : Mode) (φc : Nat)
  /-- `prop_pw__c2`: the datum's class is 2, `rdi = u`, the substitutions still to run -/
  | c2 (u : Handle) (subs : List (List Handle × List Handle)) (md : Mode)
      (inn : Option (List Handle × Handle)) (φc : Nat)
  /-- `prop_pw__ret0`: the model answers `none` -/
  | ret0 (φc : Nat)
  /-- `prop_pw__ret1`: the model answers `some never` -/
  | ret1 (φc : Nat)
  /-- `prop_pw__pwm_miss`: as `constE`, and PWM holds no slot of `h` (the inline find and
  `prop_pw__const_slow`) -/
  | pwmMiss (h c us : Handle) (φc : Nat)
  /-- `prop_pw__r0`: the model answers `none`, `r8` the key -/
  | r0 (φc : Nat)
  /-- `prop_pw__r1`: the model answers `some never`, `r8` the key -/
  | r1 (φc : Nat)
  /-- `prop_pw__out`: the model answers `v` at the state `σ'`, `eax` its code, `r8` the key; the image the
  answer stands on is the memory assertion's -/
  | out (v : Option PropWhen) (σ' : RState) (φ' : Nat)

/-! ### The per-cut assertions on the registers -/

variable (nd : Nat) (x : KArgs (KView.withEnv W) HE) (t : MachineData)

/-- `prop_pw__walk`. -/
def PreWalk (φc : Nat) (h : Handle) (s : MachineData) : Prop :=
  Hot W nd x t φc s ∧ s.regs.rdi.toBitVec.toNat = h ∧ LiveE x.σ.store h ∧
    Goal (KView.withEnv W) x = (proofPWGoLH x.fe h >>= tailP) x.σ

/-- `prop_pw__app`: as the walk, and the node is an application. -/
def PreApp (φc : Nat) (h : Handle) (s : MachineData) : Prop :=
  PreWalk W nd x t φc h s ∧ ∃ f a, x.σ.store.viewE? h = some (.app f a)

/-- `prop_pw__head`: the walk is over (the block loads the tag into `eax` itself). -/
def PreHead (φc : Nat) (h : Handle) (v : NodeE) (s : MachineData) : Prop :=
  Hot W nd x t φc s ∧ s.regs.rdi.toBitVec.toNat = h ∧ x.σ.store.viewE? h = some v ∧
    (∀ f a, v ≠ .app f a) ∧
    Goal (KView.withEnv W) x = (proofPWGoLH x.fe h >>= tailP) x.σ

def PreConstE (φc : Nat) (h c us : Handle) (s : MachineData) : Prop :=
  Hot W nd x t φc s ∧ s.regs.rdi.toBitVec.toNat = h ∧ h < 2 ^ 32 ∧
    x.σ.store.viewE? h = some (.const c us) ∧
    Goal (KView.withEnv W) x = (headProofPWLH x.fe h >>= tailP) x.σ

/-- `prop_pw__proj`: the head is a projection node. -/
def PreProjE (φc : Nat) (h S y : Handle) (i : Nat) (s : MachineData) : Prop :=
  Hot W nd x t φc s ∧ s.regs.rdi.toBitVec.toNat = h ∧ h < 2 ^ 32 ∧
    x.σ.store.viewE? h = some (.proj S i y) ∧
    Goal (KView.withEnv W) x = (headProofPWLH x.fe h >>= tailP) x.σ

/-- `prop_pw__tsp`. -/
def PreTsp (φc : Nat) (T : Handle) (md : Mode) (s : MachineData) : Prop :=
  Hot W nd x t φc s ∧ s.regs.rdi.toBitVec.toNat = T ∧ LiveE x.σ.store T ∧
    OutOK x.fe x.σ x.a.e md s.regs.r8.toBitVec ∧
    Goal (KView.withEnv W) x = (typeSortPWLH x.fe T >>= HK md) x.σ

/-- `prop_pw__tsp_pi`: the ∀ walk's head. -/
def PreTspPi (φc : Nat) (root h : Handle) (d : Nat) (md : Mode) (s : MachineData) : Prop :=
  Hot W nd x t φc s ∧ s.regs.rdi.toBitVec.toNat = h ∧ s.regs.rsi.toBitVec.toNat = root ∧
    s.regs.r11.toBitVec.toNat = d ∧ d + h < 2 ^ 32 ∧ (∃ ty b, x.σ.store.viewE? h = some (.forallE ty b)) ∧
    OutOK x.fe x.σ x.a.e md s.regs.r8.toBitVec ∧
    Goal (KView.withEnv W) x = (typeSortPWGoLH x.fe root h d >>= HK md) x.σ ∧
    LiveE x.σ.store root

/-- `prop_pw__tsp_npi` (the block loads the tag into `eax` itself). -/
def PreTspNpi (φc : Nat) (root h : Handle) (d : Nat) (v : NodeE) (md : Mode) (s : MachineData) : Prop :=
  Hot W nd x t φc s ∧ s.regs.rdi.toBitVec.toNat = h ∧ s.regs.rsi.toBitVec.toNat = root ∧
    s.regs.r11.toBitVec.toNat = d ∧ x.σ.store.viewE? h = some v ∧ (∀ ty b, v ≠ .forallE ty b) ∧
    OutOK x.fe x.σ x.a.e md s.regs.r8.toBitVec ∧
    Goal (KView.withEnv W) x = (typeSortPWGoLH x.fe root h d >>= HK md) x.σ ∧
    LiveE x.σ.store root

/-- `prop_pw__tsp_app`: the spine walk's head. -/
def PreTspApp (φc : Nat) (root h : Handle) (d n : Nat) (md : Mode) (s : MachineData) : Prop :=
  Hot W nd x t φc s ∧ s.regs.rdi.toBitVec.toNat = h ∧ s.regs.rsi.toBitVec.toNat = root ∧
    s.regs.r11.toBitVec.toNat = d ∧ s.regs.r10.toBitVec.toNat = n ∧ n + h < 2 ^ 32 ∧
    (∃ f a, x.σ.store.viewE? h = some (.app f a)) ∧ OutOK x.fe x.σ x.a.e md s.regs.r8.toBitVec ∧
    AppInv (KView.withEnv W) x root d md h n ∧
    LiveE x.σ.store root

/-- `prop_pw__htp`. -/
def PreHtp (φc : Nat) (root hd : Handle) (d n : Nat) (v : NodeE) (md : Mode) (s : MachineData) : Prop :=
  Hot W nd x t φc s ∧ s.regs.rdi.toBitVec.toNat = hd ∧ s.regs.rsi.toBitVec.toNat = root ∧
    s.regs.r11.toBitVec.toNat = d ∧ s.regs.r10.toBitVec.toNat = n ∧ n < 2 ^ 32 ∧
    LiveE x.σ.store root ∧
    x.σ.store.viewE? hd = some v ∧
    BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 (tagOf (.e v)) ∧
    OutOK x.fe x.σ x.a.e md s.regs.r8.toBitVec ∧
    Goal (KView.withEnv W) x = (headTypePWLH x.fe root d hd n >>= HK md) x.σ

/-- `prop_pw__bd`: the binder-domain walk. -/
def PreBd (φc : Nat) (ee : Handle) (kk n : Nat) (md : Mode) (s : MachineData) : Prop :=
  Hot W nd x t φc s ∧ s.regs.rsi.toBitVec.toNat = ee ∧ s.regs.rcx.toBitVec.toNat = kk ∧
    s.regs.r10.toBitVec.toNat = n ∧ n < 2 ^ 32 ∧ LiveE x.σ.store ee ∧
    OutOK x.fe x.σ x.a.e md s.regs.r8.toBitVec ∧
    Goal (KView.withEnv W) x = ((binderDomH kk ee >>= bdK x.fe n) >>= HK md) x.σ

/-- `prop_pw__peel`. -/
def PrePeel (φc : Nat) (ee : Handle) (k : Nat) (inn : Option (List Handle × Handle)) (md : Mode)
    (s : MachineData) : Prop :=
  Hot W nd x t φc s ∧ s.regs.rsi.toBitVec.toNat = ee ∧ s.regs.r10.toBitVec.toNat = k ∧ k < 2 ^ 32 ∧
    LiveE x.σ.store ee ∧ OutOK x.fe x.σ x.a.e md s.regs.r8.toBitVec ∧ InOK x.fe x.σ inn s.regs.r9.toBitVec ∧
    Goal (KView.withEnv W) x = (peelPisWH x.fe k ee >>= PK md inn) x.σ

/-- `prop_pw__peel_k`: as `peel`, with at least one binder left. -/
def PrePeelK (φc : Nat) (ee : Handle) (k : Nat) (inn : Option (List Handle × Handle)) (md : Mode)
    (s : MachineData) : Prop :=
  PrePeel W nd x t φc ee k inn md s ∧ k ≠ 0

/-- `prop_pw__peel0`: no binder left. -/
def PrePeel0 (φc : Nat) (ee : Handle) (inn : Option (List Handle × Handle)) (md : Mode)
    (s : MachineData) : Prop :=
  Hot W nd x t φc s ∧ s.regs.rsi.toBitVec.toNat = ee ∧ s.regs.r10.toBitVec = 0#64 ∧
    LiveE x.σ.store ee ∧ OutOK x.fe x.σ x.a.e md s.regs.r8.toBitVec ∧ InOK x.fe x.σ inn s.regs.r9.toBitVec ∧
    Goal (KView.withEnv W) x = (peelPisWH x.fe 0 ee >>= PK md inn) x.σ

def PreUw0 (φc : Nat) (ee : Handle) (k : Nat) (inn : Option (List Handle × Handle)) (md : Mode)
    (s : MachineData) : Prop :=
  Hot W nd x t φc s ∧ s.regs.rsi.toBitVec.toNat = ee ∧ s.regs.r10.toBitVec.toNat = k ∧ k < 2 ^ 32 ∧
    LiveE x.σ.store ee ∧ OutOK x.fe x.σ x.a.e md s.regs.r8.toBitVec ∧ InOK x.fe x.σ inn s.regs.r9.toBitVec ∧
    Goal (KView.withEnv W) x = ((unwrapIdDefsH x.fe 4 ee >>= aUW x.fe k) >>= PK md inn) x.σ

/-- `prop_pw__uw`: the unwrap at the fuel in `r11`. -/
def PreUw (φc : Nat) (ee : Handle) (f k : Nat) (inn : Option (List Handle × Handle)) (md : Mode)
    (s : MachineData) : Prop :=
  Hot W nd x t φc s ∧ s.regs.rsi.toBitVec.toNat = ee ∧ s.regs.r10.toBitVec.toNat = k ∧ k < 2 ^ 32 ∧
    s.regs.r11.toBitVec.toNat = f ∧ 1 ≤ f ∧ f ≤ 4 ∧
    LiveE x.σ.store ee ∧ OutOK x.fe x.σ x.a.e md s.regs.r8.toBitVec ∧ InOK x.fe x.σ inn s.regs.r9.toBitVec ∧
    Goal (KView.withEnv W) x = ((unwrapIdDefsH x.fe f ee >>= aUW x.fe k) >>= PK md inn) x.σ

/-- `prop_pw__uw_done`: the unwrapped term. -/
def PreUwDone (φc : Nat) (ee : Handle) (k : Nat) (inn : Option (List Handle × Handle)) (md : Mode)
    (s : MachineData) : Prop :=
  Hot W nd x t φc s ∧ s.regs.rsi.toBitVec.toNat = ee ∧ s.regs.r10.toBitVec.toNat = k ∧ k < 2 ^ 32 ∧
    LiveE x.σ.store ee ∧ OutOK x.fe x.σ x.a.e md s.regs.r8.toBitVec ∧ InOK x.fe x.σ inn s.regs.r9.toBitVec ∧
    Goal (KView.withEnv W) x = (aUW x.fe k ee >>= PK md inn) x.σ

/-- `prop_pw__res`. -/
def PreRes (φc : Nat) (ee : Handle) (inn : Option (List Handle × Handle)) (md : Mode)
    (s : MachineData) : Prop :=
  Hot W nd x t φc s ∧ s.regs.rsi.toBitVec.toNat = ee ∧ LiveE x.σ.store ee ∧
    OutOK x.fe x.σ x.a.e md s.regs.r8.toBitVec ∧ InOK x.fe x.σ inn s.regs.r9.toBitVec ∧
    Goal (KView.withEnv W) x = ((residualLH (some ee) >>= ikM inn) >>= HK md) x.σ

/-- `prop_pw__res_sort`: the residual is `sort u`. -/
def PreResSort (φc : Nat) (ee u : Handle) (inn : Option (List Handle × Handle)) (md : Mode)
    (s : MachineData) : Prop :=
  Hot W nd x t φc s ∧ s.regs.rsi.toBitVec.toNat = ee ∧ x.σ.store.viewE? ee = some (.sort u) ∧
    OutOK x.fe x.σ x.a.e md s.regs.r8.toBitVec ∧ InOK x.fe x.σ inn s.regs.r9.toBitVec ∧
    Goal (KView.withEnv W) x = (ikM inn (some u) >>= HK md) x.σ

/-- `prop_pw__c1`: the class step answered a `PropWhen` that is not of class 2, so no substitution runs. -/
def PreC1 (φc : Nat) (pw : PropWhen) (md : Mode) (s : MachineData) : Prop :=
  Hot W nd x t φc s ∧ PropWhen.isClass2 pw = false ∧ pw.isNever = false ∧ pw.isProp = true ∧
    OutOK x.fe x.σ x.a.e md s.regs.r8.toBitVec ∧
    Goal (KView.withEnv W) x =
      .ok (match md with | .proj => none | _ => some pw, x.σ)

/-- `prop_pw__c2`: the class step is of class 2, so the substitutions run (`rdi = u`). The first seven
conjuncts are the ones this definition always had; the last two are what the region needs and `Cut.c2` did
not pin down. `Regions` quantifies over EVERY value of `subs`, so without the last one
the region is false: the text runs `prop_pw_lsub` once per non-zero substitution register, which is
`subsOf x.σ inn md`, while the model runs `substAllLH subs u`, and for any other `subs` both the answer and
the model STATE differ. Without the class-2 conjunct the region is false too: `pwOfDatumH` substitutes only
when the datum is of class 2, and the text at `prop_pw__c2` always substitutes. -/
def PreC2 (φc : Nat) (u : Handle) (subs : List (List Handle × List Handle)) (md : Mode)
    (inn : Option (List Handle × Handle)) (s : MachineData) : Prop :=
  Hot W nd x t φc s ∧ s.regs.rdi.toBitVec.toNat = u ∧ u < 2 ^ 32 ∧ (x.σ.store.decodeL u).isSome ∧
    OutOK x.fe x.σ x.a.e md s.regs.r8.toBitVec ∧ InOK x.fe x.σ inn s.regs.r9.toBitVec ∧
    Goal (KView.withEnv W) x = (pwOfDatumHF2 (.lvl u subs) >>= fun pw =>
      pure (match md with | .proj => (if pw.isNever then some pw else none) | _ => some pw)) x.σ ∧
    (∀ l, x.σ.store.decodeL u = some l → PropWhen.isClass2 (Level.zeronessOf l) = true) ∧
    subs = subsOf x.σ inn md

/-- `prop_pw__ret0` / `prop_pw__ret1`: the model's answer is settled. -/
def PreRet (φc : Nat) (v : Option PropWhen) (s : MachineData) : Prop :=
  Hot W nd x t φc s ∧ Goal (KView.withEnv W) x = .ok (v, x.σ)

/-- `prop_pw__r0` / `prop_pw__r1`: the model's answer is settled at the call's state, and `r8` holds the key. -/
def PreR (φc : Nat) (v : Option PropWhen) (s : MachineData) : Prop :=
  PreRet W nd x t φc v s ∧ OutKey x.fe x.σ x.a.e s.regs.r8.toBitVec

/-- `prop_pw__out`, the registers: the stack and the callee-saved registers are the call's, the answer `v` is
settled at `σ'`, `eax` holds its code, `r8` the key. -/
def PreOut (v : Option PropWhen) (σ' : RState) (φ' : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.df = false ∧ Kept t s ∧ Kraken.X64.SysV.SavedRegs t s ∧
    t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    x.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
    x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ fuelTop ∧ KRep (KView.withEnv W) x.fe x.x x.σ ∧
    x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ Goal (KView.withEnv W) x = .ok (v, σ') ∧
    s.regs.rax.toBitVec.toNat = pwCode v ∧ OutKey x.fe x.σ x.a.e s.regs.r8.toBitVec

/-! ### The table -/

/-- The phase scale of the measure. -/
def ph : Nat := 1125899906842624

/-- The local part of the measure in the peel/unwrap phase: `k` is primary (`prop_pw__uw_done` jumps back
to `prop_pw__peel_k` with `k - 1`), then the label, then the unwrap fuel. -/
def pl (k c : Nat) : Nat := k * 2048 + c

def cuts (R : SepProp) (ra : Int64) : Cuts Cut where
  lab
    | .entry => "prop_pw"
    | .walk .. => "prop_pw__walk"
    | .app .. => "prop_pw__app"
    | .head .. => "prop_pw__head"
    | .constE .. => "prop_pw__const"
    | .projE .. => "prop_pw__proj"
    | .tsp .. => "prop_pw__tsp"
    | .tspPi .. => "prop_pw__tsp_pi"
    | .tspNpi .. => "prop_pw__tsp_npi"
    | .tspApp .. => "prop_pw__tsp_app"
    | .htp .. => "prop_pw__htp"
    | .bd .. => "prop_pw__bd"
    | .peel .. => "prop_pw__peel"
    | .peelK .. => "prop_pw__peel_k"
    | .peel0 .. => "prop_pw__peel0"
    | .uw0 .. => "prop_pw__uw0"
    | .uw .. => "prop_pw__uw"
    | .uwDone .. => "prop_pw__uw_done"
    | .res .. => "prop_pw__res"
    | .resSort .. => "prop_pw__res_sort"
    | .c1 .. => "prop_pw__c1"
    | .c2 .. => "prop_pw__c2"
    | .ret0 .. => "prop_pw__ret0"
    | .ret1 .. => "prop_pw__ret1"
    | .pwmMiss .. => "prop_pw__pwm_miss"
    | .r0 .. => "prop_pw__r0"
    | .r1 .. => "prop_pw__r1"
    | .out .. => "prop_pw__out"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
        Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (propPwC W nd).args x s ∧ (propPwC W nd).acc x s
    | .walk h φc => PreWalk W nd x t φc h
    | .app h φc => PreApp W nd x t φc h
    | .head h v φc => PreHead W nd x t φc h v
    | .constE h c us φc => PreConstE W nd x t φc h c us
    | .projE h S y i φc => PreProjE W nd x t φc h S y i
    | .tsp T md φc => PreTsp W nd x t φc T md
    | .tspPi root h d md φc => PreTspPi W nd x t φc root h d md
    | .tspNpi root h d v md φc => PreTspNpi W nd x t φc root h d v md
    | .tspApp root h d n md φc => PreTspApp W nd x t φc root h d n md
    | .htp root hd d n v md φc => PreHtp W nd x t φc root hd d n v md
    | .bd ee kk n md φc => PreBd W nd x t φc ee kk n md
    | .peel ee k inn md φc => PrePeel W nd x t φc ee k inn md
    | .peelK ee k inn md φc => PrePeelK W nd x t φc ee k inn md
    | .peel0 ee inn md φc => PrePeel0 W nd x t φc ee inn md
    | .uw0 ee k inn md φc => PreUw0 W nd x t φc ee k inn md
    | .uw ee f k inn md φc => PreUw W nd x t φc ee f k inn md
    | .uwDone ee k inn md φc => PreUwDone W nd x t φc ee k inn md
    | .res ee inn md φc => PreRes W nd x t φc ee inn md
    | .resSort ee u inn md φc => PreResSort W nd x t φc ee u inn md
    | .c1 pw md φc => PreC1 W nd x t φc pw md
    | .c2 u subs md inn φc => PreC2 W nd x t φc u subs md inn
    | .ret0 φc => PreRet W nd x t φc none
    | .ret1 φc => PreRet W nd x t φc (some .never)
    | .pwmMiss h c us φc => PreConstE W nd x t φc h c us
    | .r0 φc => PreR W nd x t φc none
    | .r1 φc => PreR W nd x t φc (some .never)
    | .out v σ' φ' => PreOut W nd x t v σ' φ'
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((KCells (KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ emp ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .walk _ φc | .app _ φc | .head _ _ φc | .constE _ _ _ φc | .projE _ _ _ _ φc | .tsp _ _ φc | .tspPi _ _ _ _ φc
    | .tspNpi _ _ _ _ _ φc | .tspApp _ _ _ _ _ φc | .htp _ _ _ _ _ _ φc | .bd _ _ _ _ φc
    | .peel _ _ _ _ φc | .peelK _ _ _ _ φc | .peel0 _ _ _ φc | .uw0 _ _ _ _ φc | .uw _ _ _ _ _ φc
    | .uwDone _ _ _ _ φc | .res _ _ _ φc | .resSort _ _ _ _ φc | .c1 _ _ φc | .c2 _ _ _ _ φc
    | .ret0 φc | .ret1 φc | .pwmMiss _ _ _ φc | .r0 φc | .r1 φc =>
        fun _ => SepProp.Satisfies (HotMem W x R ra t φc)
    | .out _ σ' φ' => fun _ m => ∃ x' : KImg (KView.withEnv W), OutX W x σ' x' ∧ m ⊨ OutMem W x R ra t x' φ'
  meas
    | .entry => fun _ => 2 ^ 63
    | .walk h _ => fun _ => 9 * ph + 8 * h + 4
    | .app h _ => fun _ => 9 * ph + 8 * h + 3
    | .head h _ _ => fun _ => 9 * ph + 8 * h + 2
    | .constE h _ _ _ => fun _ => 9 * ph + 8 * h + 1
    | .projE h _ _ _ _ => fun _ => 9 * ph + 8 * h + 1
    | .tsp T _ _ => fun _ => 8 * ph + 4 * T + 3
    | .tspPi _ h _ _ _ => fun _ => 8 * ph + 4 * h + 2
    | .tspNpi _ h _ _ _ _ => fun _ => 8 * ph + 4 * h + 1
    | .tspApp _ h _ _ _ _ => fun _ => 8 * ph + 4 * h
    | .htp .. => fun _ => 7 * ph
    | .bd ee _ _ _ _ => fun _ => 6 * ph + ee
    | .peel _ k _ _ _ => fun _ => 5 * ph + pl k 1024
    | .peelK _ k _ _ _ => fun _ => 5 * ph + pl k 896
    | .peel0 .. => fun _ => 5 * ph + pl 0 960
    | .uw0 _ k _ _ _ => fun _ => 5 * ph + pl k 768
    | .uw _ f k _ _ _ => fun _ => 5 * ph + pl k (512 + 32 * f)
    | .uwDone _ k _ _ _ => fun _ => 5 * ph + pl k 256
    | .res .. => fun _ => 4 * ph + 1
    | .resSort .. => fun _ => 4 * ph
    | .c2 .. => fun _ => 3 * ph
    | .c1 .. => fun _ => 2
    | .ret0 _ => fun _ => 0
    | .ret1 _ => fun _ => 0
    | .pwmMiss h _ _ _ => fun _ => 9 * ph + 8 * h
    | .r0 _ => fun _ => 1
    | .r1 _ => fun _ => 1
    | .out .. => fun _ => 0

end Table

/-! ## The returns -/

section Ret

variable [XHost] (W : KView)

omit [XHost] in
/-- The memory at a return of the hot path: the return cell given back to the stack area. The hot path
pushes nothing, so the area below is the call's and only the cell changes shape. -/
theorem ret_mem {m : DataMem} {r lo ra : BitVec 64} {A B C R : SepProp}
    (hm : m ⊨ (r ↦₆₄ ra) ∗ ((A ∗ B ∗ C ∗ memRegion lo (r.toNat - lo.toNat)) ∗ R)) :
    m ⊨ memRegion r 8 ∗ ((A ∗ B ∗ C ∗ memRegion lo (r.toNat - lo.toNat)) ∗ R) :=
  SepProp.Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) hm

/-- **A return of the hot path** (`prop_pw__ret0`, `prop_pw__ret1`, `prop_pw__c1`): the state and the image
are the call's, so only the return cell moves. -/
theorem pw_ret {nd : Nat} {x : KArgs (KView.withEnv W) HE} {R : SepProp} {ra : Int64} {t st : MachineData}
    (v : Option PropWhen) (φ' : Nat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : M3c.proofPWLHF2 x.fe x.a.e x.σ = .ok (v, x.σ))
    (hrax : st.regs.rax.toBitVec.toNat = pwCode v)
    (hrep : KRep (KView.withEnv W) x.fe x.x x.σ) (hφ : φ' ≤ x.φ)
    {P : SepProp} (hm : st.dmem ⊨ P)
    (hP : P ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((KCells (KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim φ' x.e ∗ emp ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    (propPwC W nd).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine rmC.out_ret (KView.withEnv W) v x.σ x.x φ' hrsp hdf hsaved hkept
    ⟨hres, hrax, hrep, KGeom.refl _, Store.Ext.refl _, hφ, fun _ _ _ => rfl⟩ ?_
  exact ret_mem (SepProp.Satisfies.mono hP hm)

/-- **A give-up of `prop_pw`**: a callee's. -/
theorem pw_end {nd : Nat} {x : KArgs (KView.withEnv W) HE} {R : SepProp} {ra : Int64}
    {t t' st : MachineData} {pc : Int64}
    (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc st) (h14 : t'.regs.r14 = t.regs.r14)
    (h15 : t'.regs.r15 = t.regs.r15) (hk : Kept t t') (hm : st.dmem ⊨ anyHeap ∗ R) :
    (propPwC W nd).Outcome 0 x R ra t ⟨st, pc⟩ :=
  rmC.out_end_of (KView.withEnv W) h h14 h15 hk hm

end Ret

/-! ## The regions, and the contract from them -/

section Assemble

variable [XHost] (W : KView)

def Regions (nd : Nat) : Prop :=
  256 ≤ nd → ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table") →
    ConLecheX86.F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness") →
    ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find") →
    (∃ ndS, ndS + 64 ≤ nd ∧
      (PropPw.lsubC W ndS).Meets 0 (Kraken.Labels.label! "prop_pw_lsub")) →
    ∀ (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData) (i : Cut),
      (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) i

set_option maxRecDepth 20000 in
theorem prop_pw_meets_code {k : Nat} (_hk : XInfixAt PropPw.code k) (nd : Nat) (hnd : 256 ≤ nd)
    (heft : ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
    (hz : ConLecheX86.F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness"))
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hlsub : ∃ ndS, ndS + 64 ≤ nd ∧
      (PropPw.lsubC W ndS).Meets 0 (Kraken.Labels.label! "prop_pw_lsub"))
    (hreg : Regions W nd) :
    (propPwC W nd).Meets 0 (Kraken.Labels.label! "prop_pw") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [propPwC, rmC, KnotWords, LimitCell, FuelCell, TowerCell] at hmem
  exact (cuts W nd x t R ra).runs_label (fun i => hreg hnd heft hz hef hlsub x R ra t i) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end Assemble

end ConLecheX86.F2.Prove.F7.Pw164
