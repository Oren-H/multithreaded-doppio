import ConLecheX86.F2.Prove.Head.RProj
import ConLecheX86.F2.Prove.Head.RProjOpenRel
import ConLecheX86.F2.Prove.Head.RProjOpenArea
import ConLecheX86.F2.Prove.Head.LvC
import ConLecheX86.F2.Prove.Head.RPk
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.KCallF
import ConLecheX86.F2.Prove.F5.Spine2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE resH)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.POpen

/-! ## The callees -/

/-- What is asked of the walk that puts levels into a term. -/
def LvOK (fe : EnvV) (lv : Handle → Handle → RM Handle) : Prop :=
  ∀ {t L : Handle} {σ σ' : RState} {r : Handle} {T T' : Expr}, lv t L σ = .ok (r, σ') → σ.store.WF → TabOK fe σ.store → σ.store.decodeE t = some T →
    σ.store.lbr t < satLbr → L ≠ 0 → LvS fe σ.store L T T' → σ'.store.decodeE r = some T' ∧ σ'.store.lbr r < satLbr

section

variable [XHost] {W : KView} (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns)

structure Callees11 (wm : WMem (KView.withEnv W)) (lr : EnvV → Handle → Handle → Array Handle → RM Handle) (n : Nat)
    (y : KArgs (KView.withEnv W) RunA) : Prop where
  lv : (lvC (KView.withEnv W) (fun fe => (C fe y.e (K fe n y.e)).lv) n).Meets 0 (Kraken.Labels.label! "asks_wm_lv")
  lvR : LvOK y.fe (runP K C n y).C.lv
  inst : ∀ m, (instC GdS LvS lr (KView.withEnv W) wm m).Meets 0 (Kraken.Labels.label! "wm_inst")
  instF : ∀ A t e, (runP K C n y).C.inst A t e = wmInstHF2 (lr y.fe) A t e
  lrR : LrOK (LvS y.fe) (lr y.fe)
  mkp : ∃ nd, nd + 48 ≤ cStackSlack ∧ (mkProjK (KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "st_mk_proj")
  get : ∃ ng, ng + 48 ≤ cStackSlack ∧ (pgetC W ng).Meets 0 (Kraken.Labels.label! "kr_wcore_get")

end

/-! ## The rest of the step -/

/-- The projection built, asked as a whole. -/
def openBuild (P : WmP) (s : MS) : RM Next := do
  let (v, A) ← P.C.inst s.A s.t s.e
  pure (.pk, { s with A := A, t := v })

/-- The step behind the structure `y` under the top `e`. -/
def openRest (P : WmP) (s : MS) (S : Handle) (i : Nat) (y : Handle) (e : Nat) : RM Next := do
  match ← Red.view (← Red.appFn y) with
  | .const c us =>
    let args ← Red.appArgs y
    match ← ctorField P.fe S i c us args.length with
    | some j =>
      if s.c = 0 then pure (.hand, s) else
      match args[j]? with
      | some f => pure (.disp, { s with t := f, e := e, c := s.c - 1 })
      | none => throw .exhausted
    | none => openBuild P s
  | _ => openBuild P s

/-- The step behind the structure `y`, a node: the projection of it built, its kept answer asked. -/
noncomputable def openAsk (P : WmP) (s : MS) (S : Handle) (i : Nat) (y : Handle) (e : Nat) : RM Next := do
  let t ← M3c.mkProjHF2 S i y
  match ← whnfCoreLookupH P.fe P.eager false t with
  | some v => rPkAns { s with t := t } v
  | none => openRest P { s with t := t } S i y e

/-- The step from a turn of the walk to the structure. -/
noncomputable def openFrom (P : WmP) (s : MS) (S : Handle) (i : Nat) (x z : Handle) (e : Nat) : RM Next := do
  let (A, y, e, b) ← followVar P s.A x s.e z e
  if b then openAsk P { s with A := A } S i y e else openRest P { s with A := A } S i y e

theorem rProjOpen_eq (P : WmP) (s : MS) (S : Handle) (i : Nat) (x : Handle) : rProjOpenF2 P s S i x = openFrom P s S i x x s.e := rfl

/-! ## The table -/

section

variable [XHost] (L : Lim2) {W : KView} (hs : W.Stk) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns)
  (wm : WMem (KView.withEnv W))

/-- **What holds at every place inside**: a part of the step is done, a projection `S i` is the head, its environment stands. -/
structure OCom (n : Nat) (y : KArgs (KView.withEnv W) RunA) (t : MachineData) (b : BitVec 64) (S : Handle) (i : Nat) (g : G W) (run : RM Next)
    (g' : G W) (q : MachineData) : Prop where
  fway : FWay L K C n y t b .disp g run g' q
  rbx : q.regs.rbx.toBitVec = BitVec.ofNat 64 g'.s.t
  r13 : q.regs.r13.toBitVec = slotAt b g'.s.a
  r12 : q.regs.r12.toBitVec = slotAt b g'.s.e
  view : ∃ x, g'.σ.store.viewE? g'.s.t = some (.proj S i x)
  hw : HwOK (runP K C n y) b .disp g'.s g'.w
  wf : g'.s.A.Wf
  c : g'.s.c ≤ 4096
  env : HdS y.fe g'.σ.store g'.s.A g'.s.sb g'.s.A.nx g'.s.t g'.s.e
  note : NoteOK wm g'.s.sb g'.w.nt g'.s.A g'.σ.store g'.x.kept

/-- The places inside. -/
inductive OCut (W : KView)
  /-- `wm_run__proj_open`: the walk begins (again) -/
  | po (g' : G W)
  /-- `wm_run__pv`: the term `z` under the top `e`, its records below `hi` -/
  | pv (g' : G W) (z : Handle) (e hi : Nat)
  /-- `wm_run__pq`: the structure is the node `a`, out of a slot or a record -/
  | pq (g' : G W) (a : Handle)
  /-- `wm_run__pv_end`: the structure `y` under the top `e` -/
  | pe (g' : G W) (y : Handle) (e : Nat)
  /-- `wm_run__pw`: down the spine of `y`, at `cur`, an application; the arguments passed -/
  | pw (g' : G W) (y : Handle) (e : Nat) (cur : Handle) (acc : List Handle)
  /-- `wm_run__ph`: the spine's head -/
  | ph (g' : G W) (y : Handle) (e : Nat) (cur : Handle) (acc : List Handle)
  /-- `wm_run__pt`: the constructor's type `ty` has `m` more arguments to take; the field is argument `j` of `acc`, `r` steps from the end -/
  | pt (g' : G W) (y : Handle) (e : Nat) (acc : List Handle) (j r m : Nat) (ty : Handle)
  /-- `wm_run__pa`: `r` steps from the argument `f` at `cur` -/
  | pa (g' : G W) (e : Nat) (f cur : Handle) (r : Nat) (acc : List Handle)
  /-- `wm_run__pn`: the projection is built -/
  | pn (g' : G W)

/-- **The inner table** of the region that began at `g`. -/
def ocuts (n : Nat) (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (S : Handle) (i : Nat) (x : Handle)
    (g : G W) : Cuts (OCut W) where
  lab
    | .po .. => "wm_run__proj_open"
    | .pv .. => "wm_run__pv"
    | .pq .. => "wm_run__pq"
    | .pe .. => "wm_run__pv_end"
    | .pw .. => "wm_run__pw"
    | .ph .. => "wm_run__ph"
    | .pt .. => "wm_run__pt"
    | .pa .. => "wm_run__pa"
    | .pn .. => "wm_run__pn"
  pre
    | .po g' => fun q => OCom L K C wm n y t b S i g (openFrom (runP K C n y) g'.s S i x x g'.s.e) g' q ∧ g'.σ.store.viewE? g'.s.t = some (.proj S i x)
    | .pv g' z e hi => fun q => OCom L K C wm n y t b S i g (openFrom (runP K C n y) g'.s S i x z e) g' q ∧ q.regs.rdi.toBitVec = BitVec.ofNat 64 z ∧
        q.regs.rsi.toBitVec = slotAt b e ∧ hi ≤ g'.s.A.nx ∧ HdS y.fe g'.σ.store g'.s.A g'.s.sb hi z e ∧ g'.σ.store.viewE? g'.s.t = some (.proj S i x)
    | .pq g' a => fun q => OCom L K C wm n y t b S i g (openAsk (runP K C n y) g'.s S i a g'.s.e) g' q ∧ q.regs.rdi.toBitVec = BitVec.ofNat 64 a ∧
        Node0 g'.σ.store a
    | .pe g' z e => fun q => OCom L K C wm n y t b S i g (openRest (runP K C n y) g'.s S i z e) g' q ∧ q.regs.rdi.toBitVec = BitVec.ofNat 64 z ∧
        q.regs.rsi.toBitVec = slotAt b e ∧ LiveE g'.σ.store z
    | .pw g' z e cur acc => fun q => OCom L K C wm n y t b S i g (openRest (runP K C n y) g'.s S i z e) g' q ∧ q.regs.rdi.toBitVec = BitVec.ofNat 64 z ∧
        q.regs.rsi.toBitVec = slotAt b e ∧ q.regs.rdx.toBitVec.toNat = cur ∧ q.regs.rcx.toBitVec.toNat = acc.length ∧
        Red.appFnS g'.σ.store z = Red.appFnS g'.σ.store cur ∧ Red.appArgsAccS g'.σ.store z [] = Red.appArgsAccS g'.σ.store cur acc ∧
        LiveE g'.σ.store z ∧ acc.length + cur ≤ z ∧ ∃ f a, g'.σ.store.viewE? cur = some (.app f a)
    | .ph g' z e cur acc => fun q => OCom L K C wm n y t b S i g (openRest (runP K C n y) g'.s S i z e) g' q ∧ q.regs.rdi.toBitVec = BitVec.ofNat 64 z ∧
        q.regs.rsi.toBitVec = slotAt b e ∧ q.regs.rdx.toBitVec.toNat = cur ∧ q.regs.rcx.toBitVec.toNat = acc.length ∧
        Red.appFnS g'.σ.store z = some cur ∧ Red.appArgsAccS g'.σ.store z [] = some acc ∧ LiveE g'.σ.store z ∧ LiveE g'.σ.store cur ∧ acc.length < 2 ^ 32
    | .pt g' z e acc j r m ty => fun q => OCom L K C wm n y t b S i g (fun σ => (if (Red.peelPisS σ.store m ty).isSome then
          (if g'.s.c = 0 then pure (.hand, g'.s) else
            match acc[j]? with
            | some f => pure (.disp, { g'.s with t := f, e := e, c := g'.s.c - 1 })
            | none => throw .exhausted : RM Next)
          else openBuild (runP K C n y) g'.s) σ) g' q ∧ q.regs.rdi.toBitVec = BitVec.ofNat 64 z ∧ q.regs.rsi.toBitVec = slotAt b e ∧
        q.regs.rdx.toBitVec = BitVec.ofNat 64 ty ∧ q.regs.r8.toBitVec = BitVec.ofNat 64 m ∧ q.regs.rax.toBitVec = BitVec.ofNat 64 r ∧
        Red.appArgsAccS g'.σ.store z [] = some acc ∧ LiveE g'.σ.store z ∧ LiveE g'.σ.store ty ∧ 1 ≤ m ∧ m < 2 ^ 32 ∧ 1 ≤ r ∧ r < 2 ^ 32 ∧ j + r = acc.length
    | .pa g' e f cur r acc => fun q => OCom L K C wm n y t b S i g (pure (.disp, { g'.s with t := f, e := e })) g' q ∧ q.regs.rdi.toBitVec = BitVec.ofNat 64 cur ∧
        q.regs.rsi.toBitVec = slotAt b e ∧ q.regs.rax.toBitVec = BitVec.ofNat 64 r ∧ 1 ≤ r ∧ r < 2 ^ 32 ∧ LiveE g'.σ.store cur ∧
        Red.appArgsAccS g'.σ.store cur [] = some acc ∧ r ≤ acc.length ∧ acc[acc.length - r]? = some f
    | .pn g' => fun q => OCom L K C wm n y t b S i g (openBuild (runP K C n y) g'.s) g' q
  mem
    | .po g' | .pv g' .. | .pq g' .. | .pe g' .. | .pw g' .. | .ph g' .. | .pt g' .. | .pa g' .. | .pn g' => fun _ => SepProp.Satisfies (Mem y R ra t b g')
  meas
    | .po g' => fun _ => 2 ^ 45 + (lvLeft g'.s.A * 2 ^ 16 + 2 ^ 15)
    | .pv g' _ _ hi => fun _ => 2 ^ 45 + (lvLeft g'.s.A * 2 ^ 16 + hi)
    | .pq .. => fun _ => 2 ^ 44 + 2 ^ 34
    | .pe .. => fun _ => 2 ^ 44 + 2 ^ 33
    | .pw _ _ _ cur _ => fun _ => 2 ^ 44 + cur
    | .ph .. => fun _ => 2 ^ 43
    | .pt _ _ _ _ _ _ m _ => fun _ => 2 ^ 42 + m
    | .pa _ _ _ _ r _ => fun _ => 2 ^ 41 + r
    | .pn .. => fun _ => 0

/-- An exit of the outer region, from the inside. -/
theorem exit_in {T : MachineState → Prop} {ι : Type} {D : Cuts ι} {n₁ : Nat} {a : Int64} {q : MachineData} {A : DataMem → Prop}
    (h : ExitS (fun a s' => Runs a s' T) a q A) : ExitS (fun a s' => Runs a s' (D.Tgt T n₁)) a q A :=
  fun m hm => (h m hm).mono fun _ => Or.inl

end

end ConLecheX86.F2.Prove.Head.POpen
