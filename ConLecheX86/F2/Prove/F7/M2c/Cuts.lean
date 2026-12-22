import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.M2c.Code
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import X86WP.Loop.Tactic
import ConLecheX86.M3a.Scope
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.M2c
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.M2c

open_if_ns ConLecheX86.F2.Prove.F7

/-! ## The model after each cut (pieces of `majorToCtorH`) -/

noncomputable section Model

variable (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (major : Handle)

/-- K after `mk_app_n`: the guard, the io type, `defeq`, proof irrelevance, the view. -/
def certTail (tmaj fab : Handle) : RM MajorViewH := do
  if ← Red.fabGuardD d fab major then do
    let tfab ← k.inferIO d fab
    if ← k.defeq d tmaj tfab then
      if ← proofIrrelHF2 fe eager k d fab major then ctorViewH fe fab
      else pure (.stuck major)
    else pure (.stuck major)
  else pure (.stuck major)

/-- η after `mk_app_n`: the guard, the view (no certificate). -/
def etaFab (fab : Handle) : RM MajorViewH := do
  if ← Red.fabGuardD d fab major then ctorViewH fe fab
  else pure (.stuck major)

/-- After `mk_app_n` in mode `mode` (0 K, 1 η). -/
def fabTail (mode : Nat) (tmaj fab : Handle) : RM MajorViewH :=
  if mode = 1 then etaFab fe d major fab else certTail fe eager k d major tmaj fab

/-- The arguments of the fabricated application: K the first `cnP` of the spine, else the spine and the
projections. -/
def fabArgs (mode : Nat) (margs : List Handle) (cnP : Nat) (projs : List Handle) : List Handle :=
  if mode = 0 then margs.take cnP else margs ++ projs

def appRest (mode : Nat) (h : Handle) (margs : List Handle) (cnP : Nat) (tmaj : Handle) (projs : List Handle) :
    RM MajorViewH := do
  let fab ← Red.mkAppNF2 h (fabArgs mode margs cnP projs)
  fabTail fe eager k d major mode tmaj fab

def afterProjs (mode : Nat) (rlc ust : Handle) (margs : List Handle) (cnP : Nat) (tmaj : Handle)
    (projs : List Handle) : RM MajorViewH := do
  let h ← Red.mkEF2 (.const rlc ust)
  appRest fe eager k d major mode h margs cnP tmaj projs

def bufRest (mode extra : Nat) (rlc T ust : Handle) (margs : List Handle) (cnP : Nat) (tmaj : Handle) :
    RM MajorViewH := do
  let projs ← projNodesHF2 T major (List.range extra)
  afterProjs fe eager k d major mode rlc ust margs cnP tmaj projs

def projRest (mode extra i : Nat) (ps : List Handle) (rlc T ust : Handle) (margs : List Handle) (cnP : Nat)
    (tmaj : Handle) : RM MajorViewH := do
  let ps' ← projNodesHF2 T major (List.range' i (extra - i))
  afterProjs fe eager k d major mode rlc ust margs cnP tmaj (ps ++ ps')

def kTail (rlc : Handle) (cvj : CValH) (cnP : Nat) (T : Handle) : RM MajorViewH := do
  let tmaj₀ ← k.inferIO d major
  let tmaj ← k.whnf d tmaj₀
  match ← Red.view (← Red.appFn tmaj) with
  | .const T' ust => do
    let nust ← Red.lsLen ust
    if T' == T ∧ cvj.lps.length = nust then do
      let margs ← Red.appArgs tmaj
      if cnP ≤ margs.length then do
        let h ← Red.mkEF2 (.const rlc ust)
        let fab ← Red.mkAppNF2 h (margs.take cnP)
        certTail fe eager k d major tmaj fab
      else pure (.stuck major)
    else pure (.stuck major)
  | _ => pure (.stuck major)

def etaTail (T : Handle) (cvT : CValH) (tbl : ProjTableH) : RM MajorViewH := do
  let tmaj₀ ← k.inferIO d major
  let tmaj ← k.whnf d tmaj₀
  match ← Red.view (← Red.appFn tmaj) with
  | .const T' ust => do
    let margs ← Red.appArgs tmaj
    let ustL ← Red.lsView ust
    if T' == T ∧ margs.length = tbl.numParams ∧ ustL.length = cvT.lps.length then do
      let projs ← projNodesHF2 T major (List.range tbl.numFields)
      let h ← Red.mkEF2 (.const tbl.ctor ust)
      let fab ← Red.mkAppNF2 h (margs ++ projs)
      etaFab fe d major fab
    else pure (.stuck major)
  | _ => pure (.stuck major)

def tailAt (mode : Nat) (rlc : Handle) (cvj : CValH) (cnP : Nat) (T : Handle) (cvT : CValH)
    (tb? : Option ProjTableH) : RM MajorViewH :=
  match mode, tb? with
  | 0, _ => kTail fe eager k d major rlc cvj cnP T
  | 1, some tbl => etaTail fe k d major T cvT tbl
  | _, _ => pure (.stuck major)

/-- After the η test (`etaRescueTableH`): the η rescue at the table it answers, else stuck. -/
def etaOr (rlc : Handle) (cvj : CValH) (T : Handle) (cvT : CValH) (caps : IndCapsH) (tb? : Option ProjTableH) :
    RM MajorViewH :=
  match etaRescueTableH tb? rlc cvj cvT caps with
  | some tbl => etaTail fe k d major T cvT tbl
  | none => pure (.stuck major)

end Model

/-! ## The frame -/

/-- The base of the frame words (`rbp` from the prologue on): `t.rsp - 168` (four pushes and 136 bytes). -/
def fb (t : MachineData) : BitVec 64 := t.regs.rsp.toBitVec - 168#64

/-- The seventeen frame words F[0..128] (`w<o>` at `fb + o`): R, base, major, d, Cj, base_j, CT, base_T, tmaj,
tbl, rl.ctor, T, cnP, mode, ust, k, fab. -/
structure Loc where
  w0 : BitVec 64
  w8 : BitVec 64
  w16 : BitVec 64
  w24 : BitVec 64
  w32 : BitVec 64
  w40 : BitVec 64
  w48 : BitVec 64
  w56 : BitVec 64
  w64 : BitVec 64
  w72 : BitVec 64
  w80 : BitVec 64
  w88 : BitVec 64
  w96 : BitVec 64
  w104 : BitVec 64
  w112 : BitVec 64
  w120 : BitVec 64
  w128 : BitVec 64

def LocCells (b : BitVec 64) (l : Loc) : SepProp :=
  (b ↦₆₄ l.w0) ∗ ((b + 8#64) ↦₆₄ l.w8) ∗ ((b + 16#64) ↦₆₄ l.w16) ∗ ((b + 24#64) ↦₆₄ l.w24) ∗
    ((b + 32#64) ↦₆₄ l.w32) ∗ ((b + 40#64) ↦₆₄ l.w40) ∗ ((b + 48#64) ↦₆₄ l.w48) ∗ ((b + 56#64) ↦₆₄ l.w56) ∗
    ((b + 64#64) ↦₆₄ l.w64) ∗ ((b + 72#64) ↦₆₄ l.w72) ∗ ((b + 80#64) ↦₆₄ l.w80) ∗ ((b + 88#64) ↦₆₄ l.w88) ∗
    ((b + 96#64) ↦₆₄ l.w96) ∗ ((b + 104#64) ↦₆₄ l.w104) ∗ ((b + 112#64) ↦₆₄ l.w112) ∗
    ((b + 120#64) ↦₆₄ l.w120) ∗ ((b + 128#64) ↦₆₄ l.w128)

/-- The return cell and the four pushed registers (`t` the entry). -/
def Saved (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec)

/-- **The frame**: the saved words and the frame words. -/
def Fr (ra : Int64) (t : MachineData) (l : Loc) : SepProp := Saved ra t ∗ LocCells (fb t) l

/-- The size of the argument buffer of `n` u32 cells: `4n` rounded up to 16 (`leaq 15(,%rcx,4); andq $-16`). -/
def bsz (n : Nat) : Nat := (4 * n + 15) / 16 * 16

def Buf (a : BitVec 64) (ws : List (BitVec 32)) (sz : Nat) : SepProp :=
  (ConLecheX86.Prove.Store.pointsToWords32 a ws) ∗ memRegion (a + BitVec.ofNat 64 (4 * ws.length)) (sz - 4 * ws.length)

/-- The u32 cells of handles. -/
def cells32 (hs : List Handle) : List (BitVec 32) := hs.map (BitVec.ofNat 32)

/-- F[0..24]: the four arguments as the prologue stored them (`movq %rdi, 0(%rbp)` ..). -/
def LocArgs (t : MachineData) (l : Loc) : Prop :=
  l.w0 = t.regs.rdi.toBitVec ∧ l.w8 = t.regs.rsi.toBitVec ∧ l.w16 = t.regs.rdx.toBitVec ∧
    l.w24 = t.regs.rcx.toBitVec

/-! ## The ghost values -/

structure G1 where
  rl : RecRuleH
  cvj : CValH
  cnP : Nat
  cnF : Nat
  T : Handle
  cvT : CValH
  caps : IndCapsH
  Cj : BitVec 64
  bj : BitVec 64
  CT : BitVec 64
  bT : BitVec 64
  tw : BitVec 64

/-- F[32..96] as the text stored them (u32 fields zero-extended). -/
def LocRec (g : G1) (l : Loc) : Prop :=
  l.w32 = g.Cj ∧ l.w40 = g.bj ∧ l.w48 = g.CT ∧ l.w56 = g.bT ∧ l.w72 = g.tw ∧
    l.w80 = BitVec.ofNat 64 g.rl.ctor ∧ l.w88 = BitVec.ofNat 64 g.T ∧ l.w96 = BitVec.ofNat 64 g.cnP

structure G2 where
  tmaj : Handle
  ust : Handle
  margs : List Handle
  extra : Nat

/-- F[64], F[112], F[120]. -/
def LocSpine (g2 : G2) (l : Loc) : Prop :=
  l.w64 = BitVec.ofNat 64 g2.tmaj ∧ l.w112 = BitVec.ofNat 64 g2.ust ∧
    l.w120 = BitVec.ofNat 64 g2.margs.length

/-- The level-parameter list of the CREC at `C` (list base `b`): the CREC's word 1 high half is `ol`, and the
counted u32 list at word `ol` of the CREC's area is `lps` (ENV or the overlay records, as `CRecAt`). -/
def LpsAt (e : EnvImg) (C b : BitVec 64) (ol : Nat) (lps : List Handle) : Prop :=
  ∃ o, (C = e.eb + BitVec.ofNat 64 (8 * o) ∧ b = e.eb ∧ fld (e.ews.getD (o + 1) 0) 32 32 = ol ∧
      ListAt e.ews e.et ol lps) ∨
    (C = e.rb + BitVec.ofNat 64 (8 * o) ∧ b = e.rb ∧ fld (e.rws.getD (o + 1) 0) 32 32 = ol ∧
      ListAt e.rws e.rt ol lps)

section Cuts

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

local notation "VW" => ConLecheX86.F2.Prove.F7.KView.withEnv W

def G1.ok (y : KArgs VW MTA) (g : G1) : Prop :=
  y.a.rules = [g.rl] ∧
    CRecAt y.x.env (.ctorInfo g.cvj g.cnP g.cnF g.T) g.Cj g.bj ∧
    CRecAt y.x.env (.indInfo g.cvT g.caps) g.CT g.bT ∧
    y.fe.findV y.σ.store g.rl.ctor = some (.ctorInfo g.cvj g.cnP g.cnF g.T) ∧
    y.fe.findV y.σ.store g.T = some (.indInfo g.cvT g.caps) ∧
    g.rl.ctor < 2 ^ 32 ∧ g.T < 2 ^ 32 ∧ g.cnP < 2 ^ 32 ∧
    IsNameN y.σ.store g.rl.ctor ∧ IsNameN y.σ.store g.T

def ModeOK (y : KArgs VW MTA) (g : G1) (mode : Nat) (tb? : Option ProjTableH) : Prop :=
  (mode = 0 ∧ y.a.isK = true ∧ tb? = none) ∨
  (mode = 1 ∧ y.a.isK = false ∧ ∃ tbl, tb? = some tbl ∧ (∃ rdx rcx, TableAt y.x.env tbl g.tw rdx rcx) ∧
    tbl.ctor = g.rl.ctor)

def G2.ok (σ : RState) (g : G1) (mode : Nat) (tb? : Option ProjTableH) (g2 : G2) : Prop :=
  LiveE σ.store g2.tmaj ∧ Red.numArgsS σ.store g2.tmaj 0 = some g2.margs.length ∧
    Red.appArgsAccS σ.store g2.tmaj [] = some g2.margs ∧
    (∃ hd, Red.appFnS σ.store g2.tmaj = some hd ∧ σ.store.viewE? hd = some (.const g.T g2.ust)) ∧
    g2.margs.length < 2 ^ 32 ∧ g2.extra < 2 ^ 32 ∧ mode ≤ 1 ∧
    (mode = 0 → g2.extra = 0 ∧ g.cnP ≤ g2.margs.length) ∧
    (mode = 1 → ∃ tbl, tb? = some tbl ∧ g2.extra = tbl.numFields)

/-- **What holds at every cut after the entry**: the entry's facts (the call `t`: the argument registers, the
image facts, the stack area), the frame's registers (`rbp = fb t`, `r14`, `r15`, DF, `Kept`), and the model: the
run of `majorToCtorH` from the entry state equals `rest` on the cut's state `σ`, whose image is `x` (`KRep`), with
the image's geometry kept, the store grown, `S_FUEL` not risen. -/
def Com (n : Nat) (y : KArgs VW MTA) (t : MachineData) (σ : RState) (x : KImg VW) (φ : Nat)
    (rest : RM MajorViewH) (s : MachineData) : Prop :=
  t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  StackArea y.lo t.regs.rsp.toBitVec ∧ y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧
  y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ y.φ ≤ n ∧ y.φ ≤ fuelTop ∧
  ConLecheX86.F2.Prove.F7.MTA.regs y.σ y.a t ∧ ConLecheX86.F2.Prove.F7.MTA.xi W y.a y.x ∧ KRep VW y.fe y.x y.σ ∧ KAcc VW y.S y.B y.x ∧
  s.regs.rbp.toBitVec = fb t ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  majorToCtorHF2 y.fe y.e (K y.fe n y.e) y.a.d y.a.c y.a.isK y.a.rules y.a.m y.σ = rest σ ∧
  KRep VW y.fe x σ ∧ KGeom VW y.x x ∧ y.σ.store.Ext σ.store ∧ φ ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ.store y.x.img x.img

/-- The memory at a cut without the buffer: the frame (`Fr`, the frame words `l`), the image at `x` with `S_FUEL`
= `φ`, the stack area below the frame, the caller's frame `R`. -/
def MemF (y : KArgs VW MTA) (R : SepProp) (ra : Int64) (t : MachineData) (x : KImg VW) (φ : Nat) (l : Loc) :
    SepProp :=
  Fr ra t l ∗ (KCells VW y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗ memRegion y.lo ((fb t).toNat - y.lo.toNat)) ∗ R

/-- The memory at a cut with the buffer at `a` (`sz` bytes, the cells `ws` written): the stack area below it. -/
def MemB (y : KArgs VW MTA) (R : SepProp) (ra : Int64) (t : MachineData) (x : KImg VW) (φ : Nat) (l : Loc)
    (a : BitVec 64) (ws : List (BitVec 32)) (sz : Nat) : SepProp :=
  Fr ra t l ∗ Buf a ws sz ∗
    (KCells VW y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗ memRegion y.lo (a.toNat - y.lo.toNat)) ∗ R

end Cuts

/-! ## The cuts -/

/-- **The cuts of `major_to_ctor`.** Each carries the model state `σ`, its image `x`, `S_FUEL` `φ` and the ghost
values of its point. -/
inductive Cut (V : KView) where
  | entry
  | lps (σ : RState) (x : KImg V) (φ : Nat) (g : G1) (tbl : ProjTableH) (oj oT j : Nat)
  | tmaj (σ : RState) (x : KImg V) (φ : Nat) (g : G1) (mode : Nat) (tb? : Option ProjTableH)
  | buf (σ : RState) (x : KImg V) (φ : Nat) (g : G1) (mode : Nat) (tb? : Option ProjTableH) (g2 : G2)
  | proj (σ : RState) (x : KImg V) (φ : Nat) (g : G1) (mode : Nat) (tb? : Option ProjTableH) (g2 : G2) (i : Nat)
      (ps : List Handle)
  | app (σ : RState) (x : KImg V) (φ : Nat) (g : G1) (mode : Nat) (tb? : Option ProjTableH) (g2 : G2)
      (ps : List Handle) (h : Handle)
  | closed (σ : RState) (x : KImg V) (φ : Nat) (g : G1) (mode : Nat) (tb? : Option ProjTableH) (g2 : G2)
      (ps : List Handle) (fab : Handle)
  | stuck (σ : RState) (x : KImg V) (φ : Nat)
  | ret (v : MajorViewH) (σ : RState) (x : KImg V) (φ : Nat)

/-- The rank of a cut (the measure): every region ends at a cut of a smaller rank; the loops by their variants. -/
def rank {V : KView} : Cut V → Nat
  | .entry => 2 ^ 40
  | .lps _ _ _ g _ _ _ j => 2 ^ 33 + 2 + (g.cvj.lps.length - j)
  | .tmaj .. => 2 ^ 33 + 1
  | .buf .. => 2 ^ 33
  | .proj _ _ _ _ _ _ g2 i _ => 4 + (g2.extra - i)
  | .app .. => 3
  | .closed .. => 2
  | .stuck .. => 1
  | .ret .. => 0

section Table

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

local notation "VW" => ConLecheX86.F2.Prove.F7.KView.withEnv W

/-- **The cut table.** -/
def cuts (n : Nat) (y : KArgs VW MTA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut VW) where
  lab
    | .entry => "major_to_ctor" | .lps .. => "major_to_ctor__lps"
    | .tmaj .. => "major_to_ctor__tmaj" | .buf .. => "major_to_ctor__buf" | .proj .. => "major_to_ctor__proj"
    | .app .. => "major_to_ctor__app" | .closed .. => "major_to_ctor__closed" | .stuck .. => "major_to_ctor__stuck" | .ret .. => "major_to_ctor__ret"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (majorToCtorC W K n).args y s ∧ (majorToCtorC W K n).acc y s
    | .lps σ x φ g tbl oj oT j => fun s =>
        Com W K n y t σ x φ
          (etaOr y.fe (K y.fe n y.e) y.a.d y.a.m g.rl.ctor g.cvj g.T g.cvT g.caps (some tbl)) s ∧
        G1.ok W y g ∧ s.regs.rsp.toBitVec = fb t ∧ y.a.isK = false ∧
        y.fe.findTableV σ.store g.T = some tbl ∧
        (∃ rdx rcx, TableAt y.x.env tbl g.tw rdx rcx) ∧ g.caps.eta = true ∧ tbl.ctor = g.rl.ctor ∧
        g.cvj.lps.length = g.cvT.lps.length ∧ j ≤ g.cvj.lps.length ∧
        (∀ i, i < j → g.cvj.lps[i]? = g.cvT.lps[i]?) ∧
        LpsAt y.x.env g.Cj g.bj oj g.cvj.lps ∧ LpsAt y.x.env g.CT g.bT oT g.cvT.lps ∧
        s.regs.rsi.toBitVec = g.bj + BitVec.ofNat 64 (8 * oj) ∧ s.regs.rdi.toBitVec = g.bT + BitVec.ofNat 64 (8 * oT) ∧
        s.regs.rcx.toBitVec.toNat = g.cvj.lps.length ∧ s.regs.rdx.toBitVec.toNat = j
    | .tmaj σ x φ g mode tb? => fun s =>
        Com W K n y t σ x φ
          (tailAt y.fe y.e (K y.fe n y.e) y.a.d y.a.m mode g.rl.ctor g.cvj g.cnP g.T g.cvT tb?) s ∧
        G1.ok W y g ∧ s.regs.rsp.toBitVec = fb t ∧ ModeOK W y g mode tb?
    | .buf σ x φ g mode tb? g2 => fun s =>
        Com W K n y t σ x φ
          (bufRest y.fe y.e (K y.fe n y.e) y.a.d y.a.m mode g2.extra g.rl.ctor g.T g2.ust g2.margs g.cnP g2.tmaj) s ∧
        G1.ok W y g ∧ s.regs.rsp.toBitVec = fb t ∧ ModeOK W y g mode tb? ∧ G2.ok σ g mode tb? g2 ∧
        s.regs.rbx.toBitVec.toNat = g2.extra
    | .proj σ x φ g mode tb? g2 i ps => fun s =>
        Com W K n y t σ x φ
          (projRest y.fe y.e (K y.fe n y.e) y.a.d y.a.m mode g2.extra i ps g.rl.ctor g.T g2.ust g2.margs g.cnP
            g2.tmaj) s ∧
        G1.ok W y g ∧ ModeOK W y g mode tb? ∧ G2.ok σ g mode tb? g2 ∧
        s.regs.rsp.toBitVec = fb t - BitVec.ofNat 64 (bsz (g2.margs.length + g2.extra)) ∧
        s.regs.r12.toBitVec = s.regs.rsp.toBitVec ∧ y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx.toBitVec.toNat = g2.extra ∧ s.regs.r13.toBitVec.toNat = i ∧ i ≤ g2.extra ∧ ps.length = i ∧
        (∀ p ∈ ps, LiveE σ.store p) ∧
        y.lim.toNat + bsz (g2.margs.length + g2.extra) ≤ (fb t).toNat
    | .app σ x φ g mode tb? g2 ps h => fun s =>
        Com W K n y t σ x φ
          (appRest y.fe y.e (K y.fe n y.e) y.a.d y.a.m mode h g2.margs g.cnP g2.tmaj ps) s ∧
        G1.ok W y g ∧ ModeOK W y g mode tb? ∧ G2.ok σ g mode tb? g2 ∧
        s.regs.rsp.toBitVec = fb t - BitVec.ofNat 64 (bsz (g2.margs.length + g2.extra)) ∧
        s.regs.r12.toBitVec = s.regs.rsp.toBitVec ∧ y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx.toBitVec.toNat = g2.extra ∧ ps.length = g2.extra ∧ (∀ p ∈ ps, LiveE σ.store p) ∧
        LiveE σ.store h ∧ s.regs.rdi.toBitVec.toNat = h ∧ s.regs.rsi.toBitVec = s.regs.rsp.toBitVec ∧
        s.regs.rdx.toBitVec = 0#64 ∧
        s.regs.rcx.toBitVec.toNat = (if mode = 0 then g.cnP else g2.margs.length + g2.extra) ∧
        y.lim.toNat + bsz (g2.margs.length + g2.extra) ≤ (fb t).toNat
    | .closed σ x φ g mode tb? g2 ps fab => fun s =>
        Com W K n y t σ x φ (fabTail y.fe y.e (K y.fe n y.e) y.a.d y.a.m mode g2.tmaj fab) s ∧
        G1.ok W y g ∧ ModeOK W y g mode tb? ∧ G2.ok σ g mode tb? g2 ∧
        s.regs.rsp.toBitVec = fb t - BitVec.ofNat 64 (bsz (g2.margs.length + g2.extra)) ∧
        y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ ps.length = g2.extra ∧
        LiveE σ.store fab ∧
        wscopedBW σ.store y.a.d fab = some true ∧
        (∃ F, σ.store.decodeE fab = some F ∧ F.looseBVarsBounded 0 = true) ∧
        y.lim.toNat + bsz (g2.margs.length + g2.extra) ≤ (fb t).toNat
    | .stuck σ x φ => fun s =>
        Com W K n y t σ x φ (pure (.stuck y.a.m)) s ∧ LiveE σ.store y.a.m
    | .ret v σ x φ => fun s =>
        Com W K n y t σ x φ (pure v) s ∧ MajorRes (v, y.a.en) σ s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((KCells VW y.S y.B y.x ∗
          KnotWords y.S y.lim y.φ y.e ∗ emp ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R))
    | .lps _ x φ g _ _ _ _ => fun _ m => ∃ l : Loc,
        LocArgs t l ∧ LocRec g l ∧ l.w104 = 0#64 ∧ m ⊨ MemF W y R ra t x φ l
    | .tmaj _ x φ g mode _ => fun _ m => ∃ l : Loc,
        LocArgs t l ∧ LocRec g l ∧ l.w104 = BitVec.ofNat 64 mode ∧ m ⊨ MemF W y R ra t x φ l
    | .buf _ x φ g mode _ g2 => fun _ m => ∃ l : Loc,
        LocArgs t l ∧ LocRec g l ∧ l.w104 = BitVec.ofNat 64 mode ∧ LocSpine g2 l ∧ m ⊨ MemF W y R ra t x φ l
    | .proj _ x φ g mode _ g2 _ ps | .app _ x φ g mode _ g2 ps _ => fun _ m => ∃ l : Loc,
        LocArgs t l ∧ LocRec g l ∧ l.w104 = BitVec.ofNat 64 mode ∧ LocSpine g2 l ∧
        m ⊨ MemB W y R ra t x φ l (fb t - BitVec.ofNat 64 (bsz (g2.margs.length + g2.extra)))
          (cells32 (g2.margs ++ ps)) (bsz (g2.margs.length + g2.extra))
    | .closed _ x φ g mode _ g2 ps fab => fun _ m => ∃ l : Loc,
        LocArgs t l ∧ LocRec g l ∧ l.w104 = BitVec.ofNat 64 mode ∧ LocSpine g2 l ∧ l.w128 = BitVec.ofNat 64 fab ∧
        m ⊨ MemB W y R ra t x φ l (fb t - BitVec.ofNat 64 (bsz (g2.margs.length + g2.extra)))
          (cells32 (g2.margs ++ ps)) (bsz (g2.margs.length + g2.extra))
    | .stuck _ x φ => fun _ m => ∃ l : Loc, l.w16 = t.regs.rdx.toBitVec ∧ m ⊨ MemF W y R ra t x φ l
    | .ret _ _ x φ => fun _ m => ∃ l : Loc, m ⊨ MemF W y R ra t x φ l
  meas
    | j => fun _ => rank j

end Table

end ConLecheX86.F2.Prove.F7.M2c
