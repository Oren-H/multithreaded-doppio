import ConLecheX86.F2.Prove.F7.Infer.RawHead

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.F2.Prove.Head (rawF)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

/-- The ghost of the entry's cuts: the buffer (the alignment slot first, `w` of it), the frame's size, the fuel left, the head. -/
structure HA where
  args : List Handle
  nd : Nat
  φ : Nat
  hd : Handle

/-- The loop's ghost at the entry's state. -/
abbrev HA.g [XHost] {W : KView} (a : HA) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) : G W := ⟨a.args, a.nd, y.σ, y.x, a.φ⟩

section

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (probeT : EnvV → Bool → Handle → RM (Option Handle))

/-- **The frame and the state** at every cut behind the frame: `LoopRegs` without `rbx` and `r13`. -/
structure HdGeo (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (g : G W) (q : MachineData) : Prop where
  bp : q.regs.rbp.toBitVec = q.regs.rsp.toBitVec + BitVec.ofNat 64 (g.nd - 4 * g.args.length)
  sp : q.regs.rsp.toBitVec.toNat + g.nd = t.regs.rsp.toBitVec.toNat - 88
  df : q.df = false
  kept : Kept t q
  r14 : q.regs.r14 = t.regs.r14
  r15 : q.regs.r15 = t.regs.r15
  r12 : q.regs.r12.toBitVec.toNat = y.a.d
  ent : EntryOK W n y t
  nd16 : g.nd % 16 = 0
  ndk : 4 * g.args.length + 48 ≤ g.nd
  lim : y.lim.toNat ≤ q.regs.rsp.toBitVec.toNat + 152
  live : ArgsOK g.σ.store g.args
  rep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe g.x g.σ
  geo : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x g.x
  ext : y.σ.store.Ext g.σ.store
  fuel : g.φ ≤ y.φ
  pads : ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store g.σ.store y.x.img g.x.img
  acc : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B g.x

/-- The loop's registers from the frame's: `rbx` a live term, `r13` in the buffer. -/
theorem HdGeo.loop {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {t : MachineData} {g : G W} {q : MachineData} (h : HdGeo W n y t g q)
    (h2 : q.regs.r13.toBitVec.toNat ≤ g.args.length) (hb : LiveE g.σ.store q.regs.rbx.toBitVec.toNat) : LoopRegs W n y t g q :=
  ⟨h.bp, h.sp, h.df, h.kept, h.r14, h.r15, h.r12, h.ent, h.nd16, h.ndk, h.lim, h2, hb, h.live, h.rep, h.geo, h.ext, h.fuel, h.pads, h.acc⟩

/-- The frame's facts at another machine state with the same `rbp rsp r12 r14 r15 df`. -/
theorem HdGeo.same {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {t : MachineData} {g : G W} {q q' : MachineData} (h : HdGeo W n y t g q)
    (h1 : q'.regs.rbp = q.regs.rbp) (h2 : q'.regs.rsp = q.regs.rsp) (h3 : q'.df = q.df) (h4 : Kept t q') (h5 : q'.regs.r14 = q.regs.r14)
    (h6 : q'.regs.r15 = q.regs.r15) (h7 : q'.regs.r12 = q.regs.r12) : HdGeo W n y t g q' :=
  { bp := by rw [h1, h2]; exact h.bp
    sp := by rw [h2]; exact h.sp
    df := h3.trans h.df
    kept := h4
    r14 := h5.trans h.r14
    r15 := h6.trans h.r15
    r12 := by rw [h7]; exact h.r12
    ent := h.ent
    nd16 := h.nd16
    ndk := h.ndk
    lim := by rw [h2]; exact h.lim
    live := h.live
    rep := h.rep
    geo := h.geo
    ext := h.ext
    fuel := h.fuel
    pads := h.pads
    acc := h.acc }

/-- **What the model says of the application**: its head and its arguments. -/
structure HdApp (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (args : List Handle) (hd : Handle) : Prop where
  app : ∃ f b, y.σ.store.viewE? y.a.i = some (.app f b)
  fn : Red.appFnS y.σ.store y.a.i = some hd
  sp : Red.appArgsAccS y.σ.store y.a.i [] = some args
  live : LiveE y.σ.store hd
  wf : y.σ.store.WF

def OldWay (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (args : List Handle) (hd : Handle) : Prop :=
  y.a.f = false → rawHeadH constTyFirst y.e y.fe y.a.i hd args.length y.σ = .ok (none, y.σ)

/-- The registers from `infer_body__spd` on: the head in `rdi`, the grade in `r13` and `rsi`, the depth in `rdx`. -/
structure HdRegs (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (a : HA) (q : MachineData) : Prop where
  geo : HdGeo W n y t (a.g y) q
  app : HdApp W y a.args a.hd
  rdi : q.regs.rdi.toBitVec.toNat = a.hd
  rsi : q.regs.rsi.toBitVec.toNat = y.a.f.toNat
  rdx : q.regs.rdx.toBitVec.toNat = y.a.d
  r13 : q.regs.r13.toBitVec.toNat = y.a.f.toNat

/-- **What the tests before the loop over the levels say**: the constant `nm` with the levels `us` = `vs`, its record `c` at the word `o` of the table. -/
structure RawRec (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (a : HA) (nm us : Handle) (vs : List Handle) (c : CInfoH) (o : Nat) : Prop where
  full : y.a.f = false
  plain : y.e = false
  view : y.σ.store.viewE? a.hd = some (.const nm us)
  lvls : y.σ.store.viewLs? us = some vs
  find : y.fe.base.findH y.σ.store nm = some c
  crec : ConLecheX86.Prove.Env.CRecOK y.x.env.ews y.x.env.et o c
  len : vs.length = c.cv.lps.length
  pos : 1 ≤ vs.length
  lp : y.σ.store.hasLP c.cv.type = true
  cl : y.σ.store.lbr c.cv.type = 0
  kept : keptTypeH false a.hd y.σ = .ok (none, y.σ)
  res : y.σ.store.resBit a.hd = true
  ovl : y.fe.ovl = []
  cty : y.σ.constTy.get? a.hd = none
  ecl : y.σ.store.lbr y.a.i = 0
  cap : a.args.length ≤ 65534
  tyl : LiveE y.σ.store c.cv.type

def nmsAt (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (o : Nat) : Nat := ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 1) 0#64) 32 32

/-- The entry's cuts. -/
inductive ECut [XHost] (W : KView)
  | app
  | hc (a : HA)
  | hg (g : G W) (hd tf : Handle)
  | raw (a : HA)
  | ridl (a : HA) (nm us : Handle) (vs : List Handle) (c : CInfoH) (o j : Nat)
  | rmark (a : HA) (nm us : Handle) (vs : List Handle) (c : CInfoH) (o : Nat)
  | sl (g : G W)
  | el (g : G W)
  | sio (g : G W)
  | rl (g : G W) (hd : Handle)

/-- **The entry's cut table.** -/
noncomputable def ecuts (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE) :
    Cuts (ECut W) where
  lab
    | .app => "infer_body__app"
    | .hc _ => "infer_body__hcall"
    | .hg .. => "infer_body__hgot"
    | .raw _ => "infer_body__raw"
    | .ridl .. => "infer_body__ridl"
    | .rmark .. => "infer_body__rmark"
    | .sl _ => "infer_body__sloop"
    | .el _ => "infer_body__eloop"
    | .sio _ => "infer_body__sio"
    | .rl .. => "infer_body__rloop"
  pre
    | .app => fun q => ArmPre W n y t v q
    | .hc a => fun q => HdRegs W n y t a q ∧ OldWay W y a.args a.hd
    | .hg g hd tf => fun q => HdGeo W n y t g q ∧ HdApp W y g.args hd ∧ OldWay W y g.args hd ∧ q.regs.r13.toBitVec.toNat = y.a.f.toNat ∧
        q.regs.rax.toBitVec.toNat = tf ∧ LiveE g.σ.store tf ∧
        (if y.a.f = true then (K y.fe n y.e).inferIO y.a.d hd else (K y.fe n y.e).infer y.a.d hd) y.σ = .ok (tf, g.σ)
    | .raw a => fun q => HdRegs W n y t a q ∧ q.regs.rbx.toBitVec.toNat = y.a.i ∧ y.a.f = false ∧ y.e = false ∧
        keptTypeH false a.hd y.σ = .ok (none, y.σ) ∧ y.σ.constTy.get? a.hd = none ∧ ∃ nm us, y.σ.store.viewE? a.hd = some (.const nm us)
    | .ridl a nm us vs c o j => fun q => HdRegs W n y t a q ∧ RawRec W y a nm us vs c o ∧ q.regs.rbx.toBitVec.toNat = c.cv.type ∧ j < vs.length ∧
        q.regs.rcx.toBitVec.toNat = j ∧ q.regs.r9.toBitVec.toNat = vs.length ∧ q.regs.r10.toBitVec = y.x.env.eb + BitVec.ofNat 64 (8 * nmsAt W y o + 4) ∧
        q.regs.r11.toBitVec = q.regs.r15.toBitVec + BitVec.ofNat 64 (4 * us + 16) ∧ ∀ i, i < j → ownL y.σ.store (vs.getD i 0) (c.cv.lps.getD i 0)
    | .rmark a nm us vs c o => fun q => HdRegs W n y t a q ∧ RawRec W y a nm us vs c o ∧ q.regs.rbx.toBitVec.toNat = c.cv.type ∧ ownLevels y.σ.store vs c.cv.lps = false
    | .sl g => (cuts L W K probeT n y R ra t v).pre (.sl g)
    | .el g => (cuts L W K probeT n y R ra t v).pre (.el g)
    | .sio g => (cuts L W K probeT n y R ra t v).pre (.sio g)
    | .rl g hd => (rcuts L W K rawF (bodyM L K n y.a y.fe y.e) n y R ra t hd).pre (.loop g)
  mem
    | .app => fun _ => SepProp.Satisfies (ArmMem W y R ra t)
    | .hc a | .raw a | .ridl a .. | .rmark a .. => fun q => SepProp.Satisfies (RawMem W y R ra t (a.g y) (y.σ.store.lbr y.a.i) freeW q)
    | .hg g _ _ => fun q => SepProp.Satisfies (RawMem W y R ra t g (y.σ.store.lbr y.a.i) freeW q)
    | .sl g => (cuts L W K probeT n y R ra t v).mem (.sl g)
    | .el g => (cuts L W K probeT n y R ra t v).mem (.el g)
    | .sio g => (cuts L W K probeT n y R ra t v).mem (.sio g)
    | .rl g hd => (rcuts L W K rawF (bodyM L K n y.a y.fe y.e) n y R ra t hd).mem (.loop g)
  meas
    | .app => fun _ => 2 ^ 34
    | .raw _ => fun _ => 2 ^ 33
    | .ridl _ _ _ vs _ _ j => fun _ => vs.length - j + 4
    | .hc _ => fun _ => 3
    | .hg .. => fun _ => 2
    | .rmark .. => fun _ => 1
    | .sl _ | .el _ | .sio _ | .rl .. => fun _ => 0

/-! ## What the entry reads of a constant's node, and the mark -/

/-- The image with the mark at the constant `hd`: its word 24 is 1. -/
abbrev markX (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (hd : Handle) : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W) :=
  { x with img := { x.img with us := x.img.us.set (hd + 6) 1#32 } }

/-- **What the view says of a constant's node**: its unit `hd + 4` is the kept type (0: none), its unit `hd + 6` the kept instance of the table's type (0: none
and no mark), and the mark written there is the model's. -/
structure ConstWords : Prop where
  kept : ∀ {fe : EnvV} {x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {σ : RState} {hd nm us : Handle},
    KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ → σ.store.viewE? hd = some (.const nm us) →
    ((x.img.us.getD (hd + 4) 0#32).toNat ≠ 0 → keptTypeH false hd σ = .ok (some (x.img.us.getD (hd + 4) 0#32).toNat, σ) ∧
      probeT fe false hd σ = .ok (some (x.img.us.getD (hd + 4) 0#32).toNat, σ) ∧ LiveE σ.store (x.img.us.getD (hd + 4) 0#32).toNat) ∧
    ((x.img.us.getD (hd + 4) 0#32).toNat = 0 → keptTypeH false hd σ = .ok (none, σ))
  cty : ∀ {fe : EnvV} {x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {σ : RState} {hd nm us : Handle},
    KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ → σ.store.viewE? hd = some (.const nm us) →
    ((x.img.us.getD (hd + 6) 0#32).toNat = 0 ↔ σ.constTy.get? hd = none)
  mark : ∀ {fe : EnvV} {x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {σ : RState} {hd nm us : Handle},
    KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ → σ.store.viewE? hd = some (.const nm us) → σ.store.resBit hd = true →
    KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe (markX W x hd) { σ with constTy := σ.constTy.put hd 1 }

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
