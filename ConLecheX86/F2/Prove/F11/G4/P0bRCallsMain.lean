import ConLecheX86.F2.Prove.F11.G4.P0bRCallsEnd
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCLFacts
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bCuts
import ConLecheX86.F2.Prove.F11.G4.P0bGFacts
import ConLecheX86.F2.Prove.F11.G4.P0bRofLend
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P0bRCalls
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4

open ConLecheX86.Prove.F11.G4.P0b
open ConLecheX86.Prove.F11.G4.P0b
open ConLecheX86.F2.Prove.F11.G4.P0b ConLecheX86.F2.Prove.F11.G4.P0bCuts
open ConLecheX86.Prove.F11.G4.P0bCuts hiding clCode clM clR gSlots grM nF rP
open ConLecheX86.Prove.F11.G4.P0bCuts hiding clCode clM clR gSlots grM nF rP
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4
open ConLecheX86.F2.Prove.F11.G4.P0bCode (code)

set_option linter.unusedSectionVars false
variable [XHost] (T : TierI)

/-! ## Helpers -/

theorem frame_area {lo r : BitVec 64} (h : lo.toNat + 152 ≤ (r + 152#64).toNat) :
    memRegion lo ((r + 152#64).toNat - lo.toNat) = memRegion r 120 ∗ (memRegion (r + 120#64) 8 ∗
      (memRegion (r + 128#64) 8 ∗ (memRegion (r + 136#64) 8 ∗ (memRegion (r + 144#64) 8 ∗
        memRegion lo (r.toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 152) h]
  have e0 : r + 152#64 - BitVec.ofNat 64 152 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hle : (r + 152#64).toNat = r.toNat + 152 := by
    have := (r + 152#64).isLt
    rw [BitVec.toNat_add] at h ⊢; simp only [BitVec.toNat_ofNat] at h ⊢; lia
  have e1 : (r + 152#64).toNat - 152 - lo.toNat = r.toNat - lo.toNat := by lia
  rw [e0, e1, show (152 : Nat) = 120 + 32 from rfl, memRegion_split _ 120 32 (by lia),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by lia),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by lia),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by lia)]
  have f1 : r + BitVec.ofNat 64 120 = r + 120#64 := rfl
  have f2 : r + 120#64 + BitVec.ofNat 64 8 = r + 128#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have f3 : r + 128#64 + BitVec.ofNat 64 8 = r + 136#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have f4 : r + 136#64 + BitVec.ofNat 64 8 = r + 144#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [f1, f2, f3, f4]
  simp only [sepConj_assoc]

theorem locals_region (r : BitVec 64) (lw : List (BitVec 64)) (hl : lw.length = 15) :
    (r ↦₆₄* lw) ⊢ memRegion r 120 := by
  rw [pointsToWords64_eq_pointsToBytes]
  have := pointsToBytes_memRegion r (unpackL lw)
  rwa [unpackL_length, hl] at this

theorem ret_none (nd : Nat) (a : IArgs T GrA) (R : SepProp) (ra : Int64) (t s st : MachineData)
    (lw : List (BitVec 64)) (b0 b1 b2 b3 : BitVec 64) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64)
    (htsp : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 152#64)
    (hlo : a.lo.toNat + 152 ≤ t.regs.rsp.toBitVec.toNat) (hlwl : lw.length = 15)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 160#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hrax : st.regs.rax.toBitVec = 0#64)
    (hres : grM T a a.σ = .ok (none, σ') ∧ KRep T.V a.fe x' σ' ∧ IGeom T a.x x' ∧ KAcc T.V a.S a.B x' ∧
      a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img ∧ a.rt.toNat ≤ rt'.toNat ∧ IbRoomOK a.rb rt' a.rl)
    (hm : st.dmem ⊨ (((s.regs.rsp.toBitVec + 152#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 144#64) ↦₆₄ b0) ∗
        ((s.regs.rsp.toBitVec + 136#64) ↦₆₄ b1) ∗ ((s.regs.rsp.toBitVec + 128#64) ↦₆₄ b2) ∗
        ((s.regs.rsp.toBitVec + 120#64) ↦₆₄ b3) ∗ (s.regs.rsp.toBitVec ↦₆₄* lw)) ∗
      KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗ (genRuleSig nd).xcells a.a ∗
      memRegion a.rt (rt'.toNat - a.rt.toNat) ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R) :
    (genRuleC T nd).Outcome 0 a R ra t ⟨st, ra⟩ := by
  obtain ⟨hmod, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ := hres
  refine ConLecheX86.F2.Prove.F11.ibC.out_ret T none σ' x' φ' rt' ?_ hdf hsaved hkept
    ⟨hmod, show st.regs.rax.toBitVec.toNat = 0 by rw [hrax]; rfl, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ ?_
  · rw [hrsp, htsp, BitVec.add_assoc]; rfl
  · have hlo' : a.lo.toNat + 152 ≤ (s.regs.rsp.toBitVec + 152#64).toNat := htsp ▸ hlo
    rw [htsp, frame_area hlo']
    have hm' := Satisfies.mono (sepConj_mono_left (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono
      (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (locals_region _ _ hlwl))))))) hm
    simp only [genRuleSig] at hm' ⊢
    xsep hm'

/-- The kind word of a recursive field: its low half minus one is `t`. -/
theorem kw_lo {tt tele : Nat} (h1 : tt + 1 < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (tt + 1 + tele * 2 ^ 32)) - 1#32)).toNat = tt := by
  have e : BitVec.setWidth 32 (BitVec.ofNat 64 (tt + 1 + tele * 2 ^ 32)) = BitVec.ofNat 32 (tt + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    lia
  rw [e, BitVec.toNat_setWidth]
  have e2 : BitVec.ofNat 32 (tt + 1) - 1#32 = BitVec.ofNat 32 tt := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  rw [e2, BitVec.toNat_ofNat]
  lia

/-- The kind word of a recursive field: its high half is `tele`. -/
theorem kw_hi {tt tele : Nat} (h1 : tt + 1 < 2 ^ 32) (h2 : tele < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (tt + 1 + tele * 2 ^ 32) >>> 32))).toNat = tele := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  lia

/-- The kind word's low half is not zero at a recursive field. -/
theorem kw_ne {tt tele : Nat} (h1 : tt + 1 < 2 ^ 32)
    (h : BitVec.setWidth 32 (BitVec.ofNat 64 (tt + 1 + tele * 2 ^ 32)) = 0#32) : False := by
  have h4 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h4
  lia

/-- `nF + rP` as a sum of two zero-extended words. -/
theorem add_tn {x y : BitVec 64} {m n : Nat} (hx : x.toNat = m) (hy : y.toNat = n) (hm : m < 2 ^ 32)
    (hn : n < 2 ^ 32) : (x + y).toNat = n + m := by
  rw [BitVec.toNat_add, hx, hy]; lia

/-- The measure of `calls` goes down one field on. -/
theorem callsMeas_succ (a : IArgs T GrA) {i : Nat} (hi : i < nF T a) : callsMeas T a (i + 1) < callsMeas T a i := by
  unfold callsMeas
  have e : nF T a - i = (nF T a - (i + 1)) + 1 := by lia
  rw [e, Nat.add_mul, Nat.one_mul]
  lia

/-- Two room pieces joined: `A`'s rest `J` and `B`'s rest `J2`. -/
theorem sep_join4 {A B J J2 P Q : SepProp} (h1 : A ∗ J ⊢ P) (h2 : B ∗ J2 ⊢ Q) : (A ∗ B) ∗ (J ∗ J2) ⊢ P ∗ Q := by
  rw [sepConj_assoc, sepConj_left_comm B J J2, ← sepConj_assoc]
  exact sepConj_mono h1 h2

theorem sat_ex {α : Sort _} {P : α → SepProp} {m : Mem 64} : (m ⊨ ∃∗ x, P x) ↔ ∃ x, m ⊨ P x :=
  ⟨fun ⟨h, ⟨x, hx⟩, hk⟩ => ⟨x, h, hx, hk⟩, fun ⟨x, h, hx, hk⟩ => ⟨h, ⟨x, hx⟩, hk⟩⟩

theorem sepExists_pure_eq {α : Type _} (p : α → Prop) (P : α → SepProp) :
    (∃∗ x, ⌜p x⌝ ∗ P x) = ∃∗ y : {x // p x}, P y.1 := by
  ext h; constructor
  · rintro ⟨x, hx⟩; dsimp only at hx; rw [pure_sepConj] at hx; exact ⟨⟨x, hx.1⟩, hx.2⟩
  · rintro ⟨⟨x, hpx⟩, hx⟩; refine ⟨x, ?_⟩; dsimp only; rw [pure_sepConj]; exact ⟨hpx, hx⟩

theorem roomHas_sub (rt rt' : BitVec 64) (R : SepProp) :
    P2.RoomHas rt rt' R = ∃∗ y : {J : SepProp // R ∗ J ⊢ memRegion rt (rt'.toNat - rt.toNat)}, R ∗ y.1 := by
  unfold P2.RoomHas; exact sepExists_pure_eq _ _

theorem hsOut_sub (L : BitVec 64) (hs : List Handle) :
    P1.HsOut L hs = ∃∗ y : {vs : List (BitVec 32) // vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)},
      X86WP.Heap.pointsToWords32 L y.1 := by
  unfold P1.HsOut; exact sepExists_pure_eq _ _

theorem cctRO_sub (A : BitVec 64) (x) :
    CctRO A x = ∃∗ y : {cw : List (BitVec 64) // CctOK x cw ∧ RdOK A 24 ∧ RdOK (cctKinds cw) (8 * x.kinds.length)},
      ((A ↦₆₄ᵣ* y.1) ∗ (cctKinds y.1 ↦₆₄ᵣ* x.kinds.map kindWord)) := by
  unfold CctRO; exact sepExists_pure_eq _ _

/-! ## The registers of a call's entry state (as `callEntry_rdi`) -/

omit [XHost] in
theorem ce_rsi (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.rsi = s.regs.rsi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
theorem ce_rdx (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.rdx = s.regs.rdx := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
theorem ce_rcx (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.rcx = s.regs.rcx := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
theorem ce_r8 (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.r8 = s.regs.r8 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
theorem tn32_64 (x : BitVec 32) : (BitVec.setWidth 32 (BitVec.setWidth 64 x)).toNat = x.toNat := by
  simp only [BitVec.toNat_setWidth]
  have := x.isLt
  lia

/-- The low half of the kind word, read back through a 32-bit view of the stored 64-bit word. -/
theorem kw_lo32 {tt tele : Nat} (h1 : tt + 1 < 2 ^ 32) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 ((tt + 1) + tele * 2 ^ 32))
      - 1#32))).toNat = tt := by
  have h := kw_lo (tele := tele) h1
  rw [BitVec.toNat_setWidth] at h
  rw [tn32_64]
  have hlt := (BitVec.setWidth 32 (BitVec.ofNat 64 ((tt + 1) + tele * 2 ^ 32)) - 1#32).isLt
  lia

open Lean Meta Elab Tactic in
partial def kAtom (e : Expr) : MetaM Bool := do
  let e := e.consumeMData
  if !e.hasFVar || e.isFVar then return true
  match e with
  | .proj _ _ b => kAtom b
  | .app .. =>
    match e.getAppFn with
    | .const n _ =>
      let args := e.getAppArgs
      if let some info ← getProjectionFnInfo? n then
        if !info.fromClass && args.size == info.numParams + 1 then return ← kAtom args[args.size - 1]!
        return false
      if n == ``UInt64.ofBitVec && args.size == 1 then return ← kAtom args[0]!
      return false
    | _ => return false
  | _ => return false

open Lean Meta Elab Tactic in
def fieldValue (e : Expr) : Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``UInt64.ofBitVec 1 then e.appArg! else e

open Lean Meta Elab Tactic in
partial def collectVals (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
  let add (acc : Array Expr) (v : Expr) : MetaM (Array Expr) := do
    let v := fieldValue v
    if v.hasLooseBVars || v.hasMVar then return acc
    if ← kAtom v then return acc
    if acc.contains v then return acc
    return acc.push v
  match e with
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let mut acc := acc
    if f.isConstOf ``Reg64s.mk then
      for a in args do acc ← add acc a
      return acc
    if f.isConstOf ``Reg64s.set64 && args.size == 3 then
      acc ← add acc args[2]!
      return ← collectVals args[0]! acc
    if f.isConstOf ``Reg64s.set && args.size == 4 then
      acc ← add acc args[3]!
      return ← collectVals args[0]! acc
    if f.isConstOf ``MachineData.mk then
      for a in args, i in [0:args.size] do
        if i == 0 then acc ← collectVals a acc else acc ← add acc a
      return acc
    acc ← collectVals f acc
    for a in args do acc ← collectVals a acc
    return acc
  | .lam _ t b _ | .forallE _ t b _ => do collectVals b (← collectVals t acc)
  | .letE _ t v b _ => do collectVals b (← collectVals v (← collectVals t acc))
  | .mdata _ b => collectVals b acc
  | .proj _ _ b => collectVals b acc
  | _ => return acc

open Lean Meta Elab Tactic in
def replaceTerm (t v x : Expr) : Expr :=
  t.replace fun e => if e == v then some x else none

open Lean Meta Elab Tactic in
def atomize (g : MVarId) (v : Expr) (xn hn : Name) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let ty ← inferType v
  withLocalDeclD xn ty fun x => do
    withLocalDeclD hn (← mkEq v x) fun h => do
      let g' ← mkFreshExprSyntheticOpaqueMVar (replaceTerm t v x) (← g.getTag)
      g.assign (mkApp2 (← mkLambdaFVars #[x, h] g') v (← mkEqRefl v))
      return g'.mvarId!

open Lean Meta Elab Tactic in
elab "xatomsC" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let vals ← g.withContext do collectVals t #[]
  let vals := vals.qsort (fun a b => a.sizeWithoutSharing > b.sizeWithoutSharing)
  let mut g := g
  let mut t := t
  let mut n := 0
  for v in vals do
    unless (t.find? (· == v)).isSome do continue
    g ← atomize g v (Name.mkSimple s!"xv{n + 1}") (Name.mkSimple s!"hxv{n + 1}")
    t ← instantiateMVars (← g.getType)
    n := n + 1
  replaceMainGoal [g]
  if n == 0 then logInfo "xatoms: no computed value in a stepped record"

open Lean Meta Elab Tactic in
elab "xunatomC" " at " h:ident : tactic => withMainContext do
  for d in (← getLCtx) do
    let s := d.userName.toString
    if s.startsWith "hxv" then
      evalTactic (← `(tactic| try rw [← $(mkIdent d.userName):ident] at $h:ident))

open Lean Meta Elab Tactic in
elab "xunatomG" : tactic => withMainContext do
  for d in (← getLCtx) do
    let s := d.userName.toString
    if s.startsWith "hxv" then
      evalTactic (← `(tactic| try rw [← $(mkIdent d.userName):ident]))

/-- `movl c(%a), r` inside a read-only word list: half of word `j`. -/
theorem ro_rd32 {P F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} (c : Nat) {j sh : Nat}
    (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (hj : c / 8 = j) (hs : 8 * (c % 8) = sh) (hc : c % 8 + 4 ≤ 8) (hb : j < ws.length)
    (hc2 : c < 2 ^ 64) : MemRd (Satisfies P) (a + BitVec.ofNat 64 c) .W32 ((ws.getD j 0#64 >>> sh).setWidth 32) := by
  subst hj hs
  exact MemRd.of_words64RO_in_at (w := .W32) h
    (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hc2) hc hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gr_calls {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsv : (ConLecheX86.F2.Prove.F11.G4.P1.slotVarC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_slot_var"))
    (hih : (ConLecheX86.F2.Prove.F11.G4.P2.ihPartsIC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_ih_parts"))
    (han : (mkAppNK T nd).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (a : IArgs T GrA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GG T) :
    (gcuts T nd a R ra t).Region ((genRuleC T nd).Outcome 0 a R ra t) (.calls g) := by
  by_cases hgi : g.i = nF T a
  · exact calls_end T hk nd hal hsv han a R ra t g hgi
  have hk' := gCode_of hk
  xenter hk'
  obtain ⟨⟨htsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hlwl, hlw0⟩,
    ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, ⟨hs, hhit, hnohit, hfvl, hwsl, hfvlive, hwslive, hlw1⟩,
    hlw7, hile, hpvl, hpvlive, hlw6, hihl, hihlive, hw32l, hinH, hpre32, hdone⟩ := hpre
  obtain ⟨-, -, ⟨hdi, hsi, hdx, hcx, hr8, hr9, hnrc, hn32, hlvls, hglive, hcct, hnames⟩, hrep0, hφt, hlim, hneed, hroom0⟩ :=
    id hargs
  obtain ⟨hka0, hra0, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (nd + 224) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs152 : s.regs.rsp.toBitVec.toNat + 152 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 152) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    have := harea.2.1
    lia
  have hts : t.regs.rsp.toBitVec - 152#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 152) (by lia)
  rw [hts] at hsr hsw
  simp only [gMem, gFrameMem, genRuleSig, GRO, GROw, CctRO, P2.RoomHas]
  rw [← hbx, ← hbp]
  refine wpS_sat_ex (by
    conv => lhs; simp only [sepExists_sepConj, sepConj_sepExists]
    exact entails_refl _) (fun J => ?_)
  refine wpS_sat_ex (by exact entails_refl _) (fun cw => ?_)
  refine wpS_pd (by xpd) (fun hG => ?_)
  refine wpS_pd (by xpd) (fun hC => ?_)
  refine wpS_pd (by xpd) (fun hJ => ?_)
  simp only [callsRm, P1.HsOut]
  refine wpS_sat_ex (by
    conv => lhs; simp only [sepExists_sepConj, sepConj_sepExists]
    exact entails_refl _) (fun vP => ?_)
  refine wpS_sat_ex (by exact entails_refl _) (fun vW => ?_)
  refine wpS_sat_ex (by exact entails_refl _) (fun vF => ?_)
  refine wpS_pd (by xpd) (fun hF => ?_)
  refine wpS_pd (by xpd) (fun hW => ?_)
  refine wpS_pd (by xpd) (fun hP => ?_)
  obtain ⟨hgok, hrdG, hslots, hfits⟩ := hG
  obtain ⟨hcw, hrdx, hrdk⟩ := hC
  have hGall : GOK a.a.g a.a.q.gw ∧ RdOK s.regs.rbx.toBitVec 64 ∧ a.a.q.rd.slots = a.a.g.slots ∧
      G4T.MinorSlot.RdFits a.a.q.rd a.a.q.Ps ∧ RdOK (gRD a.a.q.gw) 24 ∧ RdOK a.a.q.SA (24 * a.a.q.rd.slots.length) :=
    ⟨hgok, hrdG, hslots, hfits⟩
  have hcwl : cw.length = 3 := hcw.len
  have hgwl : a.a.q.gw.length = 8 := hgok.len
  have hkl : a.a.x.kinds.length = nF T a := hcw.nkinds
  have hvFl : vF.length = nF T a := by rw [← hfvl, ← hF.1, List.length_map]
  have hvWl : vW.length = nF T a := by rw [← hwsl, ← hW.1, List.length_map]
  have hvPl : vP.length = rP T a := by rw [← hpvl, ← hP.1, List.length_map]
  have hnF : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat = nF T a := by
    have h1 := hcw.nf
    simp only [hi32] at h1
    rw [BitVec.toNat_setWidth, h1]
    show a.a.x.nF % 2 ^ 64 = a.a.x.nF
    have := (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)).isLt
    rw [h1] at this; lia
  have hnF32 : nF T a < 2 ^ 32 := by
    have h1 := hcw.nf
    have := (hi32 cw 0).isLt
    rw [h1] at this; exact this
  xstep 2
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (ro_rd32 (a := s.regs.rbp.toBitVec) (ws := cw) 4 (j := 0) (sh := 32) (by xent) rfl rfl (by decide)
      (by rw [hcwl]; decide) (by decide)) (hrdx.sub 4 4 (by decide)))) WrM.reg32 ?_
  xstep 4
  ·
    exfalso
    apply hgi
    have heq : g.lw.getD 7 0#64 = BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)) := by
      first
        | assumption
        | exact beq_iff_eq.1 (by assumption)
        | exact (beq_iff_eq.1 (by assumption)).symm
        | exact (by assumption : BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)) = _).symm
    have h1 := congrArg BitVec.toNat heq
    rw [hlw7, hnF] at h1
    exact h1
  ·
    rename_i hne _ _ _ _
    have hi : g.i < nF T a := by
      have h1 := beq_eq_false_iff_ne.1 hne
      have h2 : (g.lw.getD 7 0#64).toNat ≠ nF T a := fun h => h1 (BitVec.eq_of_toNat_eq (h.trans hnF.symm))
      lia
    have hb : (g.lw.getD 7 0#64).toNat < (List.map kindWord a.a.x.kinds).length := by
      rw [List.length_map]; lia
    xstep 5
    ·
      xrun hk'
      rename_i hz
      have hgi : g.i < a.a.x.kinds.length := by lia
      have hkg : (List.map kindWord a.a.x.kinds).getD (g.lw.getD 7 0#64).toNat 0#64 =
          kindWord (a.a.x.kinds.getD g.i .ordinary) := by
        rw [hlw7, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hgi]; rfl
      have hko : a.a.x.kinds.getD g.i .ordinary = .ordinary := by
        have hmem : a.a.x.kinds.getD g.i .ordinary ∈ a.a.x.kinds := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgi]; exact List.getElem_mem _
        have hok := hcw.kinds _ hmem
        rw [hkg] at hz
        revert hok hz
        rcases a.a.x.kinds.getD g.i .ordinary with _ | ⟨tt, tele⟩
        · intro _ _; rfl
        · intro h2 h1
          exfalso
          obtain ⟨h1a, -⟩ : tt + 1 < 2 ^ 32 ∧ tele < 2 ^ 32 := h1
          first | exact kw_ne h1a h2 | exact kw_ne h1a (beq_iff_eq.1 h2)
      have hi1 : (g.lw.getD 7 0#64 + 1#64).toNat = g.i + 1 := by
        rw [BitVec.toNat_add, hlw7]; simp only [BitVec.toNat_ofNat]; lia
      xatomsC
      xcut (.calls { g with lw := g.lw.set 7 (g.lw.getD 7 0#64 + 1#64), i := g.i + 1 })
      case pre =>
        refine ⟨⟨htsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16,
            by dsimp only; rw [List.length_set]; exact hlwl,
            by dsimp only; rw [getD_set_ne' (by decide)]; exact hlw0⟩,
          ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩,
          ⟨hs, hhit, hnohit, hfvl, hwsl, hfvlive, hwslive, by dsimp only; rw [getD_set_ne' (by decide)]; exact hlw1⟩,
          by dsimp only; rw [getD_set_eq' (show 7 < g.lw.length by lia), hi1],
          by dsimp only; lia, hpvl, hpvlive,
          by dsimp only; rw [getD_set_ne' (by decide)]; exact hlw6,
          by dsimp only; lia, hihlive, hw32l,
          by dsimp only; rw [getD_set_ne' (by decide)]; exact hinH, hpre32, ?_⟩
        show GDone T a (grFromCalls T a g.s g.fvs g.ws g.pv (g.i + 1) g.ihs) g.σ
        rw [← grFromCalls_ord T a g.s g.fvs g.ws g.pv g.ihs g.i hi hko]
        exact hdone
      case mem =>
        xunatomC at hm
        have hJ' : callsRm T { g with lw := g.lw.set 7 (g.lw.getD 7 0#64 + 1#64), i := g.i + 1 } ∗ J ⊢
            memRegion a.rt (g.rt.toNat - a.rt.toNat) := by
          simp only [callsRm]
          simp (disch := decide) only [getD_set_ne']
          exact hJ
        simp only [gMem, gFrameMem, genRuleSig, GRO, GROw]
        rw [← hbx, ← hbp, pure_sepConj_of_true hGall, roomHas_sub, cctRO_sub]
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine sat_ex.2 ⟨⟨J, hJ'⟩, sat_ex.2 ⟨⟨cw, hcw, hrdx, hrdk⟩, ?_⟩⟩
        dsimp only
        simp only [callsRm]
        simp (disch := decide) only [getD_set_ne']
        rw [hsOut_sub (g.lw.getD 2 0#64) g.fvs, hsOut_sub (g.lw.getD 3 0#64) g.ws,
          hsOut_sub (g.lw.getD 4 0#64) g.pv]
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine sat_ex.2 ⟨⟨vP, hP⟩, sat_ex.2 ⟨⟨vW, hW⟩, sat_ex.2 ⟨⟨vF, hF⟩, ?_⟩⟩⟩
        dsimp only
        xsep hm
      case meas =>
        show callsMeas T a (g.i + 1) < callsMeas T a g.i
        exact callsMeas_succ T a hi
    ·
      have h8i : (g.lw.getD 7 0#64 * 8#64).toNat = 8 * g.i := by
        rw [BitVec.toNat_mul, hlw7]; simp only [BitVec.toNat_ofNat]; lia
      have hrk4 : RdOK (cw.getD 2 0#64 + g.lw.getD 7 0#64 * 8#64 + 4#64) 4 := by
        refine RdOK.within hrdk ?_
        have e : cw.getD 2 0#64 + g.lw.getD 7 0#64 * 8#64 + 4#64 - cctKinds cw = g.lw.getD 7 0#64 * 8#64 + 4#64 := by
          simp only [cctKinds]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e, BitVec.toNat_add, h8i]; simp only [BitVec.toNat_ofNat]; lia
      rename_i hnz
      have hgi : g.i < a.a.x.kinds.length := by lia
      have hkg : (List.map kindWord a.a.x.kinds).getD (g.lw.getD 7 0#64).toNat 0#64 =
          kindWord (a.a.x.kinds.getD g.i .ordinary) := by
        rw [hlw7, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hgi]; rfl
      obtain ⟨tt, tele, hkd, htt, htele⟩ : ∃ tt tele, a.a.x.kinds.getD g.i .ordinary = .recursive tt tele ∧
          tt + 1 < 2 ^ 32 ∧ tele < 2 ^ 32 := by
        have hmem : a.a.x.kinds.getD g.i .ordinary ∈ a.a.x.kinds := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgi]; exact List.getElem_mem _
        have hok := hcw.kinds _ hmem
        rw [hkg] at hnz
        revert hok hnz
        rcases a.a.x.kinds.getD g.i .ordinary with _ | ⟨tt, tele⟩
        · intro h1 h2; simp [kindWord] at h1 h2
        · intro h1 h2; first | exact ⟨tt, tele, rfl, h1⟩ | exact ⟨tt, tele, rfl, h2⟩
      have hkw : (List.map kindWord a.a.x.kinds).getD (g.lw.getD 7 0#64).toNat 0#64 =
          BitVec.ofNat 64 ((tt + 1) + tele * 2 ^ 32) := by rw [hkg, hkd]; rfl
      have h4i : (g.lw.getD 7 0#64 * 4#64).toNat = 4 * g.i := by
        rw [BitVec.toNat_mul, hlw7]; simp only [BitVec.toNat_ofNat]; lia
      have hrw : RdOK (g.lw.getD 3 0#64 + g.lw.getD 7 0#64 * 4#64) 4 := by
        refine RdOK.within hW.2 ?_
        have e : g.lw.getD 3 0#64 + g.lw.getD 7 0#64 * 4#64 - g.lw.getD 3 0#64 = g.lw.getD 7 0#64 * 4#64 := by
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e, h4i]; lia
      have hbw : (g.lw.getD 7 0#64).toNat < vW.length := by lia
      xstep 3
      simp (disch := decide) only [getD_set_ne']
      xstep 1
      refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
        (ro_rd32 (a := s.regs.rbx.toBitVec) (ws := a.a.q.gw) 52 (j := 6) (sh := 32) (by xent) rfl rfl (by decide)
          (by rw [hgwl]; decide) (by decide)) (hrdG.sub 52 4 (by decide)))) WrM.reg32 ?_
      refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
        (ro_rd32 (a := s.regs.rbp.toBitVec) (ws := cw) 4 (j := 0) (sh := 32) (by xent) rfl rfl (by decide)
          (by rw [hcwl]; decide) (by decide)) (hrdx.sub 4 4 (by decide)))) WrM.reg32 ?_
      xrun hk'
      have hwi : g.i < g.ws.length := by lia
      have hrcx : (BitVec.setWidth 64 (vW.getD (g.lw.getD 7 0#64).toNat 0#32)).toNat = g.ws[g.i] := by
        rw [BitVec.toNat_setWidth, hlw7, w32_getD_toNat hW.1 hwi]
        have := (vW.getD g.i 0#32).isLt; rw [w32_getD_toNat hW.1 hwi] at this; lia
      have hnp : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32))).toNat = rP T a := by
        have h1 := hgok.npre
        simp only [hi32] at h1
        rw [BitVec.toNat_setWidth, h1]
        show a.a.g.pre.length % 2 ^ 64 = a.a.g.pre.length
        have := (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32)).isLt
        rw [h1] at this; lia
      have hrP32 : rP T a < 2 ^ 32 := by
        have h1 := hgok.npre
        have := (hi32 a.a.q.gw 6).isLt
        rw [h1] at this; exact this
      have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
      have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
        have := harea.below (n := 160) (by lia)
        rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 160 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          at this
      have hracc : IbRoomAcc a.S g.rt a.rl := roomAcc_up hra0 hrt hroom.le2
      xatomsC
      xcallI hih with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
        ⟨a.a.G, a.a.g, a.a.q, tt, tele, g.ws[g.i], rP T a + nF T a⟩⟩ : IArgs T P2.IhA) (frame := F1)
      case hmem =>
        simp only [IAt, P2.ihSig, GRO, GROw]
        rw [pure_sepConj_of_true ⟨hgok, hbx ▸ hrdG, hslots, hfits⟩, ← hbx]
        xent
      case h14 => rw [h14]; exact hS
      case h15 => rw [h15]; exact hB
      case hregs =>
        refine ⟨by rw [callEntry_rdi]; exact hbx, ?_, ?_, ?_, ?_, hwslive _ (List.getElem_mem _)⟩
        · rw [ce_rsi]; dsimp only; xunatomG; (try dsimp only); rw [hkw]; exact kw_lo htt
        · rw [ce_rdx]; dsimp only; xunatomG; (try dsimp only); rw [hkw]; exact kw_hi htt htele
        · rw [ce_rcx]; dsimp only; xunatomG; (try dsimp only); exact hrcx
        · rw [ce_r8]; dsimp only; xunatomG; (try dsimp only); exact add_tn hnF hnp hnF32 hrP32
      case hrep => exact hrep
      case htop => exact Nat.le_trans hφ hφt
      case hlo => exact hlim
      case hneed => show a.lo.toNat + (nd + 64) + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hroom => exact hroom
      case hacc => exact hka
      case hracc => exact hracc
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · exact end_any' hm' (by xent)
      case hret =>
        intro s1 v1 σ1 x1 φ1 rt1 hm1 hres1 hrep1 hgeo1 hacc1 hext1 hφ1 hext1_pk hrt1 hroom1
        have hrtg : g.rt.toNat ≤ rt1.toNat := hrt1
        have hgeo1' : IGeom T a.x x1 := ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1
        have hext1' : a.σ.store.Ext σ1.store := hext.trans hext1
        have hext1'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
        have hφ1' : φ1 ≤ a.φ := Nat.le_trans hφ1 hφ
        have hrt1' : a.rt.toNat ≤ rt1.toNat := Nat.le_trans hrt hrtg
        have hrep1' : KRep T.V a.fe x1 σ1 := hrep1
        have hka1 : KAcc T.V a.S a.B x1 := hacc1
        have hroom1' : IbRoomOK a.rb rt1 a.rl := hroom1
        have hih1 : @ClassGen.ihPartsF2 RState T.I a.a.g tt tele g.ws[g.i] (a.a.g.pre.length + a.a.x.nF) g.σ =
            .ok (v1, σ1) := hm1
        clear hm1
        clear hφ1 hrt1
        cases v1 with
        | none =>
          have hrax : s1.regs.rax.toBitVec.toNat = 0 := hres1
          have hrax0 : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hrax
          have hxc : GRO a.a.G a.a.g a.a.q ∗ HsRO a.a.namesA (List.map (fun x => x.name) a.a.cvGs) ∗
              HsRO a.a.q.RC a.a.q.rd.recCls ∗ ((s.regs.rbp.toBitVec ↦₆₄ᵣ* cw) ∗
                (cctKinds cw ↦₆₄ᵣ* List.map kindWord a.a.x.kinds)) ⊢ (genRuleSig nd).xcells a.a := by
            simp only [genRuleSig, CctRO]
            rw [hbp]
            exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
              (Entails.sepExists_right cw (pure_intro ⟨hcw, hbp ▸ hrdx, hrdk⟩))))
          have hroomE : ((X86WP.Heap.pointsToWords32 (g.lw.getD 2 0#64) vF ∗
                X86WP.Heap.pointsToWords32 (g.lw.getD 3 0#64) vW ∗
                X86WP.Heap.pointsToWords32 (g.lw.getD 4 0#64) vP ∗
                ConLecheX86.Prove.Store.pointsToWords32 (g.lw.getD 5 0#64) g.w32) ∗ J) ∗
              memRegion g.rt (rt1.toNat - g.rt.toNat) ⊢ memRegion a.rt (rt1.toNat - a.rt.toNat) := by
            rw [← region_join hrt hrtg]
            refine sepConj_mono_left (entails_trans (sepConj_mono_left ?_) hJ)
            simp only [callsRm, P1.HsOut]
            exact sepConj_mono (Entails.sepExists_right vF (pure_intro hF))
              (sepConj_mono (Entails.sepExists_right vW (pure_intro hW))
                (sepConj_mono_left (Entails.sepExists_right vP (pure_intro hP))))
          simp only [IAt, P2.ihSig]
          xstep 2
          all_goals first
            | (rename_i hz0
               simp only [BitVec.and_self, hrax0, beq_self_eq_true, Bool.true_eq_false] at hz0
               done)
            | (xrun hk'
               xend
               refine ret_none T nd a R ra t s _
                 ((g.lw.set 13 (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.map kindWord a.a.x.kinds).getD
                    (g.lw.getD 7 0#64).toNat 0#64) - 1#32))).set 12
                  (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.map kindWord a.a.x.kinds).getD
                    (g.lw.getD 7 0#64).toNat 0#64 >>> 32))))
                 t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec t.regs.r13.toBitVec σ1 x1 φ1 rt1 htsp
                 (by lia) (by rw [List.length_set, List.length_set]; exact hlwl) (by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
                 (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept (by first | rfl | exact hrax0)
                 ⟨hdone none σ1 (grFromCalls_ih_none T a g.s g.fvs g.ws g.pv g.ihs g.i hi hkd hwi hih1), hrep1',
                   hgeo1', hka1, hext1', hφ1', hext1'_pk, hrt1', hroom1'⟩ ?_
               refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
                 (sepConj_mono hxc (sepConj_mono_left hroomE)))))) ?_
               xunatomC at hm
               xsep hm)
        | some p =>
          obtain ⟨xs, idx⟩ := p
          obtain ⟨hxlive, hidxlive⟩ := hres1
          have hrdRD : RdOK (gRD a.a.q.gw) 24 := hfits.2.1
          have hg4 : 4 ≤ g.rt.toNat := by have := hinH.2; lia
          simp only [IAt, P2.ihSig, P2.IhpOwn, GRO, GROw, G4T.MinorSlot.RdRO, G4T.MinorSlot.RdCellsRO]
          rw [← hbx]
          refine wpS_sat_ex (by
            conv => lhs; simp only [sepExists_sepConj, sepConj_sepExists]
            exact entails_refl _) (fun iw => ?_)
          refine wpS_pd (by xpd) (fun hG1 => ?_)
          refine wpS_pd (by xpd) (fun hxl => ?_)
          refine wpS_pd (by xpd) (fun hI => ?_)
          simp only [P2.RoomHas]
          refine wpS_sat_ex (by
            conv => lhs; simp only [sepExists_sepConj, sepConj_sepExists]
            exact entails_refl _) (fun J2 => ?_)
          refine wpS_pd (by xpd) (fun hJ2 => ?_)
          have hraxlo : g.rt.toNat ≤ s1.regs.rax.toBitVec.toNat := hI.2.2.1.1
          xstep 2
          all_goals first
            | (exfalso
               have h0 : s1.regs.rax.toBitVec = 0#64 := by assumption
               have h1 : s1.regs.rax.toBitVec.toNat = 0 := by rw [h0]; rfl
               exact absurd (Nat.le_trans hg4 (h1 ▸ hraxlo)) (by decide))
            | (xstep 1
               refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
                 (MemRd.of_words64RO_in (a := s.regs.rbx.toBitVec) (ea := s.regs.rbx.toBitVec + 32#64) (ws := a.a.q.gw) (off := 32) (by xent)
                   (by rw [X86WP.bv_add_sub_cancel_left]; rfl) (by decide) (by rw [hgwl]; decide))
                 (hrdG.sub 32 8 (by decide)))) WrM.reg64 ?_
               xrun hk'
               xcut (.rof ⟨σ1, x1, φ1, rt1,
                  (((g.lw.set 13 (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.map kindWord a.a.x.kinds).getD
                    (g.lw.getD 7 0#64).toNat 0#64) - 1#32))).set 12
                  (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.map kindWord a.a.x.kinds).getD
                    (g.lw.getD 7 0#64).toNat 0#64 >>> 32)))).set 8 s1.regs.rax.toBitVec),
                  g.s, g.fvs, g.ws, g.pv, g.ihs, g.i, g.w32, tt, tele, xs, idx, iw⟩ 0)
               case pre =>
                 have hl15 : (((g.lw.set 13 (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.map kindWord
                     a.a.x.kinds).getD (g.lw.getD 7 0#64).toNat 0#64) - 1#32))).set 12
                     (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.map kindWord a.a.x.kinds).getD
                     (g.lw.getD 7 0#64).toNat 0#64 >>> 32)))).set 8 s1.regs.rax.toBitVec).length = 15 := by
                   simp only [List.length_set]; exact hlwl
                 refine ⟨⟨htsp, hbx, hbp, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB,
                     ⟨s0, hs0, hargs, hacc⟩, hal16, hl15,
                     by (try dsimp only); simp (disch := decide) only [getD_set_ne']; exact hlw0⟩,
                   ⟨hrep1', hgeo1', hka1, hext1', hφ1', hext1'_pk, hrt1', hroom1'⟩,
                   ⟨hs, hhit, hnohit, hfvl, hwsl, fun h hh => (hfvlive h hh).ext hext1,
                     fun h hh => (hwslive h hh).ext hext1,
                     by (try dsimp only); simp (disch := decide) only [getD_set_ne']; exact hlw1⟩,
                   by (try dsimp only); simp (disch := decide) only [getD_set_ne']; exact hlw7, hi, hpvl,
                   fun h hh => (hpvlive h hh).ext hext1,
                   by (try dsimp only); simp (disch := decide) only [getD_set_ne']; exact hlw6, hihl,
                   fun h hh => (hihlive h hh).ext hext1, hw32l,
                   by (try dsimp only); simp (disch := decide) only [getD_set_ne']; exact ⟨hinH.1, Nat.le_trans hinH.2 hrtg⟩,
                   hpre32, hkd, ?_, ?_, hxl, hxlive, hidxlive, hI.1, ?_, ?_, ?_, Nat.zero_le _, ?_,
                   fun r' hr' => absurd hr' (Nat.not_lt_zero _), ?_⟩
                 · (try dsimp only)
                   simp (disch := decide) only [getD_set_ne']
                   rw [getD_set_eq' (show 13 < g.lw.length by lia), hkw]
                   exact kw_lo htt
                 · (try dsimp only)
                   simp (disch := decide) only [getD_set_ne']
                   rw [getD_set_eq' (show 12 < (g.lw.set 13 _).length by rw [List.length_set]; lia), hkw]
                   exact kw_hi htt htele
                 · (try dsimp only)
                   rw [getD_set_eq' (show 8 < ((g.lw.set 13 _).set 12 _).length by simp only [List.length_set]; lia)]
                   exact ⟨Nat.le_trans hrt hI.2.2.1.1, hI.2.2.1.2⟩
                 · first | rfl | (simp; done)
                 · first | rfl | (simp; done)
                 · (try dsimp only)
                   xunatomG
                   (try dsimp only)
                   (try simp (disch := decide) only [getD_set_ne'])
                   (try rw [getD_set_eq' (show 13 < g.lw.length by lia)])
                   rw [hkw]; exact kw_lo32 htt
                 · exact GDone.of_eq T hdone (grFromCalls_ih_some T a g.s g.fvs g.ws g.pv g.ihs g.i hi hkd hwi hih1)
               case mem =>
                 xunatomC at hm
                 try simp only [P2.IhpAt] at hm
                 simp only [gMem, gFrameMem, genRuleSig, GRO, GROw, G4T.MinorSlot.RdRO, G4T.MinorSlot.RdCellsRO]
                 rw [← hbx, ← hbp, pure_sepConj_of_true hGall, roomHas_sub, cctRO_sub]
                 simp only [sepExists_sepConj_left, sepExists_sepConj_right]
                 refine sat_ex.2 ⟨⟨J ∗ J2, ?_⟩, sat_ex.2 ⟨⟨cw, hcw, hrdx, hrdk⟩, ?_⟩⟩
                 · rw [← region_join hrt hrtg]
                   simp only [rofRm, callsRm]
                   simp (disch := decide) only [getD_set_ne']
                   rw [getD_set_eq' (show 8 < ((g.lw.set 13 _).set 12 _).length by simp only [List.length_set]; lia)]
                   exact sep_join4 hJ hJ2
                 try dsimp only
                 simp only [rofRm, callsRm]
                 simp (disch := decide) only [getD_set_ne']
                 rw [getD_set_eq' (show 8 < ((g.lw.set 13 _).set 12 _).length by simp only [List.length_set]; lia)]
                 rw [hsOut_sub (g.lw.getD 2 0#64) g.fvs, hsOut_sub (g.lw.getD 3 0#64) g.ws,
                   hsOut_sub (g.lw.getD 4 0#64) g.pv]
                 simp only [sepExists_sepConj_left, sepExists_sepConj_right]
                 refine sat_ex.2 ⟨⟨vP, hP⟩, sat_ex.2 ⟨⟨vW, hW⟩, sat_ex.2 ⟨⟨vF, hF⟩, ?_⟩⟩⟩
                 try dsimp only
                 xsep hm
               case meas =>
                 show 2 ^ 34 + (nF T a - g.i) * (a.a.cvGs.length + 2) + a.a.cvGs.length - 0 < callsMeas T a g.i
                 unfold callsMeas
                 lia)

end ConLecheX86.F2.Prove.F11.G4.P0bRCalls
