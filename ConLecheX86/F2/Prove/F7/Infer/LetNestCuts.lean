import ConLecheX86.F2.Prove.F7.Infer.LetNestModel
import ConLecheX86.F2.Prove.F7.Infer.BindCuts
import ConLecheX86.F2.Prove.F7.Infer.BindDone

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLeche.Cached (peelFuel)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.LetNest
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer ConLecheX86.F2.Prove.F7.Infer.Body
open ConLecheX86.F2.Prove.F7.Infer.Body.Bind (StOK BRest bKCells_eq peel64 peelR peel32 peelW bwpS_ent)

/-- `(4 nm + 47) & -16`: the size of the buffer the text takes (the values, 32 bytes of cells). -/
def nOf (nm : Nat) : Nat := (4 * nm + 47) / 16 * 16

/-! ## The buffer when it is taken -/

/-- The buffer at `infer_body__lets_counted` (`r` its lowest byte, `r + 32` = `rbp`): the size, the count, the type's cell, eight bytes that
nothing uses, the first value, the rest of the values, the padding. -/
def NBuf (r : BitVec 64) (nm c : Nat) (v0 v1 v2 : BitVec 64) (f0 : BitVec 32) (gf : List (BitVec 32)) : SepProp :=
  (r ↦₆₄ v0) ∗ ((r + 8#64) ↦₆₄ v1) ∗ ((r + 16#64) ↦₆₄ v2) ∗ memRegion (r + 24#64) 8 ∗ ((r + 32#64) ↦₃₂ f0) ∗
    X86WP.Heap.pointsToWords32 (r + 32#64 + BitVec.ofNat 64 (4 * 1)) gf ∗
    memRegion (r + 32#64 + BitVec.ofNat 64 (4 * nm)) (c - 32 - 4 * nm)

theorem nbuf_sat {m : DataMem} {r : BitVec 64} {nm c : Nat} {F : SepProp} (hn : 1 ≤ nm) (hc : 32 + 4 * nm ≤ c)
    (hr : c ≤ 2 ^ 64) (h : m ⊨ memRegion r c ∗ F) :
    ∃ (v0 v1 v2 : BitVec 64) (f0 : BitVec 32) (gf : List (BitVec 32)),
      gf.length = nm - 1 ∧ m ⊨ NBuf r nm c v0 v1 v2 f0 gf ∗ F := by
  obtain ⟨v0, h⟩ := peel64 h (by omega) hr (a' := r + 8#64) rfl
  obtain ⟨v1, h⟩ := peel64 h (by omega) (by omega) (a' := r + 16#64) (by rw [BitVec.add_assoc]; rfl)
  obtain ⟨v2, h⟩ := peel64 h (by omega) (by omega) (a' := r + 24#64) (by rw [BitVec.add_assoc]; rfl)
  have h := peelR (i := 8) h (by omega) (by omega) (a' := r + 32#64) (by rw [BitVec.add_assoc]; rfl)
  obtain ⟨f0, h⟩ := peel32 h (by omega) (by omega) (a' := r + 32#64 + BitVec.ofNat 64 (4 * 1)) rfl
  obtain ⟨gf, hgf, h⟩ := peelW (nm - 1) h (by omega) (by omega) (a' := r + 32#64 + BitVec.ofNat 64 (4 * nm)) (by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  refine ⟨v0, v1, v2, f0, gf, hgf, ?_⟩
  rw [show c - 8 - 8 - 8 - 8 - 4 - 4 * (nm - 1) = c - 32 - 4 * nm by omega] at h
  simp only [NBuf]
  xsep h

theorem bwpS_nbuf [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {r : BitVec 64} {nm c : Nat} (hn : 1 ≤ nm) (hc : 32 + 4 * nm ≤ c)
    (hr : c ≤ 2 ^ 64) (he : P ⊢ memRegion r c ∗ F)
    (h : ∀ (v0 v1 v2 : BitVec 64) (f0 : BitVec 32) (gf : List (BitVec 32)), gf.length = nm - 1 →
        wpS p Q E s (SepProp.Satisfies (NBuf r nm c v0 v1 v2 f0 gf ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨v0, v1, v2, f0, gf, hgf, hm'⟩ := nbuf_sat hn hc hr (SepProp.Satisfies.mono he hm)
  exact h v0 v1 v2 f0 gf hgf m hm'

/-- The tag byte read at a node, compared with `8`. -/
theorem tag8 {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (ht : BitVec.setWidth 8 (ws.getD h 0#32) = 8#8) : ∃ ty v b, e = .letE ty v b := by
  have htw : (ws.getD h 0#32).toNat % 256 = tagOf (.e e) := Bind.tag_word har hv
  have := congrArg BitVec.toNat ht
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  cases e <;> simp only [tagOf] at htw <;> first | exact ⟨_, _, _, rfl⟩ | omega

theorem ntag8 {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (ht : (BitVec.setWidth 8 (ws.getD h 0#32) == 8#8) = false) : tagOf (.e e) ≠ 8 := by
  intro he
  have htw : (ws.getD h 0#32).toNat % 256 = tagOf (.e e) := Bind.tag_word har hv
  refine ne_of_beq_false ht (BitVec.eq_of_toNat_eq ?_)
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

section
variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-! ## The cut table -/

inductive Cut (V : KView) where
  /-- `infer_body__lets`: the outermost let is checked, its body is a let; the state there -/
  | lets (σc : RState) (xc : KImg V) (φc : Nat)
  /-- `infer_body__lets_count`: `cnt` lets counted, the node `tc` next -/
  | count (σc : RState) (xc : KImg V) (φc cnt tc : Nat)
  /-- `infer_body__lets_counted`: as `count`, at the count `nm` where the text stops -/
  | counted (σc : RState) (xc : KImg V) (φc nm tc : Nat)
  | loop (σc : RState) (xc : KImg V) (φc nm p tp : Nat) (vs : List Handle) (gf : List (BitVec 32)) (w16 : BitVec 64)
  /-- `infer_body__lets_leaf`: the nest stopped at `tp` after `nm` lets -/
  | leaf (σc : RState) (xc : KImg V) (φc nm tp : Nat) (vs : List Handle) (w16 : BitVec 64)

/-- What every cut keeps: the entry's facts and the arm's node. -/
def NBase (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (ty v b : Handle)
    (s : MachineData) : Prop :=
  s.df = false ∧ Kept t s ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.regs.r12.toBitVec.toNat = y.a.d ∧ EntryOK W n y t ∧ y.a.f = false ∧
    y.σ.store.viewE? y.a.i = some (.letE ty v b) ∧ KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x

/-- The registers at `infer_body__lets`: `rcx` = the outermost let's body `b`, itself a let; the model is at the nest below. -/
def LetsPre (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (ty v b : Handle)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88#64 ∧ NBase W n y t ty v b s ∧ StOK W y σc xc φc ∧
    s.regs.rbx.toBitVec.toNat = y.a.i ∧ s.regs.rcx.toBitVec.toNat = b ∧
    bodyM L K n y.a y.fe y.e y.σ = inferLetsHF2 (K y.fe n y.e) y.a.d peelFuel b [v].toArray σc

def NCPre (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (ty v b : Handle)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc cnt tc : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88#64 ∧ NBase W n y t ty v b s ∧ StOK W y σc xc φc ∧
    s.regs.rbx.toBitVec.toNat = y.a.i ∧ s.regs.rax.toBitVec.toNat = cnt ∧ s.regs.rcx.toBitVec.toNat = tc ∧
    bodyM L K n y.a y.fe y.e y.σ = inferLetsHF2 (K y.fe n y.e) y.a.d peelFuel b [v].toArray σc ∧
    1 ≤ cnt ∧ cnt ≤ peelFuel + 1 ∧ LWalk σc.store b (cnt - 1) tc ∧ LiveE σc.store tc

/-- The registers of the buffer: `rsp` is `t.rsp - 88 - nOf nm`, `rbp = rsp + 32`, the room test passed. -/
def NBufRegs (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (nm : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec.toNat + nOf nm + 88 = t.regs.rsp.toBitVec.toNat ∧
    s.regs.rbp.toBitVec = s.regs.rsp.toBitVec + 32#64 ∧ y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat

/-- The registers at `infer_body__lets_loop`. -/
def NLPre (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (ty v b : Handle)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm p tp : Nat) (vs : List Handle)
    (gf : List (BitVec 32)) (s : MachineData) : Prop :=
  NBufRegs W y t nm s ∧ NBase W n y t ty v b s ∧ StOK W y σc xc φc ∧
    s.regs.rbx.toBitVec.toNat = tp ∧ s.regs.r13.toBitVec.toNat = p ∧
    bodyM L K n y.a y.fe y.e y.σ = inferLetsHF2 (K y.fe n y.e) y.a.d (peelFuel - (p - 1)) tp vs.toArray σc ∧
    vs.length = p ∧ gf.length = nm - p ∧ (∀ a ∈ vs, LiveE σc.store a) ∧
    LPeelEnd σc.store nm tp (nm - p) ∧ 1 ≤ p ∧ p ≤ nm ∧ nm ≤ peelFuel + 1

/-- The registers at `infer_body__lets_leaf`. -/
def NFPre (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (ty v b : Handle)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm tp : Nat) (vs : List Handle)
    (s : MachineData) : Prop :=
  NBufRegs W y t nm s ∧ NBase W n y t ty v b s ∧ StOK W y σc xc φc ∧
    s.regs.rbx.toBitVec.toNat = tp ∧ s.regs.r13.toBitVec.toNat = nm ∧
    bodyM L K n y.a y.fe y.e y.σ = inferLetsLeafHF2 (K y.fe n y.e) y.a.d tp vs.toArray σc ∧
    vs.length = nm ∧ (∀ a ∈ vs, LiveE σc.store a) ∧ LiveE σc.store tp ∧ 1 ≤ nm ∧ nm ≤ peelFuel + 1

/-- The memory at `infer_body__lets_loop` (`r = rsp`, `q = rbp`). -/
def NLMem (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) (r q : BitVec 64) (nm p : Nat) (vs : List Handle)
    (gf : List (BitVec 32)) (w16 : BitVec 64) : SepProp :=
  X86WP.Heap.pointsToWords32 y.B xc.img.us ∗ BRest (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B xc ∗ KnotWords y.S y.lim φc y.e ∗
    memRegion y.lo (r.toNat - y.lo.toNat) ∗
    (r ↦₆₄ BitVec.ofNat 64 (nOf nm)) ∗ ((r + 8#64) ↦₆₄ BitVec.ofNat 64 nm) ∗ ((r + 16#64) ↦₆₄ w16) ∗ memRegion (r + 24#64) 8 ∗
    X86WP.Heap.pointsToWords32 q (vs.map (BitVec.ofNat 32)) ∗
    X86WP.Heap.pointsToWords32 (q + BitVec.ofNat 64 (4 * p)) gf ∗
    memRegion (q + BitVec.ofNat 64 (4 * nm)) (nOf nm - 32 - 4 * nm) ∗ BFrame ra t ∗ R

/-- The memory at `infer_body__lets_leaf`: the array whole (`fw` its words). -/
def NFMem (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) (r q : BitVec 64) (nm : Nat) (fw : List (BitVec 32))
    (w16 : BitVec 64) : SepProp :=
  X86WP.Heap.pointsToWords32 y.B xc.img.us ∗ BRest (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B xc ∗ KnotWords y.S y.lim φc y.e ∗
    memRegion y.lo (r.toNat - y.lo.toNat) ∗
    (r ↦₆₄ BitVec.ofNat 64 (nOf nm)) ∗ ((r + 8#64) ↦₆₄ BitVec.ofNat 64 nm) ∗ ((r + 16#64) ↦₆₄ w16) ∗ memRegion (r + 24#64) 8 ∗
    X86WP.Heap.pointsToWords32 q fw ∗ memRegion (q + BitVec.ofNat 64 (4 * nm)) (nOf nm - 32 - 4 * nm) ∗ BFrame ra t ∗ R

def cuts (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (ty v b : Handle) : Cuts (Cut (ConLecheX86.F2.Prove.F7.KView.withEnv W)) where
  lab
    | .lets .. => "infer_body__lets"
    | .count .. => "infer_body__lets_count"
    | .counted .. => "infer_body__lets_counted"
    | .loop .. => "infer_body__lets_loop"
    | .leaf .. => "infer_body__lets_leaf"
  pre
    | .lets σc xc φc => LetsPre L W K n y t ty v b σc xc φc
    | .count σc xc φc cnt tc => fun s => NCPre L W K n y t ty v b σc xc φc cnt tc s ∧ LiveE σc.store v
    | .counted σc xc φc nm tc => fun s =>
        (NCPre L W K n y t ty v b σc xc φc nm tc s ∧ LiveE σc.store v) ∧ LStop σc.store nm tc
    | .loop σc xc φc nm p tp vs gf _ => NLPre L W K n y t ty v b σc xc φc nm p tp vs gf
    | .leaf σc xc φc nm tp vs _ => NFPre L W K n y t ty v b σc xc φc nm tp vs
  mem
    | .lets _ xc φc => fun _ => SepProp.Satisfies (RetMem W y R ra t xc φc)
    | .count _ xc φc _ _ => fun _ => SepProp.Satisfies (RetMem W y R ra t xc φc)
    | .counted _ xc φc _ _ => fun _ => SepProp.Satisfies (RetMem W y R ra t xc φc)
    | .loop _ xc φc nm p _ vs gf w16 => fun s =>
        SepProp.Satisfies (NLMem W y R ra t xc φc s.regs.rsp.toBitVec s.regs.rbp.toBitVec nm p vs gf w16)
    | .leaf _ xc φc nm _ vs w16 => fun s =>
        SepProp.Satisfies (NFMem W y R ra t xc φc s.regs.rsp.toBitVec s.regs.rbp.toBitVec nm (vs.map (BitVec.ofNat 32)) w16)
  meas
    | .lets .. => fun _ => 2 ^ 40
    | .count _ _ _ cnt _ => fun _ => 2 ^ 39 + (2 ^ 30 - cnt)
    | .counted .. => fun _ => 2 ^ 38
    | .loop _ _ _ _ p .. => fun _ => 2 ^ 37 + (2 ^ 30 - p)
    | .leaf .. => fun _ => 0

end

end

end ConLecheX86.F2.Prove.F7.Infer.Body.LetNest
