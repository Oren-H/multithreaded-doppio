import ConLecheX86.F2.Prove.F7.Infer.LetNestModel
import ConLecheX86.F2.Prove.F7.Infer.BindCuts
import ConLecheX86.F2.Prove.F7.Infer.BindDone
import ConLecheX86.F2.Prove.F7.Infer.ClosedVals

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

/-- The buffer at `infer_body__lets_counted` (`r` its lowest byte, `r + 32` = `rbp`): the size, the count, the type's cell, the cell of the
let's stored range, the first value, the rest of the values, the padding. -/
def NBuf (r : BitVec 64) (nm c : Nat) (v0 v1 v2 v3 : BitVec 64) (f0 : BitVec 32) (gf : List (BitVec 32)) : SepProp :=
  (r ↦₆₄ v0) ∗ ((r + 8#64) ↦₆₄ v1) ∗ ((r + 16#64) ↦₆₄ v2) ∗ ((r + 24#64) ↦₆₄ v3) ∗ ((r + 32#64) ↦₃₂ f0) ∗
    X86WP.Heap.pointsToWords32 (r + 32#64 + BitVec.ofNat 64 (4 * 1)) gf ∗
    memRegion (r + 32#64 + BitVec.ofNat 64 (4 * nm)) (c - 32 - 4 * nm)

theorem nbuf_sat {m : DataMem} {r : BitVec 64} {nm c : Nat} {F : SepProp} (hn : 1 ≤ nm) (hc : 32 + 4 * nm ≤ c)
    (hr : c ≤ 2 ^ 64) (h : m ⊨ memRegion r c ∗ F) :
    ∃ (v0 v1 v2 v3 : BitVec 64) (f0 : BitVec 32) (gf : List (BitVec 32)),
      gf.length = nm - 1 ∧ m ⊨ NBuf r nm c v0 v1 v2 v3 f0 gf ∗ F := by
  obtain ⟨v0, h⟩ := peel64 h (by omega) hr (a' := r + 8#64) rfl
  obtain ⟨v1, h⟩ := peel64 h (by omega) (by omega) (a' := r + 16#64) (by rw [BitVec.add_assoc]; rfl)
  obtain ⟨v2, h⟩ := peel64 h (by omega) (by omega) (a' := r + 24#64) (by rw [BitVec.add_assoc]; rfl)
  obtain ⟨v3, h⟩ := peel64 h (by omega) (by omega) (a' := r + 32#64) (by rw [BitVec.add_assoc]; rfl)
  obtain ⟨f0, h⟩ := peel32 h (by omega) (by omega) (a' := r + 32#64 + BitVec.ofNat 64 (4 * 1)) rfl
  obtain ⟨gf, hgf, h⟩ := peelW (nm - 1) h (by omega) (by omega) (a' := r + 32#64 + BitVec.ofNat 64 (4 * nm)) (by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  refine ⟨v0, v1, v2, v3, f0, gf, hgf, ?_⟩
  rw [show c - 8 - 8 - 8 - 8 - 4 - 4 * (nm - 1) = c - 32 - 4 * nm by omega] at h
  simp only [NBuf]
  xsep h

theorem bwpS_nbuf [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {r : BitVec 64} {nm c : Nat} (hn : 1 ≤ nm) (hc : 32 + 4 * nm ≤ c)
    (hr : c ≤ 2 ^ 64) (he : P ⊢ memRegion r c ∗ F)
    (h : ∀ (v0 v1 v2 v3 : BitVec 64) (f0 : BitVec 32) (gf : List (BitVec 32)), gf.length = nm - 1 →
        wpS p Q E s (SepProp.Satisfies (NBuf r nm c v0 v1 v2 v3 f0 gf ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨v0, v1, v2, v3, f0, gf, hgf, hm'⟩ := nbuf_sat hn hc hr (SepProp.Satisfies.mono he hm)
  exact h v0 v1 v2 v3 f0 gf hgf m hm'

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

/-! ## The word at `-8(%rbp)`: the outermost let's stored range -/

def LClosed (st : Store) (w8 : BitVec 64) (vs : List Handle) (tp : Handle) : Prop :=
  w8 = 0#64 → (∀ a ∈ vs, st.lbr a = 0) ∧ st.lbr tp ≤ vs.length ∧ st.lbr tp < ConLecheX86.Model.satLbr

/-- A live node's stored range stays when the store grows. -/
theorem lbr_live {st st' : Store} (hwf : st.WF2) (hx : st.Ext st') {a : Handle} (hl : LiveE st a) : st'.lbr a = st.lbr a := by
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 (Bind.dec_live hwf.toWF hl)
  exact ConLecheX86.Link.Head.lbr_ext hx hX

theorem LClosed.ext {st st' : Store} (hwf : st.WF2) (hx : st.Ext st') {w8 : BitVec 64} {vs : List Handle} {tp : Handle}
    (hvs : ∀ a ∈ vs, LiveE st a) (htp : LiveE st tp) (h : LClosed st w8 vs tp) : LClosed st' w8 vs tp := by
  intro h0
  obtain ⟨h1, h2, h3⟩ := h h0
  rw [lbr_live hwf hx htp]
  exact ⟨fun a ha => by rw [lbr_live hwf hx (hvs a ha)]; exact h1 a ha, h2, h3⟩

/-- The values, in the form `inst_rev_range_c` asks. -/
theorem LClosed.cells {st : Store} {vs : List Handle} (h : ∀ a ∈ vs, st.lbr a = 0) (h32 : ∀ a ∈ vs, a < 2 ^ 32) :
    ∀ v ∈ vs.map (BitVec.ofNat 32), st.lbr v.toNat = 0 := by
  intro v hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h32 a ha)]
  exact h a ha

theorem LClosed.step {st : Store} (hwf : st.WF) {w8 : BitVec 64} {vs : List Handle} {tp ty v b vo : Handle} (hv : st.viewE? tp = some (.letE ty v b))
    (h : LClosed st w8 vs tp) (hvo : w8 = 0#64 → st.lbr vo = 0) : LClosed st w8 (vs ++ [vo]) b := by
  intro h0
  obtain ⟨h1, h2, h3⟩ := h h0
  obtain ⟨-, -, h4, h5⟩ := Bind.lbr_let hwf hv h2 h3
  refine ⟨fun a ha => ?_, by rw [List.length_append]; exact h4, h5⟩
  rcases List.mem_append.1 ha with ha | ha
  · exact h1 a ha
  · rw [List.mem_singleton.1 ha]; exact hvo h0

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
  | loop (σc : RState) (xc : KImg V) (φc nm p tp : Nat) (vs : List Handle) (gf : List (BitVec 32)) (w16 w8 : BitVec 64)
  /-- `infer_body__lets_leaf`: the nest stopped at `tp` after `nm` lets -/
  | leaf (σc : RState) (xc : KImg V) (φc nm tp : Nat) (vs : List Handle) (w16 w8 : BitVec 64)
  /-- `infer_body__lets_ty_put`: let `p` (`ty'`, `v'`, `b'`), its type with the values put in is `tyo` (`rax`) -/
  | tyPut (σc : RState) (xc : KImg V) (φc nm p tp : Nat) (vs : List Handle) (gf : List (BitVec 32)) (w16 w8 : BitVec 64) (ty' v' b' tyo : Handle)
  /-- `infer_body__lets_val_put`: its value with the values put in is `vo` (`rax`) -/
  | valPut (σc : RState) (xc : KImg V) (φc nm p tp : Nat) (vs : List Handle) (gf : List (BitVec 32)) (w16 w8 : BitVec 64) (ty' v' b' tyo vo : Handle)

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
    (gf : List (BitVec 32)) (w8 : BitVec 64) (s : MachineData) : Prop :=
  NBufRegs W y t nm s ∧ NBase W n y t ty v b s ∧ StOK W y σc xc φc ∧
    s.regs.rbx.toBitVec.toNat = tp ∧ s.regs.r13.toBitVec.toNat = p ∧
    bodyM L K n y.a y.fe y.e y.σ = inferLetsHF2 (K y.fe n y.e) y.a.d (peelFuel - (p - 1)) tp vs.toArray σc ∧
    vs.length = p ∧ gf.length = nm - p ∧ (∀ a ∈ vs, LiveE σc.store a) ∧
    LPeelEnd σc.store nm tp (nm - p) ∧ 1 ≤ p ∧ p ≤ nm ∧ nm ≤ peelFuel + 1 ∧ LClosed σc.store w8 vs tp

/-- What holds at the two cuts inside a turn: the loop's facts but the model's rest, and the let at hand. -/
def NPPre (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (ty v b : Handle)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm p tp : Nat) (vs : List Handle)
    (gf : List (BitVec 32)) (w8 : BitVec 64) (ty' v' b' : Handle) (s : MachineData) : Prop :=
  NBufRegs W y t nm s ∧ NBase W n y t ty v b s ∧ StOK W y σc xc φc ∧
    s.regs.rbx.toBitVec.toNat = tp ∧ s.regs.r13.toBitVec.toNat = p ∧ σc.store.viewE? tp = some (.letE ty' v' b') ∧
    vs.length = p ∧ gf.length = nm - p ∧ (∀ a ∈ vs, LiveE σc.store a) ∧
    LPeelEnd σc.store nm b' (nm - (p + 1)) ∧ 1 ≤ p ∧ p < nm ∧ nm ≤ peelFuel + 1 ∧ LClosed σc.store w8 vs tp

/-- At `infer_body__lets_ty_put`: the let's type `tyo`, and what the rest of the turn leaves. -/
def NTPre (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (ty v b : Handle)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm p tp : Nat) (vs : List Handle)
    (gf : List (BitVec 32)) (w8 : BitVec 64) (ty' v' b' tyo : Handle) (s : MachineData) : Prop :=
  NPPre W n y t ty v b σc xc φc nm p tp vs gf w8 ty' v' b' s ∧ s.regs.rax.toBitVec.toNat = tyo ∧ LiveE σc.store tyo ∧
    ∀ {tty w u vo tv : Handle} {σ2 σ3 σ4 σ5 σ6 : RState}, (K y.fe n y.e).infer y.a.d tyo σc = .ok (tty, σ2) →
      (K y.fe n y.e).whnf y.a.d tty σ2 = .ok (w, σ3) → σ3.store.viewE? w = some (.sort u) → instListRevHF2 v' vs.toArray 0 σ3 = .ok (vo, σ4) →
      (K y.fe n y.e).infer y.a.d vo σ4 = .ok (tv, σ5) → (K y.fe n y.e).defeq y.a.d tv tyo σ5 = .ok (true, σ6) →
      bodyM L K n y.a y.fe y.e y.σ = inferLetsHF2 (K y.fe n y.e) y.a.d (peelFuel - p) b' (vs ++ [vo]).toArray σ6

/-- At `infer_body__lets_val_put`: the let's value `vo`, the type in its cell. -/
def NVPre (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (ty v b : Handle)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm p tp : Nat) (vs : List Handle)
    (gf : List (BitVec 32)) (w16 w8 : BitVec 64) (ty' v' b' tyo vo : Handle) (s : MachineData) : Prop :=
  NPPre W n y t ty v b σc xc φc nm p tp vs gf w8 ty' v' b' s ∧ s.regs.rax.toBitVec.toNat = vo ∧ LiveE σc.store vo ∧ (w8 = 0#64 → σc.store.lbr vo = 0) ∧
    w16.toNat = tyo ∧ LiveE σc.store tyo ∧
    ∀ {tv : Handle} {σ5 σ6 : RState}, (K y.fe n y.e).infer y.a.d vo σc = .ok (tv, σ5) → (K y.fe n y.e).defeq y.a.d tv tyo σ5 = .ok (true, σ6) →
      bodyM L K n y.a y.fe y.e y.σ = inferLetsHF2 (K y.fe n y.e) y.a.d (peelFuel - p) b' (vs ++ [vo]).toArray σ6

/-- The registers at `infer_body__lets_leaf`. -/
def NFPre (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (ty v b : Handle)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm tp : Nat) (vs : List Handle)
    (w8 : BitVec 64) (s : MachineData) : Prop :=
  NBufRegs W y t nm s ∧ NBase W n y t ty v b s ∧ StOK W y σc xc φc ∧
    s.regs.rbx.toBitVec.toNat = tp ∧ s.regs.r13.toBitVec.toNat = nm ∧
    bodyM L K n y.a y.fe y.e y.σ = inferLetsLeafHF2 (K y.fe n y.e) y.a.d tp vs.toArray σc ∧
    vs.length = nm ∧ (∀ a ∈ vs, LiveE σc.store a) ∧ LiveE σc.store tp ∧ 1 ≤ nm ∧ nm ≤ peelFuel + 1 ∧
    (w8 = 0#64 → ∀ a ∈ vs, σc.store.lbr a = 0)

/-- The memory at `infer_body__lets_loop` (`r = rsp`, `q = rbp`). -/
def NLMem (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) (r q : BitVec 64) (nm p : Nat) (vs : List Handle)
    (gf : List (BitVec 32)) (w16 w8 : BitVec 64) : SepProp :=
  X86WP.Heap.pointsToWords32 y.B xc.img.us ∗ BRest (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B xc ∗ KnotWords y.S y.lim φc y.e ∗
    memRegion y.lo (r.toNat - y.lo.toNat) ∗
    (r ↦₆₄ BitVec.ofNat 64 (nOf nm)) ∗ ((r + 8#64) ↦₆₄ BitVec.ofNat 64 nm) ∗ ((r + 16#64) ↦₆₄ w16) ∗ ((r + 24#64) ↦₆₄ w8) ∗
    X86WP.Heap.pointsToWords32 q (vs.map (BitVec.ofNat 32)) ∗
    X86WP.Heap.pointsToWords32 (q + BitVec.ofNat 64 (4 * p)) gf ∗
    memRegion (q + BitVec.ofNat 64 (4 * nm)) (nOf nm - 32 - 4 * nm) ∗ BFrame ra t ∗ R

/-- The memory at `infer_body__lets_leaf`: the array whole (`fw` its words). -/
def NFMem (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) (r q : BitVec 64) (nm : Nat) (fw : List (BitVec 32))
    (w16 w8 : BitVec 64) : SepProp :=
  X86WP.Heap.pointsToWords32 y.B xc.img.us ∗ BRest (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B xc ∗ KnotWords y.S y.lim φc y.e ∗
    memRegion y.lo (r.toNat - y.lo.toNat) ∗
    (r ↦₆₄ BitVec.ofNat 64 (nOf nm)) ∗ ((r + 8#64) ↦₆₄ BitVec.ofNat 64 nm) ∗ ((r + 16#64) ↦₆₄ w16) ∗ ((r + 24#64) ↦₆₄ w8) ∗
    X86WP.Heap.pointsToWords32 q fw ∗ memRegion (q + BitVec.ofNat 64 (4 * nm)) (nOf nm - 32 - 4 * nm) ∗ BFrame ra t ∗ R

def cuts (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (ty v b : Handle) : Cuts (Cut (ConLecheX86.F2.Prove.F7.KView.withEnv W)) where
  lab
    | .lets .. => "infer_body__lets"
    | .count .. => "infer_body__lets_count"
    | .counted .. => "infer_body__lets_counted"
    | .loop .. => "infer_body__lets_loop"
    | .leaf .. => "infer_body__lets_leaf"
    | .tyPut .. => "infer_body__lets_ty_put"
    | .valPut .. => "infer_body__lets_val_put"
  pre
    | .lets σc xc φc => LetsPre L W K n y t ty v b σc xc φc
    | .count σc xc φc cnt tc => fun s => NCPre L W K n y t ty v b σc xc φc cnt tc s ∧ LiveE σc.store v
    | .counted σc xc φc nm tc => fun s =>
        (NCPre L W K n y t ty v b σc xc φc nm tc s ∧ LiveE σc.store v) ∧ LStop σc.store nm tc
    | .loop σc xc φc nm p tp vs gf _ w8 => NLPre L W K n y t ty v b σc xc φc nm p tp vs gf w8
    | .leaf σc xc φc nm tp vs _ w8 => NFPre L W K n y t ty v b σc xc φc nm tp vs w8
    | .tyPut σc xc φc nm p tp vs gf _ w8 ty' v' b' tyo => NTPre L W K n y t ty v b σc xc φc nm p tp vs gf w8 ty' v' b' tyo
    | .valPut σc xc φc nm p tp vs gf w16 w8 ty' v' b' tyo vo => NVPre L W K n y t ty v b σc xc φc nm p tp vs gf w16 w8 ty' v' b' tyo vo
  mem
    | .lets _ xc φc => fun _ => SepProp.Satisfies (RetMem W y R ra t xc φc)
    | .count _ xc φc _ _ => fun _ => SepProp.Satisfies (RetMem W y R ra t xc φc)
    | .counted _ xc φc _ _ => fun _ => SepProp.Satisfies (RetMem W y R ra t xc φc)
    | .loop _ xc φc nm p _ vs gf w16 w8 => fun s =>
        SepProp.Satisfies (NLMem W y R ra t xc φc s.regs.rsp.toBitVec s.regs.rbp.toBitVec nm p vs gf w16 w8)
    | .leaf _ xc φc nm _ vs w16 w8 => fun s =>
        SepProp.Satisfies (NFMem W y R ra t xc φc s.regs.rsp.toBitVec s.regs.rbp.toBitVec nm (vs.map (BitVec.ofNat 32)) w16 w8)
    | .tyPut _ xc φc nm p _ vs gf w16 w8 _ _ _ _ => fun s =>
        SepProp.Satisfies (NLMem W y R ra t xc φc s.regs.rsp.toBitVec s.regs.rbp.toBitVec nm p vs gf w16 w8)
    | .valPut _ xc φc nm p _ vs gf w16 w8 _ _ _ _ _ => fun s =>
        SepProp.Satisfies (NLMem W y R ra t xc φc s.regs.rsp.toBitVec s.regs.rbp.toBitVec nm p vs gf w16 w8)
  meas
    | .lets .. => fun _ => 2 ^ 40
    | .count _ _ _ cnt _ => fun _ => 2 ^ 39 + (2 ^ 30 - cnt)
    | .counted .. => fun _ => 2 ^ 38
    | .loop _ _ _ _ p .. => fun _ => 2 ^ 37 + 3 * (2 ^ 30 - p) + 2
    | .leaf .. => fun _ => 0
    | .tyPut _ _ _ _ p .. => fun _ => 2 ^ 37 + 3 * (2 ^ 30 - p) + 1
    | .valPut _ _ _ _ p .. => fun _ => 2 ^ 37 + 3 * (2 ^ 30 - p)

end

end

end ConLecheX86.F2.Prove.F7.Infer.Body.LetNest
