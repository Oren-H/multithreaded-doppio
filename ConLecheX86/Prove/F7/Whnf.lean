import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.Prove.F7.WhnfModel
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Loop.Tactic
import X86WP.Heap.Narrow
import Kraken.X64.Parser
import ConLecheX86Text.G7c1

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.Prove.F7.Whnf

open ConLecheX86.Prove.F7

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

/-! ## The callees' signatures -/

/-- `kr_x_get(rdi h, rsi KX_WHNF = 0)`: the handle and the slot number. -/
def getRegs (σ : RState) (h : Handle) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = h ∧ t.regs.rsi.toBitVec.toNat = 0 ∧ LiveE σ.store h

/-- `kr_x_put(rdi h, rsi KX_WHNF = 0, rdx v)`. -/
structure HV where
  h : Handle
  v : Handle

def putRegs (σ : RState) (p : HV) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = p.h ∧ t.regs.rsi.toBitVec.toNat = 0 ∧ t.regs.rdx.toBitVec.toNat = p.v ∧
    LiveE σ.store p.h ∧ LiveE σ.store p.v

/-- `reduce_nat(rdi e, rsi d)`, `unfold_def(rdi e)`: a handle (and the depth). -/
def eRegs (σ : RState) (h : Handle) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = h ∧ LiveE σ.store h

/-! ## Small lemmas -/

/-- `wcallK hc with y (frame := f)`: a call to a function in the knot form. -/
syntax "wcallK " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| wcallK $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F7.wpS_callK _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- The stack area split below the frame of 40 bytes, top-relative. -/
theorem area_split40 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 40) 40 ∗ memRegion lo ((r - 40#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 40) h]
  congr 2
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A live expression node is not handle 0 and lies below `2^32` (its three words inside the arena). -/
theorem live_facts {st : Store} {img : StoreImg} (hok : StoreImgOK st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.ws.length ∧ img.ws.length ≤ 2 ^ 32 ∧ h < img.ws.length ∧ h < 2 ^ 32 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have hs := hok.wf.span h ent he
  have hs2 : (h : Nat) + ent.node.words ≤ st.top := hs.2
  have h3 : 3 ≤ ent.node.words := by
    rw [hnode]; cases e <;> simp only [Node.words] <;> (try split) <;> omega
  have := hok.wf.top_le
  have := hok.wf.cap_le
  rw [hok.arena.len]
  refine ⟨?_, by omega, by omega, by omega, by omega⟩
  rintro rfl
  exact absurd hs.1 (by decide)

/-- The zero-extended low byte of a live expression node's header word is its tag. -/
theorem tag_val {st : Store} {ws : List (BitVec 64)} (har : ArenaOK st ws) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD h 0#64)) = BitVec.ofNat 32 (tagOf (.e e)) := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have ht := (har.node h ent hn).1.tag
  rw [he] at ht
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  have ht' : (ws.getD h 0#64).toNat % 256 = tagOf (.e e) := by
    have := ht; unfold fld at this; simpa using this
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- The store's and the view's cells besides the arena. -/
def KRest (V : KView) (S B : BitVec 64) (x : KImg V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗
    HotCells S 128#64 136#64 144#64 152#64 160#64 x.img.tapp ∗
    HotCells S 192#64 200#64 208#64 216#64 224#64 x.img.tlam ∗
    HotCells S 256#64 264#64 272#64 280#64 288#64 x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ((S + 8192#64) ↦₃₂* x.hs) ∗ V.keptCells S B x.kept

theorem KCells_eq (V : KView) (S B : BitVec 64) (x : KImg V) :
    KCells V S B x = (B ↦₆₄* x.img.ws) ∗ KRest V S B x := by
  simp only [KCells, StoreCells, KRest, sepConj_assoc]

/-- A return cell given back as a region of 8 bytes. -/
theorem ret_cell {P X : SepProp} {a v : BitVec 64} (h : P ⊢ (a ↦₆₄ v) ∗ X) : P ⊢ memRegion a 8 ∗ X :=
  SepProp.entails_trans h (sepConj_mono_left (pointsTo64_memRegion a v))

theorem fuel_sub1 {φ : Nat} (h1 : 1 ≤ φ) (h2 : φ < 2 ^ 64) :
    BitVec.ofNat 64 φ - 1#64 = BitVec.ofNat 64 (φ - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem fuel_pos {φ : Nat} (h : (BitVec.ofNat 64 φ).ult 1#64 = false) (h2 : φ < 2 ^ 64) : 1 ≤ φ := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
  omega

theorem zext32 {v : BitVec 64} {n : Nat} (h : v.toNat = n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 v)).toNat = n := by
  simp only [BitVec.toNat_setWidth]
  omega

theorem sub40_toNat {r : BitVec 64} (h : 40 ≤ r.toNat) : (r - 40#64).toNat = r.toNat - 40 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- **The stack area at the frame of four pushed words and the pad** (`[r - 40, r)`, `r` the entry's `rsp`). -/
theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
        memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 40) h, show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + 8)))) = r - 40#64 := rfl
  have e2 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by bv_omega
  have e3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by bv_omega
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by bv_omega
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by bv_omega
  have e6 : r.toNat - (8 + (8 + (8 + (8 + 8)))) - lo.toNat = (r - 40#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e1, e2, e3, e4, e5, e6]
  simp only [sepConj_assoc]

/-- **The memory at `whnf`'s return**: the return cell, the four saved words and the pad given back to the stack
area, the post's parts `A B C`, the caller's frame. -/
theorem ret_mem {m : DataMem} {r lo ra v1 v2 v3 v4 : BitVec 64} {A B C R : SepProp}
    (h40 : lo.toNat + 40 ≤ r.toNat)
    (hm : m ⊨ (r ↦₆₄ ra) ∗ ((r - 8#64) ↦₆₄ v1) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 24#64) ↦₆₄ v3) ∗
      ((r - 32#64) ↦₆₄ v4) ∗ memRegion (r - 40#64) 8 ∗ memRegion lo ((r - 40#64).toNat - lo.toNat) ∗
      A ∗ B ∗ C ∗ R) :
    m ⊨ memRegion r 8 ∗ ((A ∗ B ∗ C ∗ memRegion lo (r.toNat - lo.toNat)) ∗ R) := by
  rw [frame5 h40]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _)))))) ?_
  xent

theorem low32_eq0 {v : BitVec 64} {r : Nat} (h : v.toNat = r) (hr : r < 2 ^ 32)
    (h0 : BitVec.setWidth 32 v = 0#32) : r = 0 := by
  have := congrArg BitVec.toNat h0
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  omega

theorem low32_ne0 {v : BitVec 64} (h : v.toNat = 0) (h0 : (BitVec.setWidth 32 v == 0#32) = false) : False := by
  have hv : v = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h)
  subst hv
  simp at h0

/-- The frame relative to the stack pointer `b` of the loop and the put (`b = t.rsp - 40`). -/
def FrameS (ra : Int64) (t : MachineData) (b : BitVec 64) : SepProp :=
  ((b + 40#64) ↦₆₄ ra.toBitVec) ∗ ((b + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion b 8

/-- The return memory in the frame's `b`-relative form. -/
theorem ret_mem_b {m : DataMem} {b lo ra v1 v2 v3 v4 : BitVec 64} {A B C R : SepProp}
    (h40 : lo.toNat + 40 ≤ (b + 40#64).toNat) (hb : b.toNat + 40 < 2 ^ 64)
    (hm : m ⊨ ((b + 40#64) ↦₆₄ ra) ∗ ((b + 32#64) ↦₆₄ v1) ∗ ((b + 24#64) ↦₆₄ v2) ∗ ((b + 16#64) ↦₆₄ v3) ∗
      ((b + 8#64) ↦₆₄ v4) ∗ memRegion b 8 ∗ memRegion lo (b.toNat - lo.toNat) ∗ A ∗ B ∗ C ∗ R) :
    m ⊨ memRegion (b + 40#64) 8 ∗ ((A ∗ B ∗ C ∗ memRegion lo ((b + 40#64).toNat - lo.toNat)) ∗ R) := by
  have e1 : b + 40#64 - 8#64 = b + 32#64 := by bv_omega
  have e2 : b + 40#64 - 16#64 = b + 24#64 := by bv_omega
  have e3 : b + 40#64 - 24#64 = b + 16#64 := by bv_omega
  have e4 : b + 40#64 - 32#64 = b + 8#64 := by bv_omega
  have e5 : b + 40#64 - 40#64 = b := by bv_omega
  have := @ret_mem m (b + 40#64) lo ra v1 v2 v3 v4 A B C R h40
  rw [e1, e2, e3, e4, e5] at this
  exact this hm

theorem rax_none {v : BitVec 64} (h : v.toNat = 0) (hz : (v == 0#64) = false) : False := by
  have : v = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h)
  subst this
  simp at hz

theorem rax_some {v : BitVec 64} {r : Nat} (h : v.toNat = r) (h0 : r ≠ 0) (hz : v = 0#64) : False := by
  subst hz
  simp at h
  omega

theorem t_of_s {s t : BitVec 64} (h : s = t - 40#64) : t = s + 40#64 := by
  rw [h]; bv_omega

variable (V : KView) (K : EnvV → Nat → Bool → KnotH) [XHost]

/-- `kr_x_get` in the knot form at `fuelTop`: the whnf slot's probe `probeW fe e h`. -/
def getC (probeW : EnvV → Bool → Handle → RM (Option Handle)) (ng : Nat) : Contract (KArgs V Handle) :=
  rmC V { regs := getRegs, res := resOH, need := ng } (fun h fe e => probeW fe e h) fuelTop

/-- `kr_x_put` in the knot form at `fuelTop`: the whnf slot's put `putW fe e h v`. -/
def putC (putW : EnvV → Bool → Handle → Handle → RM Unit) (np : Nat) : Contract (KArgs V HV) :=
  rmC V { regs := putRegs, res := fun _ _ _ => True, need := np } (fun p fe e => putW fe e p.h p.v) fuelTop

def rnC (nr f : Nat) : Contract (KArgs V HD) :=
  rmC V { regs := HD.regs, res := resOH, need := nr } (fun x fe e => M3c.reduceNatH (K fe f e) fe x.d x.i) f

/-- `unfold_def` at `fuelTop`: M3c's `unfoldDefinitionH`. -/
def udC (nu : Nat) : Contract (KArgs V Handle) :=
  rmC V { regs := eRegs, res := resOH, need := nu } (fun h fe _ => M3c.unfoldDefinitionH fe h) fuelTop

/-! ## The model's run after the loop head -/

/-! ## The cut table -/

/-- The saved registers and the pad below the return cell (`t` the entry). -/
def FrameCells (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8

theorem frame_rel {ra : Int64} {t : MachineData} {b : BitVec 64} (hb : t.regs.rsp.toBitVec = b + 40#64) :
    FrameCells ra t = FrameS ra t b := by
  have e1 : b + 40#64 - 8#64 = b + 32#64 := by bv_omega
  have e2 : b + 40#64 - 16#64 = b + 24#64 := by bv_omega
  have e3 : b + 40#64 - 24#64 = b + 16#64 := by bv_omega
  have e4 : b + 40#64 - 32#64 = b + 8#64 := by bv_omega
  have e5 : b + 40#64 - 40#64 = b := by bv_omega
  simp only [FrameCells, FrameS, hb, e1, e2, e3, e4, e5]

end ConLecheX86.Prove.F7.Whnf
