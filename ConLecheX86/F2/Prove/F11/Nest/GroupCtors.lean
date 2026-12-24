import ConLecheX86.F2.Prove.F11.Nest.GroupCtorsLemmas
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.Prove.F11.Nest.Code.IbNestGroup
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest.GroupCtorsP
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.Prove.F11.Nest.Code.IbNestGroup (code_ib_nest_group_ctors)

/-! ## Small facts -/

section
variable [XHost]

/-- An existential of the memory assertion, opened. -/
theorem wpS_sat_ex {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {X : α → SepProp} (he : P ⊢ ∃∗ x, X x)
    (h : ∀ x, wpS p Q E s (SepProp.Satisfies (X x))) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, ⟨x, hx⟩, hk⟩ := SepProp.Satisfies.mono he hm
  exact h x m ⟨hh, hx, hk⟩

/-- A pure fact of the memory assertion, taken out. -/
theorem wpS_sat_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ ⌜φ⌝ ∗ P')
    (h : φ → wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- A give-up's memory: the frame `R` beside anything. -/
theorem end_any' {m : Mem 64} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- The room's access facts at a higher top. -/
theorem IbRoomAcc.mono' {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have := rt.isLt; have := rt'.isLt
  rw [BitVec.toNat_sub]; lia

end

theorem callEntry_r14' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem callEntry_rdi' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem callEntry_rdi (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]

/-- The room after an allocation of `n` bytes. -/
theorem roomOK_alloc {b t l : BitVec 64} {n : Nat} (h : IbRoomOK b t l) (hn : n ≤ l.toNat - t.toNat)
    (h8 : n % 8 = 0) : IbRoomOK b (t + BitVec.ofNat 64 n) l ∧ (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
  have hl := l.isLt
  have ht : (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := h.le2
    rw [Nat.mod_eq_of_lt (a := n) (by lia), Nat.mod_eq_of_lt (by lia)]
  refine ⟨⟨?_, ?_, ?_, h.al_lim⟩, ht⟩ <;> rw [ht]
  · have := h.le1; lia
  · have := h.le2; lia
  · have := h.al_top; lia

theorem IGeom.refl' (T : TierI) (x : KImg T.V) : IGeom T x x :=
  ⟨ConLecheX86.F2.Prove.F7.Geom.refl _, T.V.tGeom_refl _, rfl, T.V.keptGeom_refl _, T.V.envG_refl _⟩

theorem IGeom.trans' (T : TierI) {a b c : KImg T.V} (h1 : IGeom T a b) (h2 : IGeom T b c) : IGeom T a c :=
  ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1, T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

/-- The stack area at a frame of nine words below `r`. -/
theorem frame9 {lo r : BitVec 64} (h : lo.toNat + 72 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 72#64) 8 ∗ (memRegion (r - 64#64) 8 ∗
      (memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
        (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
          memRegion lo ((r - 72#64).toNat - lo.toNat))))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 72) h]
  have hs : ∀ (b : BitVec 64) (k n : Nat), n = 8 + k → k + 8 ≤ 2 ^ 64 → memRegion b n = memRegion b 8 ∗
      memRegion (b + BitVec.ofNat 64 8) k := fun b k n hn hk => hn ▸ memRegion_split b 8 k (by lia)
  rw [hs _ 64 72 rfl (by decide), hs _ 56 64 rfl (by decide), hs _ 48 56 rfl (by decide), hs _ 40 48 rfl (by decide),
    hs _ 32 40 rfl (by decide), hs _ 24 32 rfl (by decide), hs _ 16 24 rfl (by decide), hs _ 8 16 rfl (by decide)]
  have e0 : r - BitVec.ofNat 64 72 = r - 72#64 := rfl
  have e1 : r - 72#64 + BitVec.ofNat 64 8 = r - 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 64#64 + BitVec.ofNat 64 8 = r - 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 56#64 + BitVec.ofNat 64 8 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e9 : r.toNat - 72 - lo.toNat = (r - 72#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]
  simp only [sepConj_assoc]

/-- The stack area at the frame of nine words, from the loop's `rsp` `r` (the entry's `r + 72`). -/
theorem frame9s {lo r : BitVec 64} (h : lo.toNat + 72 ≤ (r + 72#64).toNat) :
    memRegion lo ((r + 72#64).toNat - lo.toNat) = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗
      (memRegion (r + 16#64) 8 ∗ (memRegion (r + 24#64) 8 ∗ (memRegion (r + 32#64) 8 ∗ (memRegion (r + 40#64) 8 ∗
        (memRegion (r + 48#64) 8 ∗ (memRegion (r + 56#64) 8 ∗ (memRegion (r + 64#64) 8 ∗
          memRegion lo (r.toNat - lo.toNat))))))))) := by
  rw [frame9 h]
  have e0 : r + 72#64 - 72#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : r + 72#64 - 64#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 72#64 - 56#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 72#64 - 48#64 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r + 72#64 - 40#64 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r + 72#64 - 32#64 = r + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r + 72#64 - 24#64 = r + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r + 72#64 - 16#64 = r + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r + 72#64 - 8#64 = r + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]

syntax "xcallIE " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallIE $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F11.wpS_callIE _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-! ## The cuts -/

variable [XHost] (T : TierI)

/-- The pure part of the GRP record: its entry words. -/
def GrpWs (G : BitVec 64) (grp : List (Handle × Handle)) (ws : List (BitVec 64)) : Prop :=
  ws.length = grp.length ∧
    (∀ i (hi : i < grp.length), (lo32 ws i).toNat = (grp[i]).1 ∧ (hi32 ws i).toNat = (grp[i]).2) ∧
    RdOK G (8 * (grp.length + 1)) ∧ 8 * (grp.length + 1) ≤ 2 ^ 64

structure G where
  σ : RState
  x : KImg T.V
  φ : Nat
  rs : List Rc
  aw : List (BitVec 64)
  ws : List (BitVec 64)
  p0 : BitVec 64

inductive Cut (T : TierI) | entry | scan (g : G T) | copy (g : G T) (i : Nat) | word (g : G T) (i d : Nat)

/-- The chain's base: just above `A` (`8 n` bytes at the entry's room top). -/
abbrev A8 (a : IArgs T GC) : BitVec 64 := a.rt + BitVec.ofNat 64 (8 * a.a.grp.length)

/-- The room's top at the scan's head: the chain's end. -/
abbrev rtop (a : IArgs T GC) (g : G T) : BitVec 64 := ctop (A8 T a) g.rs

/-- The facts the entry hands to every cut. -/
def EntryOK (nd : Nat) (a : IArgs T GC) (t : MachineData) : Prop :=
  t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    a.φ ≤ fuelTop ∧ a.lo.toNat + cStackSlack ≤ a.lim.toNat ∧ a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat ∧
    StackArea a.lo t.regs.rsp.toBitVec ∧ IbRoomAcc a.S a.rt a.rl ∧ IbRoomOK a.rb a.rt a.rl ∧
    a.a.grp.length < 2 ^ 61 ∧ (∀ p ∈ a.a.grp, IsNameN a.σ.store p.1)

/-- The facts of the scan loop head after the records `g.rs`. -/
def ScanRegs (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (a : IArgs T GC) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 ∧
    s.regs.rbp.toBitVec = BitVec.ofNat 64 a.a.grp.length ∧
    s.regs.r12.toBitVec.toNat = g.rs.length ∧ g.rs.length ≤ a.a.grp.length ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧ EntryOK T nd a t ∧
    g.p0.toNat = a.a.nPc ∧
    Done T a.fe a.a.nPc (a.a.grp.map (·.1)) a.σ g.rs.length (csAll g.rs) g.σ ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    (A8 T a).toNat = a.rt.toNat + 8 * a.a.grp.length ∧ ChainOK (ConLecheX86.F2.Prove.F11.Nest.LpsEnv a.a.E) (A8 T a) g.rs ∧
    IbRoomOK a.rb (rtop T a g) a.rl ∧
    g.aw.length = a.a.grp.length ∧ (∀ j (hj : j < g.rs.length), g.aw.getD j 0#64 = (g.rs[j]).c) ∧
    GrpWs a.a.G a.a.grp g.ws ∧
    g.x.env = a.x.env ∧ L.img a.x.env = a.a.E ∧
    ∀ c ∈ csAll g.rs, LiveE g.σ.store c.1.type

/-- The nine frame words at the loop heads (`w24` the word at `24(%rsp)`: free in the scan, `R` after it). -/
def FrameW (ra : Int64) (t s : MachineData) (a : IArgs T GC) (tot : BitVec 64) (p0 : BitVec 64)
    (w24 : SepProp) : SepProp :=
  ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec + 32#64) 8 ∗
    w24 ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ a.rt) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ tot) ∗
    (s.regs.rsp.toBitVec ↦₆₄ p0)

/-- The memory of the scan loop head. -/
def scanMem (a : IArgs T GC) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) : SepProp :=
  FrameW T ra t s a (BitVec.ofNat 64 (csAll g.rs).length) g.p0 (memRegion (s.regs.rsp.toBitVec + 24#64) 8) ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb (rtop T a g) a.rl ∗
    (a.a.G ↦₆₄ᵣ BitVec.ofNat 64 a.a.grp.length) ∗ (s.regs.rbx.toBitVec ↦₆₄ᵣ* g.ws) ∗ (a.rt ↦₆₄* g.aw) ∗
    Chain (A8 T a) g.rs ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

abbrev rsz (g : G T) : Nat := 8 + 24 * (csAll g.rs).length

/-- The facts the copy and word loop heads share (the scan done: `g.rs` all the records, `R` at the chain's end). -/
def CopyBase (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (a : IArgs T GC) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 ∧
    s.regs.rbp.toBitVec = BitVec.ofNat 64 a.a.grp.length ∧ g.rs.length = a.a.grp.length ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧ EntryOK T nd a t ∧
    Done T a.fe a.a.nPc (a.a.grp.map (·.1)) a.σ g.rs.length (csAll g.rs) g.σ ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    (A8 T a).toNat = a.rt.toNat + 8 * a.a.grp.length ∧ ChainOK (ConLecheX86.F2.Prove.F11.Nest.LpsEnv a.a.E) (A8 T a) g.rs ∧
    IbRoomOK a.rb (rtop T a g + BitVec.ofNat 64 (rsz T g)) a.rl ∧
    (rtop T a g + BitVec.ofNat 64 (rsz T g)).toNat = (rtop T a g).toNat + rsz T g ∧
    g.aw.length = a.a.grp.length ∧ (∀ j (hj : j < g.rs.length), g.aw.getD j 0#64 = (g.rs[j]).c) ∧
    GrpWs a.a.G a.a.grp g.ws ∧ g.x.env = a.x.env ∧ L.img a.x.env = a.a.E ∧
    ∀ c ∈ csAll g.rs, LiveE g.σ.store c.1.type

/-- The facts of the copy loop head after `i` records. -/
def CopyRegs (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (a : IArgs T GC) (t s : MachineData) (g : G T) (i : Nat) : Prop :=
  CopyBase T L nd a t s g ∧ s.regs.r12.toBitVec.toNat = i ∧ i ≤ a.a.grp.length ∧
    s.regs.rdi.toBitVec = rtop T a g + BitVec.ofNat 64 (8 + 8 * (cwAll (g.rs.take i)).length)

def WordRegs (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (a : IArgs T GC) (t s : MachineData) (g : G T) (i d : Nat) : Prop :=
  CopyBase T L nd a t s g ∧ s.regs.r12.toBitVec.toNat = i ∧ i < a.a.grp.length ∧ d ≤ (rcAt g.rs i).cw.length ∧
    s.regs.r13.toBitVec.toNat = (rcAt g.rs i).cw.length - d ∧
    s.regs.rsi.toBitVec = (rcAt g.rs i).c + BitVec.ofNat 64 (8 + 8 * d) ∧
    s.regs.rdi.toBitVec = rtop T a g + BitVec.ofNat 64 (8 + 8 * ((cwAll (g.rs.take i)).length + d))

/-- The memory both copy heads share: the frame (`R` at `24(%rsp)`), the state, the room above `R`, the GRP, `A`,
the records before `i`, the stack area. -/
def copyFix (a : IArgs T GC) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) (i : Nat) : SepProp :=
  FrameW T ra t s a (BitVec.ofNat 64 (csAll g.rs).length) g.p0
      ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ rtop T a g) ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗
    IbRoom a.S a.rb (rtop T a g + BitVec.ofNat 64 (rsz T g)) a.rl ∗
    (a.a.G ↦₆₄ᵣ BitVec.ofNat 64 a.a.grp.length) ∗ ((a.a.G + 8#64) ↦₆₄ᵣ* g.ws) ∗ (a.rt ↦₆₄* g.aw) ∗
    Chain (A8 T a) (g.rs.take i) ∗ (rtop T a g ↦₆₄ BitVec.ofNat 64 (csAll g.rs).length) ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

/-- The memory of the copy loop head after `i` records. -/
def copyMem (a : IArgs T GC) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) (i : Nat) : SepProp :=
  copyFix T a R ra t s g i ∗ Chain (ctop (A8 T a) (g.rs.take i)) (g.rs.drop i) ∗
    ((rtop T a g + 8#64) ↦₆₄* cwAll (g.rs.take i)) ∗
    memRegion s.regs.rdi.toBitVec (24 * (csAll g.rs).length - 8 * (cwAll (g.rs.take i)).length)

def wordMem (a : IArgs T GC) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) (i d : Nat) : SepProp :=
  copyFix T a R ra t s g i ∗
    memRegion (ctop (A8 T a) (g.rs.take i)) ((rcAt g.rs i).c.toNat - (ctop (A8 T a) (g.rs.take i)).toNat) ∗
    ((rcAt g.rs i).c ↦₆₄ BitVec.ofNat 64 (rcAt g.rs i).cs.length) ∗
    (((rcAt g.rs i).c + 8#64) ↦₆₄* (rcAt g.rs i).cw.take d) ∗ (s.regs.rsi.toBitVec ↦₆₄* (rcAt g.rs i).cw.drop d) ∗
    memRegion ((rcAt g.rs i).c + BitVec.ofNat 64 (8 + 8 * (rcAt g.rs i).cw.length))
      ((rcAt g.rs i).r1.toNat - ((rcAt g.rs i).c.toNat + 8 + 8 * (rcAt g.rs i).cw.length)) ∗
    Chain (rcAt g.rs i).r1 (g.rs.drop (i + 1)) ∗
    ((rtop T a g + 8#64) ↦₆₄* (cwAll (g.rs.take i) ++ (rcAt g.rs i).cw.take d)) ∗
    memRegion s.regs.rdi.toBitVec (24 * (csAll g.rs).length - 8 * ((cwAll (g.rs.take i)).length + d))

def cuts (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (a : IArgs T GC) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut T) where
  lab | .entry => "ib_nest_group_ctors" | .scan _ => "ib_nest_group_ctors__scan"
      | .copy .. => "ib_nest_group_ctors__copy" | .word .. => "ib_nest_group_ctors__word"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (groupCtorsC T L nd).args a s ∧ (groupCtorsC T L nd).acc a s
    | .scan g => fun s => ScanRegs T L nd a t s g ∧ s.regs.rbx.toBitVec = a.a.G + 8#64
    | .copy g i => fun s => CopyRegs T L nd a t s g i
    | .word g i d => fun s => WordRegs T L nd a t s g i d
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((groupCtorsC T L nd).pre a t.noMem ∗ R))
    | .scan g => fun s => SepProp.Satisfies (scanMem T a R ra t s g)
    | .copy g i => fun s => SepProp.Satisfies (copyMem T a R ra t s g i)
    | .word g i d => fun s => SepProp.Satisfies (wordMem T a R ra t s g i d)
  meas
    | .entry => fun _ => 2 ^ 64
    | .scan g => fun _ => 2 ^ 63 + (a.a.grp.length - g.rs.length)
    | .copy g i => fun _ => 2 * ((cwAll g.rs).length - (cwAll (g.rs.take i)).length) +
        2 * (a.a.grp.length - i) + 1
    | .word g i d => fun _ => 2 * ((cwAll g.rs).length - ((cwAll (g.rs.take i)).length + d)) +
        2 * (a.a.grp.length - i)

theorem r_entry {k : Nat} (hk : XInfixAt code_ib_nest_group_ctors k) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T GC) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T L 160 a R ra t).Region ((groupCtorsC T L 160).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hn32, hnames⟩, hrep, hφ, hlim, hneed, hroom⟩, hE⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + 160 ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h72 : a.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) h72
  refine wpS_sat_ex (by
    conv =>
      lhs
      simp only [groupCtorsC, ConLecheX86.F2.Prove.F11.Nest.gcSig, GrpRO]
      delta ibEC ibC MachineData.noMem
      dsimp only
      simp only [sepExists_sepConj, sepConj_sepExists]
    exact entails_refl _) (fun ws => ?_)
  refine wpS_sat_pure (by
    conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _) (fun hws => ?_)
  rw [← hsp, frame9 h72]
  rw [← hsi]
  have hG : RdOK s.regs.rsi.toBitVec (8 * (a.a.grp.length + 1)) := hsi ▸ hws.2.2.1
  xrun hk
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hn8 : (BitVec.ofNat 64 a.a.grp.length * 8#64).toNat = 8 * a.a.grp.length := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  have hr8 : round8 (8 * a.a.grp.length) = 8 * a.a.grp.length := by unfold round8; lia
  have hr72 : (s.regs.rsp.toBitVec - 72#64).toNat = s.regs.rsp.toBitVec.toNat - 72 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hlo' : s.regs.rsp.toBitVec - 72#64 - BitVec.ofNat 64 ((s.regs.rsp.toBitVec - 72#64).toNat - a.lo.toNat) =
      a.lo := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hr72]; lia
  xcallRe hal0 with (⟨a.rb, a.rt, a.rl⟩ : AllocArgs)
  case room => exact (s.regs.rsp.toBitVec - 72#64).toNat - a.lo.toNat
  case hroom => rw [hr72]; lia
  case hD => lia
  case hmem =>
    simp only [Reg64s.get64, ibAllocC, callEntry_r14']
    rw [hlo', h14]
    xent
  case hal => show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0; rw [hr72]; lia
  case hdf => exact hdf
  case hargs => exact hroom
  case hacc => show IbRoomAcc _ _ _; rw [callEntry_r14', h14]; exact hra
  case hstk =>
    have := (harea.below (n := 80) (by lia)).guard (slack := 0) (by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    simp only [Reg64s.get64]
    rwa [show s.regs.rsp.toBitVec - 72#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 80 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
    · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
    · exact end_any' hm' (by xent)
  case hret =>
    intro s' hres
    obtain ⟨hrax, -⟩ := hres
    have hrax' : s'.regs.rax.toBitVec = a.rt := hrax
    refine wpS_sat_pure (by
      conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hal1 => ?_)
    simp only [Reg64s.get64, F7.callEntry_r14, callEntry_rdi, callEntry_r14', callEntry_rdi', hn8, hr8] at hal1 ⊢
    rw [hlo', h14]
    rw [region_words_eq a.rt _ (by lia)]
    refine wpS_sat_ex (by
      conv => lhs; simp only [sepExists_sepConj, sepConj_sepExists]
      exact entails_refl _) (fun aw => ?_)
    refine wpS_sat_pure (by
      conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun haw => ?_)
    xrun hk
    obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    obtain ⟨hroom8, ht8⟩ := roomOK_alloc hroom hal1.1 (by lia)
    xcut (.scan ⟨a.σ, a.x, a.φ, [], aw, ws, s.regs.rdi.toBitVec⟩)
    · refine ⟨⟨?_, rfl, rfl, Nat.zero_le _, h14', h15', ?_, hkept, ⟨by rw [← h14']; exact h14,
        by rw [← h15']; exact h15, by rw [← hsp]; exact hal, hφ, hlim, by rw [← hsp]; exact hneed',
        by rw [← hsp]; exact harea, hra, hroom, hn32, hnames⟩, hdi, Done.zero _ _ _ _ _, hrep, IGeom.refl' T _, hka,
        ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl, ?_, trivial, ?_, haw, fun j hj => absurd hj (Nat.not_lt_zero _),
        hws, rfl, hE, fun c hc => by simp [csAll] at hc⟩, ?_⟩
      · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
      · first | rfl | exact hdf
      · exact ht8
      · exact hroom8
      · rw [hsi]
    · simp only [scanMem, FrameW, rtop, A8, ctop, Chain, csAll, List.map_nil, List.flatten_nil, List.length_nil,
        sepConj_emp, emp_sepConj]
      rw [hrax', hbx, hbp, h12, h13, hsi] at hm
      rw [hsi]
      xnormt
      xsep hm
    · show 2 ^ 63 + (a.a.grp.length - 0) < 2 ^ 64
      lia

set_option maxHeartbeats 4000000 in
theorem r_scan {k : Nat} (hk : XInfixAt code_ib_nest_group_ctors k) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)
    (hnc : (nestContainerC T L 80).Meets 0 (Kraken.Labels.label! "ib_nest_container"))
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T GC) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T L 160 a R ra t).Region ((groupCtorsC T L 160).Outcome 0 a R ra t) (.scan g) := by
  xenter hk
  obtain ⟨⟨htsp, hbp, h12, hi, h14, h15, hdf, hkept, hent, hp0, hdone, hrep, hgeo, hka, hext, hφ, hext_pk, hA8, hchain,
    hroom, haw, hawc, hws, henv, hE, hlv⟩, hbx⟩ := hpre
  obtain ⟨hS, hB, hal, hφt, hlim, hneed, harea, hra, hroom0, hn32, hnames⟩ := id hent
  simp only [scanMem, FrameW]
  have hs72 : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    have := harea.2.1
    lia
  have hts : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) (by lia)
  rw [hts] at hsr hsw
  have hGb : RdOK s.regs.rbx.toBitVec (8 * a.a.grp.length) := by
    rw [hbx]; exact hws.2.2.1.sub 8 _ (by lia)
  have hle := chain_le hchain
  have hA8' : a.rt.toNat + 8 * a.a.grp.length ≤ (rtop T a g).toNat := by
    have := hle; simp only [rtop] at this ⊢; lia
  have hrl := hroom.le2
  have hwr : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hra.2.2.2
  have hcs := chain_size hchain
  have hcwl := cwAll_length hchain
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hrsp_sub : (s.regs.rsp.toBitVec - BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - a.lo.toNat)) = a.lo := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := harea.1; lia
  xstep 3
  focus xrun hk
  rotate_left 1
  case ht.h.h.h.h =>
    rename_i hge _ _
    have hn : g.rs.length = a.a.grp.length := by
      have : ¬ s.regs.r12.toBitVec.toNat < s.regs.rbp.toBitVec.toNat := by
        simpa [BitVec.ult] using hge
      rw [hbp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)] at this
      lia
    have hm0 : 8 + 24 * (csAll g.rs).length < 2 ^ 64 := by
      rcases Nat.eq_zero_or_pos g.rs.length with h0 | h0
      · have : g.rs = [] := List.eq_nil_of_length_eq_zero h0
        rw [this]; simp [csAll]
      · have := (rtop T a g).isLt; simp only [rtop] at this hcs; lia
    have hrdi : ((BitVec.ofNat 64 (csAll g.rs).length + BitVec.ofNat 64 (csAll g.rs).length * 2#64) <<< 3 +
        8#64).toNat = 8 + 24 * (csAll g.rs).length := by
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      lia
    have hr8 : round8 (8 + 24 * (csAll g.rs).length) = 8 + 24 * (csAll g.rs).length := by unfold round8; lia
    xcallRe hal0 with (⟨a.rb, rtop T a g, a.rl⟩ : AllocArgs)
    case room => exact s.regs.rsp.toBitVec.toNat - a.lo.toNat
    case hroom => show 8 + 0 ≤ s.regs.rsp.toBitVec.toNat - a.lo.toNat; lia
    case hD => lia
    case hmem =>
      simp only [Reg64s.get64, ibAllocC, callEntry_r14']
      rw [hrsp_sub, h14, hS]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => exact hdf
    case hargs => exact hroom
    case hacc =>
      show IbRoomAcc _ _ _; rw [callEntry_r14', h14, hS]
      exact IbRoomAcc.mono' hra (Nat.le_trans (Nat.le_add_right _ _) hA8') hrl
    case hstk =>
      have := (harea.below (n := 80) (by lia)).guard (slack := 0) (by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
      simp only [Reg64s.get64]
      rwa [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 80 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    case hend =>
      intro ra' a' s' hg hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact end_any' hm' (by xent)
    case hret =>
      intro s' hres
      obtain ⟨hrax, -⟩ := hres
      have hrax' : s'.regs.rax.toBitVec = rtop T a g := hrax
      refine wpS_sat_pure (by
        conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
        exact entails_refl _) (fun hal1 => ?_)
      simp only [Reg64s.get64, callEntry_r14', callEntry_rdi', hrdi, hr8] at hal1 ⊢
      rw [hrsp_sub, h14, hS]
      have hRt := hrax'
      rw [memRegion_split (rtop T a g) 8 (24 * (csAll g.rs).length) (by lia)]
      have hwR : WrOK s'.regs.rax.toBitVec (8 + 24 * (csAll g.rs).length) := by
        rw [hrax']
        refine hwr.within ?_
        have := hal1.1
        rw [BitVec.toNat_sub]; simp only [rtop] at hA8' this ⊢; lia
      rw [← hrax']
      xrun hk
      obtain ⟨hroomR, htR⟩ := roomOK_alloc hroom hal1.1 (by lia)
      xcut (.copy g 0)
      · refine ⟨⟨htsp, hbp, hn, rfl, h15, ?_, hkept, hent, hdone, hrep, hgeo, hka, hext, hφ, hext_pk, hA8, hchain, hroomR, htR,
          haw, hawc, hws, henv, hE, hlv⟩, rfl, Nat.zero_le _, ?_⟩
        · first | rfl | exact hdf
        · rw [hrax']; simp [cwAll]
      · simp only [copyMem, copyFix, FrameW, List.take_zero, List.drop_zero, Chain, ctop, cwAll, List.map_nil,
          List.flatten_nil, List.length_nil, pointsToWords64_nil, Nat.mul_zero, Nat.sub_zero, emp_sepConj]
        rw [hrax', hbx] at hm
        rw [hrax']
        xnormt
        xsep hm
      · have := (rtop T a g).isLt
        simp only [rtop, List.take_zero, cwAll, List.map_nil, List.flatten_nil, List.length_nil] at this hcs ⊢
        lia
  case h.hf =>
    rename_i hlt
    have hi' : g.rs.length < a.a.grp.length := by
      have : s.regs.r12.toBitVec.toNat < s.regs.rbp.toBitVec.toNat := by simpa [BitVec.ult] using hlt
      rw [hbp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)] at this
      lia
    have hi8 : s.regs.r12.toBitVec.toNat < a.a.grp.length := by lia
    have hwsl : g.ws.length = a.a.grp.length := hws.1
    xrun hk
    have hC : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.ws.getD s.regs.r12.toBitVec.toNat 0#64))).toNat =
        (a.a.grp[g.rs.length]'hi').1 := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), h12]
      exact (hws.2.1 _ hi').1
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 80) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at this
    xcallIE hnc with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, rtop T a g, a.rl,
        ⟨(a.a.grp[g.rs.length]'hi').1, a.a.E⟩⟩ : IArgs T NC) (frame := F1)
    case hmem =>
      delta IAt ctnSig
      dsimp only
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨?_, IsNameN.ext hext (hnames _ (List.getElem_mem hi'))⟩
      exact hC
    case hxargs => exact (congrArg L.img henv).trans hE
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + 80 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hroom => exact hroom
    case hacc => exact hka
    case hracc => exact IbRoomAcc.mono' hra (Nat.le_trans (Nat.le_add_right _ _) hA8') hrl
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact end_any' hm' (by xent)
    case hret =>
      intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hx1
      rcases v with _ | ⟨nPc2, ctors⟩
      ·
        delta IAt ctnSig
        dsimp only
        simp only [ConLecheX86.F2.Prove.F11.Nest.NC.out]
        xstep 4
        all_goals bv_pruneK
        xend
        exact ConLecheX86.F2.Prove.F11.ibEC.out_end T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept
          (end_any' hm (by xent))
      ·
        obtain ⟨hraxn, hn2⟩ := id hres1
        delta IAt ctnSig
        dsimp only
        simp only [ConLecheX86.F2.Prove.F11.Nest.NC.out, ConLecheX86.F2.Prove.F11.Nest.CtsOut]
        refine wpS_sat_ex (by
          conv => lhs; simp only [sepExists_sepConj, sepConj_sepExists]
          exact entails_refl _) (fun cw => ?_)
        refine wpS_sat_pure (by
          conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
          exact entails_refl _) (fun hcw => ?_)
        obtain ⟨hrep2, hlps2, hc1, hc2⟩ := hcw
        have hraxn' : s1.regs.rax.toBitVec.toNat = nPc2 := hraxn
        have hc1' : (rtop T a g).toNat ≤ s1.regs.rdx.toBitVec.toNat := hc1
        have hc2' : s1.regs.rdx.toBitVec.toNat + 8 + 8 * cw.length ≤ rt1.toNat := hc2
        clear hraxn hc1 hc2
        have hne1 : s1.regs.rax.toBitVec ≠ 18446744073709551615#64 := by
          intro h; rw [h] at hraxn'; simp at hraxn'; lia
        dsimp only at hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hx1 hrep1
        have hrl1 : rt1.toNat ≤ a.rl.toNat := hroom1.le2
        have hrd : RdOK s1.regs.rdx.toBitVec 8 := RdOK.within_wr hwr (by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; lia)]; lia)
        rw [pointsToWords64_cons]
        xrun hk
        ·
          xend
          exact ConLecheX86.F2.Prove.F11.ibEC.out_end T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept
            (end_any' hm (by xent))
        all_goals
          rename_i hb
          have hok : (nPc2 == a.a.nPc || ctors.length == 0) = true := by
            first
              | (have e : nPc2 = a.a.nPc := by rw [← hraxn', hb, hp0]
                 simp [e])
              | (have e1 := congrArg BitVec.toNat hb
                 have e2 := hrep2.1
                 have e3 := rt1.isLt
                 simp only [BitVec.toNat_ofNat] at e1
                 have e : ctors.length = 0 := by lia
                 simp [e])
          have hM1' : @nestContainer RState T.I a.fe ((a.a.grp.map (·.1))[g.rs.length]'(by simpa using hi')) g.σ =
              .ok (some (nPc2, ctors), σ1) := by rw [List.getElem_map]; exact hM1
          have htot : BitVec.ofNat 64 ctors.length + BitVec.ofNat 64 (csAll g.rs).length =
              BitVec.ofNat 64 ((csAll g.rs).length + ctors.length) := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          xcut (.scan ⟨σ1, x1, φ1, g.rs ++ [⟨s1.regs.rdx.toBitVec, ctors, cw, rt1⟩],
            g.aw.set g.rs.length s1.regs.rdx.toBitVec, g.ws, g.p0⟩)
          · refine ⟨⟨htsp, hbp, ?_, ?_, h14, h15, ?_, hkept, hent, hp0, ?_, hrep1, IGeom.trans' T hgeo hgeo1, hka1,
              ⟨fun h e he => hext1.nodes h e (hext.nodes h e he), Nat.le_trans hext.top hext1.top,
                hext1.cap.trans hext.cap, hext1.ctx.trans hext.ctx⟩, Nat.le_trans hφ1 hφ,
              ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk, hA8,
              chainOK_append hchain ⟨hrep2, hlps2, hc1', hc2'⟩, ?_, ?_,
              ?_, hws, hx1.trans henv, hE, ?_⟩, hbx⟩
            · show (s.regs.r12.toBitVec + 1#64).toNat = (g.rs ++ [_]).length
              rw [BitVec.toNat_add, h12, List.length_append, List.length_singleton]
              simp only [BitVec.toNat_ofNat]; lia
            · simp only [List.length_append, List.length_singleton]; lia
            · first | rfl | exact hdf
            · show Done T a.fe a.a.nPc _ a.σ (g.rs ++ [_]).length (csAll (g.rs ++ [_])) σ1
              rw [csAll_append, List.length_append, List.length_singleton]
              exact Done.step (by simpa using hi') hdone hM1' hok
            · show IbRoomOK a.rb (ctop (A8 T a) (g.rs ++ [_])) a.rl
              rw [ctop_append]; exact hroom1
            · simp [haw]
            · intro j hj
              simp only [List.length_append, List.length_singleton] at hj
              rcases Nat.lt_or_ge j g.rs.length with hj' | hj'
              · rw [List.getElem_append_left hj', ← hawc j hj']
                simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Nat.ne_of_gt hj')]
              · have hj2 : j = g.rs.length := by lia
                subst hj2
                simp [List.getD_eq_getElem?_getD, haw, hi']
            ·
              intro c hc
              rw [csAll_append] at hc
              rcases List.mem_append.mp hc with h | h
              · exact ConLecheX86.Prove.F7.LiveE.ext hext1 (hlv c h)
              · exact hn2.2.2.1 c h
          · simp only [scanMem, FrameW, rtop, csAll_append, List.length_append, chain_append, ctop_append, RcCells,
              pointsToWords64_cons]
            simp only [rtop] at hm
            rw [h12, htot] at hm
            xnormt
            xsep hm
          · simp only [List.length_append, List.length_singleton]; lia

/-- The frame's nine words and the stack below them: the stack area of the entry again. -/
theorem frame_back {lo r : BitVec 64} (h : lo.toNat + 72 ≤ (r + 72#64).toNat)
    (w0 w8 w16 w24 b4 b3 b2 b1 : BitVec 64) :
    ((r ↦₆₄ w0) ∗ ((r + 8#64) ↦₆₄ w8) ∗ ((r + 16#64) ↦₆₄ w16) ∗ ((r + 24#64) ↦₆₄ w24) ∗ memRegion (r + 32#64) 8 ∗
      ((r + 40#64) ↦₆₄ b4) ∗ ((r + 48#64) ↦₆₄ b3) ∗ ((r + 56#64) ↦₆₄ b2) ∗ ((r + 64#64) ↦₆₄ b1) ∗
      memRegion lo (r.toNat - lo.toNat)) ⊢ memRegion lo ((r + 72#64).toNat - lo.toNat) := by
  rw [frame9s h]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))))))

set_option maxHeartbeats 4000000 in
theorem r_copy {k : Nat} (hk : XInfixAt code_ib_nest_group_ctors k) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)
    (a : IArgs T GC) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (i : Nat) :
    (cuts T L 160 a R ra t).Region ((groupCtorsC T L 160).Outcome 0 a R ra t) (.copy g i) := by
  xenter hk
  obtain ⟨⟨htsp, hbp, hn, h14, h15, hdf, hkept, hent, hdone, hrep, hgeo, hka, hext, hφ, hext_pk, hA8, hchain, hroomR, htR,
    haw, hawc, hws, henv, hE, hlv⟩, h12, hi, hrdi⟩ := hpre
  obtain ⟨hS, hB, hal, hφt, hlim, hneed, harea, hra, hroom0, hn32, hnames⟩ := id hent
  simp only [copyMem, copyFix, FrameW]
  have hs72 : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    have := harea.2.1
    lia
  have hts : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) (by lia)
  rw [hts] at hsr hsw
  have hle := chain_le hchain
  have hA8' : a.rt.toNat + 8 * a.a.grp.length ≤ (rtop T a g).toNat := by
    have := hle; simp only [rtop] at this ⊢; lia
  have hrl := hroomR.le2
  have hwr : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hra.2.2.2
  have hcs := chain_size hchain
  have hcwl := cwAll_length hchain
  rcases Nat.lt_or_ge i a.a.grp.length with hin | hin
  ·
    have hin' : i < g.rs.length := by lia
    have hok := rcOK_at hchain hin'
    have hr1 := r1_le_ctop hchain hin'
    have hci : g.aw.getD s.regs.r12.toBitVec.toNat 0#64 = (rcAt g.rs i).c := by
      rw [h12, hawc i hin', rcAt_eq hin']
    have hrc : RdOK (rcAt g.rs i).c 8 := RdOK.within_wr hwr (by
      have := hok.2.1; have := hok.2.2; have := chain_le (chainOK_take hchain i)
      simp only [rtop] at hA8' hrl
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; lia)]
      have := (rtop T a g).isLt
      simp only [rtop] at htR hrl
      lia)
    rw [drop_rcAt hin']
    simp only [Chain, RcCells, pointsToWords64_cons]
    xstep 5
    focus xrun hk
    rotate_left 1
    · rw [hci]
      xrun hk
      have hcwi : (rcAt g.rs i).cw.length = 3 * (rcAt g.rs i).cs.length := hok.1.1
      have hcb := hok.2.2
      have hr1b := (rcAt g.rs i).r1.isLt
      xcut (.word g i 0)
      · refine ⟨⟨htsp, hbp, hn, h14, h15, ?_, hkept, hent, hdone, hrep, hgeo, hka, hext, hφ, hext_pk, hA8, hchain, hroomR,
          htR, haw, hawc, hws, henv, hE, hlv⟩, h12, hin, Nat.zero_le _, ?_, ?_, ?_⟩
        · first | rfl | exact hdf
        · simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.sub_zero]
          lia
        · simp
        · simpa using hrdi
      · simp only [wordMem, copyFix, FrameW, List.take_zero, List.drop_zero, pointsToWords64_nil, List.append_nil,
          Nat.add_zero, emp_sepConj]
        xnormt
        xsep hm
      · lia
    · rename_i hb
      exfalso
      have h1 : ¬ s.regs.r12.toBitVec.toNat < s.regs.rbp.toBitVec.toNat := by simpa [BitVec.ult] using hb
      rw [hbp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)] at h1
      lia
  ·
    have hin' : i = a.a.grp.length := by lia
    subst hin'
    xstep 4
    focus xrun hk
    rotate_left 1
    · rename_i hb
      exfalso
      have h1 : s.regs.r12.toBitVec.toNat < s.regs.rbp.toBitVec.toNat := by simpa [BitVec.ult] using hb
      rw [hbp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)] at h1
      lia
    · xend
      have hd' : Done T a.fe a.a.nPc (a.a.grp.map (·.1)) a.σ (a.a.grp.map (·.1)).length (csAll g.rs) g.σ := by
        rw [List.length_map, ← hn]; exact hdone
      have htk : g.rs.take a.a.grp.length = g.rs := List.take_of_length_le (by lia)
      have hdr : g.rs.drop a.a.grp.length = [] := List.drop_of_length_le (by lia)
      have hA8b := (A8 T a).isLt
      refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T (csAll g.rs) g.σ g.x g.φ (rtop T a g + BitVec.ofNat 64 (rsz T g)) ?_ ?_
        ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ⟨Done.last hd', ?_, hrep, hgeo, hka, hext, hφ, hext_pk, ?_, hroomR⟩ henv ?_
      · show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
        rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · first | rfl | exact hdf
      ·
        refine ⟨?_, hlv⟩
        show 24 * (csAll g.rs).length + 8 < 2 ^ 64
        have hrl := hroomR.le2
        have hl := a.rl.isLt
        rw [htR] at hrl
        simp only [rsz] at hrl
        lia
      · rw [htR]; simp only [rtop] at hA8' ⊢; lia
      · simp only [ConLecheX86.F2.Prove.F11.Nest.gcSig]
        rw [htsp]
        have hfr := frame_back (lo := a.lo) (r := s.regs.rsp.toBitVec) (by rw [← htsp]; lia) g.p0
          (BitVec.ofNat 64 (csAll g.rs).length) a.rt (rtop T a g) t.regs.r13.toBitVec t.regs.r12.toBitVec
          t.regs.rbp.toBitVec t.regs.rbx.toBitVec
        have hco := ctsOut_intro (lo := a.rt) (Rt := rtop T a g) (rt' := rtop T a g + BitVec.ofNat 64 (rsz T g))
          (aw := g.aw) hchain (by rw [haw]; exact hA8) (by rw [haw]; lia) rfl (by
            rw [htR]; simp only [rsz]; lia)
        refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ ra.toBitVec)
          (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
            (sepConj_mono (grpRO_intro hws) (sepConj_mono hco hfr))))))) ?_
        rw [htk, hdr] at hm
        simp only [Chain, memRegion_zero, sepConj_emp, emp_sepConj,
          show 24 * (csAll g.rs).length - 8 * (cwAll g.rs).length = 0 by lia] at hm
        xsep hm

/-- An access inside `A`'s room span (a write fact from `a` of `N` bytes, the place by its number). -/
theorem acc_w [XHost] {a x : BitVec 64} {N n k : Nat} (hw : WrOK a N) (hx : x.toNat = k) (h1 : a.toNat ≤ k)
    (h2 : k + n ≤ a.toNat + N) : WrOK x n :=
  hw.within (by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; lia)]; lia)

theorem toNat_addN {c : BitVec 64} {m : Nat} (h : c.toNat + m < 2 ^ 64) :
    (c + BitVec.ofNat 64 m).toNat = c.toNat + m := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia : m < 2 ^ 64)]; exact Nat.mod_eq_of_lt h

theorem bv_add8 {x : BitVec 64} {p q : Nat} (h : q = p + 8) : x + BitVec.ofNat 64 p + 8#64 = x + BitVec.ofNat 64 q := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia

theorem bv_8add {x : BitVec 64} (k : Nat) : x + 8#64 + BitVec.ofNat 64 (8 * k) = x + BitVec.ofNat 64 (8 + 8 * k) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia

set_option maxHeartbeats 4000000 in
theorem r_word {k : Nat} (hk : XInfixAt code_ib_nest_group_ctors k) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)
    (a : IArgs T GC) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (i d : Nat) :
    (cuts T L 160 a R ra t).Region ((groupCtorsC T L 160).Outcome 0 a R ra t) (.word g i d) := by
  xenter hk
  obtain ⟨⟨htsp, hbp, hn, h14, h15, hdf, hkept, hent, hdone, hrep, hgeo, hka, hext, hφ, hext_pk, hA8, hchain, hroomR, htR,
    haw, hawc, hws, henv, hE, hlv⟩, h12, hi, hd, h13, hrsi, hrdi⟩ := hpre
  obtain ⟨hS, hB, hal, hφt, hlim, hneed, harea, hra, hroom0, hn32, hnames⟩ := id hent
  simp only [wordMem, copyFix, FrameW]
  have hs72 : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    have := harea.2.1
    lia
  have hts : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) (by lia)
  rw [hts] at hsr hsw
  have hin' : i < g.rs.length := by lia
  have hok := rcOK_at hchain hin'
  have hr1 := r1_le_ctop hchain hin'
  have hrtE : rtop T a g = ctop (A8 T a) g.rs := rfl
  rw [← hrtE] at hr1
  have hlt := chain_le (chainOK_take hchain i)
  have hle := chain_le hchain
  rw [← hrtE] at hle
  have hrl := hroomR.le2
  have hwr : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hra.2.2.2
  have hcwl := cwAll_length hchain
  have hXl := cwAll_take_le g.rs hin'
  have hcwi : (rcAt g.rs i).cw.length = 3 * (rcAt g.rs i).cs.length := hok.1.1
  have hcb := hok.2.2
  have hcl := hok.2.1
  have hr1b := (rcAt g.rs i).r1.isLt
  have hRb := (rtop T a g + BitVec.ofNat 64 (rsz T g)).isLt
  have hrszE : rsz T g = 8 + 24 * (csAll g.rs).length := rfl
  rw [hrszE] at htR hRb hrl
  rcases Nat.lt_or_ge d (rcAt g.rs i).cw.length with hdl | hdl
  ·
    have hrsiN : s.regs.rsi.toBitVec.toNat = (rcAt g.rs i).c.toNat + (8 + 8 * d) := by
      rw [hrsi, toNat_addN (by lia)]
    have hrdiN : s.regs.rdi.toBitVec.toNat =
        (rtop T a g).toNat + (8 + 8 * ((cwAll (g.rs.take i)).length + d)) := by
      rw [hrdi, toNat_addN (by lia)]
    have hrsr : RdOK s.regs.rsi.toBitVec 8 := RdOK.of_wr (acc_w hwr hrsiN (by lia) (by lia))
    have hrdw : WrOK s.regs.rdi.toBitVec 8 := acc_w hwr hrdiN (by lia) (by lia)
    rw [List.drop_eq_getElem_cons hdl, pointsToWords64_cons]
    rw [show 24 * (csAll g.rs).length - 8 * ((cwAll (g.rs.take i)).length + d) =
        8 + (24 * (csAll g.rs).length - 8 * ((cwAll (g.rs.take i)).length + d) - 8) by lia,
      memRegion_split _ 8 _ (by lia)]
    xrun hk
    · xcut (.word g i (d + 1))
      · refine ⟨⟨htsp, hbp, hn, h14, h15, ?_, hkept, hent, hdone, hrep, hgeo, hka, hext, hφ, hext_pk, hA8, hchain, hroomR,
          ?_, haw, hawc, hws, henv, hE, hlv⟩, h12, hi, hdl, ?_, ?_, ?_⟩
        · first | rfl | exact hdf
        · rw [hrszE]; exact htR
        · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h13]; lia
        · show s.regs.rsi.toBitVec + 8#64 = _
          rw [hrsi]; exact bv_add8 (by lia)
        · show s.regs.rdi.toBitVec + 8#64 = _
          rw [hrdi]; exact bv_add8 (by lia)
      · simp only [wordMem, copyFix, FrameW]
        have e1 : (rcAt g.rs i).c + 8#64 + BitVec.ofNat 64 (8 * (List.take d (rcAt g.rs i).cw).length) =
            s.regs.rsi.toBitVec := by
          rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hdl), bv_8add, hrsi]
        have e2 : rtop T a g + 8#64 + BitVec.ofNat 64
            (8 * (cwAll (List.take i g.rs) ++ List.take d (rcAt g.rs i).cw).length) = s.regs.rdi.toBitVec := by
          rw [List.length_append, List.length_take, Nat.min_eq_left (Nat.le_of_lt hdl), bv_8add, hrdi]
        rw [List.take_succ_eq_append_getElem hdl, ← List.append_assoc,
          ConLecheX86.WordArrays.pointsToWords64_append ((rcAt g.rs i).c + 8#64) (List.take d (rcAt g.rs i).cw),
          ConLecheX86.WordArrays.pointsToWords64_append (rtop T a g + 8#64) (cwAll (List.take i g.rs) ++ List.take d (rcAt g.rs i).cw),
          e1, e2, show 24 * (csAll g.rs).length - 8 * ((cwAll (List.take i g.rs)).length + (d + 1)) =
            24 * (csAll g.rs).length - 8 * ((cwAll (List.take i g.rs)).length + d) - 8 by lia]
        simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
        xnormt
        xsep hm
      · lia
    · rename_i hb
      exfalso
      have e := congrArg BitVec.toNat hb
      rw [h13] at e
      simp at e
      lia
  ·
    have hdl' : d = (rcAt g.rs i).cw.length := by lia
    subst hdl'
    xstep 3
    focus xrun hk
    rotate_left 1
    · rename_i hb
      exfalso
      have e : s.regs.r13.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [h13]; simp)
      simp [e] at hb
    · xcut (.copy g (i + 1))
      · refine ⟨⟨htsp, hbp, hn, h14, h15, ?_, hkept, hent, hdone, hrep, hgeo, hka, hext, hφ, hext_pk, hA8, hchain, hroomR,
          ?_, haw, hawc, hws, henv, hE, hlv⟩, ?_, by lia, ?_⟩
        · first | rfl | exact hdf
        · rw [hrszE]; exact htR
        · show (s.regs.r12.toBitVec + 1#64).toNat = i + 1
          rw [BitVec.toNat_add, h12]; simp only [BitVec.toNat_ofNat]; lia
        · show s.regs.rdi.toBitVec = _
          rw [cwAll_take_succ hin', List.length_append]; exact hrdi
      · simp only [copyMem, copyFix, FrameW]
        rw [chain_take_succ (A8 T a) hin', ctop_take_succ _ hin', cwAll_take_succ hin']
        simp only [RcCells, pointsToWords64_cons, List.length_append]
        simp only [List.take_length, List.drop_length, pointsToWords64_nil] at hm
        xnormt
        xsep hm
      · rw [cwAll_take_succ hin', List.length_append]; lia

/-- `ib_nest_group_ctors` meets `groupCtorsC T 160` at every placement of its own code. -/
theorem gc_meets_code {k : Nat} (hk : XInfixAt code_ib_nest_group_ctors k) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)
    (hnc : (nestContainerC T L 80).Meets 0 (Kraken.Labels.label! "ib_nest_container"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) :
    (groupCtorsC T L 160).Meets 0 (Kraken.Labels.label! "ib_nest_group_ctors") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal', hdf, _⟩ := hcall
  exact (cuts T L 160 x R ra t).runs_label
    (fun | .entry => r_entry T hk L hal x R ra t
         | .scan g => r_scan T hk L hnc hal x R ra t g
         | .copy g i => r_copy T hk L x R ra t g i
         | .word g i d => r_word T hk L x R ra t g i d)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal', hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.Nest.GroupCtorsP

namespace ConLecheX86.F2.Prove.F11.Nest.Proof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Proof

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest

variable [XHost]

end ConLecheX86.F2.Prove.F11.Nest.Proof
