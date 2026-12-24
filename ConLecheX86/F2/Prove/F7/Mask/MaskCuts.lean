import ConLecheX86.F2.Prove.F7.Mask.MaskModel
import ConLecheX86.F2.Prove.F7.Mask.MaskCode
import ConLecheX86.F2.Prove.F7.Mask.WalkC
import ConLecheX86.F2.Prove.F7.ProjFieldCuts
import ConLecheX86.F2.Prove.F7.StkView

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link ConLecheX86.Link.Head
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC

namespace ConLecheX86.F2.Prove.F7.MaskTop
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.Mask (YBelow walkM walkC walkNeed WA RowOK maskC)

/-- The state behind the walk, or before the return. -/
structure G (V : KView) where
  σ : RState
  xi : KImg V
  φ : Nat
  ws : List (BitVec 64)

inductive Cut (V : KView) where
  | entry
  | makeN
  | makeY (ws : List (BitVec 64))
  | none
  | keep (g : G V) (b : Bool) (w : MW)
  | wait (g : G V) (w : MW)
  | out (g : G V) (y : Nat)

variable [XHost] {W : KView} (hs : W.Stk)

/-- The area's place: the top of the explicit stack. -/
abbrev areaAt (x : KArgs (KView.withEnv W) Handle) : BitVec 64 := (hs.stk x.x).top

/-- What holds of the call throughout. -/
structure Stat (nk m : Nat) (x : KArgs (KView.withEnv W) Handle) (t : MachineData) : Prop where
  h14 : t.regs.r14.toBitVec = x.S
  h15 : t.regs.r15.toBitVec = x.B
  live : LiveE x.σ.store x.a
  rep : KRep (KView.withEnv W) x.fe x.x x.σ
  top : x.φ ≤ fuelTop
  slack : x.lo.toNat + cStackSlack ≤ x.lim.toNat
  need : x.lo.toNat + nk ≤ t.regs.rsp.toBitVec.toNat
  acc : KAcc (KView.withEnv W) x.S x.B x.x
  area : StackArea x.lo t.regs.rsp.toBitVec
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  m1 : 1 ≤ m
  m16 : m ≤ 16

/-- The call's state but for scratch registers and the flags. -/
def Pre0 (m : Nat) (x : KArgs (KView.withEnv W) Handle) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧
  s.regs.rdi.toBitVec.toNat = x.a ∧ s.regs.rsi.toBitVec.toNat = m

/-- The explicit stack has room for the area. -/
def Room (x : KArgs (KView.withEnv W) Handle) : Prop := (areaAt hs x).toNat + 16384 ≤ (hs.stk x.x).lim.toNat

/-- The table's place for the call. -/
def cellAt (m : Nat) (x : KArgs (KView.withEnv W) Handle) : BitVec 64 := maskAt x.S + BitVec.ofNat 64 (8 * maskIx x.a m)

/-- What stands in the frame. -/
def PreF (x : KArgs (KView.withEnv W) Handle) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15

/-- What the walk leaves. -/
structure Walked (m : Nat) (x : KArgs (KView.withEnv W) Handle) (g : G (KView.withEnv W)) (b : Bool) (w : MW) : Prop where
  miss : ¬ Hit x.σ x.a m
  closed : x.σ.store.lbr x.a = 0
  room : Room hs x
  run : maskWalkHF2 x.fe x.a m (roomed x.σ (x.σ.hm.room - maskArea)) = .ok ((b, w), g.σ)
  row : b = true → RowOK m w.row
  rep : KRep (KView.withEnv W) x.fe g.xi g.σ
  geom : KGeom (KView.withEnv W) (hs.setTop x.x (areaAt hs x + 16384#64)) g.xi
  ext : x.σ.store.Ext g.σ.store
  fuel : g.φ ≤ x.φ
  pads : KPadsKept x.σ.store g.σ.store x.x.img g.xi.img
  len : g.ws.length = 2048

/-- The registers that the walk keeps. -/
def KeptR (m : Nat) (x : KArgs (KView.withEnv W) Handle) (s : MachineData) : Prop :=
  s.regs.rbp.toBitVec = areaAt hs x ∧ s.regs.rbx.toBitVec.toNat = x.a ∧ s.regs.r12.toBitVec = BitVec.ofNat 64 (m * 2 ^ 27) ∧ s.regs.r13.toBitVec = cellAt m x

/-- What is answered. -/
structure Done (m : Nat) (x : KArgs (KView.withEnv W) Handle) (g : G (KView.withEnv W)) (y : Nat) : Prop where
  run : projMaskHF2 x.fe x.a m x.σ = .ok (y, g.σ)
  lt : y < 2 ^ 32
  below : YBelow y m
  rep : KRep (KView.withEnv W) x.fe g.xi g.σ
  geom : KGeom (KView.withEnv W) x.x g.xi
  ext : x.σ.store.Ext g.σ.store
  fuel : g.φ ≤ x.φ
  pads : KPadsKept x.σ.store g.σ.store x.x.img g.xi.img

/-- The memory at the call. -/
def Mem0 (x : KArgs (KView.withEnv W) Handle) (R : SepProp) (ra : Int64) (b : BitVec 64) : SepProp :=
  (b ↦₆₄ ra.toBitVec) ∗ ((KCells (KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)

/-- The memory at the call with the area's words apart. -/
def MemY (x : KArgs (KView.withEnv W) Handle) (R : SepProp) (ra : Int64) (ws : List (BitVec 64)) (b : BitVec 64) : SepProp :=
  (b ↦₆₄ ra.toBitVec) ∗ ((hs.kRest x.S x.B x.x ∗ ((x.S + 680#64) ↦₆₄ areaAt hs x) ∗ ((x.S + 688#64) ↦₆₄ (hs.stk x.x).lim) ∗ (areaAt hs x ↦₆₄* ws) ∗
    memRegion (areaAt hs x + 16384#64) ((hs.stk x.x).lim.toNat - (areaAt hs x + 16384#64).toNat)) ∗ KnotWords x.S x.lim x.φ x.e ∗
      memRegion x.lo (b.toNat - x.lo.toNat) ∗ R)

/-- The memory in the frame at `b`; `A` is the area, or nothing once it is given back. -/
def MemF (x : KArgs (KView.withEnv W) Handle) (R : SepProp) (ra : Int64) (t : MachineData) (g : G (KView.withEnv W)) (A : SepProp) (b : BitVec 64) : SepProp :=
  (((b + 40#64) ↦₆₄ ra.toBitVec) ∗ ((b + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((b + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion b 8) ∗
    ((KCells (KView.withEnv W) x.S x.B g.xi ∗ KnotWords x.S x.lim g.φ x.e ∗ memRegion x.lo (b.toNat - x.lo.toNat)) ∗ A ∗ R)

/-- The cut table of `proj_mask`. -/
noncomputable def cuts (m : Nat) (x : KArgs (KView.withEnv W) Handle) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut (KView.withEnv W)) where
  lab
    | .entry => "proj_mask"
    | .makeN | .makeY _ => "proj_mask__make"
    | .none => "proj_mask__none"
    | .keep .. => "proj_mask__keep"
    | .wait .. => "proj_mask__wait"
    | .out .. => "proj_mask__out"
  pre
    | .entry => fun s => Pre0 m x t s
    | .makeN => fun s => Pre0 m x t s ∧ ¬ Hit x.σ x.a m ∧ ¬ Room hs x
    | .makeY ws => fun s => Pre0 m x t s ∧ ¬ Hit x.σ x.a m ∧ Room hs x ∧ ws.length = 2048 ∧ s.regs.r9.toBitVec = cellAt m x
    | .none => fun s => Pre0 m x t s ∧ projMaskHF2 x.fe x.a m x.σ = .ok (maskNone, x.σ)
    | .keep g b w => fun s => PreF x t s ∧ KeptR hs m x s ∧ Walked hs m x g b w ∧ (!b && w.wait) = false ∧
        s.regs.rcx.toBitVec = BitVec.ofNat 64 (if b then rowW w.row else maskNone)
    | .wait g w => fun s => PreF x t s ∧ KeptR hs m x s ∧ Walked hs m x g false w ∧ w.wait = true ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 maskNone
    | .out g y => fun s => PreF x t s ∧ Done m x g y ∧ s.regs.rax.toBitVec.toNat = y
  mem
    | .entry | .makeN | .none => fun s => Satisfies (Mem0 x R ra s.regs.rsp.toBitVec)
    | .makeY ws => fun s => Satisfies (MemY hs x R ra ws s.regs.rsp.toBitVec)
    | .keep g _ _ | .wait g _ => fun s => Satisfies (MemF x R ra t g (areaAt hs x ↦₆₄* g.ws) s.regs.rsp.toBitVec)
    | .out g _ => fun s => Satisfies (MemF x R ra t g emp s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 5
    | .makeN | .makeY _ => fun _ => 4
    | .keep .. | .wait .. => fun _ => 3
    | .out .. => fun _ => 2
    | .none => fun _ => 1

/-! ## The frame and the area -/

omit [XHost] in
/-- The frame's parts cut from the stack area below `r`. -/
theorem frame40 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 40#64) 8 ∗ memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  open ConLecheX86.F2.Prove.F7.ProjField in
  rw [below (lo := lo) (r := r) (c := r) 0 8 (d := r - 8#64) (by simp) rfl (by omega), below (lo := lo) (r := r) (c := r - 8#64) 8 8 (d := r - 16#64) rfl rfl (by omega),
    below (lo := lo) (r := r) (c := r - 16#64) 16 8 (d := r - 24#64) rfl rfl (by omega), below (lo := lo) (r := r) (c := r - 24#64) 24 8 (d := r - 32#64) rfl rfl (by omega),
    below (lo := lo) (r := r) (c := r - 32#64) 32 8 (d := r - 40#64) rfl rfl (by omega)]

/-- **Where there is room, the area's words stand apart.** -/
theorem mem_open {x : KArgs (KView.withEnv W) Handle} {R : SepProp} {ra : Int64} {b : BitVec 64} {mm : DataMem} (hr : Room hs x) (h : mm ⊨ Mem0 x R ra b) :
    ∃ ws : List (BitVec 64), ws.length = 2048 ∧ (mm ⊨ MemY hs x R ra ws b) := by
  have h1 : mm ⊨ memRegion (areaAt hs x) (8 * 2048) ∗ ((b ↦₆₄ ra.toBitVec) ∗ ((hs.kRest x.S x.B x.x ∗ ((x.S + 680#64) ↦₆₄ areaAt hs x) ∗ ((x.S + 688#64) ↦₆₄ (hs.stk x.x).lim) ∗
      memRegion (areaAt hs x + 16384#64) ((hs.stk x.x).lim.toNat - (areaAt hs x + 16384#64).toNat)) ∗ KnotWords x.S x.lim x.φ x.e ∗
        memRegion x.lo (b.toNat - x.lo.toNat) ∗ R)) := by
    refine Satisfies.mono ?_ h
    unfold Mem0
    rw [hs.kcells_open (n := 16384) hr]
    show _ ⊢ memRegion (areaAt hs x) 16384 ∗ _
    xent
  have h2 := Satisfies.mono (sepConj_mono_left (ConLecheX86.F2.Prove.F7.ProjField.region_words 2048 (areaAt hs x) (by decide))) h1
  simp only [sepExists_sepConj_left] at h2
  obtain ⟨hh, ⟨ws, g2⟩, g1⟩ := h2
  dsimp only at g2
  rw [sepConj_assoc, pure_sepConj] at g2
  refine ⟨ws, g2.1, Satisfies.mono ?_ (⟨hh, g2.2, g1⟩ : mm ⊨ _)⟩
  unfold MemY
  xent

/-- **The top put back**: the image, what it stands for, what the call has kept, and the explicit stack behind the walk. -/
theorem lowered {m : Nat} {x : KArgs (KView.withEnv W) Handle} {g : G (KView.withEnv W)} {b : Bool} {w : MW} (hrep0 : KRep (KView.withEnv W) x.fe x.x x.σ)
    (h : Walked hs m x g b w) :
    KRep (KView.withEnv W) x.fe (hs.setTop g.xi (areaAt hs x)) (roomed g.σ (g.σ.hm.room + maskArea)) ∧ KGeom (KView.withEnv W) x.x (hs.setTop g.xi (areaAt hs x)) ∧
      hs.stk g.xi = { hs.stk x.x with top := areaAt hs x + 16384#64 } := by
  obtain ⟨hg, hst⟩ := hs.kgeom_setTop h.geom
  have hroom := h.room
  have hl := (hs.stk x.x).lim.isLt
  have hA : (areaAt hs x + 16384#64).toNat = (areaAt hs x).toNat + 16384 := by
    unfold Room at hroom
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hr1 := hs.krep_room h.rep
  have hr2 := hs.krep_setTop (areaAt hs x) h.rep
  refine ⟨?_, hg, hst⟩
  have e : g.σ.hm.room + maskArea = (hs.stk g.xi).lim.toNat - (areaAt hs x).toNat := by
    rw [hr1, hst]
    show (hs.stk x.x).lim.toNat - (areaAt hs x + 16384#64).toNat + 16384 = (hs.stk x.x).lim.toNat - (areaAt hs x).toNat
    unfold Room at hroom
    omega
  unfold roomed
  rw [e]
  exact hr2

end ConLecheX86.F2.Prove.F7.MaskTop
