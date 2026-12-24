import ConLecheX86.F2.FlushCone.Cap16.PromoteArea
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.F2.FlushCone.Cap16.PromoteRun
import ConLecheX86.Prove.Store.AccGrow
import X86WP.Loop.Tactic
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoTable2
import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.Flush.TiledS2Flush
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.FlushCone.Cap16.PromoteLeafHelpCZ
import ConLecheX86.F2.FlushCone.Cap16.PartCarry

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open X86WP.Loop (Cuts)

namespace ConLecheX86.F2.Prove.Cap16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16

/-! ## The walk's algebra: a counted loop extends the chain on the right -/

/-- **Two chains in a row**: the pins' walk starts in the store the levels' walk left. -/
theorem PromotedList.append {sb : Nat} {src st st1 st2 : Store} {as as' bs bs' : List Handle}
    (h1 : PromotedList sb src st st1 as as') (h2 : PromotedList sb src st1 st2 bs bs') :
    PromotedList sb src st st2 (as ++ bs) (as' ++ bs') := by
  revert h2
  induction h1 with
  | nil => intro h2; simpa using h2
  | cons hw _ ih => intro h2; exact PromotedList.cons hw (ih h2)

namespace FireProof

open ConLecheX86.Prove.F5c (StackFit)

variable [XHost]

def code : Program :=
  ConLecheX86.F2.Prove.Cap16.Code.b_cap_promote_fire ++ ConLecheX86.F2.Prove.Cap16.Code.b_cap_promote_fire__go ++ ConLecheX86.F2.Prove.Cap16.Code.b_cap_promote_fire__lev ++
    ConLecheX86.F2.Prove.Cap16.Code.b_cap_promote_fire__pins ++ ConLecheX86.F2.Prove.Cap16.Code.b_cap_promote_fire__pin ++
    ConLecheX86.F2.Prove.Cap16.Code.b_cap_promote_fire__out

theorem code_eq : code = ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote_fire := rfl

/-- The record with other level words. -/
def withLev (f : Fire) (ws : List (BitVec 32)) : Fire := { f with lev := ws }

/-- The record with other level and pin words. -/
def withLevPins (f : Fire) (ws ps : List (BitVec 32)) : Fire := { f with lev := ws, pins := ps }

inductive Cut (V : Tables2) (x : FireArgs V)
  /-- `cap_promote_fire`: the kind test, nothing pushed yet. -/
  | entry
  /-- `cap_promote_fire__go`: the kind is 1 or 2; still nothing pushed. -/
  | go
  /-- `cap_promote_fire__lev`: the levels loop's head, nothing promoted yet. -/
  | lev
  | pins (st : Store) (img : StoreImg2) (vi : V.Img) (ws : List (BitVec 32))
  /-- `cap_promote_fire__pin`: the pins loop's head; the levels are `ws` and no pin is promoted yet. -/
  | pin (st : Store) (img : StoreImg2) (vi : V.Img) (ws : List (BitVec 32))
  | out (st : Store) (img : StoreImg2) (vi : V.Img) (f' : Fire)

variable {V : Tables2}

def fireTail (a : BitVec 64) (f : Fire) : SepProp :=
  if f.kind.toNat % 256 = 1 then
    ConLecheX86.Prove.Store.pointsToWords32 (a + 8#64) f.lev ∗
      ((a + BitVec.ofNat 64 f.pinOff) ↦₃₂ BitVec.ofNat 32 f.pins.length) ∗
      ConLecheX86.Prove.Store.pointsToWords32 (a + BitVec.ofNat 64 (f.pinOff + 4)) f.pins
  else if f.kind.toNat % 256 = 2 then
    ConLecheX86.Prove.Store.pointsToWords32 (a + 8#64) f.lev
  else SepProp.emp

/-- **The head of a record, whatever its kind**: `FireCells` begins with the kind word and the level count
at every kind (`movzbl (%rdi), %eax` reads the first before the two `jz`s tell the kinds apart). -/
theorem FireCells_head (a : BitVec 64) (f : Fire) :
    FireCells a f = ((a ↦₃₂ f.kind) ∗ ((a + 4#64) ↦₃₂ BitVec.ofNat 32 f.lev.length) ∗
      fireTail a f) := by
  by_cases h1 : f.kind.toNat % 256 = 1
  · rw [FireCells_one h1]; unfold fireTail; rw [if_pos h1]
  · by_cases h2 : f.kind.toNat % 256 = 2
    · rw [FireCells_two h2]; unfold fireTail; rw [if_neg h1, if_pos h2]
    · rw [FireCells_other h1 h2]; unfold fireTail
      rw [if_neg h1, if_neg h2, SepProp.sepConj_emp]

def savedFrame (t : MachineData) (r : BitVec 64) : SepProp :=
  ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      memRegion r 8

def frameRegs (x : FireArgs V) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.regs.r13.toBitVec = BitVec.ofNat 64 (x.fire.kind.toNat % 256) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8

def cutAcc (x : FireArgs V) (t : MachineData) (img : StoreImg2) (vi : V.Img) : Prop :=
  StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img ∧ V.acc t.regs.r14.toBitVec vi ∧
    ScratchAcc t.regs.r15.toBitVec x.img.limit x.sus.old ∧
    WrOK x.a x.fire.span ∧
    StackArea x.lo t.regs.rsp.toBitVec ∧ StackFit x.lo x.lim t.regs.rsp.toBitVec needFire ∧
    (fireC V).args x t.noMem ∧ (x.fire.kind.toNat % 256 = 1 ∨ x.fire.kind.toNat % 256 = 2)

/-- **The model half of the walk's invariant**, shared by both loops: the store and images are sound and have
only grown. -/
def cutModel (x : FireArgs V) (t : MachineData) (st : Store) (img : StoreImg2) (vi : V.Img) : Prop :=
  StoreImgOK2 st img ∧ V.ok st img vi ∧ V.acc t.regs.r14.toBitVec vi ∧ Grow2 x.img img ∧
    LitResOK st x.lr ∧ st.WF2 ∧ ScratchOK x.src img.us x.sus.old ∧
    img.limit = x.img.limit ∧ SrcAgree x.src st x.sb ∧ st.decl = x.st.decl ∧
    (∀ (hh : Handle) (v : NodeN), st.node? hh = some (.n v) → x.st.node? hh = none →
      F2.Prove.Env.nw img.us hh = 0) ∧
    ConLecheX86.F2.Flush.Promote.CacheZero2 st img.us x.st.top ∧
    ConLecheX86.Model.Store.PadsOK2 st img.us

def frameMem (x : FireArgs V) (t : MachineData) (img : StoreImg2) (vi : V.Img) (f' : Fire)
    (R : SepProp) (ra : Int64) (r : BitVec 64) : SepProp :=
  ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ savedFrame t r ∗
    ((x.toCallArgs.cells t.regs.r15.toBitVec t.regs.r14.toBitVec img vi r ∗ FireCells x.a f') ∗ R)

def cuts (x : FireArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V x) where
  lab
    | .entry => "cap_promote_fire"
    | .go => "cap_promote_fire__go"
    | .lev .. => "cap_promote_fire__lev"
    | .pins .. => "cap_promote_fire__pins"
    | .pin .. => "cap_promote_fire__pin"
    | .out .. => "cap_promote_fire__out"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
        Kept t s ∧ (fireC V).args x t.noMem ∧ (fireC V).acc x t.noMem ∧
        X86WP.RdOK s.regs.rsp.toBitVec 8 ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
        s.regs.rdi.toBitVec = x.a
    | .go => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
        Kept t s ∧ (fireC V).args x t.noMem ∧ (fireC V).acc x t.noMem ∧
        X86WP.RdOK s.regs.rsp.toBitVec 8 ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
        s.regs.rdi.toBitVec = x.a ∧
        (x.fire.kind.toNat % 256 = 1 ∨ x.fire.kind.toNat % 256 = 2)
    | .lev => fun s => frameRegs x t s ∧ s.regs.rbx.toBitVec = x.a ∧
        s.regs.rbp.toBitVec = BitVec.ofNat 64 x.fire.lev.length ∧
        s.regs.r12.toBitVec = 0#64 ∧ cutModel x t x.st x.img x.vi ∧ cutAcc x t x.img x.vi
    | .pins st img vi ws => fun s => frameRegs x t s ∧ s.regs.rbx.toBitVec = x.a ∧
        s.regs.rbp.toBitVec = BitVec.ofNat 64 x.fire.lev.length ∧
        ws.length = x.fire.lev.length ∧
        PromotedList x.sb x.src x.st st (x.fire.lev.map (·.toNat)) (ws.map (·.toNat)) ∧
        cutModel x t st img vi ∧ cutAcc x t img vi
    | .pin st img vi ws => fun s => frameRegs x t s ∧
        s.regs.rbx.toBitVec = x.a + BitVec.ofNat 64 (x.fire.pinOff + 4) ∧
        s.regs.rbp.toBitVec = BitVec.ofNat 64 x.fire.pins.length ∧
        s.regs.r12.toBitVec = 0#64 ∧ x.fire.kind.toNat % 256 = 1 ∧
        ws.length = x.fire.lev.length ∧
        PromotedList x.sb x.src x.st st (x.fire.lev.map (·.toNat)) (ws.map (·.toNat)) ∧
        cutModel x t st img vi ∧ cutAcc x t img vi
    | .out st img vi f' => fun s => frameRegs x t s ∧ f'.kind = x.fire.kind ∧
        f'.lev.length = x.fire.lev.length ∧ f'.pins.length = x.fire.pins.length ∧
        PromotedList x.sb x.src x.st st x.fire.hs f'.hs ∧ cutModel x t st img vi ∧
        cutAcc x t img vi
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (((fireC V).pre x s) ∗ R))
    | .go => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (((fireC V).pre x s) ∗ R))
    | .lev => fun s => SepProp.Satisfies (frameMem x t x.img x.vi x.fire R ra s.regs.rsp.toBitVec)
    | .pins _ img vi ws => fun s =>
        SepProp.Satisfies (frameMem x t img vi (withLev x.fire ws) R ra s.regs.rsp.toBitVec)
    | .pin _ img vi ws => fun s =>
        SepProp.Satisfies (frameMem x t img vi (withLev x.fire ws) R ra s.regs.rsp.toBitVec)
    | .out _ img vi f' => fun s => SepProp.Satisfies (frameMem x t img vi f' R ra s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 ^ 64 + 1
    | .go => fun _ => 2 ^ 64
    | .lev => fun _ => 3
    | .pins .. => fun _ => 2
    | .pin .. => fun _ => 1
    | .out .. => fun _ => 0

/-- **Every word of the prologue's frame and the return cell above it may be read.** They lie inside the
stack area the contract's `acc` gives (`StackArea x.lo t.rsp` is `WrOK x.lo (t.rsp + 8 - x.lo)`), and
`StackFit … needFire` puts the frame's floor 64 bytes above `x.lo`, so no offset of the frame reaches below
it. The five pops of the epilogue and the `ret` are the five uses. -/
theorem frameRd {x : FireArgs V} {t s : MachineData}
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64)
    (harea : StackArea x.lo t.regs.rsp.toBitVec)
    (hfit : StackFit x.lo x.lim t.regs.rsp.toBitVec needFire) {j : Nat} (hj : j + 8 ≤ 48) :
    RdOK (s.regs.rsp.toBitVec + BitVec.ofNat 64 j) 8 := by
  have hfloor : x.lo.toNat + needFire ≤ t.regs.rsp.toBitVec.toNat := hfit.2
  simp only [needFire, needKid] at hfloor
  have hrd : RdOK (t.regs.rsp.toBitVec - BitVec.ofNat 64 40) (40 + 8) :=
    (harea.guard (slack := 40) (by lia)).1
  rw [hsp]
  refine hrd.within ?_
  have e : (t.regs.rsp.toBitVec - BitVec.ofNat 64 40 + BitVec.ofNat 64 j
      - (t.regs.rsp.toBitVec - BitVec.ofNat 64 40)) = BitVec.ofNat 64 j := by
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- The top eight bytes of a stack area. -/
theorem areaTop8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat)
      = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 8) h]
  have e : r.toNat - 8 - lo.toNat = (r - 8#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e]

omit [XHost] in
/-- The next eight bytes, below `r - k`. -/
theorem areaNext8 {lo r : BitVec 64} {k k' : Nat} (hk : k + 8 = k') (h : lo.toNat + k' ≤ r.toNat) :
    memRegion lo ((r - BitVec.ofNat 64 k).toNat - lo.toNat)
      = memRegion (r - BitVec.ofNat 64 k') 8
        ∗ memRegion lo ((r - BitVec.ofNat 64 k').toNat - lo.toNat) := by
  subst hk
  have hr := r.isLt
  have e1 : (r - BitVec.ofNat 64 k).toNat = r.toNat - k := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e2 : (r - BitVec.ofNat 64 (k + 8)).toNat = r.toNat - (k + 8) := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 8) (r := r - BitVec.ofNat 64 k) (by rw [e1]; lia)]
  have e3 : r - BitVec.ofNat 64 k - BitVec.ofNat 64 8 = r - BitVec.ofNat 64 (k + 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [e2]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e3, e1, e2, show r.toNat - k - 8 - lo.toNat = r.toNat - (k + 8) - lo.toNat by lia]

omit [XHost] in
/-- **The stack area at the fire frame** (`[r - 40, r)`: four pushes and the alignment word). -/
theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
          memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  rw [areaTop8 (by lia), areaNext8 (k := 8) (k' := 16) rfl (by lia),
    areaNext8 (k := 16) (k' := 24) rfl (by lia), areaNext8 (k := 24) (k' := 32) rfl (by lia),
    areaNext8 (k := 32) (k' := 40) rfl (by lia)]

theorem recRd {a : BitVec 64} {N : Nat} (hwr : WrOK a N) {j n : Nat} (hj : j + n ≤ N)
    (hj64 : j < 2 ^ 64) : RdOK (a + BitVec.ofNat 64 j) n := by
  refine RdOK.within_wr hwr ?_
  rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj64]
  lia

/-- The same for a write (`movl %eax, (%rcx)`, the answer put back into the word it came from). -/
theorem recWr {a : BitVec 64} {N : Nat} (hwr : WrOK a N) {j n : Nat} (hj : j + n ≤ N)
    (hj64 : j < 2 ^ 64) : WrOK (a + BitVec.ofNat 64 j) n := by
  refine hwr.within ?_
  rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj64]
  lia

theorem eight_le_span (f : Fire) : 8 ≤ f.span := by
  unfold Fire.span
  split
  · simp only [Fire.pinOff]; lia
  · split <;> lia

omit [XHost] in
/-- Four words read back into registers and the pad are five owned regions again. -/
theorem fiveRegions {p q u v w : BitVec 64} {a b c d : BitVec 64} :
    ((p ↦₆₄ a) ∗ (q ↦₆₄ b) ∗ (u ↦₆₄ c) ∗ (v ↦₆₄ d) ∗ memRegion w 8)
      ⊢ memRegion p 8 ∗ memRegion q 8 ∗ memRegion u 8 ∗ memRegion v 8 ∗ memRegion w 8 :=
  SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
      (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
        (SepProp.sepConj_mono_left (pointsTo64_memRegion _ _))))

omit [XHost] in
theorem outMem {x : FireArgs V} {img : StoreImg2} {vi : V.Img} {f' : Fire} {R : SepProp}
    {B S ra v13 v12 vbp vbx r : BitVec 64} (hlo : x.lo.toNat + 40 ≤ r.toNat) :
    ((r ↦₆₄ ra) ∗ (((r - 32#64) ↦₆₄ v13) ∗ ((r - 24#64) ↦₆₄ v12) ∗ ((r - 16#64) ↦₆₄ vbp) ∗
        ((r - 8#64) ↦₆₄ vbx) ∗ memRegion (r - 40#64) 8) ∗
        ((x.toCallArgs.cells B S img vi (r - 40#64) ∗ FireCells x.a f') ∗ R))
      ⊢ memRegion r 8 ∗ ((x.toCallArgs.cells B S img vi r ∗ FireCells x.a f') ∗ R) := by
  refine Entails.trans (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono_left fiveRegions)) ?_
  simp only [ConLecheX86.F2.Prove.Cap16.CallArgs.cells]
  rw [frame5 (r := r) hlo]
  xentU

def levFrame (x : FireArgs V) (t : MachineData) (R : SepProp) (ra : Int64) (r : BitVec 64) : SepProp :=
  ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ savedFrame t r ∗
    (((x.a ↦₃₂ x.fire.kind) ∗ ((x.a + 4#64) ↦₃₂ BitVec.ofNat 32 x.fire.lev.length) ∗
        (if x.fire.kind.toNat % 256 = 1 then
          ((x.a + BitVec.ofNat 64 x.fire.pinOff) ↦₃₂ BitVec.ofNat 32 x.fire.pins.length) ∗
            ConLecheX86.Prove.Store.pointsToWords32 (x.a + BitVec.ofNat 64 (x.fire.pinOff + 4))
              x.fire.pins
        else SepProp.emp)) ∗ R)

/-! ## What a counted run hands back -/

omit [XHost] in
/-- **The store stays well formed along a walk.** `runC`'s post does not carry `st'.WF`, but the cut
invariant needs it: every promoted word's `Promoted` has it as its own first field, and a word below the
scratch base leaves the store alone. -/
theorem PromotedList.wf {sb : Nat} {src st st' : Store} {hs hs' : List Handle}
    (hl : PromotedList sb src st st' hs hs') : st.WF2 → st'.WF2 := by
  induction hl with
  | nil => exact id
  | @cons st0 st1 _ h _ _ _ hw _ ih =>
      intro h0
      refine ih ?_
      rcases Nat.lt_or_ge h sb with hlt | hge
      · show st1.WF2
        rw [(hw.1 hlt).2]; exact h0
      · exact (hw.2 hge).wf

omit [XHost] in
theorem PromotedList.keeps {sb : Nat} {src st st' : Store} {hs hs' : List Handle}
    (hl : PromotedList sb src st st' hs hs') : KeepsBelow st st' sb := by
  induction hl with
  | nil => exact fun _ _ _ => rfl
  | cons hw _ ih =>
    intro k hk1 hk2
    rw [ih k hk1 (Nat.lt_of_lt_of_le hk2 (Run.PromotedW.ext hw).top), Run.PromotedW.keeps hw k hk1 hk2]

omit [XHost] in
theorem Fire.mem_hs_of_lev {f : Fire} (hk : f.kind.toNat % 256 = 1 ∨ f.kind.toNat % 256 = 2)
    {w : BitVec 32} (hw : w ∈ f.lev) : w.toNat ∈ f.hs := by
  simp only [Fire.hs]
  rcases hk with hk | hk
  · rw [if_pos hk]
    first
      | exact List.mem_map_of_mem (List.mem_append_left _ hw)
      | exact List.mem_map_of_mem _ (List.mem_append_left _ hw)
      | (simp only [List.mem_map]; exact ⟨w, List.mem_append_left _ hw, rfl⟩)
  · rw [if_neg (by lia), if_pos hk]
    first
      | exact List.mem_map_of_mem hw
      | exact List.mem_map_of_mem _ hw
      | (simp only [List.mem_map]; exact ⟨w, hw, rfl⟩)

omit [XHost] in
theorem Fire.mem_hs_of_pin {f : Fire} (hk : f.kind.toNat % 256 = 1) {w : BitVec 32}
    (hw : w ∈ f.pins) : w.toNat ∈ f.hs := by
  simp only [Fire.hs]
  rw [if_pos hk]
  first
    | exact List.mem_map_of_mem (List.mem_append_right _ hw)
    | exact List.mem_map_of_mem _ (List.mem_append_right _ hw)
    | (simp only [List.mem_map]; exact ⟨w, List.mem_append_right _ hw, rfl⟩)

omit [XHost] in
/-- **Clearing the low bit** (`andq $-2, %rax`, the even-count padding of the level words): the mask is every
bit but the lowest, so the value is rounded down to an even number. Read off the bits, since `omega` has no
`&&&`. -/
theorem land_clear_low {k : Nat} (hk : k < 2 ^ 64) : k &&& (2 ^ 64 - 2) = 2 * (k / 2) := by
  have hmask : (2:Nat) ^ 64 - 2 = (2 ^ 63 - 1) <<< 1 := by
    rw [Nat.shiftLeft_eq]
  have hval : 2 * (k / 2) = (k / 2) <<< 1 := by
    rw [Nat.shiftLeft_eq]; lia
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, hmask, hval, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one]
  cases i with
  | zero => simp
  | succ j =>
    simp only [Nat.succ_sub_one, Nat.testBit_div_two, Nat.one_le_iff_ne_zero,
      Bool.true_and, Nat.add_sub_cancel]
    by_cases hj : j < 63
    · simp [hj]
    · have hb : Nat.testBit k (j + 1) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by lia) (by lia)))
      simp [hj, hb]

omit [XHost] in
/-- **The level words' even-count padding as the text computes it** (`movq %rbp, %rax; addq $1, %rax;
andq $-2, %rax`): `Fire.pinOff`'s own `2 * ((n + 1) / 2)`. -/
theorem pad_even {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 64 n + 1#64) &&& (-2#64) = BitVec.ofNat 64 (2 * ((n + 1) / 2)) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 n + 1#64).toNat = n + 1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  have h2 : (-2#64 : BitVec 64).toNat = 2 ^ 64 - 2 := by
    first | rfl | decide | (simp only [BitVec.toNat_neg, BitVec.toNat_ofNat]; lia)
  rw [BitVec.toNat_and, h1, h2, land_clear_low (by lia), BitVec.toNat_ofNat]
  lia

omit [XHost] in
theorem hs_two {f : Fire} (h2 : f.kind.toNat % 256 = 2) :
    f.hs = f.lev.map (·.toNat) := by
  simp only [Fire.hs]
  rw [if_neg (show ¬(f.kind.toNat % 256 = 1) by lia), if_pos h2]

omit [XHost] in
theorem hs_two_withLev {f : Fire} {ws : List (BitVec 32)} (h2 : f.kind.toNat % 256 = 2) :
    (withLev f ws).hs = ws.map (·.toNat) := by
  simp only [withLev]
  simp only [Fire.hs]
  rw [if_neg (show ¬(f.kind.toNat % 256 = 1) by lia), if_pos h2]

omit [XHost] in
/-- **The kind byte the text reads** (`movzbl (%rdi), %eax`, then `cmpl $1` and `cmpl $2`) against the number
`fireC` speaks of: the low byte of the kind word, as a number. -/
theorem kind_byte {kd : BitVec 32} {v : Nat} (hv : v < 256)
    (h : BitVec.setWidth 32 (BitVec.setWidth 8 kd) = BitVec.ofNat 32 v) : kd.toNat % 256 = v := by
  have h2 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2
  lia

omit [XHost] in
/-- The same test failing: the kind is not that number. -/
theorem kind_byte_ne {kd : BitVec 32} {v : Nat} (hv : v < 256)
    (h : (BitVec.setWidth 32 (BitVec.setWidth 8 kd) == BitVec.ofNat 32 v) = false) :
    ¬(kd.toNat % 256 = v) := by
  intro hc
  rw [beq_eq_false_iff_ne] at h
  refine h (BitVec.eq_of_toNat_eq ?_)
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- **A record of any other kind has no walk at all**: no handle word of it is touched (356-359). -/
theorem hs_other {f : Fire} (h1 : ¬(f.kind.toNat % 256 = 1)) (h2 : ¬(f.kind.toNat % 256 = 2)) :
    f.hs = [] := by
  simp only [Fire.hs]
  rw [if_neg h1, if_neg h2]

omit [XHost] in
/-- The frame's floor as a number, when the stack area reaches that far. -/
theorem sub40 {r : BitVec 64} {lo : Nat} (h : lo + 40 ≤ r.toNat) :
    (r - BitVec.ofNat 64 40).toNat = r.toNat - 40 := by
  have := r.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- The entry's `rsp` is 8 past a 16-byte boundary (the `call` pushed the return address); 40 bytes lower --
four pushes and the alignment word -- it is on one, which is what a `call` inside the frame needs. -/
theorem rsp40 {r : BitVec 64} (h : r.toNat % 16 = 8) :
    (r - BitVec.ofNat 64 40).toNat % 16 = 0 := by
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem satOpen4 {α β γ δ : Type} {φ : α → β → γ → δ → Prop} {C : α → β → γ → δ → SepProp}
    {R : SepProp} {m : Mem 64}
    (hm : m ⊨ (∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) ∗ R) :
    ∃ a b c d, φ a b c d ∧ m ⊨ C a b c d ∗ R := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, holds_sepExists_iff] at hh
  obtain ⟨a, b, c, d, hh⟩ := hh
  rw [sepConj_assoc, pure_sepConj] at hh
  exact ⟨a, b, c, d, hh.1, h, hh.2, hk⟩

def pinFrame (x : FireArgs V) (t : MachineData) (ws : List (BitVec 32)) (R : SepProp) (ra : Int64)
    (r : BitVec 64) : SepProp :=
  ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ savedFrame t r ∗
    (((x.a ↦₃₂ x.fire.kind) ∗ ((x.a + 4#64) ↦₃₂ BitVec.ofNat 32 x.fire.lev.length) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (x.a + 8#64) ws ∗
        ((x.a + BitVec.ofNat 64 x.fire.pinOff) ↦₃₂ BitVec.ofNat 32 x.fire.pins.length)) ∗ R)

theorem r_out {k : Nat} (hk : XInfixAt code k) (x : FireArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) (st : Store) (img : StoreImg2) (vi : V.Img) (f' : Fire) :
    (cuts x R ra t).Region ((fireC V).Outcome 0 x R ra t) (Cut.out st img vi f') := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h13, hal⟩, hkind, hlevlen, hpinslen, hchain, hmodel, hacc⟩ := hpre
  obtain ⟨hsacc, hvacc, hscracc, hwr, harea, hfit, hargs, hk12⟩ := hacc
  obtain ⟨himg, hvok, hvacc', hgrow, hlit, hwf, hscr, hlim, hsrc, hdecl, hfresh, hcz, hpz⟩ :=
    id hmodel
  simp only [frameMem, savedFrame]
  xnorm
  xrun hk
  all_goals (try exact frameRd hsp harea hfit (by lia))
  xend
  refine Or.inl ⟨rfl, ⟨by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hdf, ⟨rfl, rfl, rfl, rfl, h14, h15⟩, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  have hlo40 : x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat := by
    have h := hfit.2
    simp only [needFire, needKid] at h
    lia
  rw [hsp, show t.regs.rsp.toBitVec - 40#64 + 40#64 = t.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 40#64 + 8#64 = t.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 40#64 + 16#64 = t.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 40#64 + 24#64 = t.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 40#64 + 32#64 = t.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
  simp only [fireC, memRegion_zero, SepProp.emp_sepConj, sepExists_sepConj_left,
    sepExists_sepConj_right]
  refine SepProp.Satisfies.mono ?_ hm
  refine Entails.sepExists_right st (Entails.sepExists_right img
    (Entails.sepExists_right vi (Entails.sepExists_right f' ?_)))
  rw [pure_sepConj_of_true ⟨hchain, hkind, hlevlen, hpinslen, himg, hvok, hvacc', hgrow,
    hlit, hscr, hsrc, hdecl, hfresh, hcz, hpz⟩]
  exact outMem hlo40

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem r_go {k : Nat} (hk : XInfixAt code k) (x : FireArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region ((fireC V).Outcome 0 x R ra t) Cut.go := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargs, hacc, hrd, hal, hdi, hk12⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨-, himg, hvok, hwf, hsb, hlit, hscr, hsrc, hlimsb, hhs, hlev32, hpins32,
    hfit, hpz⟩ := id hargs
  obtain ⟨hsacc, hvacc, hwr, harea, hscracc⟩ := id hacc
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  rw [← hsp'] at hfit harea
  have hlo40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by
    have h := hfit.2
    simp only [needFire, needKid] at h
    lia
  obtain ⟨hrdF, hwrF⟩ := harea.guard (slack := 40) (by lia)
  simp only [fireC, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, FireCells_lev12 hk12]
  rw [frame5 (r := s.regs.rsp.toBitVec) hlo40, ← hdi]
  have hrd0 : RdOK s.regs.rdi.toBitVec 1 := by
    rw [hdi]
    refine (RdOK.of_wr hwr).within ?_
    rw [BitVec.sub_self, BitVec.toNat_zero]
    have := eight_le_span x.fire
    lia
  have hrd4 : RdOK (s.regs.rdi.toBitVec + 4#64) 4 := by
    rw [hdi]; exact recRd hwr (j := 4) (n := 4) (by have := eight_le_span x.fire; lia) (by lia)
  xnorm
  xrun hk
  xcut Cut.lev
  · refine ⟨⟨by rw [hsp], hdf, hkept, h14, h15, ?_, hal⟩, hdi, ?_, ?_,
      ⟨himg, hvok, hvacc, Grow2.refl _, hlit, hwf, hscr, rfl, hsrc, rfl,
        fun _ _ h1 h2 => by rw [h2] at h1; simp at h1,
        ConLecheX86.F2.Prove.Cap16.GoLeafArms.cacheZero_refl x.st x.img.us, hpz⟩,
      ⟨hsacc, hvacc, hscracc, hwr, by rw [← hsp']; exact harea, by rw [← hsp']; exact hfit, hargs,
        hk12⟩⟩
    · ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · first | rfl | trivial | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · simp only [frameMem, savedFrame, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, FireCells_lev12 hk12]
    rw [← h13, ← h12, ← hbp, ← hbx, ← h14, ← h15, ← hdi,
      show s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xnormt
    xsep hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem r_lev {k : Nat} (hk : XInfixAt code k)
    (hkid : (kidCallC V).Meets 0 (Kraken.Labels.label! "cap_promote_kid"))
    (x : FireArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region ((fireC V).Outcome 0 x R ra t) Cut.lev := by
  intro s hpre m hm
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h13, hal⟩, hbx, hbp, h12, hmodel, hacc⟩ := hpre
  obtain ⟨himg, hvok, hvacc, hgrow, hlit, hwf, hscr, hlim, hsrc, hdecl, hfresh, hcz, hpz⟩ :=
    hmodel
  obtain ⟨hsacc, hvacc2, hscracc, hwr, harea, hfit, hargs, hk12⟩ := hacc
  obtain ⟨-, -, -, -, hsb, -, hscr0, hsrc0, hlimsb, hlive, hlev32, hpins32, -⟩ := id hargs
  have h40 : x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat := by
    have h := hfit.2; simp only [needFire, needKid] at h; lia
  have hsp40 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; exact sub40 h40
  refine Run.runLev_runs (code_eq ▸ hk) V hkid
    { toCallArgs := x.toCallArgs, a := x.a + 8#64, hs := x.fire.lev }
    (levFrame x t R ra s.regs.rsp.toBitVec) { s with dmem := m } _ ?hout ?hend ?hmem ?hargs ?hacc
    ?hD ?hbp ?h12 hdf ?hal
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsp]; exact rsp40 hal
  case h12 => exact h12
  case hbp => exact hbp
  case hD => rw [hbx]
  case hargs =>
    refine ⟨himg, hvok, hwf, hsb, hlit, hscr, hsrc, hlimsb, ?_, hlev32, ?_, hpz⟩
    · intro w hw hge
      exact hlive w.toNat (Fire.mem_hs_of_lev hk12 hw) hge
    · show StackFit x.lo x.lim s.regs.rsp.toBitVec Run.needIdx
      refine ⟨hfit.1, ?_⟩
      have h2 := hfit.2
      simp only [needFire, needKid] at h2
      simp only [Run.needIdx, needKid, hsp40]
      lia
  case hacc =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img
      rw [h14, h15]; exact hsacc
    · show V.acc s.regs.r14.toBitVec x.vi
      rw [h14]; exact hvacc2
    · show WrOK (x.a + 8#64) (4 * x.fire.lev.length)
      exact recWr hwr (j := 8) (by have := Fire.span_lev12 hk12; lia) (by lia)
    · show StackArea x.lo s.regs.rsp.toBitVec
      rw [hsp]; exact harea.below h40
    · show ScratchAcc s.regs.r15.toBitVec x.img.limit x.sus.old
      rw [h15]; exact hscracc
  case hmem =>
    show SepProp.Satisfies ((x.toCallArgs.cells s.regs.r15.toBitVec s.regs.r14.toBitVec x.img x.vi
      s.regs.rsp.toBitVec ∗ ConLecheX86.Prove.Store.pointsToWords32 (x.a + 8#64) x.fire.lev) ∗
      levFrame x t R ra s.regs.rsp.toBitVec) m
    rw [h14, h15]
    have hm2 : SepProp.Satisfies (frameMem x t x.img x.vi x.fire R ra s.regs.rsp.toBitVec) m := hm
    simp only [frameMem, levFrame, FireCells_lev12 hk12, ConLecheX86.F2.Prove.Cap16.CallArgs.cells] at hm2 ⊢
    xsep hm2
  case hend =>
    intro a' s'' hends hm'
    refine Or.inl ?_
    refine Or.inr ⟨?_, ?_⟩
    · refine ⟨hends.1, ?_, ?_, hends.2.2.2.1, ?_⟩
      · show s''.regs.r14 = t.regs.r14
        rw [hends.2.1]; exact h14
      · show s''.regs.r15 = t.regs.r15
        rw [hends.2.2.1]; exact h15
      · exact ConLecheX86.Prove.Exit.kept_trans hkept hends.2.2.2.2
    · repeat (replace hm' := Run.any_absorb hm')
      exact hm'
  case hout =>
    intro s' hiout _h12 hpost
    obtain ⟨hosp, hobx, hobp, ho13, ho14, ho15, hodf, hokept⟩ := hiout
    simp only [runC] at hpost
    obtain ⟨st', img', vi', ws, hphi, hpost'⟩ := satOpen4 hpost
    obtain ⟨hchain, hok1, hvok1, hva1, hgr1, hlr1, hscr1, hsrc1, hdecl1,
      hfresh1, hcz1, hpz1⟩ := hphi
    have hlen : ws.length = x.fire.lev.length := by
      have h := hchain.length_eq
      simp only [ConLecheX86.F2.Prove.Cap16.RunArgs.ns, List.length_map] at h
      lia
    have hp2 : s'.dmem ⊨ (x.toCallArgs.cells s.regs.r15.toBitVec s.regs.r14.toBitVec img' vi'
        s.regs.rsp.toBitVec ∗ ConLecheX86.Prove.Store.pointsToWords32 (x.a + 8#64) ws) ∗
        levFrame x t R ra s.regs.rsp.toBitVec := hpost'
    rw [h14, h15] at hp2
    refine Runs.done (Or.inr ⟨Cut.pins st' img' vi' ws, rfl, ⟨⟨⟨?_, hodf, ?_, ?_, ?_, ?_, hal⟩, ?_, ?_,
      hlen, hchain, ⟨hok1, hvok1, ?_, ?_, hlr1, ?_, hscr1, ?_, hsrc1, hdecl1, hfresh1, hcz1, hpz1⟩,
      ⟨?_, ?_, hscracc, hwr, harea, hfit, hargs, hk12⟩⟩, ?_⟩,
      by simp only [cuts]; lia⟩)
    · show s'.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64
      rw [hosp]; exact hsp
    · exact ConLecheX86.Prove.Exit.kept_trans hkept hokept
    · show s'.regs.r14 = t.regs.r14
      rw [ho14]; exact h14
    · show s'.regs.r15 = t.regs.r15
      rw [ho15]; exact h15
    · show s'.regs.r13.toBitVec = BitVec.ofNat 64 (x.fire.kind.toNat % 256)
      rw [ho13]; exact h13
    · show s'.regs.rbx.toBitVec = x.a
      rw [hobx]; exact hbx
    · show s'.regs.rbp.toBitVec = BitVec.ofNat 64 x.fire.lev.length
      rw [hobp]; exact hbp
    · show V.acc t.regs.r14.toBitVec vi'
      rw [← h14]; exact hva1
    · exact Run.grow_trans hgrow hgr1
    · exact PromotedList.wf hchain hwf
    · show img'.limit = x.img.limit
      exact (limit_eq himg hok1 (Run.PromotedList.ext hchain)).trans hlim
    · show StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img'
      exact ConLecheX86.Prove.Store.StoreAcc2.of_grow hsacc hgr1
    · show V.acc t.regs.r14.toBitVec vi'
      rw [← h14]; exact hva1
    · show SepProp.Satisfies (frameMem x t img' vi' (withLev x.fire ws) R ra s'.regs.rsp.toBitVec)
        s'.dmem
      rw [hosp]
      have hk12w : (withLev x.fire ws).kind.toNat % 256 = 1 ∨
          (withLev x.fire ws).kind.toNat % 256 = 2 := hk12
      simp only [frameMem, levFrame, FireCells_lev12 hk12w, ConLecheX86.F2.Prove.Cap16.CallArgs.cells] at hp2 ⊢
      simp only [withLev, Fire.pinOff, hlen] at hp2 ⊢
      xsep hp2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem r_pin {k : Nat} (hk : XInfixAt code k)
    (hkid : (kidCallC V).Meets 0 (Kraken.Labels.label! "cap_promote_kid"))
    (x : FireArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (st : Store) (img : StoreImg2) (vi : V.Img) (ws : List (BitVec 32)) :
    (cuts x R ra t).Region ((fireC V).Outcome 0 x R ra t) (Cut.pin st img vi ws) := by
  intro s hpre m hm
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h13, hal⟩, hbx, hbp, h12, hkind, hlen, hchain, hmodel, hacc⟩ := hpre
  obtain ⟨himg, hvok, hvacc, hgrow, hlit, hwf, hscr, hlim, hsrc, hdecl, hfresh, hcz, hpz⟩ :=
    hmodel
  obtain ⟨hsacc, hvacc2, hscracc, hwr, harea, hfit, hargs, hk12⟩ := hacc
  obtain ⟨-, -, -, -, hsb, -, hscr0, hsrc0, hlimsb, hlive, hlev32, hpins32, -⟩ := id hargs
  have h40 : x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat := by
    have h := hfit.2; simp only [needFire, needKid] at h; lia
  have hsp40 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; exact sub40 h40
  have hext : ConLecheX86.Model.Store.Ext x.st st := Run.PromotedList.ext hchain
  have hoff : x.fire.pinOff + 4 < 2 ^ 64 := by simp only [Fire.pinOff]; lia
  refine Run.runPin_runs (code_eq ▸ hk) V hkid
    { toCallArgs := { x.toCallArgs with st := st, img := img, vi := vi },
      a := x.a + BitVec.ofNat 64 (x.fire.pinOff + 4), hs := x.fire.pins }
    (pinFrame x t ws R ra s.regs.rsp.toBitVec) { s with dmem := m } _ ?hout ?hend ?hmem ?hargs ?hacc
    ?hD ?hbp ?h12 hdf ?hal
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsp]; exact rsp40 hal
  case h12 => exact h12
  case hbp => exact hbp
  case hD => rw [hbx]; simp
  case hargs =>
    refine ⟨himg, hvok, hwf, hsb, hlit, hscr, hsrc, by rw [hlim]; exact hlimsb,
      ?_, hpins32, ?_, hpz⟩
    · intro w hw hge
      exact hlive w.toNat (Fire.mem_hs_of_pin hkind hw) hge
    · show StackFit x.lo x.lim s.regs.rsp.toBitVec Run.needIdx
      refine ⟨hfit.1, ?_⟩
      have h2 := hfit.2
      simp only [needFire, needKid] at h2
      simp only [Run.needIdx, needKid, hsp40]
      lia
  case hacc =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img
      rw [h14, h15]; exact hsacc
    · show V.acc s.regs.r14.toBitVec vi
      rw [h14]; exact hvacc2
    · show WrOK (x.a + BitVec.ofNat 64 (x.fire.pinOff + 4)) (4 * x.fire.pins.length)
      exact recWr hwr (j := x.fire.pinOff + 4) (by have := Fire.span_one hkind; lia) hoff
    · show StackArea x.lo s.regs.rsp.toBitVec
      rw [hsp]; exact harea.below h40
    · show ScratchAcc s.regs.r15.toBitVec img.limit x.sus.old
      rw [h15, hlim]; exact hscracc
  case hmem =>
    show SepProp.Satisfies ((({ x.toCallArgs with st := st, img := img, vi := vi } :
        CallArgs V).cells s.regs.r15.toBitVec s.regs.r14.toBitVec img vi
      s.regs.rsp.toBitVec ∗ ConLecheX86.Prove.Store.pointsToWords32
        (x.a + BitVec.ofNat 64 (x.fire.pinOff + 4)) x.fire.pins) ∗
      pinFrame x t ws R ra s.regs.rsp.toBitVec) m
    rw [h14, h15]
    have hm2 : SepProp.Satisfies
        (frameMem x t img vi (withLev x.fire ws) R ra s.regs.rsp.toBitVec) m := hm
    have hk1w : (withLev x.fire ws).kind.toNat % 256 = 1 := hkind
    simp only [frameMem, pinFrame, FireCells_one hk1w, ConLecheX86.F2.Prove.Cap16.CallArgs.cells] at hm2 ⊢
    simp only [withLev, Fire.pinOff, hlen, hlim] at hm2 ⊢
    xsep hm2
  case hend =>
    intro a' s'' hends hm'
    refine Or.inl ?_
    refine Or.inr ⟨?_, ?_⟩
    · refine ⟨hends.1, ?_, ?_, hends.2.2.2.1, ?_⟩
      · show s''.regs.r14 = t.regs.r14
        rw [hends.2.1]; exact h14
      · show s''.regs.r15 = t.regs.r15
        rw [hends.2.2.1]; exact h15
      · exact ConLecheX86.Prove.Exit.kept_trans hkept hends.2.2.2.2
    · repeat (replace hm' := Run.any_absorb hm')
      exact hm'
  case hout =>
    intro s' hiout _h12 hpost
    obtain ⟨hosp, hobx, hobp, ho13, ho14, ho15, hodf, hokept⟩ := hiout
    simp only [runC] at hpost
    obtain ⟨st', img', vi', ps, hphi, hpost'⟩ := satOpen4 hpost
    obtain ⟨hchain2, hok1, hvok1, hva1, hgr1, hlr1, hscr1, hsrc1, hdecl1,
      hfresh1, hcz1, hpz1⟩ := hphi
    have hlen2 : ps.length = x.fire.pins.length := by
      have h := hchain2.length_eq
      simp only [ConLecheX86.F2.Prove.Cap16.RunArgs.ns, List.length_map] at h
      lia
    have hp2 : s'.dmem ⊨ (x.toCallArgs.cells s.regs.r15.toBitVec s.regs.r14.toBitVec img' vi'
        s.regs.rsp.toBitVec ∗ ConLecheX86.Prove.Store.pointsToWords32
          (x.a + BitVec.ofNat 64 (x.fire.pinOff + 4)) ps) ∗
        pinFrame x t ws R ra s.regs.rsp.toBitVec := by
      have h := hpost'
      simp only [ConLecheX86.F2.Prove.Cap16.CallArgs.cells, hlim] at h ⊢
      exact h
    rw [h14, h15] at hp2
    refine Runs.done (Or.inr ⟨Cut.out st' img' vi' (withLevPins x.fire ws ps), rfl,
      ⟨⟨⟨?_, hodf, ?_, ?_, ?_, ?_, hal⟩, rfl, hlen, hlen2, ?_,
        ⟨hok1, hvok1, ?_, ?_, hlr1, ?_, hscr1, ?_, hsrc1, hdecl1.trans hdecl,
          freshTrans himg (Run.PromotedList.ext hchain2) hgr1 hfresh hfresh1,
          ConLecheX86.F2.Prove.Cap16.GoLeafArms.cz_trans hwf.toWF himg hgr1 (PromotedList.wf hchain2 hwf).toWF
            (PromotedList.keeps hchain2) hcz hcz1, hpz1⟩,
        ⟨?_, ?_, hscracc, hwr, harea, hfit, hargs, hk12⟩⟩, ?_⟩,
      by simp only [cuts]; lia⟩)
    · show s'.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64
      rw [hosp]; exact hsp
    · exact ConLecheX86.Prove.Exit.kept_trans hkept hokept
    · show s'.regs.r14 = t.regs.r14
      rw [ho14]; exact h14
    · show s'.regs.r15 = t.regs.r15
      rw [ho15]; exact h15
    · show s'.regs.r13.toBitVec = BitVec.ofNat 64 (x.fire.kind.toNat % 256)
      rw [ho13]; exact h13
    · show PromotedList x.sb x.src x.st st' x.fire.hs (withLevPins x.fire ws ps).hs
      simp only [Fire.hs, withLevPins, if_pos hkind, List.map_append]
      exact PromotedList.append hchain hchain2
    · show V.acc t.regs.r14.toBitVec vi'
      rw [← h14]; exact hva1
    · exact Run.grow_trans hgrow hgr1
    · exact PromotedList.wf hchain2 hwf
    · show img'.limit = x.img.limit
      exact (limit_eq himg hok1 (Run.PromotedList.ext hchain2)).trans hlim
    · show StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img'
      exact ConLecheX86.Prove.Store.StoreAcc2.of_grow hsacc hgr1
    · show V.acc t.regs.r14.toBitVec vi'
      rw [← h14]; exact hva1
    · show SepProp.Satisfies
        (frameMem x t img' vi' (withLevPins x.fire ws ps) R ra s'.regs.rsp.toBitVec) s'.dmem
      rw [hosp]
      have hk1p : (withLevPins x.fire ws ps).kind.toNat % 256 = 1 := hkind
      simp only [frameMem, pinFrame, FireCells_one hk1p, ConLecheX86.F2.Prove.Cap16.CallArgs.cells] at hp2 ⊢
      simp only [withLevPins, Fire.pinOff, hlen, hlen2] at hp2 ⊢
      xsep hp2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem r_pins {k : Nat} (hk : XInfixAt code k)
    (x : FireArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (st : Store) (img : StoreImg2) (vi : V.Img) (ws : List (BitVec 32)) :
    (cuts x R ra t).Region ((fireC V).Outcome 0 x R ra t) (Cut.pins st img vi ws) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h13, hal⟩, hbx, hbp, hlen, hchain, hmodel, hacc⟩ := hpre
  obtain ⟨himg, hvok, hvacc, hgrow, hlit, hwf, hscr, hlim, hsrc, hdecl, hfresh, hcz, hpz⟩ :=
    hmodel
  obtain ⟨hsacc, hvacc2, hscracc, hwr, harea, hfit, hargs, hk12⟩ := hacc
  obtain ⟨-, -, -, -, hsb, -, hscr0, hsrc0, hlimsb, hlive, hlev32, hpins32, -⟩ := id hargs
  have hneg2 : (18446744073709551614#64 : BitVec 64) = -2#64 := by decide
  have haddr : x.a + BitVec.ofNat 64 (withLev x.fire ws).pinOff
      = s.regs.rbx.toBitVec + (s.regs.rbp.toBitVec + 1#64 &&& 18446744073709551614#64) * 4#64 + 8#64 := by
    rw [hneg2]
    simp only [withLev, Fire.pinOff, hlen]
    rw [hbx, hbp, pad_even (by lia)]
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hbx12 : s.regs.rbx.toBitVec + (s.regs.rbp.toBitVec + 1#64 &&& 18446744073709551614#64) * 4#64 + 12#64
      = x.a + BitVec.ofNat 64 (x.fire.pinOff + 4) := by
    rw [hneg2, Fire.pinOff]
    rw [hbx, hbp, pad_even (by lia)]
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hk12w : (withLev x.fire ws).kind.toNat % 256 = 1 ∨
      (withLev x.fire ws).kind.toNat % 256 = 2 := hk12
  simp only [frameMem, savedFrame, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, FireCells_lev12 hk12w]
  rw [haddr]
  xnorm
  xrun hk stops ["cap_promote_fire__out"]
  ·
    have hb : (BitVec.setWidth 32 s.regs.r13.toBitVec == 1#32) = false := by assumption
    have hk2 : x.fire.kind.toNat % 256 = 2 := by
      rcases hk12 with hk1 | hk2
      · rw [h13, hk1] at hb; exact absurd hb (by decide)
      · exact hk2
    xcut (Cut.out st img vi (withLev x.fire ws))
    · refine ⟨⟨hsp, hdf, hkept, h14, h15, h13, hal⟩, rfl, hlen, rfl, ?_,
        ⟨himg, hvok, hvacc, hgrow, hlit, hwf, hscr, hlim, hsrc, hdecl, hfresh, hcz, hpz⟩,
        ⟨hsacc, hvacc2, hscracc, hwr, harea, hfit, hargs, hk12⟩⟩
      show PromotedList x.sb x.src x.st st x.fire.hs (withLev x.fire ws).hs
      rw [hs_two hk2, hs_two_withLev hk2]
      exact hchain
    · simp only [frameMem, savedFrame, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, FireCells_lev12 hk12w]
      rw [haddr]
      xnormt
      xsep hm
  ·
    have ha : BitVec.setWidth 32 s.regs.r13.toBitVec = 1#32 := by assumption
    have hk1 : x.fire.kind.toNat % 256 = 1 := by
      rcases hk12 with hk1 | hk2
      · exact hk1
      · rw [h13, hk2] at ha; exact absurd ha (by decide)
    have hk1w : (withLev x.fire ws).kind.toNat % 256 = 1 := hk1
    rw [if_pos hk1w]
    have hrdp : RdOK (s.regs.rbx.toBitVec +
        (s.regs.rbp.toBitVec + 1#64 &&& 18446744073709551614#64) * 4#64 + 8#64) 4 := by
      rw [← haddr]
      exact recRd hwr (j := (withLev x.fire ws).pinOff)
        (by simp only [withLev, Fire.pinOff, hlen, Fire.span_one hk1]; lia)
        (by simp only [withLev, Fire.pinOff, hlen]; lia)
    xrun hk
    xcut (Cut.pin st img vi ws)
    · refine ⟨⟨hsp, hdf, hkept, h14, h15, h13, hal⟩, ?_, ?_, ?_, hk1, hlen, hchain,
        ⟨himg, hvok, hvacc, hgrow, hlit, hwf, hscr, hlim, hsrc, hdecl, hfresh, hcz, hpz⟩,
        ⟨hsacc, hvacc2, hscracc, hwr, harea, hfit, hargs, hk12⟩⟩
      · exact hbx12
      · show BitVec.setWidth 64 (BitVec.ofNat 32 (withLev x.fire ws).pins.length)
          = BitVec.ofNat 64 x.fire.pins.length
        simp only [withLev]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · first | rfl | trivial
    · simp only [frameMem, savedFrame, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, FireCells_one hk1w]
      rw [haddr]
      xnormt
      xsep hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : FireArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region ((fireC V).Outcome 0 x R ra t) Cut.entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargs, hacc, hrd, hal, hdi⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨-, himg, hvok, hwf, hsb, hlit, hscr, hsrc, hlimsb, hhs, hlev32, hpins32,
    hfit, hpz⟩ := id hargs
  obtain ⟨hsacc, hvacc, hwr, harea, hscracc⟩ := id hacc
  have hrd0 : RdOK s.regs.rdi.toBitVec 1 := by
    rw [hdi]
    refine (RdOK.of_wr hwr).within ?_
    rw [BitVec.sub_self, BitVec.toNat_zero]
    have := eight_le_span x.fire
    lia
  simp only [fireC, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, FireCells_head]
  rw [← hdi]
  xnorm
  xrun hk stops ["cap_promote_fire__go", "cap_promote_fire__go"]
  ·
    xcut Cut.go
    · exact ⟨hsp, hsaved, hdf, hkept, hargs, hacc, hrd, hal, hdi,
        Or.inl (kind_byte (by lia) (by assumption))⟩
    · simp only [fireC, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, FireCells_head]
      rw [← hdi]
      xnormt
      xsep hm
  ·
    xcut Cut.go
    · exact ⟨hsp, hsaved, hdf, hkept, hargs, hacc, hrd, hal, hdi,
        Or.inr (kind_byte (by lia) (by assumption))⟩
    · simp only [fireC, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, FireCells_head]
      rw [← hdi]
      xnormt
      xsep hm
  ·
    have h1 : ¬(x.fire.kind.toNat % 256 = 1) := kind_byte_ne (by lia) (by assumption)
    have h2 : ¬(x.fire.kind.toNat % 256 = 2) := kind_byte_ne (by lia) (by assumption)
    xend
    refine Or.inl ⟨rfl, ⟨by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hdf, ⟨hbx, hbp, h12, h13, h14, h15⟩, ?_⟩, hkept, trivial⟩
    apply sysv_ret_mem (by lia)
    simp only [fireC, FireCells_head, memRegion_zero, SepProp.emp_sepConj,
      sepExists_sepConj_left, sepExists_sepConj_right]
    refine SepProp.Satisfies.mono ?_ hm
    refine Entails.sepExists_right x.st (Entails.sepExists_right x.img
      (Entails.sepExists_right x.vi (Entails.sepExists_right x.fire ?_)))
    rw [pure_sepConj_of_true ⟨by rw [hs_other h1 h2]; exact PromotedList.nil, rfl, rfl, rfl,
      himg, hvok, hvacc, Grow2.refl _, hlit, hscr, hsrc, rfl,
      fun _ _ h1 h2 => by rw [h2] at h1; simp at h1,
      ConLecheX86.F2.Prove.Cap16.GoLeafArms.cacheZero_refl x.st x.img.us, hpz⟩]
    rw [hdi, h14, h15, hsp]
    exact SepProp.sepConj_mono_left (pointsTo64_memRegion _ _)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- **`cap_promote_fire` meets `fireC`**, on every host that holds this code at any placement `k`, for every
table set `V`, every ghost record and store, every caller's frame and every entry state the System V
convention admits. The recursive callee `cap_promote_kid` is a premise through its own contract, which is how the five piece contracts are cut. -/
theorem capPromoteFire_meets_code {k : Nat} (hk : XInfixAt code k)
    (hkid : (kidCallC V).Meets 0 (Kraken.Labels.label! "cap_promote_kid")) :
    (fireC V).Meets 0 (Kraken.Labels.label! "cap_promote_fire") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  simp only [memRegion_zero, SepProp.emp_sepConj] at hmem
  obtain ⟨hal, hdf, -⟩ := hcall
  refine (cuts x R ra t).runs_label (fun c => ?_) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc,
      hstk.ret (by decide), hal, hargs.1⟩ hmem
  match c with
  | .entry => exact r_entry hk x R ra t
  | .go => exact r_go hk x R ra t
  | .lev => exact r_lev hk hkid x R ra t
  | .pins st img vi ws => exact r_pins hk x R ra t st img vi ws
  | .pin st img vi ws => exact r_pin hk hkid x R ra t st img vi ws
  | .out st img vi f' => exact r_out hk x R ra t st img vi f'

theorem capPromoteFire_meets {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote_fire k)
    (hkid : (kidCallC V).Meets 0 (Kraken.Labels.label! "cap_promote_kid")) :
    (fireC V).Meets 0 (Kraken.Labels.label! "cap_promote_fire") :=
  capPromoteFire_meets_code (code_eq ▸ hk) hkid

end FireProof

end ConLecheX86.F2.Prove.Cap16
