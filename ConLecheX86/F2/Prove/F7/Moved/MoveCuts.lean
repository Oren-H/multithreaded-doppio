import ConLecheX86.F2.Prove.F7.Moved.Walk
import ConLecheX86.F2.Prove.F7.Moved.MoveM
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCallF
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (LiveE KSig KnotWords)

namespace ConLecheX86.F2.Prove.F7.Moved
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

variable [XHost] {W : KView} {hs : W.Stk} (hc : W.CtxR hs)

/-- The single words of the image with other ones for the question. -/
def mqw (w : HmWords) (p : BitVec 32) (g c : BitVec 64) : HmWords := { w with mqPlace := p, mqGate := g, mqCred := c }

/-- The cells that `mq_move` does not touch. -/
def restM (S B : BitVec 64) (x : KImg (KView.withEnv W)) : SepProp :=
  ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗ HotCellsApp2 S x.img.tapp ∗ HotCellsLam2 S x.img.tlam ∗ HotCellsPi2 S x.img.tpi ∗
    W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ hc.rest S B x.kept ∗
    ((S + 3748#64) ↦₃₂ (0#32 : BitVec 32)) ∗ ((S + 3760#64) ↦₆₄ (hs.sws x).deepOpen) ∗ ((S + 3768#64) ↦₆₄ (hs.sws x).deepSeen) ∗ ((S + 3848#64) ↦₆₄ (hs.sws x).headOn) ∗
    ((S + 3752#64) ↦₆₄ (hs.sws x).sumOff)

/-- **The knot's cells at the image `x` with the question's words `p`, `g`, `c`.** -/
def cellsM (S B : BitVec 64) (x : KImg (KView.withEnv W)) (p : BitVec 32) (g c : BitVec 64) : SepProp :=
  (X86WP.Heap.pointsToWords32 B x.img.us) ∗ ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗
    ((S + 3672#64) ↦₆₄ hc.top x.kept) ∗ X86WP.Heap.pointsToWords32 (S + 277872640#64) (hc.ws x.kept) ∗ ((S + 3744#64) ↦₃₂ p) ∗ ((S + 3824#64) ↦₆₄ g) ∗
    ((S + 3832#64) ↦₆₄ c) ∗ restM hc S B x

theorem mcells (S B : BitVec 64) (x : KImg (KView.withEnv W)) (p : BitVec 32) (g c : BitVec 64) :
    KCells (KView.withEnv W) S B (hs.setSws x (mqw (hs.sws x) p g c)) = cellsM hc S B x p g c := by
  rw [hs.kcells_setSws]
  unfold KView.Stk.kRestSw cellsM restM StoreCells2 ConLecheX86.Hand.Kept.HmW.cells mqw
  rw [show hs.restSw S B x.kept = _ from hc.cells S B x.kept]
  ac_rfl

theorem mcells0 (S B : BitVec 64) (x : KImg (KView.withEnv W)) :
    KCells (KView.withEnv W) S B x = cellsM hc S B x (hs.sws x).mqPlace (hs.sws x).mqGate (hs.sws x).mqCred := by
  rw [hs.kcells_sw]
  unfold KView.Stk.kRestSw cellsM restM StoreCells2 ConLecheX86.Hand.Kept.HmW.cells
  rw [show hs.restSw S B x.kept = _ from hc.cells S B x.kept]
  ac_rfl

/-- The cuts: the words `p`, `g`, `c` are the ones in the cells. -/
inductive MCut (W : KView) where
  | entry
  | look (n : Nat)
  | ended (n l : Nat)
  | left (n l : Nat)
  | shut (c : BitVec 64)
  | out (p : BitVec 32) (g c : BitVec 64)
  | none
  | no (p : BitVec 32) (g c : BitVec 64)
  | ret (v : Option (Handle × Handle)) (σ : RState) (x : KImg (KView.withEnv W)) (φ : Nat)

variable (y : KArgs (KView.withEnv W) MA) (R : SepProp) (ra : Int64) (t : MachineData)

/-- The question is asked as it is, the words are `p`, `g`, `c`. -/
def Plain (p : BitVec 32) (g c : BitVec 64) : Prop := mqMoveH y.a.d y.a.a y.a.b y.σ = .ok (none, setW y.σ (mqw y.σ.hm.w p g c))

/-- A try is made. -/
structure Try (n : Nat) : Prop where
  stands : y.σ.mqStands y.σ.hm.w.mqPlace.toNat = true
  deep : ¬ y.a.d ≤ y.σ.hm.w.mqPlace.toNat
  gate : ¬ (y.σ.store.top < y.σ.hm.w.mqGate.toNat ∨ y.σ.store.cap < y.σ.store.top + mqRoom ∨ y.σ.store.lbr y.a.a ≠ 0 ∨ y.σ.store.lbr y.a.b ≠ 0 ∨ 2 ^ 29 < y.a.d)
  num : n = min (cred y.σ).toNat mqMost

/-- What the entry says and every way keeps. -/
structure Ent (nm : Nat) : Prop where
  args : (moveC (KView.withEnv W) nm).args y t.noMem
  acc : (moveC (KView.withEnv W) nm).acc y t.noMem
  al : t.regs.rsp.toBitVec.toNat % 16 = 8

/-- The registers while nothing is pushed. -/
structure TopR (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec
  saved : Kraken.X64.SysV.SavedRegs t s
  df : s.df = false
  kept : Kept t s

/-- The registers of a try: the sides in `rbx` and `rbp`, three words pushed. -/
structure TryR (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64
  rbx : s.regs.rbx.toBitVec.toNat = y.a.a
  rbp : s.regs.rbp.toBitVec.toNat = y.a.b
  r13 : s.regs.r13 = t.regs.r13
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = false
  kept : Kept t s

/-- The memory while nothing is pushed. -/
def TopM (p : BitVec 32) (g c : BitVec 64) : SepProp :=
  cellsM hc y.S y.B y.x p g c ∗ KnotWords y.S y.lim y.φ y.e ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)

/-- The three pushed words and the return address. -/
def SavedM : SepProp :=
  ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec)

/-- The memory of a try. -/
def TryM (p : BitVec 32) (g c : BitVec 64) : SepProp :=
  cellsM hc y.S y.B y.x p g c ∗ KnotWords y.S y.lim y.φ y.e ∗ memRegion y.lo ((t.regs.rsp.toBitVec - 24#64).toNat - y.lo.toNat) ∗ (SavedM ra t ∗ R)

/-- The table of the cuts. -/
def moveCuts (nm : Nat) : Cuts (MCut W) where
  lab
    | .entry => "mq_move"
    | .look _ => "mq_move__look"
    | .ended _ _ => "mq_move__stop"
    | .left _ _ => "mq_move__left"
    | .shut _ => "mq_move__shut"
    | .out _ _ _ => "mq_move__out"
    | .none => "mq_move__none"
    | .no _ _ _ => "mq_move__no"
    | .ret _ _ _ _ => "mq_move__ret"
  pre
    | .entry => fun s => TopR t s ∧ Ent y t nm ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx
    | .look n => fun s => TryR y t s ∧ Ent y t nm ∧ Try y n ∧ s.regs.r9.toBitVec.toNat = n ∧ s.regs.rdi.toBitVec.toNat = y.a.a
    | .ended n l => fun s => TryR y t s ∧ Ent y t nm ∧ (if s.regs.r9.toBitVec.msb = true then 0 else s.regs.r9.toBitVec.toNat) = l ∧ s.regs.r12.toBitVec.toNat = n ∧ l ≤ n ∧ n ≤ 2048 ∧
        Plain y y.σ.hm.w.mqPlace (BitVec.ofNat 64 (y.σ.store.top + mqAgain)) (cred y.σ - BitVec.ofNat 64 (n - l))
    | .left n l => fun s => TryR y t s ∧ Ent y t nm ∧ s.regs.r9.toBitVec.toNat = l ∧ s.regs.r12.toBitVec.toNat = n ∧ l ≤ n ∧ n ≤ 2048 ∧
        Plain y y.σ.hm.w.mqPlace (BitVec.ofNat 64 (y.σ.store.top + mqAgain)) (cred y.σ - BitVec.ofNat 64 (n - l))
    | .shut c => fun s => TryR y t s ∧ Ent y t nm ∧ Plain y y.σ.hm.w.mqPlace (BitVec.ofNat 64 (y.σ.store.top + mqAgain)) c
    | .out p g c => fun s => TryR y t s ∧ Ent y t nm ∧ Plain y p g c
    | .none => fun s => TopR t s ∧ Ent y t nm ∧ Plain y (-1) y.σ.hm.w.mqGate y.σ.hm.w.mqCred
    | .no p g c => fun s => TopR t s ∧ Ent y t nm ∧ Plain y p g c
    | .ret v σ' x' φ' => fun s => (s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s) ∧
        Ent y t nm ∧ mqRun y.a y.σ = .ok (v, σ') ∧ resM v σ' s.noMem ∧ KRep (KView.withEnv W) y.fe x' σ' ∧ KGeom (KView.withEnv W) y.x x' ∧
        y.σ.store.Ext σ'.store ∧ φ' ≤ y.φ ∧ KPadsKept y.σ.store σ'.store y.x.img x'.img
  mem
    | .entry => fun _ => SepProp.Satisfies (TopM hc y R ra t y.σ.hm.w.mqPlace y.σ.hm.w.mqGate y.σ.hm.w.mqCred)
    | .look _ | .ended _ _ | .left _ _ => fun _ => SepProp.Satisfies (TryM hc y R ra t y.σ.hm.w.mqPlace y.σ.hm.w.mqGate (cred y.σ))
    | .shut c => fun _ => SepProp.Satisfies (TryM hc y R ra t y.σ.hm.w.mqPlace y.σ.hm.w.mqGate c)
    | .out p g c => fun _ => SepProp.Satisfies (TryM hc y R ra t p g c)
    | .none => fun _ => SepProp.Satisfies (TopM hc y R ra t y.σ.hm.w.mqPlace y.σ.hm.w.mqGate y.σ.hm.w.mqCred)
    | .no p g c => fun _ => SepProp.Satisfies (TopM hc y R ra t p g c)
    | .ret _ _ x' φ' => fun _ => SepProp.Satisfies (KCells (KView.withEnv W) y.S y.B x' ∗ KnotWords y.S y.lim φ' y.e ∗
        memRegion y.lo ((t.regs.rsp.toBitVec - 24#64).toNat - y.lo.toNat) ∗ (SavedM ra t ∗ R))
  meas
    | .entry => fun _ => 100
    | .look _ => fun _ => 60
    | .ended _ _ => fun _ => 50
    | .left _ _ => fun _ => 40
    | .shut _ => fun _ => 30
    | .out _ _ _ => fun _ => 20
    | .ret _ _ _ _ => fun _ => 10
    | .none => fun _ => 6
    | .no _ _ _ => fun _ => 5

end ConLecheX86.F2.Prove.F7.Moved
