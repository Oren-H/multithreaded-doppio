import ConLecheX86.F2.Prove.F7.DqLastC
import ConLecheX86.F2.Prove.F7.DqLastCode
import ConLecheX86.F2.Prove.F7.DefeqWords
import ConLecheX86.F2.Prove.F7.DefeqMoved

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Hand.Prove.F7.DefeqPair (PairKView PairPutI)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.F2.Prove.F7.DefeqC
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Defeq (setAddr any_drop wpS_ent)
open ConLecheX86.Prove.Kept (PairImg)

namespace ConLecheX86.F2.Prove.F7.DqLast
open_if_ns ConLecheX86.Prove

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

abbrev asH (x : KArgs V LQ) : KArgs V HHD := KArgs.next V x x.x x.σ x.φ ⟨x.a.a, x.a.b, x.a.d⟩

def St (n : Nat) (x : KArgs V LQ) (t : MachineData) : Prop :=
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ LQ.regs x.σ x.a t ∧ KRep V x.fe x.x x.σ ∧ x.φ ≤ n ∧ x.φ ≤ fuelTop ∧
    x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ KAcc V x.S x.B x.x ∧ StackArea x.lo t.regs.rsp.toBitVec ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat

omit [XHost] in
/-- The registers inside the frame. -/
def InL (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s

def A3 (x : KArgs V LQ) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec.toNat = x.a.a ∧ s.regs.rsi.toBitVec.toNat = x.a.b ∧ s.regs.rdx.toBitVec.toNat = x.a.d

omit [XHost] in
def Top (t : MachineData) (M : SepProp) (R : SepProp) (ra : Int64) : SepProp :=
  M ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r8.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdx.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R

/-- The knot's cells at the image `x1` and the fuel `φ1`, the stack area below the frame, and the rest `F`. -/
def LMem (x : KArgs V LQ) (x1 : KImg V) (φ1 : Nat) (t : MachineData) (F : SepProp) : SepProp :=
  KCells V x.S x.B x1 ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ1) ∗ ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗
    memRegion x.lo ((t.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat) ∗ F

omit [XHost] in
def M0 (t : MachineData) : SepProp := memRegion (t.regs.rsp.toBitVec - 24#64) 8

def Mq (x : KArgs V LQ) (t : MachineData) : SepProp := (t.regs.rsp.toBitVec - 24#64) ↦₆₄ PairImg.key x.a.a x.a.b

def Look (P : PairKView V) (n : Nat) (x : KArgs V LQ) (t s : MachineData) : Prop :=
  InL t s ∧ St V n x t ∧ A3 V x s ∧ s.regs.r8.toBitVec = PairImg.key x.a.a x.a.b ∧ s.regs.rax.toBitVec = setAddr (P.pi x.x.kept) x.a.a x.a.b ∧ 2 ≤ x.φ ∧
    x.σ.store.resBit x.a.a = true ∧ x.σ.store.resBit x.a.b = true ∧ x.σ.hm.w.mqPlace = -1

def Got (n : Nat) (x : KArgs V LQ) (t : MachineData) (v : Bool) (σ1 : RState) (x1 : KImg V) (φ1 : Nat) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v.toNat ∧ InL t s ∧ St V n x t ∧ KRep V x.fe x1 σ1 ∧ KGeom V x.x x1 ∧ x.σ.store.Ext σ1.store ∧
    KPadsKept x.σ.store σ1.store x.x.img x1.img ∧ φ1 ≤ x.φ ∧ (K x.fe n x.e).defeq x.a.d x.a.a x.a.b x.σ = .ok (v, σ1)

inductive Cut
  | entry | way1 | mark | body | call
  | got (v : Bool) (σ1 : RState) (x1 : KImg V) (φ1 : Nat)

noncomputable def cuts (P : PairKView V) (n : Nat) (x : KArgs V LQ) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "dq_last"
    | .way1 => "dq_last__way1"
    | .mark => "dq_last__mark"
    | .body => "dq_last__body"
    | .call => "dq_last__call"
    | .got .. => "dq_last__got"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (lastC V K n).args x s ∧ (lastC V K n).acc x s ∧ (lastC V K n).args x t
    | .way1 => fun s => Look V P n x t s ∧ (P.pi x.x.kept).wayRead (4 * (P.pi x.x.kept).set x.a.a x.a.b) x.e x.a.a x.a.b = none ∧
        BitVec.setWidth 8 s.regs.rcx.toBitVec = BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat)
    | .mark => fun s => Look V P n x t s ∧ (P.pi x.x.kept).get x.e x.a.a x.a.b = 0 ∧ BitVec.setWidth 8 s.regs.rcx.toBitVec = BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat)
    | .body => fun s => Look V P n x t s ∧ last x.σ x.e x.a.a x.a.b = none
    | .call => fun s => InL t s ∧ St V n x t ∧ A3 V x s
    | .got v σ1 x1 φ1 => fun s => Got V K n x t v σ1 x1 φ1 s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells V x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .way1 | .mark | .body => fun _ => SepProp.Satisfies (LMem V x x.x (x.φ - 1) t (Top t (M0 t) R ra))
    | .call => fun _ => SepProp.Satisfies (LMem V x x.x x.φ t (Top t (M0 t) R ra))
    | .got _ _ x1 φ1 => fun _ => SepProp.Satisfies (LMem V x x1 φ1 t (Top t (M0 t) R ra))
  meas
    | .entry => fun _ => 9
    | .way1 => fun _ => 8
    | .mark => fun _ => 7
    | .body => fun _ => 6
    | .call => fun _ => 5
    | .got .. => fun _ => 1

/-! ## The frame -/

omit [XHost] in
theorem frame24 {lo r : BitVec 64} (h : lo.toNat + 24 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ memRegion lo ((r - 24#64).toNat - lo.toNat))) := by
  have e2 : r - 8#64 - 8#64 = r - 16#64 := by clear h; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 16#64 - 8#64 = r - 24#64 := by clear h e2; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hk : ∀ k, k ≤ 24 → (r - BitVec.ofNat 64 k).toNat = r.toNat - k := fun k hk => by
    have := r.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have k1 := hk 8 (by decide)
  have k2 := hk 16 (by decide)
  have p1 := ProofIrrel.peel8 (lo := lo) (r := r) (by lia)
  have p2 := ProofIrrel.peel8 (lo := lo) (r := r - 8#64) (by rw [k1]; lia)
  have p3 := ProofIrrel.peel8 (lo := lo) (r := r - 16#64) (by rw [k2]; lia)
  rw [e2] at p2; rw [e3] at p3
  rw [p1, p2, p3]

omit [XHost] in
theorem up_lits (r : BitVec 64) : r + 24#64 - 24#64 = r ∧ r + 24#64 - 16#64 = r + 8#64 ∧ r + 24#64 - 8#64 = r + 16#64 := by
  refine ⟨?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem up_top {t s : MachineData} (h : InL t s) : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by
  rw [h.1]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem sub32_lits (r : BitVec 64) : r - BitVec.ofNat 64 32 = r - 24#64 - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The frame and the return cell are readable and writable. -/
theorem fr_acc {n : Nat} {x : KArgs V LQ} {t s : MachineData} (hst : St V n x t) (h : InL t s) :
    RdOK s.regs.rsp.toBitVec (24 + 8) ∧ WrOK s.regs.rsp.toBitVec (24 + 8) := by
  obtain ⟨-, -, -, -, -, -, -, hlim, -, harea, hge⟩ := hst
  have hsl : cStackSlack = 331776 := rfl
  rw [h.1]; exact harea.guard (slack := 24) (by lia)

theorem mq_m0 (x : KArgs V LQ) (t : MachineData) : Mq V x t ⊢ M0 t := pointsTo64_memRegion _ _

set_option maxHeartbeats 1000000 in
/-- **A call inside the frame.** -/
theorem lcall {n : Nat} {β γ : Type} {regs : RState → β → MachineData → Prop} {res : γ → RState → MachineData → Prop}
    {m : β → EnvV → Bool → RM γ} {rk : Nat} {fl : Int64} {aw : Width} {tgt : RelRegOrMem} {rest : Program}
    {Q : MachineData → Prop} {P : PairKView V} {N : Nat} {x : KArgs V LQ} {R : SepProp} {ra : Int64}
    {t s : MachineData} {σ1 : RState} {x1 : KImg V} {φ1 : Nat} {M : SepProp}
    (hst : St V n x t)
    (htgt : ∀ mm, SepProp.Satisfies (LMem V x x1 φ1 t (Top t M R ra)) mm → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr fl.toBitVec)
    (hc : (rmC V { regs := regs, res := res } m rk).Meets 0 fl) (a : β)
    (hs : InL t s) (hrep : KRep V x.fe x1 σ1) (hG : KGeom V x.x x1) (hφ : φ1 ≤ x.φ) (hrk : φ1 ≤ rk)
    (hregs : regs σ1 a (callEntry s 0).noMem)
    (hret : ∀ (s2 : MachineData) (v : γ) (σ2 : RState) (x2 : KImg V) (φ2 : Nat),
      m a x.fe x.e σ1 = .ok (v, σ2) → res v σ2 s2.noMem → InL t s2 → KRep V x.fe x2 σ2 → KGeom V x.x x2 →
      σ1.store.Ext σ2.store → φ2 ≤ φ1 → KPadsKept σ1.store σ2.store x1.img x2.img →
      wpS rest Q (fun a s' => Runs a s' ((cuts V K P n x R ra t).Tgt ((lastC V K n).Outcome 0 x R ra t) N)) s2
        (SepProp.Satisfies (LMem V x x2 φ2 t (Top t M R ra)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun a s' => Runs a s' ((cuts V K P n x R ra t).Tgt ((lastC V K n).Outcome 0 x R ra t) N)) s
      (SepProp.Satisfies (LMem V x x1 φ1 t (Top t M R ra))) := by
  obtain ⟨hal, h14, h15, -, -, -, hφt, hlim, hacc, harea, hge⟩ := hst
  obtain ⟨hsp, hsaved, hdf, hkept⟩ := hs
  have hsl : cStackSlack = 331776 := rfl
  have h32 : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hS : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have hB : s.regs.r15.toBitVec = x.B := by rw [hsaved.2.2.2.2.2]; exact h15
  have hr24 : (t.regs.rsp.toBitVec - 24#64).toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 32) h32
    rwa [sub32_lits t.regs.rsp.toBitVec, ← hsp] at this
  refine ConLecheX86.F2.Prove.F7.wpS_callK V (F := Top t M R ra) htgt hc
    (ConLecheX86.F2.Prove.F7.KArgs.next V x x1 σ1 φ1 a) ?hmem hS hB hregs hrep hrk (Nat.le_trans hφ hφt) hlim
    ?hneed (hacc.of_geom hG) trivial hareaC ?hal hdf ?hret ?hend
  case hmem =>
    show LMem V x x1 φ1 t (Top t M R ra) ⊢ KAt V (ConLecheX86.F2.Prove.F7.KArgs.next V x x1 σ1 φ1 a) x1 φ1 emp s.regs.rsp.toBitVec (Top t M R ra)
    simp only [LMem, KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    rw [hsp]
    xent
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp, hr24]; lia
  case hal => rw [hsp, hr24]; lia
  case hret =>
    intro s2 v σ2 x2 φ2 hm2 hres2 hrep2 hG2 hX2 hφ2 hpk2
    refine wpS_ent ?_ (hret (afterCall s s2) v σ2 x2 φ2 hm2 hres2 ⟨hsp, hsaved, rfl, hkept⟩ hrep2 (hG.trans hG2) hX2 hφ2 hpk2)
    show KAt V (ConLecheX86.F2.Prove.F7.KArgs.next V x x1 σ1 φ1 a) x2 φ2 emp s.regs.rsp.toBitVec (Top t M R ra) ⊢ LMem V x x2 φ2 t (Top t M R ra)
    simp only [LMem, KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    rw [hsp]
    xent
  case hend =>
    intro ra' a' s'' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg ?_ ?_ ?_ (any_drop hm' (X := M ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r8.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdx.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec)) (by simp only [Top]; xent))))
    · simp only [callEntry, X86WP.set64_rsp]; exact hsaved.2.2.2.2.1
    · simp only [callEntry, X86WP.set64_rsp]; exact hsaved.2.2.2.2.2
    · simp only [Kept]; exact hkept

end ConLecheX86.F2.Prove.F7.DqLast
