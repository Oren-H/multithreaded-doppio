import ConLecheX86.F2.Prove.F7.FnzBase
import ConLecheX86.F2.Prove.F7.FnzModel
import ConLecheX86.F2.Prove.F7.FnzFrame
import ConLecheX86.F2.Prove.F7.KWalk
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aCode
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KZero
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.Prove.F7.FormerNeverZero

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.FormerNeverZero
open_if_ns ConLecheX86.Prove

open_if_ns ConLecheX86.Prove.F7.FormerNeverZero
open ConLecheX86.Prove.F7.FormerSortLoop (zext32 wpS_ent end_any live_of_decode forall_kids2)
open ConLecheX86.Prove.F7.FnzBase (CRest crec_cells EnvState)
open ConLecheX86.F2.Prove.F7.FnzBase (crec_where)
open ConLecheX86.Prove.F7.FnzFrame (sub40_toNat frame40 t_of_s40 ret_mem40)
open ConLecheX86.F2.Prove.F7.FnzFrame (FrameCellsD FrameSD frame_rel40D)

/-- The tag the machine reads from unit `h` is the node's tag. -/
theorem tag_valU {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = BitVec.ofNat 32 (tagOf (.e e)) := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have ht := (har.node h ent hn).1.tag
  rw [he] at ht
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  exact ConLecheX86.Prove.Store.tagXu ht hlt

/-- The machine's tag test, taken: the node's tag is `c`. -/
theorem tag_ofU {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) {c : Nat} (hc : c < 256)
    (ht : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = BitVec.ofNat 32 c) : tagOf (.e e) = c := by
  rw [tag_valU har hv] at ht
  have := congrArg BitVec.toNat ht
  simp only [BitVec.toNat_ofNat] at this
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  omega

/-- The machine's tag test, not taken: the node's tag is not `c`. -/
theorem tag_neU {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) {c : Nat}
    (ht : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) == BitVec.ofNat 32 c) = false) :
    tagOf (.e e) ≠ c := by
  intro hte
  rw [tag_valU har hv, hte] at ht
  simp at ht

/-- `movl 8(%r15,%rax,4)` of a `forallE` node: its body, unit `w + 2`. -/
theorem ld_hiU {us : List (BitVec 32)} {r : BitVec 64} {w body : Nat} (hr : r.toNat = w)
    (hu : us.getD (w + 2) 0 = BitVec.ofNat 32 body) (hb : body < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (r.toNat + 2) 0#32)).toNat = body := by
  rw [hr]; exact ConLecheX86.Prove.Store.unit_val hu hb

section Proof

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-! ## The cut table -/

/-- The signature of `former_never_zero`, as `formerNeverZeroC` gives it. -/
def sigFNZ : KSig FNZB Bool :=
  { regs := ConLecheX86.F2.Prove.F7.FNZB.regs, res := resB, xcells := ConLecheX86.F2.Prove.F7.FNZB.xcells, xacc := ConLecheX86.F2.Prove.F7.FNZB.xacc }

/-- Its model function at rank `n`. -/
noncomputable def modelFNZ (n : Nat) : FNZB → EnvV → Bool → RM Bool :=
  fun y fe e => formerNeverZeroHF2 fe e (K fe n e) y.D.toNat y.cvT y.caps y.usL

/-- Its outcomes are `rmC`'s (`rmCX.outcome_eq`, by `rfl`). -/
theorem outcomeCL (n d : Nat) (a : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) FNZB) (F : SepProp) (ra : Int64)
    (t : MachineData) (st : MachineState) :
    (formerNeverZeroC W K n).Outcome d a F ra t st =
      (rmC (ConLecheX86.F2.Prove.F7.KView.withEnv W) sigFNZ (modelFNZ K n) n).Outcome d a F ra t st := rfl

/-- What holds at the walk's loop head besides the memory: the frame, the four pinned registers, and the model
fact that the walk has not changed `piResultS` of the type. -/
def ResPre (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) FNZB) (t : MachineData) (cur : Handle) (s : MachineData) :
    Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec = x.a.C ∧ s.regs.rbp.toBitVec = x.a.base ∧
  s.regs.r12.toBitVec = x.a.vs.addr t.regs.r15.toBitVec ∧ s.regs.r13.toBitVec.toNat = x.a.usL.length ∧
  s.regs.rax.toBitVec.toNat = cur ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ n ∧ x.φ ≤ fuelTop ∧
  Red.piResultS x.σ.store x.a.cvT.type = Red.piResultS x.σ.store cur ∧ LiveE x.σ.store cur ∧
  KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x.x x.σ ∧ KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∧
  ConLecheX86.F2.Prove.F7.FNZB.xi W x.a x.x ∧ x.a.vs.acc ∧ LiveE x.σ.store x.a.cvT.type ∧
  (∀ w ∈ x.a.usL, (x.σ.store.decodeL w).isSome)

/-- What holds where the walk has stopped (`former_never_zero__resend`): `rax` is the node `r` the model's
`piResultS` reads, `rcx` its tag, and `r` is not a `forallE` node. -/
def ResendPre (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) FNZB) (t : MachineData) (r : Handle) (v : NodeE)
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec = x.a.C ∧ s.regs.rbp.toBitVec = x.a.base ∧
  s.regs.r12.toBitVec = x.a.vs.addr t.regs.r15.toBitVec ∧ s.regs.r13.toBitVec.toNat = x.a.usL.length ∧
  s.regs.rax.toBitVec.toNat = r ∧ s.regs.rcx.toBitVec.toNat = tagOf (.e v) ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ n ∧ x.φ ≤ fuelTop ∧
  Red.piResultS x.σ.store x.a.cvT.type = some r ∧ x.σ.store.viewE? r = some v ∧
  (∀ a b, v ≠ .forallE a b) ∧
  KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x.x x.σ ∧ KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∧
  ConLecheX86.F2.Prove.F7.FNZB.xi W x.a x.x ∧ x.a.vs.acc ∧ LiveE x.σ.store x.a.cvT.type ∧
  (∀ w ∈ x.a.usL, (x.σ.store.decodeL w).isSome)

def WalkPre (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) FNZB) (t : MachineData) (r : Handle) (v : NodeE)
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec = x.a.C ∧ s.regs.rbp.toBitVec = x.a.base ∧
  s.regs.r12.toBitVec = x.a.vs.addr t.regs.r15.toBitVec ∧ s.regs.r13.toBitVec.toNat = x.a.usL.length ∧
  s.regs.rax.toBitVec.toNat = r ∧ s.regs.rcx.toBitVec.toNat = tagOf (.e v) ∧
  (∃ q0 : Nat,
    s.regs.rdi.toBitVec = (KLoc.env x.a.base (2 * q0 + 1)).addr t.regs.r15.toBitVec ∧
    s.regs.r8.toBitVec.toNat = x.a.cvT.lps.length ∧
    ConLecheX86.F2.Prove.F7.KLoc.Holds x.x.img x.x.env
      (min x.a.cvT.lps.length x.a.usL.length) x.a.cvT.lps (KLoc.env x.a.base (2 * q0 + 1))) ∧
  s.regs.rsi.toBitVec = x.a.vs.addr t.regs.r15.toBitVec ∧
  s.regs.rdx.toBitVec.toNat = min x.a.cvT.lps.length x.a.usL.length ∧
  ConLecheX86.F2.Prove.F7.KLoc.Holds x.x.img x.x.env (min x.a.cvT.lps.length x.a.usL.length) x.a.usL x.a.vs ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ n ∧ x.φ ≤ fuelTop ∧
  Red.piResultS x.σ.store x.a.cvT.type = some r ∧ x.σ.store.viewE? r = some v ∧
  (∀ a b, v ≠ .forallE a b) ∧ (∀ u, v ≠ .sort u) ∧
  KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x.x x.σ ∧ KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∧
  ConLecheX86.F2.Prove.F7.FNZB.xi W x.a x.x ∧ x.a.vs.acc ∧ LiveE x.σ.store x.a.cvT.type ∧
  (∀ w ∈ x.a.usL, (x.σ.store.decodeL w).isSome)

def cuts (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) FNZB) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts Cut where
  lab
    | .entry => "former_never_zero"
    | .res _ => "former_never_zero__res"
    | .resend .. => "former_never_zero__resend"
    | .walk .. => "former_never_zero__walk"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (formerNeverZeroC W K n).args x s ∧
        (formerNeverZeroC W K n).acc x s
    | .res cur => ResPre W n x t cur
    | .resend r v => ResendPre W n x t r v
    | .walk r v => WalkPre W n x t r v
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ x.a.vs.cells ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .res _ => fun _ => SepProp.Satisfies (FrameCellsD ra t x.a.D ∗
        ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ x.a.vs.cells ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat)) ∗ R))
    | .resend .. => fun _ => SepProp.Satisfies (FrameCellsD ra t x.a.D ∗
        ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ x.a.vs.cells ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat)) ∗ R))
    | .walk .. => fun _ => SepProp.Satisfies (FrameCellsD ra t x.a.D ∗
        ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ x.a.vs.cells ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .res cur => fun _ => cur + 4
    | .resend .. => fun _ => 2
    | .walk .. => fun _ => 1

/-! ## The entry: the guard, the four pushes, the arguments, `eax := cvT.type` -/

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.FormerNeverZero.code k) (n : Nat)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) FNZB) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W K n x R ra t).Region ((formerNeverZeroC W K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hdecs, hlty, hr8D⟩, hrep, hφn, hφt, hlo, -⟩,
    hxi⟩, ⟨hacc, hxacc, harea⟩⟩ := hpre
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hty32 : x.a.cvT.type < 2 ^ 32 := hlty.lt32 hrep.1.wf
  obtain ⟨base, ws, lim, o, Rest, hax, hbx, hcrec, hlimw, hEC, hwrB, hgeoB⟩ :=
    crec_where hrep.2.2.1.1 hacc.2.2.1 hxi.1 x.S
  have ho6 := hcrec.1
  have hrC : RdOK s.regs.rdi.toBitVec 32 := by
    rw [hdi, hax]; exact (RdOK.of_wr hwrB).sub (8 * o) 32 (by omega)
  simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl, hEC,
    crec_cells base ws o (by omega), ← hax, ← hdi, ← h14, ← hsp]
  xrun hk
  case ht =>
    xend
    rw [outcomeCL]
    refine ConLecheX86.F2.Prove.F7.rmC.out_end (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.exhausted ?_ ?_ ?_ ?_ ?_
    · exact hsaved.2.2.2.2.1
    · exact hsaved.2.2.2.2.2
    · exact hdf
    · exact hkept
    · exact end_any hm (by xent)
  case h.hf =>
    rename_i hguard
    have hlim : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hguard; exact hguard
    have h40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; omega
    rw [memRegion_split_below (n := 40) h40]
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by omega)
    xrun hk
    xcut (.res x.a.cvT.type)
    · exact ⟨by rw [hsp], hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdi, hsi,
        by rw [hdx, hsaved.2.2.2.2.2], hcx, lo32_read hcrec.2.2.2.1,
        by rw [← hsaved.2.2.2.2.1]; exact h14, by rw [← hsaved.2.2.2.2.2]; exact h15,
        by rw [← hsp]; exact hal, by rw [← hsp]; unfold cStackSlack at hlo ⊢; omega,
        by rw [← hsp]; exact harea, hlo, hφn, hφt, rfl, hlty, hrep, hacc, hxi, hxacc, hlty, hdecs⟩
    · simp only [FrameCellsD, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl, hEC,
        crec_cells base ws o (by omega), ← hax, ← hdi, ← h14, ← hsp, sub40_toNat (by omega),
        ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← hr8D]
      xsep hm
    · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hty32 4) (by decide)

/-! ## The walk `former_never_zero__res`: `piResultS` of the type, one `forallE` body at a time -/

set_option maxHeartbeats 8000000 in
theorem r_res {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.FormerNeverZero.code k) (n : Nat)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) FNZB) (R : SepProp) (ra : Int64) (t : MachineData) (cur : Handle) :
    (cuts W K n x R ra t).Region ((formerNeverZeroC W K n).Outcome 0 x R ra t) (.res cur) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hbp, h12, h13, hax, hS14, hB15, hal, hlo1, harea, hlo, hφn, hφt,
    hmod, hcur, hrep, hacc, hxi, hxacc, hlty, hdecs⟩ := hpre
  have hb := t_of_s40 hsp
  have ht40 : 40 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; exact sub40_toNat ht40
  have hS : x.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : x.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hcur
  obtain ⟨htag1, hfl1, hw1, hw2, hw32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep.1 hv
  have hB1 : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB]; exact hacc.1.2.1
  have hax0 : s.regs.rax.toBitVec.toNat < x.x.img.us.length := by omega
  have hax2 : s.regs.rax.toBitVec.toNat + 2 < x.x.img.us.length := by omega
  refine wpS_ent (P' := FrameSD ra t x.a.D s.regs.rsp.toBitVec ∗
      ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ x.a.vs.cells ∗
        memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) ?_ ?_
  · rw [frame_rel40D hb, ← hsp]
    exact fun _ h => h
  simp only [FrameSD, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  simp only [hS, hB]
  xrun hk
  ·
    rename_i h7
    rw [hax] at h7
    have hne := tag_neU hrep.1.arena hv h7
    have hne' : ∀ a b, v ≠ .forallE a b := by
      intro a b he; exact hne (by rw [he]; rfl)
    xcut (.resend cur v)
    · refine ⟨hsp, hdf, hkept, h14, h15, hbx, hbp, h12, h13, hax, ?_, hS14, hB15, hal,
        hlo1, harea, hlo, hφn, hφt, hmod.trans (piResultS_stop hv hne'), hv, hne', hrep, hacc, hxi,
        hxacc, hlty, hdecs⟩
      rw [hax]
      have ht := congrArg BitVec.toNat (tag_valU hrep.1.arena hv)
      have hlt : tagOf (.e v) < 256 := by cases v <;> simp [tagOf]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at ht ⊢
      omega
    · rw [frame_rel40D hb, ← hsp]
      simp only [FrameSD, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      simp only [hS, hB]
      xsep hm
    · exact Nat.lt_of_lt_of_le (by decide : 2 < 4) (Nat.le_add_left 4 cur)
  ·
    rename_i h7
    rw [hax] at h7
    have hte := tag_ofU hrep.1.arena hv (by decide) h7
    obtain ⟨dom, body, rfl⟩ : ∃ a b, v = .forallE a b := by
      cases v <;> simp [tagOf] at hte <;> exact ⟨_, _, rfl⟩
    have hpk : x.x.img.us.getD (cur + 1) 0 = BitVec.ofNat 32 dom ∧ x.x.img.us.getD (cur + 2) 0 = BitVec.ofNat 32 body :=
      hfl1
    obtain ⟨hdw, hbw, hld, hlb⟩ := forall_kids2 hrep.1.wf hv
    have hd32 : dom < 2 ^ 32 := Nat.lt_trans hdw hw32
    have hb32 : body < 2 ^ 32 := Nat.lt_trans hbw hw32
    xcut (.res body)
    · exact ⟨hsp, hdf, hkept, h14, h15, hbx, hbp, h12, h13, ld_hiU hax hpk.2 hb32, hS14, hB15, hal,
        hlo1, harea, hlo, hφn, hφt, hmod.trans (piResultS_pi hrep.1.wf hv), hlb, hrep, hacc, hxi,
        hxacc, hlty, hdecs⟩
    · rw [frame_rel40D hb, ← hsp]
      simp only [FrameSD, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      simp only [hS, hB]
      xsep hm
    · exact Nat.add_lt_add_right hbw 4

end Proof

end ConLecheX86.F2.Prove.F7.FormerNeverZero
