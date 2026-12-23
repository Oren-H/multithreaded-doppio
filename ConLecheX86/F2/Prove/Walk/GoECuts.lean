import ConLecheX86.F2.Prove.Walk.GoEBase
import ConLecheX86.F2.Prove.Walk.GoEModel
import ConLecheX86.F2.Prove.Walk.GoMOut
import ConLecheX86.F2.Prove.Walk.GoMProj

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.GoE
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.GoM

open_if_ns ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.GoM

inductive Cut (V : Tables2)
  | entry | bvar | miss
  | app (f a : Nat)
  | appF (a : Nat) (c : GoM.St V) (f' : Nat)
  | appA (c : GoM.St V) (f' a' : Nat)
  | bin (lam : Bool) (ty b : Nat)
  | binT (lam : Bool) (b : Nat) (c : GoM.St V) (ty' : Nat)
  | letE (ty v b : Nat)
  | letT (v b : Nat) (c : GoM.St V) (ty' : Nat)
  | letV (b : Nat) (c : GoM.St V) (ty' v' : Nat)
  | proj (sn i e : Nat)
  | projE (sn i : Nat) (c : GoM.St V) (e' : Nat)
  | out (c : GoM.St V) (r : Nat)

variable [XHost]

/-- Inside an arm: the five words pushed, the node's handle in `rbx`, the caller's `rbp`. -/
def Arm {V : Tables2} (x : GoMArgs V) (t s : MachineData) : Prop :=
  GoM.In5 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ s.regs.rbx = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp

def cuts (V : Tables2) (dd : Nat) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "inst_rev_go_e" | .bvar => "inst_rev_go_e__bvar" | .miss => "inst_rev_go_e__miss"
    | .app .. => "inst_rev_go_e__app" | .appF .. => "inst_rev_go_e__app_f" | .appA .. => "inst_rev_go_e__app_a"
    | .bin .. => "inst_rev_go_e__bin" | .binT .. => "inst_rev_go_e__bin_t"
    | .letE .. => "inst_rev_go_e__let" | .letT .. => "inst_rev_go_e__let_t" | .letV .. => "inst_rev_go_e__let_v"
    | .proj .. => "inst_rev_go_e__proj" | .projE .. => "inst_rev_go_e__proj_e" | .out .. => "inst_rev_go_e__out"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp
    | .bvar => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp ∧
        ∃ i, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.bvar i)
    | .miss => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp ∧
        s.regs.rdx.toBitVec = GoM.keyOf x t ∧ s.regs.rcx.toBitVec = GoM.slotAddr x t ∧
        ∀ i, x.st.viewE? t.regs.rdi.toBitVec.toNat ≠ some (.bvar i)
    | .app f a => fun s => Arm x t s ∧ x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a)
    | .appF a c f' => fun s => Arm x t s ∧ s.regs.rdi.toBitVec.toNat = f' ∧
        (∃ f, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a) ∧
          GoM.Enter x f t.regs.rbp.toBitVec.toNat x.st f' c.st) ∧
        (c.st.decodeE f').isSome ∧ GoM.StOK x t.regs.r14.toBitVec c
    | .appA c f' a' => fun s => Arm x t s ∧ s.regs.r12.toBitVec.toNat = f' ∧ s.regs.rdi.toBitVec.toNat = a' ∧
        (∀ r st3, c.st.mkApp2 f' a' = some (r, st3) → GoM.Run x t r st3) ∧
        (c.st.decodeE f').isSome ∧ (c.st.decodeE a').isSome ∧ GoM.StOK x t.regs.r14.toBitVec c
    | .bin lam ty b => fun s => Arm x t s ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (GoM.binNode lam ty b)
    | .binT lam b c ty' => fun s => Arm x t s ∧ s.regs.rdi.toBitVec.toNat = ty' ∧
        (∃ ty, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (GoM.binNode lam ty b)) ∧
        (∀ r st3, GoM.mkB lam c.st ty' b = some (r, st3) → GoM.Run x t r st3) ∧
        (c.st.decodeE ty').isSome ∧ (c.st.decodeE b).isSome ∧ GoM.StOK x t.regs.r14.toBitVec c
    | .letE ty v b => fun s => Arm x t s ∧ x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.letE ty v b)
    | .letT v b c ty' => fun s => Arm x t s ∧ s.regs.rdi.toBitVec.toNat = ty' ∧
        (∃ ty, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.letE ty v b) ∧
          GoM.Enter x ty t.regs.rbp.toBitVec.toNat x.st ty' c.st) ∧
        (c.st.decodeE ty').isSome ∧ GoM.StOK x t.regs.r14.toBitVec c
    | .letV b c ty' v' => fun s => Arm x t s ∧ s.regs.r12.toBitVec.toNat = ty' ∧ s.regs.rdi.toBitVec.toNat = v' ∧
        (∃ ty v, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.letE ty v b)) ∧
        (∀ r st4, c.st.mkLetE2 ty' v' b = some (r, st4) → GoM.Run x t r st4) ∧
        (c.st.decodeE ty').isSome ∧ (c.st.decodeE v').isSome ∧ (c.st.decodeE b).isSome ∧
        GoM.StOK x t.regs.r14.toBitVec c
    | .proj sn i e => fun s => Arm x t s ∧ x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.proj sn i e)
    | .projE sn i c e' => fun s => Arm x t s ∧ s.regs.rdi.toBitVec.toNat = e' ∧
        (∃ e, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.proj sn i e)) ∧
        (∀ r st2, c.st.mkProj2 sn i e' = some (r, st2) → GoM.Run x t r st2) ∧
        (c.st.decodeN sn).isSome ∧ (c.st.decodeE e').isSome ∧ GoM.StOK x t.regs.r14.toBitVec c
    | .out c r => fun s => GoM.In5 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ s.regs.rax.toBitVec.toNat = r ∧
        GoM.Run x t r c.st ∧ GoM.StOK x t.regs.r14.toBitVec c
  mem
    | .entry | .bvar | .miss => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (GoM.cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec
          (GoM.St.init x) ∗ R))
    | .app .. | .bin .. | .letE .. | .proj .. => fun _ => SepProp.Satisfies (GoM.frame5 t.regs.rsp.toBitVec ra.toBitVec
        (GoM.keyOf x t) (GoM.slotAddr x t) t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec dd ∗
        (GoM.cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec (GoM.St.init x) ∗ R))
    | .appF _ c _ | .appA c .. | .binT _ _ c _ | .letT _ _ c _ | .letV _ c .. | .projE _ _ c _ | .out c _ => fun _ =>
        SepProp.Satisfies (GoM.frame5 t.regs.rsp.toBitVec ra.toBitVec (GoM.keyOf x t) (GoM.slotAddr x t)
          t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec dd ∗
        (GoM.cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R))
  meas
    | .entry => fun _ => 30 | .bvar => fun _ => 29 | .miss => fun _ => 28
    | .app .. => fun _ => 27 | .bin .. => fun _ => 27 | .letE .. => fun _ => 27 | .proj .. => fun _ => 27
    | .appF .. => fun _ => 26 | .letT .. => fun _ => 26
    | .appA .. => fun _ => 25 | .letV .. => fun _ => 25 | .binT .. => fun _ => 25 | .projE .. => fun _ => 25
    | .out .. => fun _ => 1

/-- The contract's outcome (the post of every region): `goEC`'s, which is `goMC`'s. -/
abbrev Post (V : Tables2) (dm dd : Nat) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    MachineState → Prop :=
  (goEC V dm dd).Outcome dd x R ra t

/-- The entry's stage, from `goEC`'s arguments. -/
theorem StOK.initE {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {t : MachineData} {S : BitVec 64}
    (hx : (goEC V dm dd).args x t) (hva : V.acc S x.vi) : GoM.StOK x S (GoM.St.init x) := by
  obtain ⟨hok, hvok, hAD, -, -, -, -, -, -, -, -, hwl, -, -, hmi, hsl, -, -, -⟩ := hx
  exact ⟨hok, hvok, hva, Grow2.refl _, hwl, hmi, hsl, Ext.refl _, hAD⟩

/-- A child unit of the visited node, read in the image of a stage. -/
theorem kid_unit {V : Tables2} {x : GoMArgs V} {S : BitVec 64} {c : GoM.St V} (hok : StoreImgOK2 x.st x.img)
    (hc : GoM.StOK x S c) {h j ch : Nat} {v : NodeE} (hv : x.st.viewE? h = some v) (hj : j < (Node.e v).units)
    (hu : x.img.us.getD (h + j) 0 = BitVec.ofNat 32 ch) (hch : ch < 2 ^ 32) :
    (BitVec.setWidth 64 (c.img.us.getD (h + j) 0#32)).toNat = ch ∧ h + j < c.img.us.length := by
  refine ⟨?_, ?_⟩
  · rw [GoM.stage_word hok hc.grow hv hj]
    exact GoP.kid_val hu hch
  · have h1 := GoM.node_span hok hv
    have h2 := hc.grow.len
    omega

/-- The range field that `movzwl 2(c), %eax` leaves, compared with 65,535. -/
theorem rng_eq {u : BitVec 32} (h : BitVec.setWidth 32 (BitVec.setWidth 16 (u >>> 16)) = 65535#32) :
    u.toNat / 2 ^ 16 % 2 ^ 16 = 65535 := by
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at h1
  have := u.isLt
  omega

theorem rng_ne {u : BitVec 32} (h : (BitVec.setWidth 32 (BitVec.setWidth 16 (u >>> 16)) == 65535#32) = false) :
    u.toNat / 2 ^ 16 % 2 ^ 16 ≠ 65535 := by
  intro he
  have h1 : BitVec.setWidth 32 (BitVec.setWidth 16 (u >>> 16)) = 65535#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    have := u.isLt
    omega
  rw [h1] at h; exact absurd h (by decide)

end ConLecheX86.F2.Prove.Walk.GoE
