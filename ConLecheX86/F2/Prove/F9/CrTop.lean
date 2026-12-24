import ConLecheX86.F2.Prove.F9.CrModel
import ConLecheX86.F2.Prove.F9.CrMarks
import ConLecheX86.F2.Prove.F9.CrCall
import ConLecheX86.F2.Prove.F9.CrOut
import ConLecheX86.F2.Prove.Walk.WnC
import ConLecheX86.F2.Prove.Walk.WkKept
import ConLecheX86.F2.Prove.Walk.WkZero
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.F2.Prove.Walk.NumStep
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.Prove.Kit.Atoms
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Env ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Kit
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc numW numW_toNat clearC)
open ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.F9.Cr.Top
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F9.Cr ConLecheX86.F2.Prove.F9.CrCode
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW OutcomeW leafCode)

theorem start_mok (ans : Handle → Option Bool) {c : NumSt} (h : NumOK c) (hN : c.num + 1 < 2 ^ 16) : MOK ans { c with num := c.num + 1 } :=
  Wn.Key.Memo.start h hN (fun k r hk => Wn.Key.Says.oldP (Nat.le_add_left _ _) hN (Nat.lt_succ_self _) k r hk)

theorem cleared_mok (ans : Handle → Option Bool) {c : NumSt} (h : NumOK c) (ht : c.wk.turn.toNat + 1 < 2 ^ 32) : MOK ans c.cleared :=
  Wn.Key.Memo.cleared h.wk ht (fun k r hk => Wn.Key.Says.oldP (Nat.le_refl _) (by decide) (by decide) k r hk)

variable [XHost]

/-- The answer `cr_go` is called at: the memo-free answer at the H-slot flags. -/
def ansT (x : GArgs) : Handle → Option Bool := crAns x.st x.V (litN x.st x.V x.hs) (litS x.st x.V x.hs)

def goX (x : GArgs) (c : NumSt) : GArgs := { x with nst := c }

def CellD (S : BitVec 64) : SepProp := memRegion (S + 3920#64) 8

def crTopD : Contract GArgs :=
  { crTopX with
    pre := fun x t => CrCells x x.nst x.f t.regs.rsp.toBitVec ∗ CellD x.S
    args := fun x t => crTopC.args x t ∧ x.lo.toNat + 64 ≤ t.regs.rsp.toBitVec.toNat
    post := fun x t _ => ∃∗ nst' : NumSt, ∃∗ f' : Nat, ⌜NumOK nst' ∧ f' ≤ x.f⌝ ∗ (CrCells x nst' f' t.regs.rsp.toBitVec ∗ CellD x.S) }

def BackD (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = Kraken.Labels.label! "consts_resolve_b" ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ st.data.regs.rsp = t.regs.rsp ∧ st.data.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t st.data ∧ st.data.df = false ∧ Kept t st.data ∧
    ∃ (c : NumSt) (f : Nat), NumOK c ∧ f ≤ x.f ∧ (st.data.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (CrCells x c f t.regs.rsp.toBitVec ∗ (CellD x.S ∗ R)))

abbrev OutD (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop := OutcomeW crTopD BackD 0 x R ra t st

def Sv (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    (((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ t.regs.rdi.toBitVec))))

omit [XHost] in
theorem split_down {lo r k k' : BitVec 64} (hk : k' = k + 8#64) (h : lo.toNat + 8 ≤ (r - k).toNat) :
    memRegion lo ((r - k).toNat - lo.toNat) = memRegion (r - k') 8 ∗ memRegion lo ((r - k').toNat - lo.toNat) := by
  subst hk
  rw [split_ret h, show r - k - 8#64 = r - (k + 8#64) by bv_omega]

omit [XHost] in
theorem split_five {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
      memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [split_ret (lo := lo) (r := r) (by lia), split_down (k := 8#64) (k' := 16#64) rfl (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
    split_down (k := 16#64) (k' := 24#64) rfl (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia), split_down (k := 24#64) (k' := 32#64) rfl (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
    split_down (k := 32#64) (k' := 40#64) rfl (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)]

omit [XHost] in
theorem sv_area {lo : BitVec 64} {t : MachineData} (h : lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat) :
    Sv t ∗ memRegion lo ((t.regs.rsp.toBitVec - 40#64).toNat - lo.toNat) ⊢ memRegion lo (t.regs.rsp.toBitVec.toNat - lo.toNat) := by
  rw [split_five h]
  unfold Sv
  simp only [sepConj_assoc]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (pointsTo64_memRegion _ _)))))

omit [XHost] in
theorem sv_up {t s : MachineData} (h : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64) :
    Sv t = ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      (((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.rdi.toBitVec)))) := by
  unfold Sv
  rw [h, show t.regs.rsp.toBitVec - 40#64 + 32#64 = t.regs.rsp.toBitVec - 8#64 by bv_omega, show t.regs.rsp.toBitVec - 40#64 + 24#64 = t.regs.rsp.toBitVec - 16#64 by bv_omega,
    show t.regs.rsp.toBitVec - 40#64 + 16#64 = t.regs.rsp.toBitVec - 24#64 by bv_omega, show t.regs.rsp.toBitVec - 40#64 + 8#64 = t.regs.rsp.toBitVec - 32#64 by bv_omega]

def Fr5 (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

def GoRegs (x : GArgs) (t s : MachineData) : Prop := Fr5 t s ∧ s.regs.rdi.toBitVec.toNat = x.h ∧ s.regs.r12.toBitVec = baseW x.e

def GoMem (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) (f : Nat) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (Sv t ∗ (CrCells x c f (t.regs.rsp.toBitVec - 40#64) ∗ (CellD x.S ∗ R)))

omit [XHost] in
theorem crCells_num (x : GArgs) (f : Nat) (r : BitVec 64) : ∃ Z : SepProp, ∀ c, CrCells x c f r = NumCells x.S c ∗ Z := by
  refine ⟨StoreCells2 x.B x.S x.img ∗ EnvCells x.S x.e ∗ FuelCell x.S f ∗ LitCell x.S x.lr ∗ ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.hs ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗
    memRegion x.lo (r.toNat - x.lo.toNat), fun c => ?_⟩
  unfold CrCells
  generalize NumCells x.S c = N
  ac_rfl

omit [XHost] in
theorem goMem_num (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) (f : Nat) : ∃ F : SepProp, ∀ c, GoMem x R ra t c f = NumCells x.S c ∗ F := by
  obtain ⟨Z, hZ⟩ := crCells_num x f (t.regs.rsp.toBitVec - 40#64)
  refine ⟨(t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (Sv t ∗ (Z ∗ (CellD x.S ∗ R))), fun c => ?_⟩
  unfold GoMem
  rw [hZ]
  generalize NumCells x.S c = N
  generalize Sv t = V
  ac_rfl

inductive TCut | entry | go (c : NumSt) | full (c : NumSt) (f : Nat)

/-- The entry's facts, kept at every cut. -/
def EntD (x : GArgs) (t : MachineData) : Prop :=
  crTopC.args x t ∧ crTopC.acc x t ∧ x.lo.toNat + 64 ≤ t.regs.rsp.toBitVec.toNat ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ RdOK t.regs.rsp.toBitVec 8

def topCuts (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts TCut where
  lab
    | .entry => "consts_resolve__door"
    | .go _ => "consts_resolve__go"
    | .full .. => "consts_resolve__full"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ EntD x t
    | .go c => fun s => GoRegs x t s ∧ EntD x t ∧ MOK (ansT x) c
    | .full c f => fun s => Fr5 t s ∧ EntD x t ∧ NumOK c ∧ f ≤ x.f
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (crTopD.pre x t.noMem ∗ R))
    | .go c => fun _ => SepProp.Satisfies (GoMem x R ra t c x.f)
    | .full c f => fun _ => SepProp.Satisfies (GoMem x R ra t c f)
  meas
    | .entry => fun _ => 2
    | .go _ => fun _ => 1
    | .full .. => fun _ => 0

/-! ## Frames -/

omit [XHost] in
/-- `xorl %r12d, %r12d; cmpq $0, 536(%r14); sete %r12b` with `S_OVL_N` = `n`: the base word. -/
theorem r12_base {n : Nat} (hn : n < 2 ^ 64) :
    (0#64).replaceLow (BitVec.ofNat 8 (BitVec.ofNat 64 n == 0#64).toNat) = if n = 0 then 1#64 else 0#64 := by
  by_cases h : n = 0
  · subst h; decide
  · have hb : (BitVec.ofNat 64 n == 0#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro e
      apply h
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      lia
    rw [hb, ite_eq_right_iff.mpr (fun e => absurd e h)]
    decide

/-- **A return of `consts_resolve`**: what the outcome asks, from the cells after the walk. -/
theorem top_ret {x : GArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (nst' : NumSt) (f' : Nat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hφ : NumOK nst' ∧ f' ≤ x.f)
    (hres : ∃ b, constsResolveH x.st x.V (natLitH x.st x.V x.V.wk) (litFlagsH x.st x.V x.V.wk) x.h = some b ∧
      st.regs.rax.toBitVec = if b then 1#64 else 0#64)
    (hlo : x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat) (hm : st.dmem ⊨ GoMem x R ra t nst' f') :
    OutD x R ra t ⟨st, ra⟩ := by
  refine Or.inl (Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩)
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) ?_) hm
  refine entails_trans ?_ (sepConj_mono_left (fun h hp => ⟨nst', f', (pure_intro hφ) h hp⟩))
  unfold CrCells
  refine entails_trans (Entails.of_eq ?_) (sepConj_mono_left (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sv_area (t := t) hlo)))))))))) 
  generalize Sv t = V
  generalize NumCells x.S nst' = N
  ac_rfl

omit [XHost] in
theorem top_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

theorem top_end {x : GArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (h : GiveUpAt t a st ∧ a = Kraken.Labels.label! "cl_exhausted") (hm : st.dmem ⊨ anyHeap ∗ R) :
    OutD x R ra t ⟨st, a⟩ :=
  Or.inl (Or.inr ⟨h, hm⟩)

omit [XHost] in
theorem split_clear {lo r : BitVec 64} (h : lo.toNat + 64 ≤ r.toNat) :
    memRegion lo ((r - 40#64).toNat - lo.toNat) = memRegion (r - 48#64) 8 ∗ (memRegion (r - 64#64) 16 ∗ memRegion lo ((r - 64#64).toNat - lo.toNat)) := by
  have hr := r.isLt
  have e : (r - 48#64).toNat = r.toNat - 48 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e' : (r - 64#64).toNat = r.toNat - 64 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [split_down (k := 40#64) (k' := 48#64) rfl (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia), memRegion_split_below (lo := lo) (r := r - 48#64) (n := 16) (by lia),
    show r - 48#64 - BitVec.ofNat 64 16 = r - 64#64 by bv_omega, e, e']
  rfl

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hcl : clearC.Meets 16 (Kraken.Labels.label! "wk_clear"))
    (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (topCuts x R ra t).Region (OutD x R ra t) .entry := by
  xenter hk
  obtain ⟨rg, zm, sta, dfl, dm⟩ := s
  obtain ⟨hregs, hdf, hkept, hent⟩ := hpre
  dsimp only at hregs hdf hmem ⊢
  subst hregs
  obtain ⟨hargsT, haccT, hlo, hal16, hretT⟩ := id hent
  obtain ⟨h14, h15, hdi, hok, hrep, hlive, hnames, hwk, hno, hlim, hlo32, hf, -⟩ := id hargsT
  obtain ⟨hsacc, heacc, hH, h56, hwN, hSA⟩ := id haccT
  have hn64 : x.e.n < 2 ^ 64 := by have := hrep.n_le; unfold COVL at this; lia
  have h32 : @LT.lt Nat _ x.h (2 ^ 32) := by
    obtain ⟨v, hv⟩ := hlive
    obtain ⟨ent, hent, -⟩ := node?_eq_some hv
    exact Nat.lt_of_lt_of_le (lt_top_of_nodes hok.wf hent) (Nat.le_trans hok.wf.top_le hok.wf.cap_le)
  have hdi32 : (BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rdi.toBitVec)).toNat = x.h := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi, Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt (by lia)]
  have hwS := hsacc.state
  have hs5 := split_five (lo := x.lo) (r := t.regs.rsp.toBitVec) (by lia)
  have hs7 := split_clear (lo := x.lo) (r := t.regs.rsp.toBitVec) hlo
  generalize hC : memRegion x.lo ((t.regs.rsp.toBitVec - 64#64).toNat - x.lo.toNat) = C at hs7
  rw [← h14] at hwS hwN
  have h536 : RdOK (t.regs.r14.toBitVec + 536#64) 8 := RdOK.of_wr (hwS.sub 536 8 (by decide))
  have h3640 : WrOK (t.regs.r14.toBitVec + 3640#64) 4 := hwS.sub 3640 4 (by decide)
  have hW5 : WrOK (t.regs.rsp.toBitVec - 40#64) 40 := hSA.2.2.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have w8 : ∀ k : Nat, k + 8 ≤ 40 → WrOK (t.regs.rsp.toBitVec - 40#64 + BitVec.ofNat 64 k) 8 := fun k hk => hW5.sub k 8 hk
  have w1 : WrOK (t.regs.rsp.toBitVec - 8#64) 8 := by have := w8 32 (by decide); rwa [show t.regs.rsp.toBitVec - 40#64 + BitVec.ofNat 64 32 = t.regs.rsp.toBitVec - 8#64 by bv_omega] at this
  have w2 : WrOK (t.regs.rsp.toBitVec - 16#64) 8 := by have := w8 24 (by decide); rwa [show t.regs.rsp.toBitVec - 40#64 + BitVec.ofNat 64 24 = t.regs.rsp.toBitVec - 16#64 by bv_omega] at this
  have w3 : WrOK (t.regs.rsp.toBitVec - 24#64) 8 := by have := w8 16 (by decide); rwa [show t.regs.rsp.toBitVec - 40#64 + BitVec.ofNat 64 16 = t.regs.rsp.toBitVec - 24#64 by bv_omega] at this
  have w4 : WrOK (t.regs.rsp.toBitVec - 32#64) 8 := by have := w8 8 (by decide); rwa [show t.regs.rsp.toBitVec - 40#64 + BitVec.ofNat 64 8 = t.regs.rsp.toBitVec - 32#64 by bv_omega] at this
  have w5 : WrOK (t.regs.rsp.toBitVec - 40#64) 8 := by have := w8 0 (by decide); rwa [show t.regs.rsp.toBitVec - 40#64 + BitVec.ofNat 64 0 = t.regs.rsp.toBitVec - 40#64 by bv_omega] at this
  have hregsG : ∀ s' : MachineData, s'.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 → s'.regs.rdi.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rdi.toBitVec) →
      s'.regs.r12.toBitVec = baseW x.e → s'.regs.r14 = t.regs.r14 → s'.regs.r15 = t.regs.r15 → s'.df = false → Kept t s' → GoRegs x t s' :=
    fun s' a1 a2 a3 a4 a5 a6 a7 => ⟨⟨a1, a4, a5, a6, a7⟩, by rw [a2]; exact hdi32, a3⟩
  have hmemG : ∀ c : NumSt, GoMem x R ra t c x.f = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (Sv t ∗
      ((StoreCells2 x.B t.regs.r14.toBitVec x.img ∗ EnvCells t.regs.r14.toBitVec x.e ∗ FuelCell t.regs.r14.toBitVec x.f ∗ LitCell t.regs.r14.toBitVec x.lr ∗
        (ConLecheX86.Prove.Store.pointsToWords32 (t.regs.r14.toBitVec + 8192#64) x.hs) ∗ ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ NumCells t.regs.r14.toBitVec c ∗
        (memRegion (t.regs.rsp.toBitVec - 48#64) 8 ∗ (memRegion (t.regs.rsp.toBitVec - 64#64) 16 ∗ C))) ∗ (CellD t.regs.r14.toBitVec ∗ R))) := by
    intro c
    unfold GoMem CrCells
    rw [← h14, hs7]
  rw [show crTopD.pre x t.noMem = CrCells x x.nst x.f t.regs.rsp.toBitVec ∗ CellD x.S from rfl]
  unfold CrCells
  rw [← h14, hs5, hs7]
  generalize hnst : x.nst = nst at hno
  simp only [NumCells, EnvCells]
  generalize hN0 : numW nst.num = n0
  generalize hO0 : numW nst.old = o0
  xrun hk
  ·
    have hnc : nst.num + 1 < 2 ^ 16 := Wn.Key.raise_lt hno.num (by rw [hN0]; assumption)
    xcut (.go { nst with num := nst.num + 1 })
    · exact ⟨hregsG _ rfl rfl (r12_base hn64) rfl rfl hdf hkept, hent, start_mok _ hno hnc⟩
    · rw [hmemG]
      unfold Sv
      simp only [NumCells, EnvCells]
      rw [← Wn.numW_up hnc, hN0, hO0]
      xsep hm
  ·
    have hc : ¬ nst.num + 1 < 2 ^ 16 := Wn.Key.raise_ge hno.num (by rw [hN0]; assumption)
    have h0 : n0 + 65536#32 = numW 0 := by rw [← hN0]; exact Wn.numW_over hno.num hc
    rw [h0]
    have e8 : t.regs.rsp.toBitVec - 40#64 - 8 = t.regs.rsp.toBitVec - 48#64 := by bv_omega
    have e16 : t.regs.rsp.toBitVec - 48#64 - BitVec.ofNat 64 16 = t.regs.rsp.toBitVec - 64#64 := by bv_omega
    xcallHe hcl with (⟨0, nst.old, nst.wn, nst.wk⟩ : NumSt) (frame := Fw)
    case hd => decide
    case hmem =>
      simp only [clearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, NumCells]
      rw [hO0, e8, e16]
      xent
    case hal => show (t.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; lia
    case hdf => exact hdf
    case hargs => exact ⟨hno.len, hwN.2.1⟩
    case hacc => exact ⟨hwS, hwN.1⟩
    case hstk =>
      show StackAt 16 (t.regs.rsp.toBitVec - 40#64 - 8)
      rw [e8]
      exact (hSA.below (n := 48) (by lia)).guard (slack := 16) (by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; lia)
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨rfl, h14', h15', hdf', -⟩ := hends
      have hg : GiveUpAt t (Kraken.Labels.label! "cl_exhausted") s' := ⟨GiveUp.exhausted, h14', h15', hdf', Kept.intro⟩
      have hR : ∀ {P F : SepProp}, (P ⊢ R ∗ F) → (P ⊢ SepProp.anyHeap ∗ R) := fun h =>
        entails_trans h (entails_trans (Entails.of_eq (sepConj_comm _ _)) (sepConj_mono_left (SepProp.entails_anyHeap _)))
      exact Runs.done (Or.inl (top_end ⟨hg, rfl⟩ (SepProp.Satisfies.mono (hR (by xent)) hm')))
    case hret =>
      intro s' _
      simp only [clearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ConLecheX86.F2.Prove.Walk.Range.wpS_pure fun hφ => ?_
      rw [e8]
      try rw [show t.regs.rsp.toBitVec - 48#64 - 16#64 = t.regs.rsp.toBitVec - 64#64 by bv_omega]
      obtain ⟨hdi', -, -, -, -, htn⟩ := hφ
      xrun hk
      xcut (.go nst.cleared)
      · exact ⟨hregsG _ rfl (congrArg UInt64.toBitVec hdi') (r12_base hn64) rfl rfl rfl hkept, hent, cleared_mok _ hno htn⟩
      · rw [hmemG]
        unfold Sv
        simp only [NumCells, EnvCells, ConLecheX86.F2.Prove.Walk.Wn.NumSt.cleared] at hm ⊢
        xsep hm

set_option maxHeartbeats 2000000 in
theorem r_full {k : Nat} (hk : XInfixAt code k) (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) (f : Nat) :
    (topCuts x R ra t).Region (OutD x R ra t) (.full c f) := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf, hkept⟩, ⟨hargsT, haccT, hlo, hal16, hretT⟩, hno, hf⟩ := hpre
  obtain ⟨h14t, h15t, -⟩ := id hargsT
  obtain ⟨hsacc, -, -, -, -, hSA⟩ := id haccT
  have hrlt := t.regs.rsp.toBitVec.isLt
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  obtain ⟨Fc, hFc⟩ := goMem_num x R ra t f
  refine wpS_label ?_
  refine ConLecheX86.F2.Prove.Walk.Wn.wpS_giveBack (S := x.S) (c := c) (F := Fc) h14s hsacc.state (Entails.of_eq (hFc c)) ?_
  have hno : NumOK (ConLecheX86.F2.Prove.Walk.Wn.setEnts c c.wk.kept) := ConLecheX86.F2.Prove.Walk.Wn.setEnts_ok hno _
  generalize ConLecheX86.F2.Prove.Walk.Wn.setEnts c c.wk.kept = c at hno ⊢
  rw [← hFc]
  have hw96 : WrOK (s.regs.r14.toBitVec + 96#64) 8 := by rw [h14s]; exact hsacc.state.sub 96 8 (by decide)
  have hR5 : RdOK s.regs.rsp.toBitVec 40 := by
    rw [hsp]; exact RdOK.of_wr (hSA.2.2.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia))
  have hS5 := sv_up hsp
  unfold GoMem
  rw [hS5, ← h14s, ← hsp]
  simp only [CrCells, NumCells, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints]
  rw [← h14s]
  xrun hk
  xend
  refine Or.inr ⟨rfl, hal16, ?_, rfl, ⟨rfl, rfl, rfl, rfl, h14, h15⟩, hdf, hkept, { c with wk := { c.wk with mark := c.wk.mark - 1#64 } }, f, { hno with wk := hno.wk.setMark _ }, hf, ?_⟩
  · apply UInt64.toBitVec_inj.mp
    show s.regs.rsp.toBitVec + 40#64 = _
    rw [hsp]; bv_omega
  · have harea := sv_area (lo := x.lo) (t := t) (by lia)
    rw [hS5, ← hsp] at harea
    refine Satisfies.mono ?_ hm
    simp only [CrCells, NumCells, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints]
    rw [← h14s]
    refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right harea)))))))))
    xent

set_option maxHeartbeats 2000000 in
theorem r_go {k : Nat} (hk : XInfixAt code k) (x : GArgs) {kl : Nat} (hleaf : XInfixAt leafCode kl)
    (hgo : MeetsW (crGoX (ansT x)) (FullC (ansT x)) 0 (Kraken.Labels.label! "cr_go"))
    (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) :
    (topCuts x R ra t).Region (OutD x R ra t) (.go c) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h14, h15, hdf, hkept⟩, hrdi, h12⟩, hent, hmo⟩ := hpre
  obtain ⟨hargsT, haccT, hlo, hal16, hretT⟩ := id hent
  obtain ⟨h14t, h15t, hdi, hok, hrep, hlive, hnames, hwk, hno, hlim, hlo32, hf, hres⟩ := id hargsT
  obtain ⟨hsacc, heacc, hH, h56, hwN, hSA⟩ := id haccT
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  have hrlt := t.regs.rsp.toBitVec.isLt
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hneed : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have e40 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; bv_omega
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hSA.below (n := 48) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
    exact this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hR5 : RdOK s.regs.rsp.toBitVec 48 := by
    rw [hsp]; exact RdOK.of_wr (hSA.2.2.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia))
  have hc : MeetsW (crGoBelowX (ansT x) (x.h + 1)) (FullC (ansT x)) 0 (Kraken.Labels.label! "cr_go") :=
    fun y R' ra' t' hcall hargs hacc hstk => hgo y R' ra' t' hcall hargs.1 hacc hstk
  have hmk : ∀ h v, x.st.node? h = some (.e v) → x.st.resBit h = true → crAns x.st x.V (litN x.st x.V x.hs) (litS x.st x.V x.hs) h = some true := by
    intro h v _ hb
    have h1 := marks_of_rbase hok.wf hres hb
    rw [natLitH_eq_litN hwk, litFlagsH_eq_litS hwk] at h1
    exact h1
  obtain ⟨Fc, hFc⟩ := goMem_num x R ra t x.f
  refine wpS_label ?_
  refine ConLecheX86.F2.Prove.Walk.Wn.wpS_save (S := x.S) (c := c) (F := Fc) h14s hsacc.state (Entails.of_eq (hFc c)) ?_
  have hmo : MOK (ansT x) (ConLecheX86.F2.Prove.Walk.Wn.setKept c c.wk.ents) := hmo.kept _
  generalize ConLecheX86.F2.Prove.Walk.Wn.setKept c c.wk.ents = c at hmo ⊢
  refine ConLecheX86.F2.Prove.Walk.Wn.wpS_entsZero (S := x.S) (c := c) (F := Fc) h14s hsacc.state (entails_refl _) ?_
  rw [← hFc]
  have hmo : MOK (ansT x) (ConLecheX86.F2.Prove.Walk.Wn.setEnts c 0#32) := hmo.ents _
  generalize ConLecheX86.F2.Prove.Walk.Wn.setEnts c 0#32 = c at hmo ⊢
  have hcell : WrOK (s.regs.r14.toBitVec + 3920#64) 8 := by rw [h14s]; exact hsacc.state.sub 3920 8 (by decide)
  have hne : (s.regs.rsp.toBitVec - 8#64 == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this; lia
  unfold GoMem CellD
  rw [← h14s, ← hsp]
  xstep 2
  refine wpS_callCrDoor (y := goX x c) (nst := c) (fu := x.f) (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (Sv t ∗ R))
    (by xtgt) hc hleaf hcell ?_ h14s h15s h12 hrdi hok hrep hlive hnames (crAns_spec hok.wf hmk) hmo
    hlim hf (Nat.lt_succ_self _) hsacc heacc hH h56 hwN hneed harea hal0 hdf ?_ ?_ ?_
  · simp only [CrCells, goX]
    rw [← h14s]
    xent
  ·
    intro s2 b nst' f' hb hrax2 hm' hn' hf'
    xstep 2
    all_goals try (exfalso; have h : (s.regs.rsp.toBitVec - 8#64) = 0#64 := by assumption
                   rw [h] at hne; exact absurd hne (by decide))
    obtain ⟨Z, hZ⟩ := crCells_num (goX x c) f' s.regs.rsp.toBitVec
    rw [hZ]
    refine ConLecheX86.F2.Prove.Walk.Wn.wpS_giveBack (S := x.S) (c := nst') h14s hsacc.state (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    rw [← sepConj_assoc, show NumCells x.S _ ∗ Z = _ from (hZ _).symm]
    have hno' : NumOK (ConLecheX86.F2.Prove.Walk.Wn.setEnts nst' nst'.wk.kept) := ConLecheX86.F2.Prove.Walk.Wn.setEnts_ok hm'.ok _
    generalize ConLecheX86.F2.Prove.Walk.Wn.setEnts nst' nst'.wk.kept = nst' at hno' ⊢
    rw [sv_up hsp, e40]
    generalize hK : CrCells (goX x c) nst' f' s.regs.rsp.toBitVec = K
    xrun hk
    xend
    refine top_ret (x := x) (R := R) (ra := ra) (t := t) nst' f' ?_ ?_ ?_ hkept ⟨hno', hf'⟩ ?_ (by lia) ?_
    · show s.regs.rsp.toBitVec + 48#64 = _
      rw [hsp]; bv_omega
    · rfl
    · exact ⟨rfl, rfl, rfl, rfl, h14, h15⟩
    · exact ⟨b, (constsResolveH_eq_lit hwk x.h).trans hb, hrax2⟩
    · refine Satisfies.mono ?_ hm
      unfold GoMem CellD
      rw [← hsp, show CrCells x nst' f' s.regs.rsp.toBitVec = K from hK, sv_up hsp, e40, ← h14s]
      refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ (s.regs.rsp.toBitVec - 8#64))))))
      xent
  ·
    intro s2 nst' f' h1 h2 h3 h4 hm' hn' hf'
    have h14c : WrOK (s2.regs.r14.toBitVec + 3920#64) 8 := by rw [h2]; exact hcell
    rw [show s.regs.r14 = s2.regs.r14 from h2.symm]
    xstep 2
    all_goals try (exfalso; have h : (0#64 == 0#64) = false := by assumption
                   exact absurd h (by decide))
    xcut (.full nst' f')
    · exact ⟨⟨by rw [h1]; exact hsp, h2.trans h14, h3.trans h15, h4, hkept⟩, hent, hm'.ok, hf'⟩
    · refine Satisfies.mono ?_ hm
      unfold GoMem CellD
      rw [← hsp, ← h14s, ← h2]
      refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ 0#64)))))
      show CrCells x nst' f' s.regs.rsp.toBitVec ∗ _ ⊢ _
      generalize CrCells x nst' f' s.regs.rsp.toBitVec = K
      generalize Sv t = V
      xent
  · intro ra' a' s' hg hm'
    have hg' := GiveUpAt.trans (t := t) hg.1 h14 h15 hkept
    repeat (first | exact Runs.done (Or.inl (top_end ⟨hg', hg.2⟩ hm')) | replace hm' := top_absorb hm')

theorem crTop_meetsW {k : Nat} (hk : XInfixAt code k) {kl : Nat} (hleaf : XInfixAt leafCode kl)
    (hcl : clearC.Meets 16 (Kraken.Labels.label! "wk_clear"))
    (hgo : ∀ ans, MeetsW (crGoX ans) (FullC ans) 0 (Kraken.Labels.label! "cr_go")) :
    MeetsW crTopD BackD 0 (Kraken.Labels.label! "consts_resolve__door") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (topCuts x R ra t).runs_label
    (fun
      | .entry => r_entry hk hcl x R ra t
      | .go c => r_go hk x hleaf (hgo _) R ra t c
      | .full c f => r_full hk x R ra t c f)
    .entry rfl ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs.1, hacc, hargs.2, hal, hstk.ret (by decide)⟩
    hmem

end ConLecheX86.F2.Prove.F9.Cr.Top
