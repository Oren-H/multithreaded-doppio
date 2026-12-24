import ConLecheX86.Plain.F2.Prove.F1.PsLines3Last

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.Canon

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

section
variable (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
  (ra : Int64) (t : MachineData) (T : MachineState → Prop) (j0 : Nat)

/-- A lambda's or an arrow's line in the loop for six to eight digits: it stands when the line behind it does. -/
def OneX (kw : List UInt8) (lab : String) : Prop := ∀ n, 6 ≤ n → n ≤ 8 → ∀ j, j0 ≤ j →
  (j + 1 < x.ls.length → NextX LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t (j + 1) T n) →
    LpH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j T kw lab n (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n)

/-- The same for nine digits. -/
def OneZ (kw : List UInt8) (lab : String) : Prop := ∀ w v, LpSet w v → ∀ j, j0 ≤ j →
  (j + 1 < x.ls.length → NextZ LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t (j + 1) T w v) →
    LpH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j T kw lab 9 w v

end

section
variable {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64}
  {t : MachineData} {T : MachineState → Prop} {j0 : Nat}

/-- Behind the entry's line every kind of next line stands, for six to eight digits. -/
theorem nextx_all {k : Nat} (hk : XInfixAt lcode k) (hLG : LGKeep LG) (hV : TablesKeep2 V) (hA : RdLoopAcc t.regs.r14.toBitVec)
    (hO : Outs LG room dc x ra t T j0 (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R)))
    (hl : OneX LG room dc x R ra t T j0 kLamW "ps_plain__kl") (hp : OneX LG room dc x R ra t T j0 kPiW "ps_plain__kp") (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8) :
    ∀ j, j0 < j → j < x.ls.length → NextX LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j T n := by
  have h : ∀ m j, x.ls.length - j ≤ m → j0 < j → j < x.ls.length → NextX LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j T n := by
    intro m
    induction m with
    | zero => intro j h1 h2 h3; omega
    | succ m ih =>
      intro j h1 h2 h3
      have hN : ∀ j', j < j' → j' < x.ls.length → NextX LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j' T n :=
        fun j' h4 h5 => ih j' (by omega) (Nat.lt_trans h2 h4) h5
      have hle := Nat.le_of_lt h2
      have hcar := x_carry_runs hk hLG hV hA.1 hA.2.1 hO n h6 h8 j h2 hN
      have hlam := hl n h6 h8 j hle fun h => hN _ (Nat.lt_succ_self _) h
      have hpi := hp n h6 h8 j hle fun h => hN _ (Nat.lt_succ_self _) h
      have hnx := fun p q => hO.next j p q h2 (Nat.le_of_lt h3)
      exact ⟨x_head_runs hk hLG hV hA.1 hA.2.1 hO n h6 h8 j hle hN, x_wrap_runs hk hLG hV hA.1 hA.2.1 hO n h6 h8 j h2 hN,
        hlam, kl_wrap hk LG room dc x _ ra t n (by omega) (by omega) (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) (Or.inr ⟨n, h6, h8, rfl, rfl⟩) hA.1 j hlam hcar hnx,
        hpi, kp_wrap hk LG room dc x _ ra t n (by omega) (by omega) (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) (Or.inr ⟨n, h6, h8, rfl, rfl⟩) hA.1 j hpi hcar hnx⟩
  exact fun j h1 h2 => h _ j (Nat.le_refl _) h1 h2

/-- Behind the entry's line every kind of next line stands, for nine. -/
theorem nextz_all {k : Nat} (hk : XInfixAt lcode k) (hLG : LGKeep LG) (hV : TablesKeep2 V) (hA : RdLoopAcc t.regs.r14.toBitVec)
    (hO : Outs LG room dc x ra t T j0 (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R)))
    (hl : OneZ LG room dc x R ra t T j0 kLamW "ps_plain__ql") (hp : OneZ LG room dc x R ra t T j0 kPiW "ps_plain__qp") (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v) :
    ∀ j, j0 < j → j < x.ls.length → NextZ LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j T w v := by
  have h : ∀ m j, x.ls.length - j ≤ m → j0 < j → j < x.ls.length → NextZ LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j T w v := by
    intro m
    induction m with
    | zero => intro j h1 h2 h3; omega
    | succ m ih =>
      intro j h1 h2 h3
      have hN : ∀ j', j < j' → j' < x.ls.length → NextZ LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j' T w v :=
        fun j' h4 h5 => ih j' (by omega) (Nat.lt_trans h2 h4) h5
      have hle := Nat.le_of_lt h2
      have hcar := z_carry_runs hk hLG hV hA.1 hA.2.1 hO w v hwv j h2 hN
      have hlam := hl w v hwv j hle fun h => hN _ (Nat.lt_succ_self _) h
      have hpi := hp w v hwv j hle fun h => hN _ (Nat.lt_succ_self _) h
      have hnx := fun p q => hO.next j p q h2 (Nat.le_of_lt h3)
      exact ⟨z_head_runs hk hLG hV hA.1 hA.2.1 hO w v hwv j hle hN, z_wrap_runs hk hLG hV hA.1 hA.2.1 hO w v hwv j h2 hN,
        hlam, ql_wrap hk LG room dc x _ ra t 9 (by omega) (by omega) w v hwv hA.1 j hlam hcar hnx,
        hpi, qp_wrap hk LG room dc x _ ra t 9 (by omega) (by omega) w v hwv hA.1 j hpi hcar hnx⟩
  exact fun j h1 h2 => h _ j (Nat.le_refl _) h1 h2

/-- **THE LOOPS STAND WHEN THEIR LINES DO.** -/
theorem loops_close {k : Nat} (hk : XInfixAt lcode k) (hLG : LGKeep LG) (hV : TablesKeep2 V) (hA : RdLoopAcc t.regs.r14.toBitVec)
    (hO : Outs LG room dc x ra t T j0 (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R)))
    (hkl : OneX LG room dc x R ra t T j0 kLamW "ps_plain__kl") (hkp : OneX LG room dc x R ra t T j0 kPiW "ps_plain__kp")
    (hql : OneZ LG room dc x R ra t T j0 kLamW "ps_plain__ql") (hqp : OneZ LG room dc x R ra t T j0 kPiW "ps_plain__qp") :
    (∀ p q, ReH LG room dc x (LpInv t.regs.r14.toBitVec ∗ KtCells t.regs.r14.toBitVec ∗ R) ra t j0 p q T) ∧
    (∀ n, 6 ≤ n → n ≤ 8 → LpH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j0 T kLamW "ps_plain__kl" n (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∧
      LpH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j0 T kPiW "ps_plain__kp" n (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n)) ∧
    (∀ w v, LpSet w v → LpH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j0 T kLamW "ps_plain__ql" 9 w v ∧
      LpH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j0 T kPiW "ps_plain__qp" 9 w v) := by
  have hX := fun n h6 h8 => nextx_all hk hLG hV hA hO hkl hkp n h6 h8
  have hZ := fun w v hwv => nextz_all hk hLG hV hA hO hql hqp w v hwv
  refine ⟨fun p q => ?_, fun n h6 h8 => ⟨hkl n h6 h8 j0 (Nat.le_refl _) fun h => hX n h6 h8 _ (Nat.lt_succ_self _) h,
    hkp n h6 h8 j0 (Nat.le_refl _) fun h => hX n h6 h8 _ (Nat.lt_succ_self _) h⟩,
    fun w v hwv => ⟨hql w v hwv j0 (Nat.le_refl _) fun h => hZ w v hwv _ (Nat.lt_succ_self _) h, hqp w v hwv j0 (Nat.le_refl _) fun h => hZ w v hwv _ (Nat.lt_succ_self _) h⟩⟩
  intro g s hF hlive hm
  have hj := hF.lt
  refine re_runs hk LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j0 p q hA.1 (hO.gen j0 p q (Nat.le_refl _) hj) (hO.on j0 p q (Nat.le_refl _) hj)
    (fun n h6 h8 g c0 t0 s hP => ?_) (fun n h6 h8 g s hP => ?_) (fun w v hwv g c0 t0 s hP => ?_) (fun w v hwv g s hP => ?_) g s hF hlive hm
  · exact x_runs hk hLG hV hA.1 hA.2.1 hO n h6 h8 j0 20 (Nat.le_refl _) (by decide) (Or.inr (Nat.le_refl _)) (hX n h6 h8) (.on j0 p q g c0 t0) s hP (Nat.le_refl _)
  · exact x_runs hk hLG hV hA.1 hA.2.1 hO n h6 h8 j0 20 (Nat.le_refl _) (by decide) (Or.inr (Nat.le_refl _)) (hX n h6 h8) (.noroom j0 p q g) s hP (Nat.add_le_add_left (by decide) _)
  · exact z_runs hk hLG hV hA.1 hA.2.1 hO w v hwv j0 20 (Nat.le_refl _) (by decide) (Or.inr (Nat.le_refl _)) (hZ w v hwv) (.on j0 p q g c0 t0) s hP (Nat.le_refl _)
  · exact z_runs hk hLG hV hA.1 hA.2.1 hO w v hwv j0 20 (Nat.le_refl _) (by decide) (Or.inr (Nat.le_refl _)) (hZ w v hwv) (.noroom j0 p q g) s hP (Nat.add_le_add_left (by decide) _)

end

def LineX (V : Tables2) (W : RestView) (kw : List UInt8) (lab old : String) : Prop :=
  ∀ (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (_ : LGKeep LG) (_ : TablesKeep2 V) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (T : MachineState → Prop) (_ : RdLoopAcc t.regs.r14.toBitVec) (n : Nat) (_ : 6 ≤ n) (_ : n ≤ 8) (j : Nat),
    (∀ p q, LnOldH LG room dc x (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t j T kw old p q) →
    (∀ p q, StepH LG room dc x (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (j + 1) T p q) →
    (j + 1 < x.ls.length → NextX LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t (j + 1) T n) →
    LpH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j T kw lab n (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n)

/-- The same for nine digits. -/
def LineZ (V : Tables2) (W : RestView) (kw : List UInt8) (lab old : String) : Prop :=
  ∀ (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (_ : LGKeep LG) (_ : TablesKeep2 V) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (T : MachineState → Prop) (_ : RdLoopAcc t.regs.r14.toBitVec) (w : BitVec 32) (v : BitVec 64) (_ : LpSet w v) (j : Nat),
    (∀ p q, LnOldH LG room dc x (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t j T kw old p q) →
    (∀ p q, StepH LG room dc x (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (j + 1) T p q) →
    (j + 1 < x.ls.length → NextZ LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t (j + 1) T w v) →
    LpH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j T kw lab 9 w v

/-- **THE STATEMENT OF THE LOOPS from their four kinds of lines.** -/
theorem loops_of_lines {k : Nat} (hk : XInfixAt lcode k) (hkl : LineX V W kLamW "ps_plain__kl" "ps_plain__lam_old") (hkp : LineX V W kPiW "ps_plain__kp" "ps_plain__pi_old")
    (hql : LineZ V W kLamW "ps_plain__ql" "ps_plain__lam_old") (hqp : LineZ V W kPiW "ps_plain__qp" "ps_plain__pi_old") : LoopStatement V W := by
  intro LG hLG hV room dc x R ra t T j0 hA hO
  exact loops_close hk hLG hV hA hO
    (fun n h6 h8 j hj hN p q g c0 t0 s hS hm => hkl LG hLG hV room dc x R ra t T hA n h6 h8 j (fun p q => hO.lam j p q hj hS.lt)
      (fun p q => hO.step (j + 1) p q (Nat.lt_succ_of_le hj) hS.lt) hN p q g c0 t0 s hS hm)
    (fun n h6 h8 j hj hN p q g c0 t0 s hS hm => hkp LG hLG hV room dc x R ra t T hA n h6 h8 j (fun p q => hO.pi j p q hj hS.lt)
      (fun p q => hO.step (j + 1) p q (Nat.lt_succ_of_le hj) hS.lt) hN p q g c0 t0 s hS hm)
    (fun w v hwv j hj hN p q g c0 t0 s hS hm => hql LG hLG hV room dc x R ra t T hA w v hwv j (fun p q => hO.lam j p q hj hS.lt)
      (fun p q => hO.step (j + 1) p q (Nat.lt_succ_of_le hj) hS.lt) hN p q g c0 t0 s hS hm)
    (fun w v hwv j hj hN p q g c0 t0 s hS hm => hqp LG hLG hV room dc x R ra t T hA w v hwv j (fun p q => hO.pi j p q hj hS.lt)
      (fun p q => hO.step (j + 1) p q (Nat.lt_succ_of_le hj) hS.lt) hN p q g c0 t0 s hS hm)

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
