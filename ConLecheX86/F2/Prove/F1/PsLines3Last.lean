import ConLecheX86.F2.Prove.F1.PsLines3Arg
import ConLecheX86.F2.Prove.F1.PsLines3Tab
import ConLecheX86.F2.Prove.F1.PsLines3Fn
import ConLecheX86.F2.Prove.F1.PsLines3Short
import ConLecheX86.F2.Prove.F1.PsLines3Ie
import ConLecheX86.F2.Prove.F1.PsLines3Any
import ConLecheX86.F2.Prove.F1.PsLines3NOld
import ConLecheX86.F2.Prove.F1.PsLines3NMade
import ConLecheX86.F2.Prove.F1.PsLines3EndK
import ConLecheX86.F2.Prove.F1.PsLines3End
import ConLecheX86.F2.Prove.F1.PsLines3ExitZ
import ConLecheX86.F2.Prove.F1.PsLines4Ie
import ConLecheX86.F2.Prove.F1.PsLines3Wrap
import ConLecheX86.F2.Prove.F1.PsLines4Fn
import ConLecheX86.F2.Prove.F1.PsLines4On
import ConLecheX86.F2.Prove.F1.PsLines4Arg
import ConLecheX86.F2.Prove.F1.PsLines4Tab
import ConLecheX86.F2.Prove.F1.PsLines3WrapZ
import ConLecheX86.F2.Prove.F1.PsLines4Short
import ConLecheX86.F2.Prove.F1.PsLines5End
import ConLecheX86.F2.Prove.F1.PsLines3In
import ConLecheX86.F2.Prove.F1.PsLines6Exit
import ConLecheX86.F2.Prove.F1.PsLines3Look
import ConLecheX86.F2.Prove.F1.PsLines3Short7
import ConLecheX86.F2.Prove.F1.PsLines4Prev

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.Canon

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

/-- **The fixpoint below a measure**: when the regions of the cuts of measure at most `M` hold, every run from such a cut reaches `post`. -/
theorem runs_below [XHost] {ι : Type} (C : Cuts ι) {post : MachineState → Prop} (M : Nat)
    (h : ∀ i s, C.pre i s → C.meas i s ≤ M → ∀ m, C.mem i s m → Runs (C.addr i) { s with dmem := m } (C.Tgt post (C.meas i s))) :
    ∀ i s, C.P i s → C.meas i s ≤ M → Runs (C.addr i) s post := by
  intro i s hp hle
  refine Cuts.runs { C with pre := fun i s => C.pre i s ∧ C.meas i s ≤ M } (fun i s hp m hm => ?_) i s ⟨⟨hp.1, hle⟩, hp.2⟩
  refine runs_trans (h i s hp.1 hp.2 m hm) fun st hst => Runs.done ?_
  rcases hst with hst | ⟨j, ha, hP, hlt⟩
  · exact Or.inl hst
  · exact Or.inr ⟨j, ha, ⟨⟨hP.1, Nat.le_of_lt (Nat.lt_of_lt_of_le hlt hp.2)⟩, hP.2⟩, hlt⟩

/-- A cut inside a line, of measure at most the loop's head or wrap at line `j1`: the line is not before `j1`. -/
theorem line_ge {n j j1 b c : Nat} (hb : b ≤ 24) (hj : j < n) (h : (2 ^ 33 + 40) * (n - j) + c ≤ (2 ^ 33 + 40) * (n - j1) + b) : j1 ≤ j := by lia

variable {V : Tables2} {W : RestView} [XHost] [LinesMore]

section
variable {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64}
  {t : MachineData} {T : MachineState → Prop} {j0 : Nat}

/-- **The loop for six to eight digits**: from every cut of measure at most `b` over line `j1` every run reaches `T`; `b` = 22 for the head, 24 for the wrap. -/
theorem x_runs {k : Nat} (hk : XInfixAt lcode k) (hLG : LGKeep LG) (hV : TablesKeep2 V)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) (hKt : WrOK (t.regs.r14.toBitVec + 2425240#64) 208)
    (hO : Outs LG room dc x ra t T j0 (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R))) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8) (j1 b : Nat) (hj0 : j0 ≤ j1) (hb : b ≤ 24)
    (hjb : j0 < j1 ∨ b ≤ 22) (hN : ∀ j, j1 < j → j < x.ls.length → NextX LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j T n)
    (i : XCut V W) (s : MachineData) (hP : (xcuts LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t n).P i s)
    (hle : (xcuts LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t n).meas i s ≤ (2 ^ 33 + 40) * (x.ls.length - j1) + b) :
    Runs ((xcuts LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t n).addr i) s T := by
  refine runs_trans (runs_below (xcuts LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t n) (post := fun st => Runs st.pc st.data T) _ (fun i s hp hle => ?_) i s hP hle) fun _ h => h
  have hrd := RdOK.of_wr hLP
  have hge : ∀ {j c : Nat}, j < x.ls.length → (2 ^ 33 + 40) * (x.ls.length - j) + c ≤ (2 ^ 33 + 40) * (x.ls.length - j1) + b → j1 ≤ j :=
    fun h1 h2 => line_ge hb h1 h2
  cases i with
  | on j p q g c0 t0 => exact x_on hk LG room dc x _ ra t n h6 h8 hLP j p q g c0 t0 s hp
  | arg j p q g c0 t0 => exact x_arg hk LG room dc x _ ra t n h6 h8 hLP j p q g c0 t0 s hp
  | tab j p q g c0 t0 => exact x_tab hk LG room dc x _ ra t n h6 h8 hLP j p q g c0 t0 s hp
  | digs j p q g c0 t0 => exact x_digs LG room dc x _ ra t n h6 h8 hLP j p q g c0 t0 s hp
  | tabin j p q g c0 t0 d i => exact x_tabin hk LG room dc x _ ra t n h6 h8 hLP j p q g c0 t0 d i s hp
  | prev j p q g c0 t0 P a => exact x_prev LG hLG room dc hV x _ ra t n h6 h8 hLP j p q g c0 t0 P a s hp
  | look j p q g c0 t0 a f =>
    have hj := (LpLine.next hp.1).1
    exact x_look hk LG hLG room dc hV x _ ra t n h6 h8 hrd j p q g c0 t0 a f
      (fun p' q' => hO.step (j + 1) p' q' (Nat.lt_succ_of_le (Nat.le_trans hj0 (hge (Nat.lt_of_succ_lt hj) hle))) (Nat.le_of_lt hj)) s hp
  | fnum2 j p q g c0 t0 P a => exact x_fnum2 hk LG room dc x _ ra t n h6 h8 hLP j p q g c0 t0 P a s hp
  | ie1 j p q g c0 t0 P a f => exact x_ie1 hk LG room dc x _ ra t n h6 h8 hLP j p q g c0 t0 P a f s hp
  | ie2 j p q g c0 t0 P a f => exact x_ie2 hk LG room dc x _ ra t n h6 h8 hLP j p q g c0 t0 P a f s hp
  | fshort1 j p q g c0 t0 P a => exact x_fshort1 hk LG room dc x _ ra t n h6 h8 hLP j p q g c0 t0 P a s hp
  | fshort2 j p q g c0 t0 P a => exact x_fshort2 hk LG room dc x _ ra t n h6 h8 hLP j p q g c0 t0 P a s hp
  | mk j p q g c0 t0 a f => exact x_mk hk LG hLG room dc hV x _ ra t n h6 h8 hrd j p q g c0 t0 a f s hp
  | any j p q g c0 t0 a f => exact x_any hk LG room dc x _ ra t n j p q g c0 t0 a f s hp
  | nold j p q g c0 t0 a f =>
    have hj := (LpLine.next hp.1).1
    exact x_nold hk LG hLG room dc hV x _ ra t n h6 h8 j p q g c0 t0 a f
      (fun p' q' => hO.step (j + 1) p' q' (Nat.lt_succ_of_le (Nat.le_trans hj0 (hge (Nat.lt_of_succ_lt hj) hle))) (Nat.le_of_lt hj)) s hp
  | nmade j p q g t0 e h p' q' => exact x_nmade hk LG room dc x _ ra t n h6 h8 hrd j p q g t0 e h p' q' s hp
  | wrap j p q g c0 t0 => exact x_wrap hk LG room dc x _ ra t n h6 h8 hLP j p q g c0 t0 s hp
  | carry j p q g c0 t0 =>
    have hj := hp.1.2.1
    have h1 : j0 < j := by
      rcases hjb with h | h
      · exact Nat.lt_of_lt_of_le h (hge hj hle)
      · have h2 : (2 ^ 33 + 40) * (x.ls.length - j) + 23 ≤ (2 ^ 33 + 40) * (x.ls.length - j1) + b := hle
        lia
    exact x_carry hk LG room dc x _ ra t n h6 h8 j p q g c0 t0 (hO.carry j p q h1 hj) s hp
  | noroom j p q g => exact x_noroom hk LG room dc x _ ra t n h6 h8 j p q g (hO.on j p q (Nat.le_trans hj0 (hge hp.2.1 hle)) hp.2.1) s hp
  | ffar j p q g c0 t0 P a => exact x_ffar hk LG room dc x _ ra t n h6 h8 j p q g c0 t0 P a s hp
  | ffar2 j p q g c0 t0 P a => exact x_ffar2 hk LG room dc x _ ra t n h6 h8 j p q g c0 t0 P a s hp
  | ffar3 j p q g c0 t0 P a => exact x_ffar3 hk LG room dc x _ ra t n h6 h8 j p q g c0 t0 P a (hO.fnread j p q (Nat.le_trans hj0 (hge hp.1.lt hle)) hp.1.lt) s hp
  | out j p q g c0 t0 P a f => exact x_out hk LG room dc x _ ra t n h6 h8 j p q g c0 t0 P a f (hO.ie j p q (Nat.le_trans hj0 (hge hp.1.lt hle)) hp.1.lt) s hp
  | fin j p q g c0 t0 P a f =>
    have hj := hge hp.1.lt hle
    exact x_end hk LG hLG room dc hV x R ra t n h6 h8 hrd hKt j p q g c0 t0 P a f (fun h => hN (j + 1) (Nat.lt_succ_of_le hj) h) s hp
  | finpi j p q g c0 t0 P a f =>
    have hj := hge hp.1.lt hle
    exact x_end_pi hk LG hLG room dc hV x R ra t n h6 h8 hrd hKt j p q g c0 t0 P a f (fun h => hN (j + 1) (Nat.lt_succ_of_le hj) h) s hp
  | finold j p q g c0 t0 P a f => exact x_finold hk LG room dc x _ ra t n h6 h8 j p q g c0 t0 P a f (hO.appmk j p q (Nat.le_trans hj0 (hge hp.1.lt hle)) hp.1.lt) s hp
  | gen j p q g c0 t0 => exact x_gen hk LG room dc x _ ra t n h6 h8 j p q g c0 t0 (hO.gen j p q (Nat.le_trans hj0 (hge (LpStW.lt hp) hle)) (LpStW.lt hp)) s hp
  | slow j p q g c0 t0 => exact x_slow hk LG room dc x _ ra t n h6 h8 j p q g c0 t0 (hO.on j p q (Nat.le_trans hj0 (hge (LpStW.lt hp) hle)) (LpStW.lt hp)) s hp

/-- From the head at line `j1`. -/
theorem x_head_runs {k : Nat} (hk : XInfixAt lcode k) (hLG : LGKeep LG) (hV : TablesKeep2 V)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) (hKt : WrOK (t.regs.r14.toBitVec + 2425240#64) 208)
    (hO : Outs LG room dc x ra t T j0 (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R))) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8) (j1 : Nat) (hj0 : j0 ≤ j1)
    (hN : ∀ j, j1 < j → j < x.ls.length → NextX LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j T n) :
    LpH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j1 T kApp0 "ps_lines__x_on" n (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) := by
  intro p q g c0 t0 s hS hm
  refine x_runs hk hLG hV hLP hKt hO n h6 h8 j1 22 hj0 (by decide) (Or.inr (Nat.le_refl _)) hN (.on j1 p q g c0 t0) s ⟨?_, ?_⟩ (Nat.le_refl _)
  · exact hS
  · exact hm

/-- From the wrap at line `j1`, a line behind the entry's. -/
theorem x_wrap_runs {k : Nat} (hk : XInfixAt lcode k) (hLG : LGKeep LG) (hV : TablesKeep2 V)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) (hKt : WrOK (t.regs.r14.toBitVec + 2425240#64) 208)
    (hO : Outs LG room dc x ra t T j0 (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R))) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8) (j1 : Nat) (hj0 : j0 < j1)
    (hN : ∀ j, j1 < j → j < x.ls.length → NextX LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j T n) :
    LpWrapH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j1 T kApp0 "ps_lines__x_wrap" n (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) := by
  intro p q g c0 t0 s hS hm
  refine x_runs hk hLG hV hLP hKt hO n h6 h8 j1 24 (Nat.le_of_lt hj0) (Nat.le_refl _) (Or.inl hj0) hN (.wrap j1 p q g c0 t0) s ⟨?_, ?_⟩ (Nat.le_refl _)
  · exact hS
  · exact hm

/-- From the carry at line `j1`, a line behind the entry's. -/
theorem x_carry_runs {k : Nat} (hk : XInfixAt lcode k) (hLG : LGKeep LG) (hV : TablesKeep2 V)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) (hKt : WrOK (t.regs.r14.toBitVec + 2425240#64) 208)
    (hO : Outs LG room dc x ra t T j0 (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R))) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8) (j1 : Nat) (hj0 : j0 < j1)
    (hN : ∀ j, j1 < j → j < x.ls.length → NextX LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j T n) :
    LpCarH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j1 T "ps_lines__x_carry" n (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) := by
  intro p q g c0 t0 s hS hm
  refine x_runs hk hLG hV hLP hKt hO n h6 h8 j1 24 (Nat.le_of_lt hj0) (Nat.le_refl _) (Or.inl hj0) hN (.carry j1 p q g c0 t0) s ⟨?_, ?_⟩ (Nat.add_le_add_left (by decide) _)
  · exact hS
  · exact hm

/-- **The loop for nine digits**: from every cut of measure at most `b` over line `j1` every run reaches `T`; `b` = 22 for the head, 24 for the wrap. -/
theorem z_runs {k : Nat} (hk : XInfixAt lcode k) (hLG : LGKeep LG) (hV : TablesKeep2 V)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) (hKt : WrOK (t.regs.r14.toBitVec + 2425240#64) 208)
    (hO : Outs LG room dc x ra t T j0 (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R))) (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v) (j1 b : Nat) (hj0 : j0 ≤ j1) (hb : b ≤ 24)
    (hjb : j0 < j1 ∨ b ≤ 22) (hN : ∀ j, j1 < j → j < x.ls.length → NextZ LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j T w v)
    (i : ZCut V W) (s : MachineData) (hP : (zcuts LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t w v).P i s)
    (hle : (zcuts LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t w v).meas i s ≤ (2 ^ 33 + 40) * (x.ls.length - j1) + b) :
    Runs ((zcuts LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t w v).addr i) s T := by
  refine runs_trans (runs_below (zcuts LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t w v) (post := fun st => Runs st.pc st.data T) _ (fun i s hp hle => ?_) i s hP hle) fun _ h => h
  have hrd := RdOK.of_wr hLP
  have hge : ∀ {j c : Nat}, j < x.ls.length → (2 ^ 33 + 40) * (x.ls.length - j) + c ≤ (2 ^ 33 + 40) * (x.ls.length - j1) + b → j1 ≤ j :=
    fun h1 h2 => line_ge hb h1 h2
  cases i with
  | on j p q g c0 t0 => exact z_on hk LG room dc x _ ra t w v hLP j p q g c0 t0 s hp
  | arg j p q g c0 t0 => exact z_arg hk LG room dc x _ ra t w v hLP j p q g c0 t0 s hp
  | tab j p q g c0 t0 => exact z_tab hk LG room dc x _ ra t w v hLP j p q g c0 t0 s hp
  | digs j p q g c0 t0 => exact z_digs LG room dc x _ ra t w v hLP j p q g c0 t0 s hp
  | tabin j p q g c0 t0 d i => exact z_tabin hk LG room dc x _ ra t w v hLP j p q g c0 t0 d i s hp
  | prev j p q g c0 t0 P a => exact z_prev LG hLG room dc hV x _ ra t w v hLP j p q g c0 t0 P a s hp
  | look j p q g c0 t0 a f =>
    have hj := (LpLine.next hp.1).1
    exact z_look hk LG hLG room dc hV x _ ra t w v hwv hrd j p q g c0 t0 a f
      (fun p' q' => hO.step (j + 1) p' q' (Nat.lt_succ_of_le (Nat.le_trans hj0 (hge (Nat.lt_of_succ_lt hj) hle))) (Nat.le_of_lt hj)) s hp
  | fnum2 j p q g c0 t0 P a => exact z_fnum2 hk LG room dc x _ ra t w v hLP j p q g c0 t0 P a s hp
  | ie1 j p q g c0 t0 P a f => exact z_ie1 hk LG room dc x _ ra t w v hLP j p q g c0 t0 P a f s hp
  | ie2 j p q g c0 t0 P a f => exact z_ie2 hk LG room dc x _ ra t w v hLP j p q g c0 t0 P a f s hp
  | fshort1 j p q g c0 t0 P a => exact z_fshort1 hk LG room dc x _ ra t w v hLP j p q g c0 t0 P a s hp
  | fshort2 j p q g c0 t0 P a => exact z_fshort2 hk LG room dc x _ ra t w v hLP j p q g c0 t0 P a s hp
  | mk j p q g c0 t0 a f => exact z_mk hk LG hLG room dc hV x _ ra t w v hrd j p q g c0 t0 a f s hp
  | any j p q g c0 t0 a f => exact z_any hk LG room dc x _ ra t w v j p q g c0 t0 a f s hp
  | nold j p q g c0 t0 a f =>
    have hj := (LpLine.next hp.1).1
    exact z_nold hk LG hLG room dc hV x _ ra t w v hwv j p q g c0 t0 a f
      (fun p' q' => hO.step (j + 1) p' q' (Nat.lt_succ_of_le (Nat.le_trans hj0 (hge (Nat.lt_of_succ_lt hj) hle))) (Nat.le_of_lt hj)) s hp
  | nmade j p q g t0 e h p' q' => exact z_nmade hk LG room dc x _ ra t w v hrd j p q g t0 e h p' q' s hp
  | wrap j p q g c0 t0 => exact z_wrap hk LG room dc x _ ra t w v hLP j p q g c0 t0 s hp
  | carry j p q g c0 t0 =>
    have hj := hp.1.2.1
    have h1 : j0 < j := by
      rcases hjb with h | h
      · exact Nat.lt_of_lt_of_le h (hge hj hle)
      · have h2 : (2 ^ 33 + 40) * (x.ls.length - j) + 23 ≤ (2 ^ 33 + 40) * (x.ls.length - j1) + b := hle
        lia
    exact z_carry hk LG room dc x _ ra t w v hwv j p q g c0 t0 (hO.carry j p q h1 hj) s hp
  | noroom j p q g => exact z_noroom hk LG room dc x _ ra t w v hwv j p q g (hO.on j p q (Nat.le_trans hj0 (hge hp.2.1 hle)) hp.2.1) s hp
  | ffar j p q g c0 t0 P a => exact z_ffar hk LG room dc x _ ra t w v hwv j p q g c0 t0 P a s hp
  | ffar2 j p q g c0 t0 P a => exact z_ffar2 hk LG room dc x _ ra t w v hwv j p q g c0 t0 P a s hp
  | ffar3 j p q g c0 t0 P a => exact z_ffar3 hk LG room dc x _ ra t w v hwv j p q g c0 t0 P a (hO.fnread j p q (Nat.le_trans hj0 (hge hp.1.lt hle)) hp.1.lt) s hp
  | out j p q g c0 t0 P a f => exact z_out hk LG room dc x _ ra t w v hwv j p q g c0 t0 P a f (hO.ie j p q (Nat.le_trans hj0 (hge hp.1.lt hle)) hp.1.lt) s hp
  | fin j p q g c0 t0 P a f =>
    have hj := hge hp.1.lt hle
    exact z_end hk LG hLG room dc hV x R ra t w v hrd hKt j p q g c0 t0 P a f (fun h => hN (j + 1) (Nat.lt_succ_of_le hj) h) s hp
  | finpi j p q g c0 t0 P a f =>
    have hj := hge hp.1.lt hle
    exact z_end_pi hk LG hLG room dc hV x R ra t w v hrd hKt j p q g c0 t0 P a f (fun h => hN (j + 1) (Nat.lt_succ_of_le hj) h) s hp
  | finold j p q g c0 t0 P a f => exact z_finold hk LG room dc x _ ra t w v hwv j p q g c0 t0 P a f (hO.appmk j p q (Nat.le_trans hj0 (hge hp.1.lt hle)) hp.1.lt) s hp
  | gen j p q g c0 t0 => exact z_gen hk LG room dc x _ ra t w v hwv j p q g c0 t0 (hO.gen j p q (Nat.le_trans hj0 (hge (LpStW.lt hp) hle)) (LpStW.lt hp)) s hp
  | slow j p q g c0 t0 => exact z_slow hk LG room dc x _ ra t w v hwv j p q g c0 t0 (hO.on j p q (Nat.le_trans hj0 (hge (LpStW.lt hp) hle)) (LpStW.lt hp)) s hp

/-- From the head at line `j1`. -/
theorem z_head_runs {k : Nat} (hk : XInfixAt lcode k) (hLG : LGKeep LG) (hV : TablesKeep2 V)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) (hKt : WrOK (t.regs.r14.toBitVec + 2425240#64) 208)
    (hO : Outs LG room dc x ra t T j0 (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R))) (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v) (j1 : Nat) (hj0 : j0 ≤ j1)
    (hN : ∀ j, j1 < j → j < x.ls.length → NextZ LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j T w v) :
    LpH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j1 T kApp0 "ps_lines__z_on" 9 w v := by
  intro p q g c0 t0 s hS hm
  refine z_runs hk hLG hV hLP hKt hO w v hwv j1 22 hj0 (by decide) (Or.inr (Nat.le_refl _)) hN (.on j1 p q g c0 t0) s ⟨?_, ?_⟩ (Nat.le_refl _)
  · exact hS
  · exact hm

/-- From the wrap at line `j1`, a line behind the entry's. -/
theorem z_wrap_runs {k : Nat} (hk : XInfixAt lcode k) (hLG : LGKeep LG) (hV : TablesKeep2 V)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) (hKt : WrOK (t.regs.r14.toBitVec + 2425240#64) 208)
    (hO : Outs LG room dc x ra t T j0 (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R))) (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v) (j1 : Nat) (hj0 : j0 < j1)
    (hN : ∀ j, j1 < j → j < x.ls.length → NextZ LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j T w v) :
    LpWrapH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j1 T kApp0 "ps_lines__z_wrap" 9 w v := by
  intro p q g c0 t0 s hS hm
  refine z_runs hk hLG hV hLP hKt hO w v hwv j1 24 (Nat.le_of_lt hj0) (Nat.le_refl _) (Or.inl hj0) hN (.wrap j1 p q g c0 t0) s ⟨?_, ?_⟩ (Nat.le_refl _)
  · exact hS
  · exact hm

/-- From the carry at line `j1`, a line behind the entry's. -/
theorem z_carry_runs {k : Nat} (hk : XInfixAt lcode k) (hLG : LGKeep LG) (hV : TablesKeep2 V)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) (hKt : WrOK (t.regs.r14.toBitVec + 2425240#64) 208)
    (hO : Outs LG room dc x ra t T j0 (LpInv t.regs.r14.toBitVec ∗ (KtCells t.regs.r14.toBitVec ∗ R))) (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v) (j1 : Nat) (hj0 : j0 < j1)
    (hN : ∀ j, j1 < j → j < x.ls.length → NextZ LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j T w v) :
    LpCarH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j1 T "ps_lines__z_carry" 9 w v := by
  intro p q g c0 t0 s hS hm
  refine z_runs hk hLG hV hLP hKt hO w v hwv j1 24 (Nat.le_of_lt hj0) (Nat.le_refl _) (Or.inl hj0) hN (.carry j1 p q g c0 t0) s ⟨?_, ?_⟩ (Nat.add_le_add_left (by decide) _)
  · exact hS
  · exact hm

end

end ConLecheX86.F2.Prove.F1.PsLines2
