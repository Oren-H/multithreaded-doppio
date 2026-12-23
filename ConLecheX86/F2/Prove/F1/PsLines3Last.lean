import ConLecheX86.F2.Prove.F1.PsLines3Arg
import ConLecheX86.F2.Prove.F1.PsLines3Tab
import ConLecheX86.F2.Prove.F1.PsLines3Fn
import ConLecheX86.F2.Prove.F1.PsLines3Short
import ConLecheX86.F2.Prove.F1.PsLines3Ie
import ConLecheX86.F2.Prove.F1.PsLines3Any
import ConLecheX86.F2.Prove.F1.PsLines3NOld
import ConLecheX86.F2.Prove.F1.PsLines3ExitZ
import ConLecheX86.F2.Prove.F1.PsLines4Ie
import ConLecheX86.F2.Prove.F1.PsLines3Wrap
import ConLecheX86.F2.Prove.F1.PsLines4Fn
import ConLecheX86.F2.Prove.F1.PsLines4On
import ConLecheX86.F2.Prove.F1.PsLines4Arg
import ConLecheX86.F2.Prove.F1.PsLines4Tab
import ConLecheX86.F2.Prove.F1.PsLines3WrapZ
import ConLecheX86.F2.Prove.F1.PsLines4Short
import ConLecheX86.F2.Prove.F1.PsLines3End
import ConLecheX86.F2.Prove.F1.PsLines5End
import ConLecheX86.F2.Prove.F1.PsLines3In

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView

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

/-- A cut inside a line, of measure at most the loop's head at line `j0`: the line is not before `j0`. -/
theorem line_ge {n j j0 c : Nat} (hj : j < n) (h : (2 ^ 33 + 40) * (n - j) + c ≤ (2 ^ 33 + 40) * (n - j0) + 20) : j0 ≤ j := by omega

/-- With more than the head's measure behind the line's, the line is behind `j0`. -/
theorem line_gt {n j j0 c : Nat} (hj : j < n) (hc : 20 < c) (h : (2 ^ 33 + 40) * (n - j) + c ≤ (2 ^ 33 + 40) * (n - j0) + 20) : j0 < j := by omega

variable {V : Tables2} {W : RestView} [XHost]

section
variable {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64}
  {t : MachineData} {T : MachineState → Prop} {j0 : Nat}

/-- **The loop for six to eight digits**: from every cut of measure at most the head's at line `j0` every run reaches `T`. -/
theorem x_runs {k : Nat} (hk : XInfixAt lcode k) (hLG : LGKeep LG) (hV : TablesKeep2 V)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152)
    (hgen : ∀ j p q, j0 ≤ j → j < x.ls.length → GenH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T)
    (hon : ∀ j p q, j0 ≤ j → j < x.ls.length → OnH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T)
    (hfn : ∀ j p q, j0 ≤ j → j < x.ls.length → FnreadH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T)
    (hie : ∀ j p q, j0 ≤ j → j < x.ls.length → IeH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T)
    (hmk : ∀ j p q, j0 ≤ j → j < x.ls.length → AppMkH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T)
    (hcarry : ∀ j p q, j0 < j → j < x.ls.length → CarryH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T)
    (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8) (i : XCut V W) (s : MachineData) (hP : (xcuts LG room dc x R ra t n).P i s)
    (hle : (xcuts LG room dc x R ra t n).meas i s ≤ (2 ^ 33 + 40) * (x.ls.length - j0) + 20) :
    Runs ((xcuts LG room dc x R ra t n).addr i) s T := by
  refine runs_trans (runs_below (xcuts LG room dc x R ra t n) (post := fun st => Runs st.pc st.data T) _ (fun i s hp hle => ?_) i s hP hle) fun _ h => h
  have hrd := RdOK.of_wr hLP
  cases i with
  | on j p q g c0 => exact x_on hk LG room dc x R ra t n h6 h8 hLP j p q g c0 s hp
  | arg j p q g c0 => exact x_arg hk LG room dc x R ra t n h6 h8 hLP j p q g c0 s hp
  | tab j p q g c0 => exact x_tab hk LG room dc x R ra t n h6 h8 hLP j p q g c0 s hp
  | fnum2 j p q g c0 P a => exact x_fnum2 hk LG room dc x R ra t n h6 h8 hLP j p q g c0 P a s hp
  | ie1 j p q g c0 P a f => exact x_ie1 hk LG hLG room dc hV x R ra t n h6 h8 hLP j p q g c0 P a f s hp
  | ie2 j p q g c0 P a f => exact x_ie2 hk LG room dc x R ra t n h6 h8 hLP j p q g c0 P a f s hp
  | fshort1 j p q g c0 P a => exact x_fshort1 hk LG room dc x R ra t n h6 h8 hLP j p q g c0 P a s hp
  | fshort2 j p q g c0 P a => exact x_fshort2 hk LG room dc x R ra t n h6 h8 hLP j p q g c0 P a s hp
  | any j p q g c0 a f => exact x_any hk LG hLG room dc hV x R ra t n h6 h8 hrd j p q g c0 a f s hp
  | nold j p q g c0 a f => exact x_nold hk LG hLG room dc hV x R ra t n j p q g c0 a f s hp
  | nmade j p q g e h p' q' => exact x_nmade hk LG room dc x R ra t n h6 h8 hrd j p q g e h p' q' s hp
  | wrap j p q g c0 => exact x_wrap hk LG room dc x R ra t n h6 h8 hLP j p q g c0 s hp
  | carry j p q g c0 => exact x_carry hk LG room dc x R ra t n h6 h8 j p q g c0 (hcarry j p q (line_gt hp.1.2.1 (by decide) hle) hp.1.2.1) s hp
  | noroom j p q g => exact x_noroom hk LG room dc x R ra t n h6 h8 j p q g (hon j p q (line_ge hp.2.1 hle) hp.2.1) s hp
  | ffar j p q g c0 P a => exact x_ffar hk LG room dc x R ra t n h6 h8 j p q g c0 P a (hfn j p q (line_ge hp.1.lt hle) hp.1.lt) s hp
  | out j p q g c0 P a f => exact x_out hk LG room dc x R ra t n h6 h8 j p q g c0 P a f (hie j p q (line_ge hp.1.lt hle) hp.1.lt) s hp
  | fin j p q g c0 P a f => exact x_end hk LG room dc x R ra t n h6 h8 j p q g c0 P a f (hmk j p q (line_ge hp.1.lt hle) hp.1.lt) s hp
  | gen j p q g c0 => exact x_gen hk LG room dc x R ra t n h6 h8 j p q g c0 (hgen j p q (line_ge (LpSt.lt hp) hle) (LpSt.lt hp)) s hp
  | slow j p q g c0 => exact x_slow hk LG room dc x R ra t n h6 h8 j p q g c0 (hon j p q (line_ge (LpSt.lt hp) hle) (LpSt.lt hp)) s hp

/-- **The loop for nine digits**, the same. -/
theorem z_runs {k : Nat} (hk : XInfixAt lcode k) (hLG : LGKeep LG) (hV : TablesKeep2 V)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152)
    (hgen : ∀ j p q, j0 ≤ j → j < x.ls.length → GenH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T)
    (hon : ∀ j p q, j0 ≤ j → j < x.ls.length → OnH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T)
    (hfn : ∀ j p q, j0 ≤ j → j < x.ls.length → FnreadH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T)
    (hie : ∀ j p q, j0 ≤ j → j < x.ls.length → IeH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T)
    (hmk : ∀ j p q, j0 ≤ j → j < x.ls.length → AppMkH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T)
    (hcarry : ∀ j p q, j0 < j → j < x.ls.length → CarryH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T)
    (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v) (i : ZCut V W) (s : MachineData) (hP : (zcuts LG room dc x R ra t w v).P i s)
    (hle : (zcuts LG room dc x R ra t w v).meas i s ≤ (2 ^ 33 + 40) * (x.ls.length - j0) + 20) :
    Runs ((zcuts LG room dc x R ra t w v).addr i) s T := by
  refine runs_trans (runs_below (zcuts LG room dc x R ra t w v) (post := fun st => Runs st.pc st.data T) _ (fun i s hp hle => ?_) i s hP hle) fun _ h => h
  have hrd := RdOK.of_wr hLP
  cases i with
  | on j p q g c0 => exact z_on hk LG room dc x R ra t w v hLP j p q g c0 s hp
  | arg j p q g c0 => exact z_arg hk LG room dc x R ra t w v hLP j p q g c0 s hp
  | tab j p q g c0 => exact z_tab hk LG room dc x R ra t w v hLP j p q g c0 s hp
  | fnum2 j p q g c0 P a => exact z_fnum2 hk LG room dc x R ra t w v hLP j p q g c0 P a s hp
  | ie1 j p q g c0 P a f => exact z_ie1 hk LG hLG room dc hV x R ra t w v hLP j p q g c0 P a f s hp
  | ie2 j p q g c0 P a f => exact z_ie2 hk LG room dc x R ra t w v hLP j p q g c0 P a f s hp
  | fshort1 j p q g c0 P a => exact z_fshort1 hk LG room dc x R ra t w v hLP j p q g c0 P a s hp
  | fshort2 j p q g c0 P a => exact z_fshort2 hk LG room dc x R ra t w v hLP j p q g c0 P a s hp
  | any j p q g c0 a f => exact z_any hk LG hLG room dc hV x R ra t w v hrd j p q g c0 a f s hp
  | nold j p q g c0 a f => exact z_nold hk LG hLG room dc hV x R ra t w v j p q g c0 a f s hp
  | nmade j p q g e h p' q' => exact z_nmade hk LG room dc x R ra t w v hrd j p q g e h p' q' s hp
  | wrap j p q g c0 => exact z_wrap hk LG room dc x R ra t w v hLP j p q g c0 s hp
  | carry j p q g c0 => exact z_carry hk LG room dc x R ra t w v hwv j p q g c0 (hcarry j p q (line_gt hp.1.2.1 (by decide) hle) hp.1.2.1) s hp
  | noroom j p q g => exact z_noroom hk LG room dc x R ra t w v hwv j p q g (hon j p q (line_ge hp.2.1 hle) hp.2.1) s hp
  | ffar j p q g c0 P a => exact z_ffar hk LG room dc x R ra t w v hwv j p q g c0 P a (hfn j p q (line_ge hp.1.lt hle) hp.1.lt) s hp
  | out j p q g c0 P a f => exact z_out hk LG room dc x R ra t w v hwv j p q g c0 P a f (hie j p q (line_ge hp.1.lt hle) hp.1.lt) s hp
  | fin j p q g c0 P a f => exact z_end hk LG room dc x R ra t w v hwv j p q g c0 P a f (hmk j p q (line_ge hp.1.lt hle) hp.1.lt) s hp
  | gen j p q g c0 => exact z_gen hk LG room dc x R ra t w v hwv j p q g c0 (hgen j p q (line_ge (LpSt.lt hp) hle) (LpSt.lt hp)) s hp
  | slow j p q g c0 => exact z_slow hk LG room dc x R ra t w v hwv j p q g c0 (hon j p q (line_ge (LpSt.lt hp) hle) (LpSt.lt hp)) s hp

end

/-- **THE LOOP STANDS**: from its entry every run reaches what the ways out reach. -/
theorem loop_stands {k : Nat} (hk : XInfixAt lcode k) : LoopStatement V W := by
  intro LG hLG hV room dc x R ra t T j0 hLP hgen hon hfn hie hmk hcarry _ p q g s hF hlive hm
  have hj := hF.lt
  have hX := fun n h6 h8 => x_runs (LG := LG) (room := room) (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (T := T) (j0 := j0) hk hLG hV hLP hgen hon hfn hie hmk hcarry n h6 h8
  have hZ := fun w v hwv => z_runs (LG := LG) (room := room) (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (T := T) (j0 := j0) hk hLG hV hLP hgen hon hfn hie hmk hcarry w v hwv
  refine re_runs hk LG room dc x R ra t j0 p q hLP (hgen j0 p q (Nat.le_refl _) hj) (hon j0 p q (Nat.le_refl _) hj) (fun n h6 h8 g c0 s hP => ?_)
    (fun n h6 h8 g s hP => ?_) (fun w v hwv g c0 s hP => ?_) (fun w v hwv g s hP => ?_) g s hF hlive hm
  · exact hX n h6 h8 (.on j0 p q g c0) s hP (Nat.le_refl _)
  · exact hX n h6 h8 (.noroom j0 p q g) s hP (Nat.add_le_add_left (by decide) _)
  · exact hZ w v hwv (.on j0 p q g c0) s hP (Nat.le_refl _)
  · exact hZ w v hwv (.noroom j0 p q g) s hP (Nat.add_le_add_left (by decide) _)

end ConLecheX86.F2.Prove.F1.PsLines2
