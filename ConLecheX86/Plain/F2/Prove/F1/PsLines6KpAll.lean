import ConLecheX86.Plain.F2.Prove.F1.PsLines6KpHead
import ConLecheX86.Plain.F2.Prove.F1.PsLines6KpBody
import ConLecheX86.Plain.F2.Prove.F1.PsLines6KpEndT
import ConLecheX86.Plain.F2.Prove.F1.PsLines6KpEndA
import ConLecheX86.Plain.F2.Prove.F1.PsLines6KpEndL
import ConLecheX86.Plain.F2.Prove.F1.PsLines6KpEndO
import ConLecheX86.Plain.F2.Prove.F1.PsLines6Close
import ConLecheX86.Plain.F2.Prove.F1.PsLines6MidNmKp
import ConLecheX86.Plain.F2.Prove.F1.PsLines6MidTyKp

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- Behind the last line there is no state of a loop. -/
theorem nextLn_none {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64}
    {t : MachineData} {j : Nat} {T : MachineState → Prop} {X L P : String} {n : Nat} {w : BitVec 32} {v : BitVec 64} (hj : ¬ j < x.ls.length) :
    NextLn LG room dc x R ra t j T X L P n w v :=
  ⟨fun _ _ _ _ _ _ h => absurd h.lt hj, fun _ _ _ _ _ _ h => absurd h.1.2.1 hj, fun _ _ _ _ _ _ h => absurd h.lt hj, fun _ _ _ _ _ _ h => absurd h.1.2.1 hj,
    fun _ _ _ _ _ _ h => absurd h.lt hj, fun _ _ _ _ _ _ h => absurd h.1.2.1 hj⟩

/-- **An arrow line in the loop for six to eight digits.** -/
theorem kp_line {k : Nat} (hk : XInfixAt lcode k) :
    LineX V W kPiW "ps_plain__kp" "ps_plain__pi_old" := by
  intro LG hLG hV room dc x R ra t T hA n h6 h8 j hold hst hN p q g c0 t0 s hS hm
  have hN' : NextX LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t (j + 1) T n := by
    by_cases h : j + 1 < x.ls.length
    · exact hN h
    · exact nextLn_none h
  have hR : ∀ i, (Kpcuts LG room dc x R ra t n j p q c0 t0).Region (fun st => Runs st.pc st.data T) i := by
    intro i
    cases i with
    | head g => exact kp_head hk LG room dc x R ra t n h6 h8 hA j p q c0 t0 g
    | k2 g => exact kp_k2 hk LG room dc x R ra t n h6 h8 hA j p q c0 t0 g
    | k3 g => exact kp_k3 hk LG room dc x R ra t n h6 h8 hA j p q c0 t0 g
    | k4 g => exact kp_k4 hk LG room dc x R ra t n h6 h8 hA j p q c0 t0 g
    | body g bi => exact kp_body hk LG room dc x R ra t n h6 h8 hA j p q c0 t0 g bi
    | nmiss g bi P => exact kp_nmiss hk LG room dc x R ra t n hA j p q c0 t0 g bi P
    | nput g bi P d v2 => exact kp_nput hk LG room dc x R ra t n hA j p q c0 t0 g bi P d v2
    | name g bi P d v2 => exact kp_name hk LG room dc x R ra t n hA j p q c0 t0 g bi P d v2
    | tmiss g bi P => exact kp_tmiss hk LG room dc x R ra t n h6 h8 hA.1 j p q c0 t0 g bi P
    | tput g bi P d v3 => exact kp_tput hk LG room dc x R ra t n j p q c0 t0 g bi P d v3
    | type g bi P d v3 => exact kp_type hk LG hLG room dc hV x R ra t n h6 h8 hA j hN' p q c0 t0 g bi P d v3
    | app g bi P v3 => exact kp_app hk LG hLG room dc hV x R ra t n h6 h8 hA j hN' p q c0 t0 g bi P v3
    | lam g bi P v3 => exact kp_lam hk LG hLG room dc hV x R ra t n h6 h8 hA j hN' p q c0 t0 g bi P v3
    | oth g bi P v3 => exact kp_oth hk LG hLG room dc hV x R ra t n h6 h8 hA j hst p q c0 t0 g bi P v3
    | slow g => exact kp_slow hk LG room dc x R ra t n h6 h8 j p q c0 t0 (hold p q) g
  exact runs_trans ((Kpcuts LG room dc x R ra t n j p q c0 t0).runs_label hR (.head g) rfl hS hm) fun _ h => h

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
