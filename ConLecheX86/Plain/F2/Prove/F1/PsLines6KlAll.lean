import ConLecheX86.Plain.F2.Prove.F1.PsLines6KlHead
import ConLecheX86.Plain.F2.Prove.F1.PsLines6KlBody
import ConLecheX86.Plain.F2.Prove.F1.PsLines6MidNmKl
import ConLecheX86.Plain.F2.Prove.F1.PsLines6MidTyKl
import ConLecheX86.Plain.F2.Prove.F1.PsLines6KlEnd
import ConLecheX86.Plain.F2.Prove.F1.PsLines6Close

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

/-- Behind the last line no line is read in the loop: every kind of next line stands. -/
theorem nextx_of_lt {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64}
    {t : MachineData} {T : MachineState → Prop} {j : Nat} {X L P : String} {n : Nat} {w : BitVec 32} {v : BitVec 64}
    (h : j < x.ls.length → NextLn LG room dc x R ra t j T X L P n w v) : NextLn LG room dc x R ra t j T X L P n w v :=
  ⟨fun p q g c0 t0 s hS => (h hS.lt).app p q g c0 t0 s hS, fun p q g c0 t0 s hS => (h hS.1.2.1).appw p q g c0 t0 s hS,
    fun p q g c0 t0 s hS => (h hS.lt).lam p q g c0 t0 s hS, fun p q g c0 t0 s hS => (h hS.1.2.1).lamw p q g c0 t0 s hS,
    fun p q g c0 t0 s hS => (h hS.lt).pi p q g c0 t0 s hS, fun p q g c0 t0 s hS => (h hS.1.2.1).piw p q g c0 t0 s hS⟩

/-- **A lambda line in the loop for six to eight digits**, from its head. -/
theorem kl_line {k : Nat} (hk : XInfixAt lcode k) :
    LineX V W kLamW "ps_plain__kl" "ps_plain__lam_old" := by
  intro LG hLG hV room dc x R ra t T hA n h6 h8 j hold hS hN' p q g c0 t0 s hst hm
  have hN := nextx_of_lt hN'
  have hR : ∀ i, (Klcuts LG room dc x R ra t n j p q c0 t0).Region (fun st => Runs st.pc st.data T) i := by
    intro i
    cases i with
    | head g => exact kl_head hk LG room dc x R ra t n h6 h8 hA j p q c0 t0 g
    | k2 g => exact kl_k2 hk LG room dc x R ra t n h6 h8 hA j p q c0 t0 g
    | k3 g => exact kl_k3 hk LG room dc x R ra t n h6 h8 hA j p q c0 t0 g
    | k4 g => exact kl_k4 hk LG room dc x R ra t n h6 h8 hA j p q c0 t0 g
    | body g bi => exact kl_body hk LG room dc x R ra t n h6 h8 hA j p q c0 t0 g bi
    | nmiss g bi P => exact kl_nmiss hk LG room dc x R ra t n hA j p q c0 t0 g bi P
    | nput g bi P d v2 => exact kl_nput hk LG room dc x R ra t n hA j p q c0 t0 g bi P d v2
    | name g bi P d v2 => exact kl_name hk LG room dc x R ra t n hA j p q c0 t0 g bi P d v2
    | tmiss g bi P => exact kl_tmiss hk LG room dc x R ra t n h6 h8 hA.1 j p q c0 t0 g bi P
    | tput g bi P d v3 => exact kl_tput hk LG room dc x R ra t n j p q c0 t0 g bi P d v3
    | type g bi P d v3 => exact kl_type hk LG hLG room dc hV x R ra t n h6 h8 hA j hN p q c0 t0 g bi P d v3
    | app g bi P v3 => exact kl_app hk LG hLG room dc hV x R ra t n h6 h8 hA j hN p q c0 t0 g bi P v3
    | oth g bi P v3 => exact kl_oth hk LG hLG room dc hV x R ra t n h6 h8 j hS p q c0 t0 g bi P v3
    | slow g => exact kl_slow hk LG room dc x R ra t n h6 h8 j p q c0 t0 (hold p q) g
  exact runs_trans ((Klcuts LG room dc x R ra t n j p q c0 t0).runs_label hR (.head g) rfl hst hm) fun _ h => h

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
