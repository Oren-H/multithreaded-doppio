import ConLecheX86.Plain.F2.Prove.F1.PsLines3OldX
import ConLecheX86.Plain.F2.Prove.F1.PsLines3OldZ
import ConLecheX86.Plain.F2.Prove.F1.PsLines3ExitZ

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
open ConLeche.Frontend (ExprRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- The younger child is no last node: the look-up. -/
theorem x_nold {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 a f : Nat)
    (hst : ∀ p' q', StepH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t (j + 1) T p' q') :
    (xcuts LG room dc x R ra t n).Region (fun st => Runs st.pc st.data T) (.nold j p q g c0 t0 a f) := by
  intro s hpre m hm
  obtain ⟨hL, hax, hne⟩ := hpre
  have hF := hL.lnF
  exact xn_runs hk LG hLG room dc hV x (LpCells t.regs.r14.toBitVec n ∗ R) ra t n j p q
    (T := (xcuts LG room dc x R ra t n).Tgt (fun st => Runs st.pc st.data T) ((2 ^ 33 + 40) * (x.ls.length - j) + 9))
    (fun g' t1 e h p' q' s' b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 hm' =>
      Runs.done (Or.inr ⟨.nmade j p q g' t1 e h p' q', rfl, ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩, by
        show Satisfies (LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ R) ra t (qSt q' q'.ids.ne t1) g' s'.regs.rsp.toBitVec) s'.dmem
        rw [b2.ids]; exact hm'⟩, by
        show (2 ^ 33 + 40) * (x.ls.length - j) - 2 ^ 33 - 2 < (2 ^ 33 + 40) * (x.ls.length - j) + 9; omega⟩))
    (by omega) (fun p' q' g' s' h1 h2 hm' => Runs.done (Or.inl (hst p' q' g' s' h1 h2 (lp_mem h6 h8 hm'))))
    g a f c0 t0 { s with dmem := m } hF.same hL.r9 hax hne hL.top hm

/-- The younger child is no last node: the look-up. -/
theorem z_nold {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64) (hwv : LpSet w v)
    {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 a f : Nat)
    (hst : ∀ p' q', StepH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t (j + 1) T p' q') :
    (zcuts LG room dc x R ra t w v).Region (fun st => Runs st.pc st.data T) (.nold j p q g c0 t0 a f) := by
  intro s hpre m hm
  obtain ⟨hL, hax, hne⟩ := hpre
  have hF := hL.lnF
  exact zn_runs hk LG hLG room dc hV x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t 9 j p q
    (T := (zcuts LG room dc x R ra t w v).Tgt (fun st => Runs st.pc st.data T) ((2 ^ 33 + 40) * (x.ls.length - j) + 9))
    (fun g' t1 e h p' q' s' b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 hm' =>
      Runs.done (Or.inr ⟨.nmade j p q g' t1 e h p' q', rfl, ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩, by
        show Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q' q'.ids.ne t1) g' s'.regs.rsp.toBitVec) s'.dmem
        rw [b2.ids]; exact hm'⟩, by
        show (2 ^ 33 + 40) * (x.ls.length - j) - 2 ^ 33 - 2 < (2 ^ 33 + 40) * (x.ls.length - j) + 9; omega⟩))
    (by omega) (fun p' q' g' s' h1 h2 hm' => Runs.done (Or.inl (hst p' q' g' s' h1 h2 (lp_memw hwv hm'))))
    g a f c0 t0 { s with dmem := m } hF.same hL.r9 hax hne hL.top hm

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
