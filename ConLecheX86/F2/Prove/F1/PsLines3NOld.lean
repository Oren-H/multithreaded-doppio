import ConLecheX86.F2.Prove.F1.PsLines3NMade
import ConLecheX86.F2.Prove.F1.PsLines3OldX
import ConLecheX86.F2.Prove.F1.PsLines3OldZ

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

theorem x_nold {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat)
    {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 a f : Nat) :
    (xcuts LG room dc x R ra t n).Region (fun st => Runs st.pc st.data T) (.nold j p q g c0 a f) := by
  intro s hpre m hm
  obtain ⟨hL, h9, hax, hne⟩ := hpre
  have hF := hL.lnF
  have hr := xn_runs hk LG hLG room dc hV x (LpCells t.regs.r14.toBitVec n ∗ R) ra t n j p q
    (T := (xcuts LG room dc x R ra t n).Tgt (fun st => Runs st.pc st.data T) ((2 ^ 33 + 40) * (x.ls.length - j) + 11)) (fun g' e h p' q' s' b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 hm' =>
      Runs.done (Or.inr ⟨.nmade j p q g' e h p' q', rfl, ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩, hm'⟩, by
        show (2 ^ 33 + 40) * (x.ls.length - j) - 2 ^ 33 - 2 < (2 ^ 33 + 40) * (x.ls.length - j) + 11; omega⟩)) g a f c0 { s with dmem := m } hF.same h9 hax hne hm
  exact hr

theorem z_nold {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64)
    {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 a f : Nat) :
    (zcuts LG room dc x R ra t w v).Region (fun st => Runs st.pc st.data T) (.nold j p q g c0 a f) := by
  intro s hpre m hm
  obtain ⟨hL, h9, hax, hne⟩ := hpre
  have hF := hL.lnF
  have hr := zn_runs hk LG hLG room dc hV x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t 9 j p q
    (T := (zcuts LG room dc x R ra t w v).Tgt (fun st => Runs st.pc st.data T) ((2 ^ 33 + 40) * (x.ls.length - j) + 11)) (fun g' e h p' q' s' b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 hm' =>
      Runs.done (Or.inr ⟨.nmade j p q g' e h p' q', rfl, ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩, hm'⟩, by
        show (2 ^ 33 + 40) * (x.ls.length - j) - 2 ^ 33 - 2 < (2 ^ 33 + 40) * (x.ls.length - j) + 11; omega⟩)) g a f c0 { s with dmem := m } hF.same h9 hax hne hm
  exact hr

end ConLecheX86.F2.Prove.F1.PsLines2
