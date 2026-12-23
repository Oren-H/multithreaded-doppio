import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.F2.Prove.F9.IfaceWholeAt
import ConLecheX86.Compose.FrPost.TwinCarry
import ConLecheX86.F2.Prove.F9.FlushIfaceR

open Kraken.X64

open X86WP (XHost)
open ConLeche ConLecheX86.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer IfaceWholeLaws)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose.FrPost.TwinCarry (withFront largsDown stepXC_meets_withFront)

namespace ConLecheX86.F2.Compose.FrPost.TwinCarry

section AbstractR
open X86WP.Heap X86WP.Mech SepProp
variable [XHost] (I : ConLecheX86.Prove.F9.Decl.Iface)
  (f : ByteArray → ByteArray → Except Exit (I.P.St × List I.P.Rec))

theorem flushCR_pre_eq (F1 : ConLecheX86.Prove.F9.Flush.FlushI I)
    (F2 : ConLecheX86.Prove.F9.Flush.FlushI (withFront I f))
    (x : ConLecheX86.Prove.F9.Flush.LArgs (withFront I f)) (t : MachineData) :
    (ConLecheX86.F2.Prove.F9.FlushR.flushCR (withFront I f) F2).pre x t
      = (ConLecheX86.F2.Prove.F9.FlushR.flushCR I F1).pre (largsDown I f x) t := by
  rfl

/-- **C2 at the abstract interface**, in premise form, at `flushCR`: the two flush records are binders, and the
three fields a flush contract reads agree. -/
theorem flushCR_meets_withFront (l : Int64)
    (F1 : ConLecheX86.Prove.F9.Flush.FlushI I)
    (F2 : ConLecheX86.Prove.F9.Flush.FlushI (withFront I f))
    (hFl : F2.Fl = F1.Fl) (hbnd : F2.bnd = F1.bnd) (hTiled : F2.Tiled = F1.Tiled)
    (h : (ConLecheX86.F2.Prove.F9.FlushR.flushCR I F1).Meets 0 l) :
    (ConLecheX86.F2.Prove.F9.FlushR.flushCR (withFront I f) F2).Meets 0 l :=
  ConLecheX86.Prove.F9.Decl.Tbl30.meets_map (largsDown I f) (fun _ _ => emp)
    (fun y t => Entails.of_eq (by rw [sepConj_emp]; exact flushCR_pre_eq I f F1 F2 y t))
    (fun _ _ hy => by
      simp only [ConLecheX86.F2.Prove.F9.FlushR.flushCR, hTiled] at hy
      exact hy)
    (fun _ _ ha => ha)
    (fun _ _ _ => Entails.of_eq (by
      rw [sepConj_emp]
      simp only [ConLecheX86.F2.Prove.F9.FlushR.flushCR, hFl, hbnd, hTiled]
      rfl))
    (fun _ _ _ hr => hr) (fun _ _ _ _ he => he) h

end AbstractR

section Tie

variable [XHost] (M : LMap) {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLaws L2 rd room cap preB)

end Tie

end ConLecheX86.F2.Compose.FrPost.TwinCarry
