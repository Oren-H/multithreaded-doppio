import ConLecheX86.Prove.F9.IfaceWholeM
import ConLecheX86.M4a.ModelAt
import ConLecheX86.Prove.F0.LayoutMapInit
import ConLecheX86.Prove.F9.ClCheckCapAcceptT
import ConLecheX86.Prove.F9.ArmX193
import ConLecheX86.Prove.F9.DeclTbl30

open Kraken.X64

open X86WP (XHost)
open X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Link
open ConLecheX86.Prove.F9.IfaceWhole (St Outer IfaceWholeLaws)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F9.Decl (Iface)

namespace ConLecheX86.Compose.FrPost.TwinCarry

section Abstract
variable [XHost] (I : Iface) (f : ByteArray → ByteArray → Except Exit (I.P.St × List I.P.Rec))

def withFront : Iface := { I with P := { I.P with front := f } }

def kargsDown (x : ConLecheX86.Prove.F9.Decl.KArgs (withFront I f)) :
    ConLecheX86.Prove.F9.Decl.KArgs I :=
  { S := x.S, B := x.B, d := x.d, σ := x.σ, g := x.g, k := x.k, r := x.r, lo := x.lo }

def largsDown (x : ConLecheX86.Prove.F9.Flush.LArgs (withFront I f)) :
    ConLecheX86.Prove.F9.Flush.LArgs I :=
  { S := x.S, B := x.B, d := x.d, s := x.s, g := x.g, lo := x.lo }

theorem stepXC_pre_eq (x : ConLecheX86.Prove.F9.Decl.KArgs (withFront I f)) (t : MachineData) :
    (ConLecheX86.Prove.F9.ArmX.stepXC (withFront I f)).pre x t
      = (ConLecheX86.Prove.F9.ArmX.stepXC I).pre (kargsDown I f x) t := by
  rfl

/-- **Swapping the front leaves the declaration step alone**, for every front: `declStep` reads the
parts `gateBefore`, `kind`, `gateAfter`, `basisOk` and `factsOk`, never `front`. Not by `rfl` alone: the matches
take `P` as a parameter, so the cases are taken first. -/
theorem declStep_withFront (P : ConLecheX86.Model.Parts)
    (g : ByteArray → ByteArray → Except Exit (P.St × List P.Rec)) :
    ConLecheX86.Model.declStep { P with front := g } = ConLecheX86.Model.declStep P := by
  obtain ⟨St, Rec, front, basisOk, gateBefore, kind, gateAfter, factsOk⟩ := P
  funext r σ
  unfold ConLecheX86.Model.declStep
  dsimp only
  cases gateBefore r σ with
  | error e => rfl
  | ok v =>
    obtain ⟨⟨⟩, σ₁⟩ := v
    dsimp only
    cases kind r σ₁ with
    | error e => rfl
    | ok w =>
      obtain ⟨⟨⟩, σ₂⟩ := w
      dsimp only

theorem stepXC_post_eq (x : ConLecheX86.Prove.F9.Decl.KArgs (withFront I f)) (t s : MachineData) :
    (ConLecheX86.Prove.F9.ArmX.stepXC I).post (kargsDown I f x) t s
      = (ConLecheX86.Prove.F9.ArmX.stepXC (withFront I f)).post x t s := by
  simp only [ConLecheX86.Prove.F9.ArmX.stepXC, ConLecheX86.Prove.F9.ArmX.withTbl,
    ConLecheX86.Prove.F9.ArmX.withRO, ConLecheX86.Prove.F9.Decl.stepC, withFront,
    declStep_withFront, kargsDown]
  rfl

theorem stepXC_meets_withFront (l : Int64)
    (h : (ConLecheX86.Prove.F9.ArmX.stepXC I).Meets 0 l) :
    (ConLecheX86.Prove.F9.ArmX.stepXC (withFront I f)).Meets 0 l :=
  ConLecheX86.Prove.F9.Decl.Tbl30.meets_map (kargsDown I f) (fun _ _ => emp)
    (fun y t => Entails.of_eq (by rw [sepConj_emp]; exact stepXC_pre_eq I f y t))
    (fun _ _ hy => hy) (fun _ _ ha => ha)
    (fun y t s => Entails.of_eq (by rw [sepConj_emp]; exact stepXC_post_eq I f y t s))
    (fun _ _ _ hr => hr) (fun _ _ _ _ he => he) h

theorem flushC_pre_eq (F1 : ConLecheX86.Prove.F9.Flush.FlushI I)
    (F2 : ConLecheX86.Prove.F9.Flush.FlushI (withFront I f))
    (x : ConLecheX86.Prove.F9.Flush.LArgs (withFront I f)) (t : MachineData) :
    (ConLecheX86.Prove.F9.Flush.flushC (withFront I f) F2).pre x t
      = (ConLecheX86.Prove.F9.Flush.flushC I F1).pre (largsDown I f x) t := by
  rfl

/-- **C2 AT THE ABSTRACT INTERFACE**, in premise form: the two flush records are binders, and the three fields
a flush contract reads agree. -/
theorem flushC_meets_withFront (l : Int64)
    (F1 : ConLecheX86.Prove.F9.Flush.FlushI I)
    (F2 : ConLecheX86.Prove.F9.Flush.FlushI (withFront I f))
    (hFl : F2.Fl = F1.Fl) (hbnd : F2.bnd = F1.bnd) (hTiled : F2.Tiled = F1.Tiled)
    (h : (ConLecheX86.Prove.F9.Flush.flushC I F1).Meets 0 l) :
    (ConLecheX86.Prove.F9.Flush.flushC (withFront I f) F2).Meets 0 l :=
  ConLecheX86.Prove.F9.Decl.Tbl30.meets_map (largsDown I f) (fun _ _ => emp)
    (fun y t => Entails.of_eq (by rw [sepConj_emp]; exact flushC_pre_eq I f F1 F2 y t))
    (fun _ _ hy => by
      simp only [ConLecheX86.Prove.F9.Flush.flushC, hTiled] at hy
      exact hy)
    (fun _ _ ha => ha)
    (fun _ _ _ => Entails.of_eq (by
      rw [sepConj_emp]
      simp only [ConLecheX86.Prove.F9.Flush.flushC, hFl, hbnd, hTiled]
      rfl))
    (fun _ _ _ hr => hr) (fun _ _ _ _ he => he) h

end Abstract

section Tie
variable [XHost] (M : LMap) (O : Outer) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLaws rd room cap preB)

end Tie

end ConLecheX86.Compose.FrPost.TwinCarry
