import ConLecheX86.F2.Prove.F9.CrBCode
import ConLecheX86.F2.Prove.F11.MentionsAnyBCode
import ConLecheX86.F2.Prove.F11.NestOccBCode
import ConLecheX86.F2.Prove.F11.RappsOldCode
import ConLecheX86.F2.Prove.F11.RfvBCode
import ConLecheX86.F2.Prove.F11.WalkFuelBCode
import ConLecheX86.F2.Prove.F5.InstLiftBCode
import ConLecheX86.F2.Prove.F7.LeafGuardBCode
import ConLecheX86.F2.Prove.F11.Code.IbTargetAbsB
import ConLecheX86.F2.Prove.F11.G0.CodeB

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk.WalksBCode

def code_walks_b : Program :=
  ConLecheX86.F2.Prove.F9.CrBCode.code ++ (ConLecheX86.F2.Prove.F11.MentionsAnyBCode.code ++ (ConLecheX86.F2.Prove.F11.NestOccBCode.code ++ (ConLecheX86.F2.Prove.F11.RappsOldCode.code ++ (ConLecheX86.F2.Prove.F11.RfvBCode.code ++ (ConLecheX86.F2.Prove.F11.WalkFuelBCode.code ++ (ConLecheX86.F2.Prove.F5.InstLiftBCode.code ++ (ConLecheX86.F2.Prove.F7.LeafGuardBCode.code ++ (ConLecheX86.F2.Prove.F11.Code.IbTargetAbsB.code ++ (ConLecheX86.F2.Prove.F11.G0.CodeB.code)))))))))

structure Placed [X86WP.XHost] (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 : Nat) : Prop where
  cr : X86WP.XInfixAt ConLecheX86.F2.Prove.F9.CrBCode.code k0
  mentionsAny : X86WP.XInfixAt ConLecheX86.F2.Prove.F11.MentionsAnyBCode.code k1
  nestOcc : X86WP.XInfixAt ConLecheX86.F2.Prove.F11.NestOccBCode.code k2
  rapps : X86WP.XInfixAt ConLecheX86.F2.Prove.F11.RappsOldCode.code k3
  rfv : X86WP.XInfixAt ConLecheX86.F2.Prove.F11.RfvBCode.code k4
  walkFuel : X86WP.XInfixAt ConLecheX86.F2.Prove.F11.WalkFuelBCode.code k5
  lift : X86WP.XInfixAt ConLecheX86.F2.Prove.F5.InstLiftBCode.code k6
  leaf : X86WP.XInfixAt ConLecheX86.F2.Prove.F7.LeafGuardBCode.code k7
  targetAbs : X86WP.XInfixAt ConLecheX86.F2.Prove.F11.Code.IbTargetAbsB.code k8
  fvarRange : X86WP.XInfixAt ConLecheX86.F2.Prove.F11.G0.CodeB.code k9

theorem placed [X86WP.XHost] {k : Nat} (hk : X86WP.XInfixAt code_walks_b k) : ∃ k0 k1 k2 k3 k4 k5 k6 k7 k8 k9, Placed k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 := by
  have h1 := hk.append_right
  have h2 := h1.append_right
  have h3 := h2.append_right
  have h4 := h3.append_right
  have h5 := h4.append_right
  have h6 := h5.append_right
  have h7 := h6.append_right
  have h8 := h7.append_right
  exact ⟨_, _, _, _, _, _, _, _, _, _, hk.append_left, h1.append_left, h2.append_left, h3.append_left, h4.append_left, h5.append_left, h6.append_left, h7.append_left, h8.append_left, h8.append_right⟩

end ConLecheX86.F2.Prove.Walk.WalksBCode
