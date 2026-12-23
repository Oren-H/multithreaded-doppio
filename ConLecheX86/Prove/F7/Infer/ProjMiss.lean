import ConLecheX86.Prove.F7.Infer.ProjBase

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.Prove.F7.Infer.Body.Proj

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

section PmissCalls

variable [XHost]

omit [XHost] in
theorem state_rax_rdx {s' : MachineData} {a d : BitVec 64} (ha : s'.regs.rax.toBitVec = a)
    (hd : s'.regs.rdx.toBitVec = d) : s' = { s' with regs := { s'.regs with rax := ⟨a⟩, rdx := ⟨d⟩ } } := by
  subst ha hd; rfl

omit [XHost] in
/-- A CREC whose kind byte is `CK_IND` (4) stands for an inductive type. -/
theorem ind_of_kind {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hk : KindAt ws lim o c)
    (h4 : fld (ws.getD o 0) 0 8 = 4) : ∃ cv caps, c = .indInfo cv caps := by
  rcases c with ⟨cv⟩ | ⟨cv, v, hh⟩ | ⟨cv⟩ | ⟨cv, caps⟩ | ⟨cv, np, nf, ind⟩ | ⟨cv, mI, rP, isK, rules⟩
  · have h1 : fld (ws.getD o 0) 0 8 = 1 := hk
    omega
  · have h1 : fld (ws.getD o 0) 0 8 = 2 := hk.1
    omega
  · have h1 : fld (ws.getD o 0) 0 8 = 3 := hk
    omega
  · exact ⟨cv, caps, rfl⟩
  · have h1 : fld (ws.getD o 0) 0 8 = 5 := hk.1
    omega
  · have h1 : fld (ws.getD o 0) 0 8 = 6 := hk.1
    omega

end PmissCalls

section Pmiss

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

end Pmiss

end ConLecheX86.Prove.F7.Infer.Body.Proj
