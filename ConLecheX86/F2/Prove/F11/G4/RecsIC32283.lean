import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Roots.ViewE2
import ConLecheX86.Prove.F11.G4.RecsIC32283

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (resB)

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11

section Own

variable [XHost] (T : TierI)

/-- **`ib_aux_rule_fire(rdi M, rsi rP)` at the u32 chunks**. -/
def auxFireIC32 (FR32 : Store → ConLecheX86.Prove.F11.RO → Dgen.RO32 → BitVec 64 → TargetMajor → Nat → Prop)
    (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.FireArgs32) :=
  ibC T { regs := fun σ x t => t.regs.rdi.toBitVec = x.m ∧ t.regs.rsi.toBitVec.toNat = x.rP ∧
            FR32 σ.store x.R x.R32 x.m x.M x.rP,
          res := fun _ _ _ => True, need := nd,
          xcells := fun x => ConLecheX86.Prove.F11.ROCells x.R ∗ Dgen.ROCells32 x.R32,
          xacc := fun x => ConLecheX86.Prove.F11.ROAcc x.R ∧ Dgen.ROAcc32 x.R32,
          out := fun _ v s rt rt' => ConLecheX86.Prove.F11.RoomWith rt rt' s.regs.rax.toBitVec
            (ConLecheX86.Prove.F11.fireBytes v)
            (∃∗ fw : List (BitVec 64), ⌜ConLecheX86.Prove.F11.FireAt v fw⌝ ∗ (s.regs.rax.toBitVec ↦₆₄* fw)) }
    (fun x _ => @auxRuleFireF2 RState T.I x.M x.rP)

def nestedOkIC32 (FR32 : Store → ConLecheX86.Prove.F11.RO → Dgen.RO32 → BitVec 64 → TargetMajor → Nat → Prop)
    (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.NestedArgs32) :=
  ibC T { regs := ConLecheX86.Prove.F11.NestedArgs32.regs FR32, res := resB,
          xcells := fun x => ConLecheX86.Prove.F11.ROCells x.R ∗ Dgen.ROCells32 x.R32,
          xacc := fun x => ConLecheX86.Prove.F11.ROAcc x.R ∧ Dgen.ROAcc32 x.R32,
          need := nd }
    (fun x _ => (do
      let f ← @generatedFireF2 RState T.I x.M x.rc.rP
      @streamNestedOkF2 RState T.I x.rc.cvR.type x.rc.mI x.rc.rP f : RM Bool))

def recsCheckIC32 (FR32 : Store → ConLecheX86.Prove.F11.RO → Dgen.RO32 → BitVec 64 → TargetMajor → Nat → Prop)
    (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.RecsArgs32) :=
  ibC T { regs := ConLecheX86.Prove.F11.RecsArgs32.regs FR32, res := ConLecheX86.Prove.F11.resU,
          xcells := fun x => ConLecheX86.Prove.F11.ROCells x.R ∗ Dgen.ROCells32 x.R32,
          xacc := fun x => ConLecheX86.Prove.F11.ROAcc x.R ∧ Dgen.ROAcc32 x.R32,
          need := nd }
    (fun x fe => @streamRecsCheckF2 RState T.I x.mode fe x.rcs x.gs)

end Own

/-- A level handle that decodes has a list view of fewer than `2 ^ 32` levels, under the image `KRep` carries. -/
theorem levels_of_decodeLs {V : ConLecheX86.F2.Prove.F7.KView} {fe : EnvV} {x : ConLecheX86.F2.Prove.F7.KImg V}
    {σ : RState} {h : Handle} (hrep : ConLecheX86.F2.Prove.F7.KRep V fe x σ) (hd : (σ.store.decodeLs h).isSome) :
    ∃ us, σ.store.viewLs? h = some us ∧ us.length < 2 ^ 32 := by
  obtain ⟨us, hv⟩ :=
    ConLecheX86.Prove.F11.G4T.IbTargetMajorOf.Out.viewLs_of_decodeLs_isSome hd
  exact ⟨us, hv, (ConLecheX86.F2.Roots.ViewE.lsnode2 hrep.1.wf2 hrep.1.arena hv).2.2.2.1⟩

theorem levels_of_fireFR32 {V : ConLecheX86.F2.Prove.F7.KView} {fe : EnvV} {x : ConLecheX86.F2.Prove.F7.KImg V}
    {σ : RState} {R : ConLecheX86.Prove.F11.RO} {R32 : Dgen.RO32}
    {m : BitVec 64} {M : TargetMajor} {rP : Nat} (hrep : ConLecheX86.F2.Prove.F7.KRep V fe x σ)
    (hfr : ConLecheX86.Prove.F11.fireFR32 σ.store R R32 m M rP) :
    ∃ us, σ.store.viewLs? M.lvls = some us ∧ us.length < 2 ^ 32 := by
  obtain ⟨-, -, -, -, hd, -⟩ := hfr
  exact levels_of_decodeLs hrep hd

end ConLecheX86.F2.Prove.F11
