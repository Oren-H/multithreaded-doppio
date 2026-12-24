import ConLecheX86.Prove.F11.G4T.ClassesCtorsLemmas
import ConLecheX86.Prove.F11.G4Callees

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T.ClassesCtors.Filtd

open ConLecheX86.Prove.F11

/-! ## Two steps of the state monad (`AM RState = StateT RState (Except Exit)`) -/

/-- A bind whose head succeeds at `s` with the answer `v` and the state `s'`. -/
theorem bind_eq_of {α β : Type} {x : AM RState α} {f : α → AM RState β} {s s' : RState} {v : α}
    (h : x s = .ok (v, s')) : (x >>= f) s = f v s' := by
  simp only [bind, StateT.bind, h, Except.bind]

/-- Two heads that agree, run at two states, bind the same. -/
theorem bind_state_congr {α β : Type} {x y : AM RState α} {f : α → AM RState β} {s s' : RState}
    (h : x s = y s') : (x >>= f) s = (y >>= f) s' := by
  simp only [bind, StateT.bind, h]

/-! ## The bridge -/

variable (T : TierI)

section Reached
variable [XHost]

end Reached

/-! ## The u32 bounds of a CS entry -/

section Cs
variable {cs : List (CValH × Nat)} {cw : List (BitVec 64)} {j : Nat} {ct : CValH × Nat}

end Cs

/-! ## The first entry's type, live at the reached state -/

theorem MsLive.nfs_ty_ext {st st' : Store} {ms : List TargetMajor} {M : TargetMajor} {c : Nat}
    {e0 : NestCtorNf} (h : MsLive st ms) (hM : ms[c]? = some M) (he : e0 ∈ M.nfs)
    (hx : st.Ext st') : LiveE st' e0.ty :=
  ((h M (List.mem_of_getElem? hM)).2.1 e0 he).ext hx

/-! ## The JOIN's precondition, assembled -/

section Join
variable [XHost]

end Join

/-! ## The region's call of `ib_open_pis` -/

section OpenPis

/-- **`testq %rax, %rax ; je` — the non-zero branch is the `some` arm.** `resOpen`'s `none` arm says
`s.regs.rax.toBitVec.toNat = 0`, which is the same fact as `= 0#64` (`BitVec.eq_of_toNat_eq`), so the branch is
a plain case split. -/
theorem opArgs_some {v : Option (List Handle × Handle)} {σ' : RState} {s : MachineData}
    (hres : resOpen v σ' s) (hne : s.regs.rax.toBitVec ≠ 0#64) : ∃ fvs r, v = some (fvs, r) := by
  cases v with
  | none =>
    exact absurd (BitVec.eq_of_toNat_eq (by rw [hres]; rfl)) hne
  | some p =>
    obtain ⟨fvs, r⟩ := p
    exact ⟨fvs, r, rfl⟩

end OpenPis

/-! ## The whole JOIN precondition, from the cut and the two calls' posts, in one step -/

section Compose
variable [XHost]

end Compose

end ConLecheX86.Prove.F11.G4T.ClassesCtors.Filtd
