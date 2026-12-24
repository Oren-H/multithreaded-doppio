import ConLecheX86.F2.Prove.Lvl.SimpWalk
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Lvl.SimpText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Lvl.LvlC (IsL lo32 hi32 dec32 cSlack LArg ocode isL_of_decodeL memo_put_self memo_put_ne)
open ConLecheX86.F2.Prove.Lvl.SimpM ConLecheX86.F2.Prove.Lvl.Simp
open_if_ns ConLecheX86.F2.Prove.Lvl.LvlC

namespace ConLecheX86.F2.Prove.Lvl.SimpTop
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Lvl

variable [XHost]

/-! ## The target of a region at a larger bound -/

/-- The end of a region, or a cut below the bound: a larger bound asks less. -/
theorem tgt_mono_d {ι : Type} {C : Cuts ι} {post : MachineState → Prop} {n₁ n₂ : Nat} (h : n₁ ≤ n₂)
    {st : MachineState} (hst : C.Tgt post n₁ st) : C.Tgt post n₂ st := by
  rcases hst with hp | ⟨j, hpc, hP, hlt⟩
  · exact Or.inl hp
  · exact Or.inr ⟨j, hpc, hP, Nat.lt_of_lt_of_le hlt h⟩

/-! ## The `imax` tests: a stage above 2 asks more than stage 2 -/

/-- `SImax` at a stage above 2 implies `SImax` at 2: its two stage conjuncts are guarded by `1 ≤ stage` and
`2 ≤ stage`, which hold at every stage from 2 on. -/
theorem SImax_mono_d {V : Tables2} {n : Nat} {x : LArgs V} {t s : MachineData} {σ₂ : RState}
    {img₂ : StoreImg2} {vi₂ : V.Img} {st : Nat} (h : SimpW.SImax V n x t s σ₂ img₂ vi₂ (st + 3)) :
    SimpW.SImax V n x t s σ₂ img₂ vi₂ 2 := by
  obtain ⟨hF, k, xh, la, lb, a, b, sa, sb, hc, hv, hbp, hsi, ha32, hb32, hda, hdb, hP, hmod, h1, h2⟩ := h
  exact ⟨hF, k, xh, la, lb, a, b, sa, sb, hc, hv, hbp, hsi, ha32, hb32, hda, hdb, hP, hmod,
    fun _ => h1 (by omega), fun _ => h2 (by omega)⟩

/-- The region at every stage above 2, from the region at stage 2: the same label (`lvl_simplify__mk2`), the same
memory assertion, a `pre` that asks more, and a measure that is not smaller. -/
theorem r_imax_ge3_d {V : Tables2} {n : Nat} {x : LArgs V} {R : SepProp} {ra : Int64} {t : MachineData}
    (himax2 : ∀ σ₂ img₂ vi₂, (SimpW.scuts V n x R ra t).Region ((simpC V).Outcome 0 x R ra t)
      (.imax σ₂ img₂ vi₂ 2)) (σ₂ : RState) (img₂ : StoreImg2) (vi₂ : V.Img) (st : Nat) :
    (SimpW.scuts V n x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.imax σ₂ img₂ vi₂ (st + 3)) := by
  intro s hpre m hm
  have h := himax2 σ₂ img₂ vi₂ s (SImax_mono_d hpre) m hm
  have eaddr : (SimpW.scuts V n x R ra t).addr (SimpW.SCut.imax σ₂ img₂ vi₂ (st + 3))
      = (SimpW.scuts V n x R ra t).addr (SimpW.SCut.imax σ₂ img₂ vi₂ 2) := rfl
  have hμ : (SimpW.scuts V n x R ra t).meas (SimpW.SCut.imax σ₂ img₂ vi₂ 2) s
      ≤ (SimpW.scuts V n x R ra t).meas (SimpW.SCut.imax σ₂ img₂ vi₂ (st + 3)) s := by
    show 2 ^ 38 - 2 ≤ 2 ^ 38 - min (st + 3) 2
    omega
  rw [eaddr]
  exact h.mono fun _ hst' => tgt_mono_d hμ hst'

/-! ## One step of the induction -/

set_option linter.unusedVariables false in
theorem simp_step {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n : Nat)
    (hself : (SimpW.simpBelow V n).Meets 0 (Kraken.Labels.label! "lvl_simplify"))
    (hcomb : (combC V).Meets 0 (Kraken.Labels.label! "lvl_combining"))
    (hsucc : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (himax : (ConLecheX86.F2.Prove.Store.mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax"))
    (hkeep : LKeep V)
    (hbin   : ∀ x R ra t, (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) .bin)
    (himax0 : ∀ x R ra t σ₂ img₂ vi₂,
        (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.imax σ₂ img₂ vi₂ 0))
    (himax1 : ∀ x R ra t σ₂ img₂ vi₂,
        (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.imax σ₂ img₂ vi₂ 1))
    (himax2 : ∀ x R ra t σ₂ img₂ vi₂,
        (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.imax σ₂ img₂ vi₂ 2))
    (hwrapq : ∀ x R ra t σ₁ img₁ vi₁,
        (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.wrapq σ₁ img₁ vi₁))
    (hwrap  : ∀ x R ra t σw imgw viw,
        (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.wrap σw imgw viw))
    (hput   : ∀ x R ra t σp imgp vip,
        (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.put σp imgp vip)) :
    (SimpW.simpBelow V (n+1)).Meets 0 (Kraken.Labels.label! "lvl_simplify") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, -⟩ := hcall
  exact (SimpW.scuts V (n+1) x R ra t).runs_label
    (fun
      | .entry => SimpW.r_entry hk V (n+1) x R ra t
      | .peel => SimpW.r_peel hk V (n+1) x R ra t
      | .bin => hbin x R ra t
      | .imax σ₂ img₂ vi₂ 0 => himax0 x R ra t σ₂ img₂ vi₂
      | .imax σ₂ img₂ vi₂ 1 => himax1 x R ra t σ₂ img₂ vi₂
      | .imax σ₂ img₂ vi₂ 2 => himax2 x R ra t σ₂ img₂ vi₂
      | .imax σ₂ img₂ vi₂ (st + 3) =>
          r_imax_ge3_d (fun σ img vi => himax2 x R ra t σ img vi) σ₂ img₂ vi₂ st
      | .wrapq σ₁ img₁ vi₁ => hwrapq x R ra t σ₁ img₁ vi₁
      | .wrap σw imgw viw => hwrap x R ra t σw imgw viw
      | .put σp imgp vip => hput x R ra t σp imgp vip) .entry rfl
    ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

/-! ## The induction and the contract -/

set_option linter.unusedVariables false in
/-- **Every handle below a bound.** The induction on the bound: at the bound `0` the contract's argument
condition is false; the step is `simp_step`, whose `.bin` region gets the contract at `n` as its self-contract. -/
theorem simp_below_meets {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (hcomb : (combC V).Meets 0 (Kraken.Labels.label! "lvl_combining"))
    (hsucc : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (himax : (ConLecheX86.F2.Prove.Store.mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax"))
    (hkeep : LKeep V)
    (hbin   : ∀ n, (SimpW.simpBelow V n).Meets 0 (Kraken.Labels.label! "lvl_simplify") →
        ∀ x R ra t, (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) .bin)
    (himax0 : ∀ n x R ra t σ₂ img₂ vi₂,
        (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.imax σ₂ img₂ vi₂ 0))
    (himax1 : ∀ n x R ra t σ₂ img₂ vi₂,
        (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.imax σ₂ img₂ vi₂ 1))
    (himax2 : ∀ n x R ra t σ₂ img₂ vi₂,
        (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.imax σ₂ img₂ vi₂ 2))
    (hwrapq : ∀ n x R ra t σ₁ img₁ vi₁,
        (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.wrapq σ₁ img₁ vi₁))
    (hwrap  : ∀ n x R ra t σw imgw viw,
        (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.wrap σw imgw viw))
    (hput   : ∀ n x R ra t σp imgp vip,
        (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.put σp imgp vip)) :
    ∀ n, (SimpW.simpBelow V n).Meets 0 (Kraken.Labels.label! "lvl_simplify") := by
  intro n
  induction n with
  | zero =>
    intro x R ra t hcall hargs hacc hstk
    exact absurd hargs.2 (Nat.not_lt_zero _)
  | succ n ih =>
    exact simp_step hk V n ih hcomb hsucc himax hkeep (hbin n ih) (himax0 n) (himax1 n) (himax2 n)
      (hwrapq n) (hwrap n) (hput n)

set_option linter.unusedVariables false in
/-- **`lvl_simplify` meets `simpC` (the code the reader reads).** Every handle is below some bound: the call's
own handle is a `Nat` below `2 ^ 64`, so the contract at the bound `rdi + 1` gives the contract. -/
theorem simp_meets_code {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (hcomb : (combC V).Meets 0 (Kraken.Labels.label! "lvl_combining"))
    (hsucc : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (himax : (ConLecheX86.F2.Prove.Store.mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax"))
    (hkeep : LKeep V)
    (hbin   : ∀ n, (SimpW.simpBelow V n).Meets 0 (Kraken.Labels.label! "lvl_simplify") →
        ∀ x R ra t, (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) .bin)
    (himax0 : ∀ n x R ra t σ₂ img₂ vi₂,
        (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.imax σ₂ img₂ vi₂ 0))
    (himax1 : ∀ n x R ra t σ₂ img₂ vi₂,
        (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.imax σ₂ img₂ vi₂ 1))
    (himax2 : ∀ n x R ra t σ₂ img₂ vi₂,
        (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.imax σ₂ img₂ vi₂ 2))
    (hwrapq : ∀ n x R ra t σ₁ img₁ vi₁,
        (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.wrapq σ₁ img₁ vi₁))
    (hwrap  : ∀ n x R ra t σw imgw viw,
        (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.wrap σw imgw viw))
    (hput   : ∀ n x R ra t σp imgp vip,
        (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.put σp imgp vip)) :
    (simpC V).Meets 0 (Kraken.Labels.label! "lvl_simplify") := by
  intro x R ra t hcall hargs hacc hstk
  exact simp_below_meets hk V hcomb hsucc himax hkeep hbin himax0 himax1 himax2 hwrapq hwrap hput
    (t.regs.rdi.toBitVec.toNat + 1) x R ra t hcall ⟨hargs, Nat.lt_succ_self _⟩ hacc hstk

set_option linter.unusedVariables false in
theorem lvl_simplify_meets {V : Tables2} {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.lvl_simplify k)
    (hcomb : (combC V).Meets 0 (Kraken.Labels.label! "lvl_combining"))
    (hsucc : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (himax : (ConLecheX86.F2.Prove.Store.mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax"))
    (hkeep : LKeep V)
    (hbin   : ∀ n, (SimpW.simpBelow V n).Meets 0 (Kraken.Labels.label! "lvl_simplify") →
        ∀ x R ra t, (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) .bin)
    (himax0 : ∀ n x R ra t σ₂ img₂ vi₂,
        (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.imax σ₂ img₂ vi₂ 0))
    (himax1 : ∀ n x R ra t σ₂ img₂ vi₂,
        (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.imax σ₂ img₂ vi₂ 1))
    (himax2 : ∀ n x R ra t σ₂ img₂ vi₂,
        (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.imax σ₂ img₂ vi₂ 2))
    (hwrapq : ∀ n x R ra t σ₁ img₁ vi₁,
        (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.wrapq σ₁ img₁ vi₁))
    (hwrap  : ∀ n x R ra t σw imgw viw,
        (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.wrap σw imgw viw))
    (hput   : ∀ n x R ra t σp imgp vip,
        (SimpW.scuts V (n+1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.put σp imgp vip)) :
    (simpC V).Meets 0 (Kraken.Labels.label! "lvl_simplify") :=
  simp_meets_code (code_eq_text2 ▸ hk) V hcomb hsucc himax hkeep hbin himax0 himax1 himax2 hwrapq hwrap hput

end ConLecheX86.F2.Prove.Lvl.SimpTop
