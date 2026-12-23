import ConLecheX86.F2.Prove.F7.M2c.Cuts
import ConLecheX86.Prove.Env.Halves
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.M2c.Code
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7.M2c
open_if_ns ConLecheX86.F2.Prove.F7.M2c

namespace ConLecheX86.F2.Prove.F7.M2c.LpsStuck
open_if_ns ConLecheX86.Prove

/-! ## Pure facts -/

/-- The halves of a word list cut at word `ol` are its halves cut at cell `2 * ol`. -/
theorem halves_drop : ∀ (ws : List (BitVec 64)) (ol : Nat),
    Halves.halves (ws.drop ol) = (Halves.halves ws).drop (2 * ol)
  | ws, 0 => by simp
  | [], _ + 1 => by simp [Halves.halves]
  | w :: ws, ol + 1 => by
      rw [List.drop_succ_cons, halves_drop ws ol, show 2 * (ol + 1) = 2 * ol + 1 + 1 by omega]
      simp only [Halves.halves, List.drop_succ_cons]

/-- The 32-bit cell `i` of a word list: word `i / 2`, half `i % 2`. -/
theorem halves_getD : ∀ (ws : List (BitVec 64)) (i : Nat),
    (Halves.halves ws).getD i 0 = (ws.getD (i / 2) 0).extractLsb' (32 * (i % 2)) 32
  | [], i => by
      simp only [Halves.halves, List.getD_nil]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.extractLsb'_toNat]
  | _ :: _, 0 => by simp [Halves.halves]
  | _ :: _, 1 => by simp [Halves.halves]
  | _ :: ws, (i + 2) => by
      rw [show (i + 2) / 2 = i / 2 + 1 from by omega, show (i + 2) % 2 = i % 2 from by omega]
      simp only [Halves.halves, List.getD_cons_succ]
      exact halves_getD ws i

/-- A 32-bit half of a word read as a number is `fld`. -/
theorem extract_fld (w : BitVec 64) (lo : Nat) :
    (w.extractLsb' lo 32).toNat = ConLecheX86.Prove.Store.fld w lo 32 := by
  simp [BitVec.extractLsb'_toNat, ConLecheX86.Prove.Store.fld, Nat.shiftRight_eq_div_pow]

/-- The `j`-th level of a counted u32 list at word `ol`: the 32-bit cell `2 * ol + 1 + j` of the area. -/
theorem lps_cell {ws : List (BitVec 64)} {lim ol : Nat} {lps : List Handle} (h : ListAt ws lim ol lps)
    {j : Nat} (hj : j < lps.length) :
    ((Halves.halves ws).getD (2 * ol + 1 + j) 0).toNat = lps[j] := by
  rw [halves_getD, extract_fld,
    show (2 * ol + 1 + j) / 2 = ol + (j + 1) / 2 from by omega,
    show 32 * ((2 * ol + 1 + j) % 2) = 32 * ((j + 1) % 2) from by omega]
  simpa only [u32At] using h.2.2 j hj

/-- The `j`-th level as the text reads it from the register that points at the list's count word. -/
theorem lps_cell_drop {ws : List (BitVec 64)} {lim ol : Nat} {lps : List Handle} (h : ListAt ws lim ol lps)
    {j : Nat} (hj : j < lps.length) :
    ((Halves.halves (ws.drop ol)).getD (j + 1) 0).toNat = lps[j] := by
  rw [halves_drop, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
    show 2 * ol + (j + 1) = 2 * ol + 1 + j by omega]
  exact lps_cell h hj

/-- **The levels at `j` differ** when the two u32 cells the text compares (`cmpl 4(%rdi,%rdx,4), %eax` after
`movl 4(%rsi,%rdx,4), %eax`) differ. Either list may lie in ENV or in the overlay records: `wsj`, `wsT` are the
words of the area each one is in. -/
theorem differ_of_cells {wsj wsT : List (BitVec 64)} {limj limT oj oT : Nat} {lj lT : List Handle}
    (hlj : ListAt wsj limj oj lj) (hlT : ListAt wsT limT oT lT) (hlen : lj.length = lT.length) {j : Nat}
    (hjlt : j < lj.length)
    (hne : (Halves.halves (wsj.drop oj)).getD (j + 1) 0 ≠ (Halves.halves (wsT.drop oT)).getD (j + 1) 0) :
    lj[j]? ≠ lT[j]? := by
  have hjT : j < lT.length := hlen ▸ hjlt
  intro h
  rw [List.getElem?_eq_getElem hjlt, List.getElem?_eq_getElem hjT] at h
  apply hne
  apply BitVec.eq_of_toNat_eq
  rw [lps_cell_drop hlj hjlt, lps_cell_drop hlT hjT]
  exact Option.some.inj h

/-- One index where the lists differ makes them different lists. -/
theorem lps_ne_of_idx {l1 l2 : List Handle} {j : Nat} (h : l1[j]? ≠ l2[j]?) : l1 ≠ l2 := by
  intro he
  exact h (by rw [he])

/-- `etaRescueTableH` answers nothing when the level lists differ. -/
theorem eta_none {tbl : ProjTableH} {ctor : Handle} {cvj cvT : CValH} {caps : IndCapsH}
    (hl : cvj.lps ≠ cvT.lps) : etaRescueTableH (some tbl) ctor cvj cvT caps = none := by
  simp [etaRescueTableH, hl]

theorem etaOr_stuck (fe : EnvV) (kn : KnotH) (d : Nat) (major : Handle) {tbl : ProjTableH}
    {rlc T : Handle} {cvj cvT : CValH} {caps : IndCapsH}
    (h : etaRescueTableH (some tbl) rlc cvj cvT caps = none) :
    etaOr fe kn d major rlc cvj T cvT caps (some tbl) = pure (.stuck major) := by
  rw [etaOr, h]

/-! ## The cut `.stuck` -/

section Stuck

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

local notation "VW" => ConLecheX86.F2.Prove.F7.KView.withEnv W

/-- `Com` on a state whose frame registers, DF and the `Kept` fields are those of the cut's state. -/
theorem com_next {n : Nat} {y : KArgs VW MTA} {t : MachineData} {σ : RState} {x : KImg VW} {φ : Nat}
    {rest : RM MajorViewH} {s s' : MachineData} (h : Com W K n y t σ x φ rest s)
    (hrbp : s'.regs.rbp = s.regs.rbp) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15)
    (hdf : s'.df = s.df) (hk : Kept s s') : Com W K n y t σ x φ rest s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, hbp, h14s, h15s, hdfs, hkept, b12, b2, b3, b4, b5⟩ := h
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, ?_, ?_, ?_, ?_, ?_, b12, b2, b3, b4, b5⟩
  · rw [hrbp]; exact hbp
  · rw [h14]; exact h14s
  · rw [h15]; exact h15s
  · rw [hdf]; exact hdfs
  · exact ⟨hk.1.trans hkept.1, hk.2.1.trans hkept.2.1, hk.2.2.1.trans hkept.2.2.1, hk.2.2.2.trans hkept.2.2.2⟩

/-- **The pre of `.stuck`** on the state `s'` after the exit edge: the levels at `j` differ (`hj`, from
`differ_of_cells`); `rbp`, `r14`, `r15`, DF and the `Kept` fields are `s`'s (each `rfl` on the stepped state). -/
theorem pre_stuck {n : Nat} {y : KArgs VW MTA} {R : SepProp} {ra : Int64} {t : MachineData}
    {σ : RState} {x : KImg VW} {φ : Nat} {g : G1} {tbl : ProjTableH} {oj oT j : Nat}
    {s s' : MachineData}
    (hpre : (cuts W K n y R ra t).pre (.lps σ x φ g tbl oj oT j) s)
    (hj : g.cvj.lps[j]? ≠ g.cvT.lps[j]?)
    (hrbp : s'.regs.rbp = s.regs.rbp) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df) (hk : Kept s s') :
    (cuts W K n y R ra t).pre (.stuck σ x φ) s' := by
  simp only [cuts] at hpre ⊢
  obtain ⟨hcom, -⟩ := hpre
  rw [etaOr_stuck _ _ _ _ (eta_none (lps_ne_of_idx hj))] at hcom
  refine ⟨com_next W K hcom hrbp h14 h15 hdf hk, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, hregs, -, -, -, -, -, -, -, -, -, -, -, hext, -⟩ := hcom
  exact hregs.2.2.2.2.1.ext hext

/-- **The rank decreases** on the exit edge, in the shape `xcut`'s `case meas` shows. -/
theorem meas_stuck {g : G1} {j : Nat} : 1 < 2 ^ 33 + 2 + (g.cvj.lps.length - j) := by
  omega

end Stuck

end ConLecheX86.F2.Prove.F7.M2c.LpsStuck
