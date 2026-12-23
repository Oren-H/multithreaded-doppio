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

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7.M2c
open_if_ns ConLecheX86.F2.Prove.F7.M2c

namespace ConLecheX86.F2.Prove.F7.M2c.LpsNext
open_if_ns ConLecheX86.Prove

/-! ## Pure facts -/

/-- The compared prefix grows by one. -/
theorem agree_succ {l1 l2 : List Handle} {j : Nat} (h : ∀ i, i < j → l1[i]? = l2[i]?)
    (hj : l1[j]? = l2[j]?) : ∀ i, i < j + 1 → l1[i]? = l2[i]? := by
  intro i hi
  rcases Nat.lt_or_ge i j with h' | h'
  · exact h i h'
  · rw [show i = j by omega]; exact hj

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

/-- **The `j`-th level as the text reads it**, from the register that points at the list's count word: the area's
words cut at word `ol` (`RegionLps.area_split`) and read as halves (`Halves.words_halves`), cell `j + 1`
(`4(%rsi,%rdx,4)` with `rdx = j`). -/
theorem lps_cell_drop {ws : List (BitVec 64)} {lim ol : Nat} {lps : List Handle} (h : ListAt ws lim ol lps)
    {j : Nat} (hj : j < lps.length) :
    ((Halves.halves (ws.drop ol)).getD (j + 1) 0).toNat = lps[j] := by
  rw [halves_drop, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
    show 2 * ol + (j + 1) = 2 * ol + 1 + j by omega]
  exact lps_cell h hj

/-- **The levels at `j` agree** when the two u32 cells the text compares (`cmpl 4(%rdi,%rdx,4), %eax` after
`movl 4(%rsi,%rdx,4), %eax`) are equal. Either list may lie in ENV or in the overlay records: `wsj`, `wsT` are the
words of the area each one is in (`RegionLps.lps_where`). -/
theorem agree_of_cells {wsj wsT : List (BitVec 64)} {limj limT oj oT : Nat} {lj lT : List Handle}
    (hlj : ListAt wsj limj oj lj) (hlT : ListAt wsT limT oT lT) (hlen : lj.length = lT.length) {j : Nat}
    (hjlt : j < lj.length)
    (heq : (Halves.halves (wsj.drop oj)).getD (j + 1) 0 = (Halves.halves (wsT.drop oT)).getD (j + 1) 0) :
    lj[j]? = lT[j]? := by
  have hjT : j < lT.length := hlen ▸ hjlt
  rw [List.getElem?_eq_getElem hjlt, List.getElem?_eq_getElem hjT, ← lps_cell_drop hlj hjlt,
    ← lps_cell_drop hlT hjT, heq]

/-! ## The cut at `j + 1` -/

section Next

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

/-- **The pre of `.lps` at `j + 1`** on the state `s'` after the loop-back edge: the registers the edge does not
write are `s`'s, `rdx` is `s`'s plus one, DF and the `Kept` fields are `s`'s (each `rfl` on the stepped state). -/
theorem pre_next {n : Nat} {y : KArgs VW MTA} {R : SepProp} {ra : Int64} {t : MachineData}
    {σ : RState} {x : KImg VW} {φ : Nat} {g : G1} {tbl : ProjTableH} {oj oT j : Nat}
    {s s' : MachineData}
    (hpre : (cuts W K n y R ra t).pre (.lps σ x φ g tbl oj oT j) s)
    (hjlt : j < g.cvj.lps.length) (hj : g.cvj.lps[j]? = g.cvT.lps[j]?)
    (hrsp : s'.regs.rsp = s.regs.rsp) (hrbp : s'.regs.rbp = s.regs.rbp) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hrsi : s'.regs.rsi = s.regs.rsi) (hrdi : s'.regs.rdi = s.regs.rdi)
    (hrcx : s'.regs.rcx = s.regs.rcx) (hrdx : s'.regs.rdx.toBitVec = s.regs.rdx.toBitVec + 1#64)
    (hdf : s'.df = s.df) (hk : Kept s s') :
    (cuts W K n y R ra t).pre (.lps σ x φ g tbl oj oT (j + 1)) s' := by
  simp only [cuts] at hpre ⊢
  obtain ⟨hcom, hg1, hsp, hisK, hft, htab, heta, htc, hlenEq, -, hjeq, hlpsj, hlpsT, hrsi0, hrdi0,
    hrcx0, hrdx0⟩ := hpre
  have hlt : g.cvj.lps.length < 2 ^ 64 := by rw [← hrcx0]; exact BitVec.isLt _
  refine ⟨com_next W K hcom hrbp h14 h15 hdf hk, hg1, ?_, hisK, hft, htab, heta, htc, hlenEq, hjlt,
    agree_succ hjeq hj, hlpsj, hlpsT, ?_, ?_, ?_, ?_⟩
  · rw [hrsp]; exact hsp
  · rw [hrsi]; exact hrsi0
  · rw [hrdi]; exact hrdi0
  · rw [hrcx]; exact hrcx0
  · rw [hrdx, BitVec.toNat_add, hrdx0, show (1#64).toNat = 1 from rfl]
    exact Nat.mod_eq_of_lt (by omega)

/-- **The variant decreases** on the loop-back edge (`rank`, the cut table's `meas`). -/
theorem rank_next {σ : RState} {x : KImg VW} {φ : Nat} {g : G1} {tbl : ProjTableH}
    {oj oT j : Nat} (hjlt : j < g.cvj.lps.length) :
    rank (Cut.lps σ x φ g tbl oj oT (j + 1)) < rank (Cut.lps σ x φ g tbl oj oT j) := by
  show 2 ^ 33 + 2 + (g.cvj.lps.length - (j + 1)) < 2 ^ 33 + 2 + (g.cvj.lps.length - j)
  omega

/-- `rank_next` in the shape `xcut`'s `case meas` shows. -/
theorem meas_next {g : G1} {j : Nat} (hjlt : j < g.cvj.lps.length) :
    2 ^ 33 + 2 + (g.cvj.lps.length - (j + 1)) < 2 ^ 33 + 2 + (g.cvj.lps.length - j) := by
  omega

end Next

end ConLecheX86.F2.Prove.F7.M2c.LpsNext
