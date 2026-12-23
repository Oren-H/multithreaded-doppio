import ConLecheX86Text.Version14
import ConLecheX86.Isa.RoImage
import ConLecheX86.Isa.DirImageBytes
import ConLecheX86Text.F2
import ConLecheX86.F2.Roots.TieRodata
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check ConLecheX86.Engine.RoImage
open X86WP (XHost)
open ConLecheX86.Engine (xhostOf)

namespace ConLecheX86.F2.Compose.Bridge.FrAccBiRo
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

open ConLecheX86.Text.Version14 (rodata)

/-- The byte length of a directive's image (it does not depend on the address). -/
def dirLen : Directive → Nat
  | Kraken.Directive.instr _ => 0
  | Kraken.Directive.label _ => 0
  | Kraken.Directive.byteArray arr => arr.data.size
  | Kraken.Directive.word n _ => n
  | Kraken.Directive.align _ _ => 0
  | Kraken.Directive.nop _ => 0
  | Kraken.Directive.nops _ => 0

theorem dirImage_length [Kraken.Labels] (d : Directive) (a : Int64) : (dirImage d a).length = dirLen d := by
  cases d with
  | word n e => rw [dirImage_word_length]; rfl
  | byteArray arr => rw [dirImage_byteArray_length]; rfl
  | instr i => rw [dirImage_instr]; rfl
  | label l => rw [dirImage_label]; rfl
  | align _ _ => rfl
  | nop _ => rfl
  | nops _ => rfl

/-- **A run's image has the summed lengths of its directives**, at every address map. -/
theorem runBytes_length [Kraken.Labels] (addr : Nat → Int64) :
    ∀ (ds : List Directive) (j : Nat), (runBytes addr ds j).length = (ds.map dirLen).sum
  | [], _ => rfl
  | d :: ds, j => by
    rw [runBytes_cons, List.length_append, dirImage_length, runBytes_length addr ds (j + 1), List.map_cons,
      List.sum_cons]

theorem split_label {ro : Program} {i n : Nat} {l : Kraken.Label} (hat : ro[i]? = some (.label l))
    (hlen : i + 1 + n ≤ ro.length) :
    ro = ro.take i ++ (Kraken.Directive.label l :: (ro.drop (i + 1)).take n) ++ ro.drop (i + 1 + n) := by
  have hlt : i < ro.length := by omega
  have h1 : ro.drop i = Kraken.Directive.label l :: ro.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hlt]
    rw [List.getElem?_eq_getElem hlt] at hat
    rw [Option.some.inj hat]
  have h2 : ro.drop (i + 1) = (ro.drop (i + 1)).take n ++ ro.drop (i + 1 + n) := by
    have h := (List.take_append_drop n (ro.drop (i + 1))).symm
    rw [List.drop_drop] at h
    exact h
  conv => lhs; rw [← List.take_append_drop i ro, h1, h2]
  simp only [List.append_assoc, List.cons_append]

/-- **A label of the `.rodata` and the `n` directives after it are readable** for `m` bytes, `m` at most their
summed lengths. -/
theorem rdOK_at_label [Host] {code : Program} {k0 k1 : Nat} {a : CallArgs} {t : MachineData}
    (hro : Code rodata k1) (hdata : ∀ d ∈ rodata, isInstrDir d = false) {i n m : Nat} {l : Kraken.Label}
    (hat : rodata[i]? = some (.label l)) (hlen : i + 1 + n ≤ rodata.length)
    (hm : m ≤ (((rodata.drop (i + 1)).take n).map dirLen).sum) :
    @RdOK (xhostOf code rodata k0 k1 a t) (Kraken.Labels.label! l).toBitVec m := by
  have hs := split_label hat hlen
  have hpre : (rodata.take i).length = i := by rw [List.length_take]; omega
  have hlab : Kraken.Labels.label! l = Host.addrOf (k1 + (rodata.take i).length) :=
    label_ro (ro := rodata) (k1 := k1) (pre := rodata.take i)
      (rest := (rodata.drop (i + 1)).take n ++ rodata.drop (i + 1 + n)) (l := l) hro (by
        conv => lhs; rw [hs]
        simp only [List.append_assoc, List.cons_append])
  have h := rdOK_run (code := code) (k0 := k0) (a := a) (t := t) hro hdata hs (n := m) (by
    rw [runBytes_length, List.map_cons]
    simp only [dirLen, List.sum_cons, Nat.zero_add]
    exact hm)
  rw [hlab]
  exact h

theorem rodata_len : 1741 ≤ rodata.length := by
  have := ConLecheX86.F2.Roots.TieRodata.length_f2; omega

set_option maxRecDepth 1000000 in
theorem nsteps_at : rodata[0]? = some (Kraken.Directive.label "bi_init__nsteps") := by rfl
set_option maxRecDepth 1000000 in
theorem strlen_at : rodata[2]? = some (Kraken.Directive.label "bi_init__strlen") := by rfl
set_option maxRecDepth 1000000 in
theorem steps_at : rodata[4]? = some (Kraken.Directive.label "bi_init__steps") := by rfl
set_option maxRecDepth 1000000 in
theorem strs_at : rodata[1691]? = some (Kraken.Directive.label "bi_init__strs") := by rfl

set_option maxRecDepth 1000000 in
theorem nsteps_len : (((rodata.drop 1).take 1).map dirLen).sum = 8 := by decide
set_option maxRecDepth 1000000 in
theorem strlen_len : (((rodata.drop 3).take 1).map dirLen).sum = 8 := by decide
set_option maxRecDepth 1000000 in
theorem steps_len : (((rodata.drop 5).take 1686).map dirLen).sum = 13488 := by decide
set_option maxRecDepth 1000000 in
theorem strs_len : (((rodata.drop 1692).take 49).map dirLen).sum = 392 := by decide

section Four
variable [Host] {code : Program} {k0 k1 : Nat} {a : CallArgs} {t : MachineData} (hro : Code rodata k1)
  (hdata : ∀ d ∈ rodata, isInstrDir d = false)
include hro hdata

theorem nsteps_rdOK :
    @RdOK (xhostOf code rodata k0 k1 a t) (@ConLecheX86.Prove.F10.BiInit.nstepsA (xhostOf code rodata k0 k1 a t))
      8 :=
  rdOK_at_label (n := 1) hro hdata nsteps_at (by have := rodata_len; omega) (Nat.le_of_eq nsteps_len.symm)

theorem strlen_rdOK :
    @RdOK (xhostOf code rodata k0 k1 a t) (@ConLecheX86.Prove.F10.BiInit.strlenA (xhostOf code rodata k0 k1 a t))
      8 :=
  rdOK_at_label (n := 1) hro hdata strlen_at (by have := rodata_len; omega) (Nat.le_of_eq strlen_len.symm)

/-- The step table, for any step count up to the 1686 words the `.rodata` holds. -/
theorem steps_rdOK {N : Nat} (hN : N ≤ 1686) :
    @RdOK (xhostOf code rodata k0 k1 a t) (@ConLecheX86.Prove.F10.BiInit.stepsA (xhostOf code rodata k0 k1 a t))
      (8 * N) :=
  rdOK_at_label (n := 1686) hro hdata steps_at (by have := rodata_len; omega) (by rw [steps_len]; omega)

/-- The string block, for any byte count up to the 392 bytes of its 49 words. -/
theorem strs_rdOK {N : Nat} (hN : N ≤ 392) :
    @RdOK (xhostOf code rodata k0 k1 a t) (@ConLecheX86.Prove.F10.BiInit.strsA (xhostOf code rodata k0 k1 a t)) N :=
  rdOK_at_label (n := 49) hro hdata strs_at (by have := rodata_len; omega) (by rw [strs_len]; omega)

end Four

set_option maxRecDepth 100000 in
/-- The pinned table's sizes: 1686 step words, 391 string bytes. -/
theorem biSteps_length : ConLecheX86.Model.Builtin.biSteps.length = 1686 := by decide
set_option maxRecDepth 100000 in
theorem biStrs_length : ConLecheX86.Model.Builtin.biStrs.length = 391 := by decide

end ConLecheX86.F2.Compose.Bridge.FrAccBiRo

/-! ## The axioms of what this file adds -/
