import ConLecheX86.F2.Compose.Bridge.FrAccBiRo
import ConLecheX86.F2.Roots.TieRodata

open Kraken.X64

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check ConLecheX86.Engine.RoImage
open X86WP (XHost)
open ConLecheX86.Engine (xhostOf)

namespace ConLecheX86.F2.Compose.Bridge.FrAccBiRo

open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge
open ConLecheX86.Text.Version26 (rodata)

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

end ConLecheX86.F2.Compose.Bridge.FrAccBiRo
