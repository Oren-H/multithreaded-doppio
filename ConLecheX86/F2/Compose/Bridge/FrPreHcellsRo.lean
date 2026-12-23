import ConLecheX86Text.Version14
import ConLecheX86.Isa.RoImage
import ConLecheX86.Isa.DirImageBytes
import ConLecheX86Text.F2
import ConLecheX86.F2.Roots.TieRodata
import ConLecheX86.F2.Prove.F10.HoistSpec
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check ConLecheX86.Engine.RoImage
open X86WP (XHost)
open ConLecheX86.Engine (xhostOf)

namespace ConLecheX86.F2.Compose.Bridge.FrPreHcellsRo
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

open ConLecheX86.Text.Version14 (rodata)

/-- The 120 directives after the label. -/
abbrev depsRun : Program := (rodata.drop 4893).take 120

set_option maxRecDepth 1000000 in
/-- The label `pr_hoist__deps` is directive 4892 of the `.rodata`. -/
theorem deps_at : rodata[4892]? = some (Kraken.Directive.label "pr_hoist__deps") := by
  rfl

theorem deps_len : 5013 ≤ rodata.length := by
  have := ConLecheX86.F2.Roots.TieRodata.length_f2; omega

/-- **The split of the `.rodata` at `pr_hoist__deps`.** -/
theorem deps_hsplit :
    rodata = rodata.take 4892 ++ (Kraken.Directive.label "pr_hoist__deps" :: depsRun) ++ rodata.drop 5013 := by
  have h1 : rodata.drop 4892 = Kraken.Directive.label "pr_hoist__deps" :: rodata.drop 4893 := by
    have hlt : 4892 < rodata.length := by have := deps_len; omega
    rw [List.drop_eq_getElem_cons hlt]
    have h := deps_at
    rw [List.getElem?_eq_getElem hlt] at h
    rw [Option.some.inj h]
  have h2 : rodata.drop 4893 = depsRun ++ rodata.drop 5013 := by
    have h := (List.take_append_drop 120 (rodata.drop 4893)).symm
    rw [List.drop_drop] at h
    exact h
  conv => lhs; rw [← List.take_append_drop 4892 rodata, h1, h2]
  simp only [List.append_assoc, List.cons_append]

/-- The bytes of a list of constant data words (`.word n (.int64 c)`) and labels, which depend on no address;
`none` on any other directive. -/
def constBytes : List Directive → Option (List (BitVec 8))
  | [] => some []
  | .word n (.int64 c) :: ds => (constBytes ds).map ((Int.toBytes n c.toInt).map (·.toBitVec) ++ ·)
  | .label _ :: ds => constBytes ds
  | _ :: _ => none

/-- Constant words and labels have the same bytes at every address map. -/
theorem runBytes_of_const [Kraken.Labels] (addr : Nat → Int64) :
    ∀ (ds : List Directive) (j : Nat) (bs : List (BitVec 8)), constBytes ds = some bs → runBytes addr ds j = bs
  | [], _, bs, h => by simp only [constBytes, Option.some.injEq] at h; subst h; rfl
  | d :: ds, j, bs, h => by
    cases d with
    | word n e =>
      cases e with
      | int64 c =>
        simp only [constBytes, Option.map_eq_some_iff] at h
        obtain ⟨r, hr, rfl⟩ := h
        rw [runBytes_cons, runBytes_of_const addr ds (j + 1) r hr, ConLecheX86.Check.dirImage_word_int64_at]
      | _ => simp [constBytes] at h
    | label l =>
      rw [runBytes_cons, runBytes_of_const addr ds (j + 1) bs h, dirImage_label, List.nil_append]
    | _ => simp [constBytes] at h

set_option maxRecDepth 1000000 in
/-- The 120 directives are constant one-byte words whose bytes are `depsBytes` (a closed computation). -/
theorem deps_constBytes : constBytes depsRun = some ConLecheX86.Prove.F10.Hoist.depsBytes := by
  decide

/-- **The image of the 120 directives is `depsBytes`**, at every address map. -/
theorem deps_runBytes [Kraken.Labels] (addr : Nat → Int64) (j : Nat) :
    runBytes addr depsRun j = ConLecheX86.Prove.F10.Hoist.depsBytes :=
  runBytes_of_const addr depsRun j _ deps_constBytes

/-- **`pr_hoist__deps` out of the text's image**, as an equality (the form of `ro_chunk_keep`). -/
theorem deps_split [Host] {code : Program} {k0 k1 : Nat} (hro : Code rodata k1)
    (hdata : ∀ d ∈ rodata, isInstrDir d = false) :
    ∃ X, textImage code rodata k0 k1 =
      ((Kraken.Labels.label! "pr_hoist__deps").toBitVec ↦ᵣ ConLecheX86.Prove.F10.Hoist.depsBytes) ∗ X := by
  have hs := deps_hsplit
  have heq := textImage_split (code := code) (k0 := k0) hro hdata hs
  have hlab : Kraken.Labels.label! "pr_hoist__deps" = Host.addrOf (k1 + (rodata.take 4892).length) :=
    label_ro (ro := rodata) (k1 := k1) (pre := rodata.take 4892) (rest := depsRun ++ rodata.drop 5013)
      (l := "pr_hoist__deps") hro (by
        conv => lhs; rw [hs]
        simp only [List.append_assoc, List.cons_append])
  have hrun : runBytes (fun i => Host.addrOf (k1 + i)) (Kraken.Directive.label "pr_hoist__deps" :: depsRun)
      (rodata.take 4892).length = ConLecheX86.Prove.F10.Hoist.depsBytes := by
    rw [runBytes_cons, deps_runBytes]
    rfl
  rw [heq, hrun, ← hlab]
  exact ⟨_, rfl⟩

set_option maxRecDepth 1000000 in
/-- **`RdOK depsA 120`** at the top link's host: the table's bytes are in the text's image. -/
theorem deps_rdOK [Host] {code : Program} {k0 k1 : Nat} {a : CallArgs} {t : MachineData} (hro : Code rodata k1)
    (hdata : ∀ d ∈ rodata, isInstrDir d = false) :
    @RdOK (xhostOf code rodata k0 k1 a t) (@ConLecheX86.Prove.F10.Hoist.depsA (xhostOf code rodata k0 k1 a t))
      120 := by
  have hs := deps_hsplit
  have hlab : Kraken.Labels.label! "pr_hoist__deps" = Host.addrOf (k1 + (rodata.take 4892).length) :=
    label_ro (ro := rodata) (k1 := k1) (pre := rodata.take 4892) (rest := depsRun ++ rodata.drop 5013)
      (l := "pr_hoist__deps") hro (by
        conv => lhs; rw [hs]
        simp only [List.append_assoc, List.cons_append])
  have hrun : runBytes (fun i => Host.addrOf (k1 + i)) (Kraken.Directive.label "pr_hoist__deps" :: depsRun)
      (rodata.take 4892).length = ConLecheX86.Prove.F10.Hoist.depsBytes := by
    rw [runBytes_cons, deps_runBytes]
    rfl
  have h := rdOK_run (code := code) (k0 := k0) (a := a) (t := t) hro hdata hs (n := 120)
    (by rw [hrun]; decide)
  show @RdOK (xhostOf code rodata k0 k1 a t) (Kraken.Labels.label! "pr_hoist__deps").toBitVec 120
  rw [hlab]
  exact h

end ConLecheX86.F2.Compose.Bridge.FrPreHcellsRo
