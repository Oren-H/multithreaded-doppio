import ConLecheX86Text.Version37
import ConLecheX86.Carry.Tie
import ConLecheX86.F2.Prove.Lvl.SubstMC
import ConLecheX86.F2.Prove.Lvl.LeqAll
import ConLecheX86.F2.Prove.Lvl.Split
import ConLecheX86.F2.Prove.Lvl.FormAll
import ConLecheX86.F2.Prove.Lvl.SplitText
import ConLecheX86.F2.Prove.Lvl.SimpText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Lvl.LvlC
open ConLecheX86.F2.Prove.Lvl.SubstM (lvlSubstMC)
open ConLecheX86.Hand.Prove.Lvl.LeqLlq (HasLlq)

namespace ConLecheX86.F2.Prove.Lvl.Leq

/-- The texts of `lvl_flat.s`, `lvl_leq.s`, `lvl_leq_split.s`, `lvl_nf.s` and `lvl_simplify.s`, one behind the other. -/
def leqText : Program :=
  ((ConLecheX86.Text.Version37.fn.lvl_flat ++ ConLecheX86.Text.Version37.fn.lvl_leq) ++ (ConLecheX86.Text.Version37.fn.lvl_leq_split ++ ConLecheX86.Text.Version37.fn.lvl_nf)) ++
    ConLecheX86.Text.Version37.fn.lvl_simplify

variable [XHost]

/-- Where the five files lie. -/
theorem leqText_parts {k : Nat} (hk : XInfixAt leqText k) : (∃ i, XInfixAt ConLecheX86.Text.Version37.fn.lvl_flat i) ∧ (∃ i, XInfixAt ConLecheX86.Text.Version37.fn.lvl_leq i) ∧
    (∃ i, XInfixAt ConLecheX86.Text.Version37.fn.lvl_leq_split i) ∧ (∃ i, XInfixAt ConLecheX86.Text.Version37.fn.lvl_nf i) ∧
    ∃ i, XInfixAt ConLecheX86.Text.Version37.fn.lvl_simplify i :=
  have h := XInfixAt.append_left hk
  ⟨⟨_, XInfixAt.append_left (XInfixAt.append_left h)⟩, ⟨_, XInfixAt.append_right (XInfixAt.append_left h)⟩, ⟨_, XInfixAt.append_left (XInfixAt.append_right h)⟩,
    ⟨_, XInfixAt.append_right (XInfixAt.append_right h)⟩, ⟨_, XInfixAt.append_right hk⟩⟩

/-- **The two comparisons by a normal form**, from the piece of the code. -/
theorem form_of_leqText {k : Nat} (hk : XInfixAt leqText k) : FormC.LvlFormC :=
  let ⟨⟨_, hf⟩, _, _, ⟨_, hn⟩, _⟩ := leqText_parts hk
  FormC.lvlFormC_of_text hf hn

/-- **`lvl_simplify` with its guard's word**, from its contract and the piece of the code. -/
theorem simpR_of_leqText {k : Nat} (hk : XInfixAt leqText k) {V : Tables2} (h : (simpC V).Meets 0 (Kraken.Labels.label! "lvl_simplify")) :
    (SimpRoom.simpRC V).Meets 0 (Kraken.Labels.label! "lvl_simplify") :=
  let ⟨_, _, _, _, ⟨_, hs⟩⟩ := leqText_parts hk
  SimpRoom.simpRC_meets (Simp.code_eq_text2.trans ConLecheX86.Carry.Tie.lvl_simplify.symm ▸ hs) h

/-- **`lvl_leq_split` meets `splitC`**, given the contracts of `lvl_simplify`, `lvl_subst_m` and the four level makers. -/
theorem lvl_leq_split_meets {k : Nat} (hk : XInfixAt leqText k) {V : Tables2} [HasLlq V]
    (hsimp : (simpC V).Meets 0 (Kraken.Labels.label! "lvl_simplify"))
    (hsubst : (lvlSubstMC V).Meets 0 (Kraken.Labels.label! "lvl_subst_m"))
    (hzero : (mkLZeroVC V).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hsucc : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hmax : (ConLecheX86.F2.Prove.Store.mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (himax : (ConLecheX86.F2.Prove.Store.mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax")) :
    (splitC V).Meets 0 (Kraken.Labels.label! "lvl_leq_split") :=
  let ⟨_, ⟨_, hl⟩, ⟨_, hs⟩, _, _⟩ := leqText_parts hk
  Split.lvl_leq_split_meets_of hs (lvl_leq_core_meets hl hsimp hsubst hzero hsucc hmax himax) hsimp hsubst hzero hsucc

/-- **`lvl_leq` meets `leqC`**, given the same callees. -/
theorem lvl_leq_meets {k : Nat} (hk : XInfixAt leqText k) {V : Tables2} [HasLlq V]
    (hsimp : (simpC V).Meets 0 (Kraken.Labels.label! "lvl_simplify"))
    (hsubst : (lvlSubstMC V).Meets 0 (Kraken.Labels.label! "lvl_subst_m"))
    (hzero : (mkLZeroVC V).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hsucc : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hmax : (ConLecheX86.F2.Prove.Store.mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (himax : (ConLecheX86.F2.Prove.Store.mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax")) :
    (leqC V).Meets 0 (Kraken.Labels.label! "lvl_leq") :=
  let ⟨_, ⟨_, hl⟩, _, _, _⟩ := leqText_parts hk
  lvl_leq_meets_of hl (simpR_of_leqText hk hsimp) (form_of_leqText hk) (lvl_leq_split_meets hk hsimp hsubst hzero hsucc hmax himax)

end ConLecheX86.F2.Prove.Lvl.Leq
