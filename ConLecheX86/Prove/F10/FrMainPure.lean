import ConLecheX86.Prove.F10.FrMainC
import ConLecheX86.Prove.Store.GenMk
import ConLecheX86.M1.LinkHC
import ConLecheX86.M5.LinkEntries
import ConLecheX86.M5.PrepLink

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Prep
open ConLecheX86.Model.Builtin hiding namesH
open ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.F1.Lines
open ConLecheX86.Prove.F10.BiInit (NameW2)
open ConLecheX86.Prove.F10.ResetIds (IdsRoom)
open ConLecheX86.Prove.F10.Prep (nflag)
open ConLecheX86.Prove.F1 (bytesU)

namespace ConLecheX86.Prove.F10.FrMain

/-! ## Helpers -/

/-- Every element of a list whose `mapM` succeeds is mapped to a value. -/
theorem fm_isSome_of_mapM {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {L : List β}, l.mapM f = some L → ∀ a ∈ l, (f a).isSome
  | [], _, _, a, ha => by simp at ha
  | b :: l, L, h, a, ha => by
    obtain ⟨c, L', hc, hl, -⟩ := ConLecheX86.Link.Prep.mapM_cons_some.1 h
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [hc]; rfl
    · exact fm_isSome_of_mapM hl a ha

/-- The names of a decoding record decode. -/
theorem fm_names_dec {st : Store} {d : DeclH} (hd : (st.decD d).isSome) :
    ∀ n ∈ Prep.namesH d, (st.decodeN n).isSome := by
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.1 hd
  exact fm_isSome_of_mapM (ConLecheX86.Link.Prep.namesH_dec hD)

/-- A decoding name handle is a name node. -/
theorem fm_node_of_decodeN {st : Store} {h : Handle} (hd : (st.decodeN h).isSome) :
    ∃ v, st.node? h = some (.n v) := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hd
  cases hnode : st.node? h with
  | none => unfold Store.decodeN at hn; simp only [Store.viewN?, hnode] at hn; cases hn
  | some nd =>
    cases nd with
    | n v => exact ⟨v, rfl⟩
    | _ => unfold Store.decodeN at hn; simp only [Store.viewN?, hnode] at hn; cases hn

/-! ## The facts -/

end ConLecheX86.Prove.F10.FrMain
