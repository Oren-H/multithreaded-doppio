import ConLecheX86.FlushCone.Cap16.PromoteInst
import ConLecheX86.FlushCone.Cap16.PartBvarSweep
import ConLecheX86.Prove.Store.GenMk
import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86Text.Pa1
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Store.GenVarLemmas
import ConLecheX86.Prove.Env.Push
import ConLecheX86.Prove.Pins.ReadSpec

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Kept (TiledTo.no_straddle TiledTo.restrict_packed)

namespace ConLecheX86.Prove.Cap16.PartPromoArgs

open ConLecheX86.Prove.Cap16

variable [XHost]

/-! ## BeforeRehash -/

/-! ## The zone store -/

/-- The zone store is the cut at `P` with the capacity `pl`. -/
theorem zone_eq (st : Store) (P pl : Nat) :
    ({ cutTo st P with cap := pl } : Store) = st.restrict (fun h => decide (h < P)) P pl := rfl

/-- A hot table of the cut store is one of the zone store. -/
theorem zone_hot {keyOf : Node → Option (BitVec 64)} {st : Store} {P pl : Nat} {t : HotImg}
    (h : HotOK keyOf (cutTo st P) t) : HotOK keyOf ({ cutTo st P with cap := pl } : Store) t :=
  HotOK.congr h (fun _ => rfl)

/-- T_GEN of the cut store is T_GEN of the zone store. -/
theorem zone_gen {st : Store} {P pl : Nat} {t : GenImg} (h : GenOK (cutTo st P) t) :
    GenOK ({ cutTo st P with cap := pl } : Store) t :=
  GenOK.congr h (fun _ => rfl)

theorem cut_node? {st : Store} {P : Nat} {h : Handle} (hh : h < P) : (cutTo st P).node? h = st.node? h := by
  unfold cutTo; rw [ConLecheX86.Link.restrict_node?]; simp [hh]

theorem cut_nodes {st : Store} {P : Nat} {h : Handle} (hh : h < P) :
    (cutTo st P).nodes[h]? = st.nodes[h]? := by
  unfold cutTo; rw [ConLecheX86.Link.restrict_nodes]; simp [hh]

theorem cut_resBit {st : Store} {P : Nat} {h : Handle} (hh : h < P) : (cutTo st P).resBit h = st.resBit h := by
  unfold cutTo; rw [ConLecheX86.Link.restrict_resBit]; simp [hh]

open ConLecheX86.Prove.Env (EnvRep EnvImg nw)

theorem cut_node?_some {st : Store} {P : Nat} {h : Handle} {x : Node} (hx : (cutTo st P).node? h = some x) :
    h < P ∧ st.node? h = some x := by
  unfold cutTo at hx
  rw [ConLecheX86.Link.restrict_node?] at hx
  by_cases hh : h < P
  · simp only [hh, decide_true, if_true] at hx
    exact ⟨hh, hx⟩
  · simp [hh] at hx

theorem cut_declOf {st : Store} {P : Nat} {h : Handle} (hh : h < P) : (cutTo st P).declOf h = st.declOf h := by
  unfold cutTo; rw [ConLecheX86.Link.restrict_declOf]; simp [hh]

theorem cut_declOf_ge {st : Store} {P : Nat} {h : Handle} (hh : ¬ h < P) : (cutTo st P).declOf h = 0 := by
  unfold cutTo; rw [ConLecheX86.Link.restrict_declOf]; simp [hh]

theorem three_le_words_n (v : NodeN) : 3 ≤ (Node.n v).words := by
  cases v <;> simp [Node.words]

/-! ## The other tables at the zone store (`V = dwT (dlT storeT)`) -/

/-- **Every declared handle of the zone store is below its top**: the cut drops the declarations at or above
`P`. -/
theorem zone_declLive {st : Store} {P pl : Nat} :
    ConLecheX86.Prove.Pins.DeclLive ({ cutTo st P with cap := pl } : Store) := by
  intro h hd
  show h < P
  by_cases hh : h < P
  · exact hh
  · exact absurd (cut_declOf_ge (st := st) hh) hd

/-- **The swept bvar table describes the zone store**, when no node lies in the gap `[P, sb)`. -/
theorem zone_bvarOK {st : Store} {P pl sb : Nat} {b : BvarImg}
    (hb : ConLecheX86.Cap16.BvarSweep.BvarOKBelow st b sb) (hPsb : P ≤ sb)
    (hgap : ∀ h : Handle, P ≤ h → h < sb → st.nodes[h]? = none) :
    BvarOK ({ cutTo st P with cap := pl } : Store) b where
  len := hb.len
  sound := fun i hi hne => by
    have hs := hb.sound i hi hne
    have hp := hb.persistent i hne
    have hlt : b.slot i < P := by
      by_cases hh : b.slot i < P
      · exact hh
      · exfalso
        have hnone := hgap (b.slot i) (Nat.le_of_not_lt hh) hp
        have : st.node? (b.slot i) = none := by unfold Store.node?; rw [hnone]; rfl
        rw [this] at hs
        cases hs
    show (cutTo st P).node? (b.slot i) = some (.e (.bvar i))
    rw [cut_node? hlt]; exact hs
  complete := fun h i hv => by
    obtain ⟨hh, hv'⟩ := cut_node?_some (st := st) (P := P) hv
    exact hb.complete h i hv' (Nat.lt_of_lt_of_le hh hPsb)

/-! ## The names' declaration words at the zone store -/

theorem name_mem_hs (c : CInfoH) : c.cv.name ∈ CInfoH.hs c := by
  cases c <;> simp [CInfoH.hs, CValH.hs, CInfoH.cv]

end ConLecheX86.Prove.Cap16.PartPromoArgs
