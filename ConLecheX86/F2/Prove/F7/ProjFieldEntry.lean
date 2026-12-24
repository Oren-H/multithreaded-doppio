import ConLecheX86.F2.Prove.F7.ProjFieldCuts
import ConLecheX86.Prove.F7.Pw164R6
import ConLecheX86.Prove.F7.WcR4Aux
import ConLecheX86.F2.Prove.Head.ProjModel

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC

namespace ConLecheX86.F2.Prove.F7.ProjField
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.DefeqLazy (kc_split)

/-- A lambda's body: the unit that holds it, and what is known of it. -/
theorem lam_units {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h ty bd : Nat} (hv : st.viewE? h = some (.lam ty bd)) :
    img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 bd ∧ bd < 2 ^ 32 ∧ bd < h ∧ h + 2 < img.us.length ∧ LiveE st bd := by
  obtain ⟨-, hF, -, hsp, h32⟩ := live_facts2 hok hv
  obtain ⟨-, hlt, -, hlb⟩ := ConLecheX86.Prove.F7.Pw164.lam_kids hok.wf hv
  have hu : (Node.e (NodeE.lam ty bd)).units = 3 := rfl
  exact ⟨hF.2, by omega, hlt, by omega, hlb⟩

/-- An application's function: the unit that holds it, and what is known of it. -/
theorem app_units {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h f a : Nat} (hv : st.viewE? h = some (.app f a)) :
    img.us.getD (h + 1) 0#32 = BitVec.ofNat 32 f ∧ img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 a ∧ f < h ∧ a < h ∧ h + 2 < img.us.length ∧
      h < 2 ^ 32 ∧ LiveE st f ∧ LiveE st a := by
  obtain ⟨-, hF, -, hsp, h32⟩ := live_facts2 hok hv
  obtain ⟨hf, ha, hlf, hla⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
  have hu : (Node.e (NodeE.app f a)).units = 3 := rfl
  exact ⟨hF.1, hF.2, hf, ha, by omega, h32, hlf, hla⟩

/-- A variable's number: the word that holds it. -/
theorem bvar_word {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h j : Nat} (hv : st.viewE? h = some (.bvar j)) :
    u64At img.us (h + 2) = BitVec.ofNat 64 j ∧ j < 2 ^ 64 ∧ h + 3 < img.us.length := by
  obtain ⟨-, hF, -, hsp, -⟩ := live_facts2 hok hv
  obtain ⟨ent, he, hn⟩ := node?_eq_some (ConLecheX86.Prove.F5.Spine.node_of_viewE hv)
  have hfit := hok.wf.fits h ent he
  rw [hn] at hfit
  have hu : (Node.e (NodeE.bvar j)).units = 6 := by simp [Node.units, Node.small, Node.words]
  have hj : j < 65536 := by simpa [Node.fits] using hfit
  exact ⟨hF, by omega, by omega⟩

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

omit [XHost] in
theorem app_of_tag5 {v : NodeE} (h : tagOf (.e v) = 5) : ∃ f a, v = .app f a := by
  cases v <;> simp [tagOf] at h <;> exact ⟨_, _, rfl⟩

omit [XHost] in
theorem not_app {v : NodeE} (h : tagOf (.e v) ≠ 5) : ∀ f a, v ≠ .app f a := by rintro f a rfl; exact h rfl

omit [XHost] in
/-- One step of a side of the walk. -/
theorem Side.step {x : KArgs V PA} {top j c f a : Nat} {as : List Handle} (hwf : x.σ.store.WF) (h : Side V x top as j c)
    (hv : x.σ.store.viewE? c = some (.app f a)) : Side V x top as (j + 1) f := by
  obtain ⟨h1, -, L, hL, hl⟩ := h
  obtain ⟨hf, -, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hwf hv
  obtain ⟨h2, h3, -⟩ := step_app hwf hv hL
  exact ⟨by rw [h1, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf], hlf, _, h2, by omega⟩

omit [XHost] in
/-- A side that has reached its head. -/
theorem Side.at_head {x : KArgs V PA} {top j c : Nat} {as : List Handle} {v : NodeE} (h : Side V x top as j c) (hv : x.σ.store.viewE? c = some v)
    (hna : ∀ f a, v ≠ .app f a) : Red.appFnS x.σ.store top = some c ∧ as.length = j := by
  obtain ⟨h1, -, L, hL, hl⟩ := h
  obtain ⟨rfl, hf⟩ := args_other hv hna hL
  exact ⟨h1.trans hf, by simpa using hl⟩

omit [XHost] in
/-- A side that stands at an application has more arguments than it has passed. -/
theorem Side.at_app {x : KArgs V PA} {top j c f a : Nat} {as : List Handle} (hwf : x.σ.store.WF) (h : Side V x top as j c)
    (hv : x.σ.store.viewE? c = some (.app f a)) : j < as.length := by
  obtain ⟨-, -, L, hL, hl⟩ := h
  have := (step_app hwf hv hL).2.1
  omega

section Regions

variable {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V PA) (ha hb : Nat) (as bs : List Handle)
  (R : SepProp) (ra : Int64) (t : MachineData)

end Regions

end ConLecheX86.F2.Prove.F7.ProjField
