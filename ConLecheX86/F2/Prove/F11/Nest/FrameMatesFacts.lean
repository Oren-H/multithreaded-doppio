import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Nest.FrameMatesFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest.Proof.FrameMatesFacts
open_if_ns ConLecheX86.Prove.F11.Nest.Proof.FrameMatesFacts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Proof

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.Prove.Env (EnvImg CRecOK ListAt KindAt u32At listWords entOff)
open ConLecheX86.F2.Prove.Env (EnvRep)

/-! ## The block's facts from the environment's image -/

theorem crec_of_findV {st : Store} {fe : EnvV} {img : StoreImg2} {e : EnvImg} {C : Handle} {c : CInfoH}
    (hr : EnvRep st fe img e) (hf : EnvV.findV st fe C = some c) :
    ∃ (ws : List (BitVec 64)) (lim o : Nat), CRecOK ws lim o c := by
  unfold EnvV.findV at hf
  cases hov : fe.ovl.find? (fun c => c.cv.name == C) with
  | some c' =>
    simp only [hov, Option.some.injEq] at hf
    subst hf
    have hmem : c' ∈ fe.ovl.reverse := List.mem_reverse.mpr (List.mem_of_find?_eq_some hov)
    obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hmem
    exact ⟨e.rws, e.rt, entOff e i, hr.ovl i c' (by rw [List.getElem?_eq_getElem hi, hci])⟩
  | none =>
    simp only [hov] at hf
    unfold EnvT.findH at hf
    cases hd : st.declOf C with
    | zero => rw [hd] at hf; exact absurd hf (by simp)
    | succ k =>
      rw [hd] at hf
      obtain ⟨hklt, -⟩ := Array.getElem?_eq_some_iff.mp hf
      have hoff : k < e.off.length := by rw [hr.off_len]; exact hklt
      exact ⟨e.ews, e.et, e.off[k], hr.crec k c _ hf (List.getElem?_eq_getElem hoff)⟩

/-! ## The tier's two uses of `KRep` -/

section Tier
variable [XHost]

theorem names_of_rep {T : TierI} {W : ConLecheX86.F2.Prove.F7.KView} (hT : T.V = ConLecheX86.F2.Prove.F7.KView.withEnv W) :
    ∀ (fe : EnvV) (x : KImg T.V) (σ : RState), KRep T.V fe x σ → NamesOK σ.store fe := by
  cases T
  dsimp only at hT
  subst hT
  exact fun _ _ _ h => ConLecheX86.F2.Prove.F7.EnvOKW.names h.2.2.1

theorem envRep_of_rep {T : TierI} {W : ConLecheX86.F2.Prove.F7.KView} (hT : T.V = ConLecheX86.F2.Prove.F7.KView.withEnv W) :
    ∀ (fe : EnvV) (x : KImg T.V) (σ : RState), KRep T.V fe x σ →
      ∃ e : EnvImg, EnvRep σ.store fe x.img e := by
  cases T
  dsimp only at hT
  subst hT
  exact fun _ x _ h => ⟨x.env, ConLecheX86.F2.Prove.F7.EnvOKW.rep h.2.2.1⟩

end Tier

/-! ## The two facts -/

section Facts
variable [XHost] {T : TierI} {W : ConLecheX86.F2.Prove.F7.KView} {fe : EnvV} {x : KImg T.V} {σ σ' : RState} {C : Handle}
  {v : List Handle}

omit [XHost] in
/-- `nestFrameMates` answers with a sub-list of the recorded block, the state unchanged. -/
theorem run_eq (hrun : @nestFrameMates RState T.I fe C σ = .ok (v, σ')) :
    σ' = σ ∧ v = nestFrameMates.go C (ConLecheX86.Prove.F11.Nest.Proof.FrameMatesFacts.blkOf fe σ.store C) [] := by
  have hm := ConLecheX86.Prove.F11.Nest.Proof.FrameMatesFacts.fm_model T.I T.store_eq fe C σ
  rw [hrun] at hm
  simp only [Except.ok.injEq, Prod.mk.injEq] at hm
  exact ⟨hm.2, hm.1⟩

/-- **Every mate is a NAME node of the store** (what `ggSig.regs` asks). -/
theorem mates_isName (hT : T.V = ConLecheX86.F2.Prove.F7.KView.withEnv W) (hrep : KRep T.V fe x σ)
    (hrun : @nestFrameMates RState T.I fe C σ = .ok (v, σ')) : ∀ h ∈ v, IsNameN σ'.store h := by
  have hn := names_of_rep hT fe x σ hrep
  obtain ⟨hσ, hv⟩ := run_eq hrun
  subst hσ; subst hv
  exact fun h hh => ConLecheX86.Prove.F11.Nest.Proof.FrameMatesFacts.blkOf_forall (fun _ _ hf => (hn.find hf).2) h (ConLecheX86.Prove.F11.Nest.Proof.FrameMatesFacts.go_nil_mem hh)

/-- **The mates are fewer than `2 ^ 32`**: the bound the environment's image gives (the block's u32 count
word).  `< 2 ^ 29` does NOT follow from it -- see the module note and `length_lt_of_room`. -/
theorem mates_length_lt (hT : T.V = ConLecheX86.F2.Prove.F7.KView.withEnv W) (hrep : KRep T.V fe x σ)
    (hrun : @nestFrameMates RState T.I fe C σ = .ok (v, σ')) : v.length < 2 ^ 32 := by
  obtain ⟨e, hr⟩ := envRep_of_rep hT fe x σ hrep
  obtain ⟨hσ, hv⟩ := run_eq hrun
  subst hσ; subst hv
  refine Nat.lt_of_le_of_lt (ConLecheX86.Prove.F11.Nest.Proof.FrameMatesFacts.go_nil_length_le C _) (ConLecheX86.Prove.F11.Nest.Proof.FrameMatesFacts.blkOf_length_lt (Nat.two_pow_pos 32) ?_)
  intro cv caps hf
  obtain ⟨ws, lim, o, hcr⟩ := crec_of_findV hr hf
  exact ConLecheX86.Prove.F11.Nest.Proof.FrameMatesFacts.all_length_lt hcr

/-- **The two facts the model gives**: the mates are name nodes of the store, and fewer than `2 ^ 32`. -/
theorem mates_facts (hT : T.V = ConLecheX86.F2.Prove.F7.KView.withEnv W) (hrep : KRep T.V fe x σ)
    (hrun : @nestFrameMates RState T.I fe C σ = .ok (v, σ')) :
    v.length < 2 ^ 32 ∧ ∀ h ∈ v, IsNameN σ'.store h :=
  ⟨mates_length_lt hT hrep hrun, mates_isName hT hrep hrun⟩

end Facts

end ConLecheX86.F2.Prove.F11.Nest.Proof.FrameMatesFacts
