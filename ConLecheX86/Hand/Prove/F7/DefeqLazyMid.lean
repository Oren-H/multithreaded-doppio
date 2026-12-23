import ConLecheX86.Hand.Prove.F7.DefeqLazyCuts
import ConLecheX86.F2.Prove.F7.PropIrrel
import ConLecheX86.F2.Prove.F7.ProofIrrel
import ConLecheX86.F2.Prove.F7.QuickDefeq
import ConLecheX86.F2.Prove.F7.ProjPair
import ConLecheX86.Hand.Prove.F5.HeadWalk
import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.Prove.F7.WcR3Aux

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC
open ConLeche

namespace ConLecheX86.F2.Prove.F7.DefeqLazy
open_if_ns ConLecheX86.Prove

/-! ## Tag facts -/

/-- A header byte equal to `c` is the tag `c`. -/
theorem tag_of_eq {m : Nat} {v : NodeE} {w : BitVec m} {c : Nat} (ht : (BitVec.setWidth 8 w).toNat = tagOf (.e v))
    (hc : BitVec.setWidth 8 w = BitVec.ofNat 8 c) (hc8 : c < 256) : tagOf (.e v) = c := by
  rw [← ht, hc, BitVec.toNat_ofNat]; omega

/-- A header byte other than `c` is not the tag `c`. -/
theorem tag_of_ne {m : Nat} {v : NodeE} {w : BitVec m} {c : Nat} (ht : (BitVec.setWidth 8 w).toNat = tagOf (.e v))
    (hc : (BitVec.setWidth 8 w == BitVec.ofNat 8 c) = false) (hc8 : c < 256) : tagOf (.e v) ≠ c := by
  intro he
  have e : BitVec.setWidth 8 w = BitVec.ofNat 8 c :=
    BitVec.eq_of_toNat_eq (by rw [ht, he, BitVec.toNat_ofNat]; omega)
  rw [e] at hc
  exact absurd hc (by simp)

/-- Two application nodes at different handles: `quick_defeq`'s model answers `none` with no step. -/
theorem qd_apps {k : KnotH} {d a b : Nat} {va vb : NodeE} {σ : RState} (hne : a ≠ b)
    (ha : σ.store.viewE? a = some va) (hb : σ.store.viewE? b = some vb)
    (hta : tagOf (.e va) = 5) (htb : tagOf (.e vb) = 5) : quickDefEqHF2 k d a b σ = .ok (none, σ) :=
  QuickDefeq.qd_none hne ha hb (Or.inl ⟨hta.trans htb.symm, Or.inl hta⟩)

/-- **`whnf_core`'s frame-less exit in the model**: at every rank above 0 an application whose spine head is a constant that is no
recursor's is its own cheap `whnfCore` answer, the state unchanged. -/
def WcSlot (K : EnvV → Nat → Bool → KnotH) : Prop :=
  ∀ {fe : EnvV} {f : Nat} {e : Bool} {d : Nat} {i f0 a0 hh cn us : Handle} {σ : RState},
    σ.store.viewE? i = some (.app f0 a0) → Red.appFnS σ.store i = some hh → σ.store.viewE? hh = some (.const cn us) →
    (∀ cv mI rP isK rules, fe.findV σ.store cn ≠ some (.recInfo cv mI rP isK rules)) →
    (K fe (f + 1) e).whnfCore true d i σ = .ok (i, σ)

/-- The fuel word counted down twice. -/
theorem fuel_sub2 {φ : Nat} (h2 : 2 ≤ φ) (h : φ < 2 ^ 64) :
    BitVec.ofNat 64 (φ - 2) = BitVec.ofNat 64 φ - 2#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The fuel word is at least 2 when counting it down by two borrows nothing. -/
theorem fuel_ge2 {φ : Nat} (h : (BitVec.ofNat 64 φ).ult 2#64 = false) (h2 : φ < 2 ^ 64) : 2 ≤ φ := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
  omega

/-- A level-list node's count word (units `us + 2`, `us + 3`) and place. -/
theorem ls_word {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Handle} {L : List Handle}
    (hl : st.viewLs? us = some L) :
    u64At img.us (us + 2) = BitVec.ofNat 64 L.length ∧ us + 4 ≤ img.us.length ∧ us < 2 ^ 32 := by
  have hn := ConLecheX86.Link.node?_of_viewLs hl
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  obtain ⟨-, hF⟩ := hok.arena.node us ent hent
  have h1 := hok.wf2.span us ent hent
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  have h5 := hok.arena.len
  rw [hev] at hF h1
  have hu : 4 ≤ (Node.ls L).units := by
    simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false]
    omega
  refine ⟨hF.1, ?_, ?_⟩ <;> simp only [Handle] at h1 ⊢ <;> omega

theorem node_lt {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {c : Handle} {nd : Node}
    (hn : st.node? c = some nd) : c + 2 ≤ img.us.length ∧ c < 2 ^ 32 := by
  obtain ⟨ent, hent, -⟩ := node?_eq_some hn
  have h1 := hok.wf2.span c ent hent
  have h2 : 3 ≤ ent.node.units := by
    unfold Node.units
    split
    · omega
    · have := two_le_words ent.node; omega
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  have h5 := hok.arena.len
  constructor <;> simp only [Handle] at h1 ⊢ <;> omega

/-- A kind byte other than 6 (a `cmpb $6` not followed by its `je`), as a fact of its own. -/
theorem kind6_ne {w : BitVec 64} (h : (BitVec.setWidth 8 w == 6#8) = false) : (BitVec.setWidth 8 w == 6#8) = false :=
  h

/-- A register that holds the spine head the walk found holds 0 or the spine head. -/
theorem headZ_of {σ : RState} {a h : Handle} {r : BitVec 64} (hf : Red.appFnS σ.store a = some h)
    (hr : r.toNat = h) (hl : (σ.store.viewE? h).isSome) : ConLecheX86.F2.Prove.F7.Arm.HeadZ σ a r := by
  unfold ConLecheX86.F2.Prove.F7.Arm.HeadZ ConLecheX86.F2.Prove.F7.Arm.HeadR
  exact Or.inr ⟨h, hf, hr, hl⟩

/-- A cleared register holds 0 or the spine head. -/
theorem headZ_of_zero {σ : RState} {a : Handle} {r : BitVec 64} (hr : r = 0#64) :
    ConLecheX86.F2.Prove.F7.Arm.HeadZ σ a r := by
  unfold ConLecheX86.F2.Prove.F7.Arm.HeadZ
  exact Or.inl hr

section Machine

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (PI : KnotH → EnvV → Nat → H → H → RM Bool)
  (LDS : Bool → KnotH → EnvV → Nat → H → H → RM DeltaStepH)
  (LR : Bool → KnotH → EnvV → Nat → H → H → RM LazyResH)

/-! ## The inline frame-less exit: the walk with a tag test that jumps elsewhere, and the frame facts -/

set_option maxHeartbeats 1000000 in
/-- **A site of the walk whose tag test jumps elsewhere**: the code holds the tag test `testBlk X` (falling through
into the walk at `L`), the walk at `L`, then the block `bH` (ending at `e`). From the tag test with `rdx` = a live
node `x.e`: a node that is not an application jumps to `X` (`hX`, every register as before); an application goes
on in `bH` from the state `walkOutD s s'` (every register but `rdx` and the flags those of `s`) with `rdx` = its
head, a live node; the arena words and the frame `F` as before. -/
theorem walk_tail_to [XHost] {L X : String} {bH : Program} {kL e : Nat}
    (hbW : XInfixAt (ConLecheX86.Hand.Prove.F5.HeadWalk.walkBlk L) kL)
    (hbH : XInfixAt bH (kL + (ConLecheX86.Hand.Prove.F5.HeadWalk.walkBlk L).length))
    (he : kL + (ConLecheX86.Hand.Prove.F5.HeadWalk.walkBlk L).length + bH.length = e)
    {T : MachineState → Prop} {s : MachineData} {P : SepProp} (x : ConLecheX86.F2.Prove.F5.Spine.SpArgs)
    (F : SepProp)
    (hdx : s.regs.rdx.toBitVec.toNat = x.e) (hlive : (x.st.viewE? x.e).isSome) (hok : StoreImgOK2 x.st x.img)
    (hacc : RdOK s.regs.r15.toBitVec (4 * x.img.us.length))
    (hmem : P ⊢ (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ F)
    (hX : ∀ s' : MachineData, ConLecheX86.Hand.Prove.F5.HeadWalk.KeptD s s' →
      ExitS (fun a s'' => Runs a s'' T) (Kraken.Labels.label! X) s'
        (SepProp.Satisfies ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ F)))
    (hret : ∀ (s' : MachineData) (f0 a0 h : Nat), x.st.viewE? x.e = some (.app f0 a0) →
      Red.appFnS x.st x.e = some h → (x.st.viewE? h).isSome → s'.regs.rdx.toBitVec.toNat = h →
      wpS bH (fun s'' => Runs (Host.addrOf e) s'' T) (fun a s'' => Runs a s'' T)
        (ConLecheX86.Hand.Prove.F5.HeadWalk.walkOutD s s')
        (SepProp.Satisfies ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ F))) :
    wpS (ConLecheX86.Hand.Prove.F5.HeadWalk.testBlk X) (fun s' => Runs (Host.addrOf kL) s' T)
      (fun a s' => Runs a s' T) s (SepProp.Satisfies P) := by
  have hlL : Kraken.Labels.label! L = Host.addrOf kL := label_head hbW rfl
  refine wpS_conseq (fun m hm => SepProp.Satisfies.mono hmem hm) ?_
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  obtain ⟨htag, -, -, h2, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  have hdx' : s.regs.rdx.toBitVec.toNat < x.img.us.length := by omega
  unfold ConLecheX86.Hand.Prove.F5.HeadWalk.testBlk
  xstep
  ·
    refine hX _ ?_
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Kept.intro⟩
  ·
    rename_i hb
    rw [hdx] at hb
    obtain ⟨f0, a0, rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htag hb
    refine wpS_nil fun m hm => ?_
    rw [← hlL]
    refine runs_trans (ConLecheX86.Hand.Prove.F5.HeadWalk.walk_runs hbW x F s
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Kept.intro⟩
      (cur := x.e) hdx rfl ⟨f0, a0, hv⟩ (Nat.le_refl _) hok hacc hm) ?_
    rintro st ⟨hpc, hK, hm', h, hfn, hlh, hdxh⟩
    rw [hpc]
    exact ConLecheX86.Hand.Prove.F5.HeadWalk.walk_contD hbH he hK (hret st.data f0 a0 h hv hfn hlh hdxh) _ hm'

end Machine

end ConLecheX86.F2.Prove.F7.DefeqLazy
