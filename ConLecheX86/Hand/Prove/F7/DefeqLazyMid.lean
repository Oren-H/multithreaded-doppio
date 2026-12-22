import ConLecheX86.Hand.Prove.F7.DefeqLazyCuts
import ConLecheX86.F2.Prove.F7.PropIrrel
import ConLecheX86.F2.Prove.F7.ProofIrrel
import ConLecheX86.F2.Prove.F7.QuickDefeq
import ConLecheX86.F2.Prove.F7.ProjPair
import ConLecheX86.Hand.Prove.F5.HeadWalk
import ConLecheX86.Hand.Prove.F7.WcFast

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

/-- The knot's whnfCore slot at every rank above 0: the loop of the lazy projection over the knot one rank down, at
the limits `L` (the form of `whnf_core`'s hypothesis `WhnfCore.Hyp.hKC`). -/
def WcSlot (K : EnvV → Nat → Bool → KnotH) (L : Lim2) : Prop :=
  ∀ fe f e c d i, (K fe (f + 1) e).whnfCore c d i =
    ConLecheX86.Hand.Model.ProjLazy.whnfCoreLoopPF2 L fe e (K fe f e) d c whnfCoreLoopFuel [] i

/-- **`whnf_core`'s frame-less exit in the model**: an application whose spine head is a constant that is no
recursor's is its own cheap `whnf_core` answer, the state unchanged. -/
theorem wc_fa_exit {K : EnvV → Nat → Bool → KnotH} {L : Lim2} (hKC : WcSlot K L) {fe : EnvV} {f : Nat}
    {e : Bool} {d : Nat} {i f0 a0 hh cn us : Handle} {σ : RState}
    (hvc : σ.store.viewE? i = some (.app f0 a0)) (hfh : Red.appFnS σ.store i = some hh)
    (hvh : σ.store.viewE? hh = some (.const cn us))
    (hnr : ∀ cv mI rP isK rules, fe.findV σ.store cn ≠ some (.recInfo cv mI rP isK rules)) :
    (K fe (f + 1) e).whnfCore true d i σ = .ok (i, σ) := by
  rw [hKC, ConLecheX86.Prove.F7.WhnfCore.fuel_succ,
    ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux.app_done hvc hfh hvh rfl
      (ConLecheX86.F2.Prove.F7.WhnfCore.stuck_norec hvh hnr),
    ConLecheX86.F2.Prove.F7.WhnfCore.finH_nil]
  rfl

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

/-! ## The walks (`b4l`, `b4zl`): the walk to a spine's head inline -/

/-- Where the block `b4l` (the walk of the first side's spine) sits in the code. -/
theorem hb_b4l [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqLazy.code k) :
    XInfixAt ConLecheX86.F2.Prove.F7.DefeqLazy.b4l (k + ConLecheX86.F2.Prove.F7.DefeqLazy.b0.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b1.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b2.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b3.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4.length) := by
  have h := X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (show XInfixAt (ConLecheX86.F2.Prove.F7.DefeqLazy.b0 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b1 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b2 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b3 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4l ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4h ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4z ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4zl ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4zh ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4c ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b5 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b6 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b6h ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b6c ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b7 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b9 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b10 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b11 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b12 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b13 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b14) k from hk)))))))))))))))))
  simp only [List.length_append, ← Nat.add_assoc] at h
  exact h

/-- Where the block `b4h` (the head tests after it) sits in the code. -/
theorem hb_b4h [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqLazy.code k) :
    XInfixAt ConLecheX86.F2.Prove.F7.DefeqLazy.b4h (k + ConLecheX86.F2.Prove.F7.DefeqLazy.b0.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b1.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b2.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b3.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4l.length) := by
  have h := X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (show XInfixAt (ConLecheX86.F2.Prove.F7.DefeqLazy.b0 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b1 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b2 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b3 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4l ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4h ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4z ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4zl ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4zh ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4c ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b5 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b6 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b6h ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b6c ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b7 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b9 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b10 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b11 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b12 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b13 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b14) k from hk))))))))))))))))
  simp only [List.length_append, ← Nat.add_assoc] at h
  exact h

/-- Where the block `b4zl` (the walk of the second side's spine) sits in the code. -/
theorem hb_b4zl [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqLazy.code k) :
    XInfixAt ConLecheX86.F2.Prove.F7.DefeqLazy.b4zl (k + ConLecheX86.F2.Prove.F7.DefeqLazy.b0.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b1.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b2.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b3.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4l.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4h.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4z.length) := by
  have h := X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (show XInfixAt (ConLecheX86.F2.Prove.F7.DefeqLazy.b0 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b1 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b2 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b3 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4l ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4h ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4z ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4zl ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4zh ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4c ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b5 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b6 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b6h ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b6c ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b7 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b9 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b10 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b11 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b12 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b13 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b14) k from hk))))))))))))))
  simp only [List.length_append, ← Nat.add_assoc] at h
  exact h

/-- Where the block `b4zh` (the head tests after it) sits in the code. -/
theorem hb_b4zh [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqLazy.code k) :
    XInfixAt ConLecheX86.F2.Prove.F7.DefeqLazy.b4zh (k + ConLecheX86.F2.Prove.F7.DefeqLazy.b0.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b1.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b2.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b3.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4l.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4h.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4z.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4zl.length) := by
  have h := X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (show XInfixAt (ConLecheX86.F2.Prove.F7.DefeqLazy.b0 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b1 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b2 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b3 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4l ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4h ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4z ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4zl ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4zh ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b4c ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b5 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b6 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b6h ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b6c ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b7 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b9 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b10 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b11 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b12 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b13 ++ ConLecheX86.F2.Prove.F7.DefeqLazy.b14) k from hk)))))))))))))
  simp only [List.length_append, ← Nat.add_assoc] at h
  exact h

/-- Where the block `b4h` (the head tests after it) ends. -/
theorem he_b4h (k : Nat) :
    k + ConLecheX86.F2.Prove.F7.DefeqLazy.b0.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b1.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b2.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b3.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4.length + (ConLecheX86.Hand.Prove.F5.HeadWalk.walkBlk "defeq_lazy__pz1_l").length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4h.length =
      k + ConLecheX86.F2.Prove.F7.DefeqLazy.b0.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b1.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b2.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b3.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4l.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4h.length := rfl

/-- Where the block `b4zh` (the head tests after it) ends. -/
theorem he_b4zh (k : Nat) :
    k + ConLecheX86.F2.Prove.F7.DefeqLazy.b0.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b1.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b2.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b3.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4l.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4h.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4z.length + (ConLecheX86.Hand.Prove.F5.HeadWalk.walkBlk "defeq_lazy__pz2_l").length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4zh.length =
      k + ConLecheX86.F2.Prove.F7.DefeqLazy.b0.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b1.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b2.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b3.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4l.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4h.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4z.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4zl.length + ConLecheX86.F2.Prove.F7.DefeqLazy.b4zh.length := rfl

set_option maxHeartbeats 4000000 in
/-- **The region at `defeq_lazy__q1n`**: `prop_irrel`'s steps in `defeq_lazy`'s frame, at the model
`PropIrrel.propIrrelP pw` of `PI`: `prop_pw(a)`, `prop_pw(b)` (through `prop_pw`'s form at the stack need `nd`),
`proof_irrel(a, b, d)`; `true` returns, `false` goes to `defeq_lazy__pi0`. -/
theorem r_q1n {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqLazy.code k) (n : Nat)
    (pw : EnvV → Handle → RM (Option PropWhen)) (hPI : ∀ e k fe, PI k fe = PropIrrel.propIrrelP pw e k fe)
    {nd : Nat} (hpw : (PropIrrel.propPwF V pw nd).Meets 0 (Kraken.Labels.label! "prop_pw"))
    (hnd : nd + 48 ≤ cStackSlack)
    (hpiA : (armC V K ProofIrrel.proofIrrelA n).Meets 0 (Kraken.Labels.label! "proof_irrel"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat) :
    (cuts V K PI LDS n x R ra t).Region ((armC V K (fun e k fe => M3c.defeqLazyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Outcome 0 x R ra t) (.q1n σ xi φ) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩, hM, hbx, hbp, hla, hlb, hroom⟩ := hpre
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hneedW : x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat := by
    unfold cStackSlack at hlim hnd; omega
  have hneedA : x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hM' : LzM V K PI LDS n x x.σ = st1 x.e (K x.fe n x.e) x.fe
      (PropIrrel.propIrrelP pw x.e (K x.fe n x.e) x.fe) (LDS x.e (K x.fe n x.e) x.fe) x.a.d x.a.a x.a.b σ := by
    rw [hM, hPI x.e]
  simp only [InMemB, FrameB]
  xrun hk
  xcallK hpw with (ConLecheX86.F2.Prove.F7.KArgs.next V x xi σ φ (⟨x.a.a⟩ : ConLecheX86.F2.Prove.F7.HE)) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx32 hbx ha32, hla⟩
  case hrep => exact hrep
  case hn => exact hφt
  case htop => exact hφt
  case hlo => exact hlim
  case hneed => exact hneedW
  case hacc => exact hacc.of_geom hG
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14t h15t hkept (by xanyL hm')))
  case hret =>
  intro s1 pa σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
  simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
  have hG1 : KGeom V x.x x1 := hG.trans hgeo1
  have hX1 : x.σ.store.Ext σ1.store := hX.trans hext1
  have hX1_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext1 hX_pk hext1_pk
  have hΨ1 : φ1 ≤ φ := hφ1
  have hΦ1 : φ1 ≤ x.φ := Nat.le_trans hφ1 hφx
  have hpa : s1.regs.rax.toBitVec.toNat = pwCode pa := hres1
  xrun hk
  any_goals (
    have hca : pwCode pa = 1 :=
      PropIrrel.code_eq hpa 1 ‹BitVec.setWidth 32 s1.regs.rax.toBitVec = 1#32› (by decide)
    xcut (.pi0 σ1 x1 φ1)
    · refine ⟨?_, hM'.trans (RM.ite_false (PropIrrel.pp_false1 hm1 hca)), hbx, hbp, hla.ext hext1,
        hlb.ext hext1⟩
      unfold InPre
      exact ⟨hsp, by first | rfl | exact hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
        Nat.le_trans hΨ1 hφn, Nat.le_trans hΨ1 hφt, hΦ1, hrep1, hacc, hG1, hX1, hX1_pk⟩
    · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
      xsep hm)
  have hn1 : pwCode pa ≠ 1 :=
    PropIrrel.code_ne hpa 1 ‹(BitVec.setWidth 32 s1.regs.rax.toBitVec == 1#32) = false› (by decide)
  xcallK hpw with (ConLecheX86.F2.Prove.F7.KArgs.next V x x1 σ1 φ1 (⟨x.a.b⟩ : ConLecheX86.F2.Prove.F7.HE)) (frame := F2)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx32 hbp hb32, hlb.ext hext1⟩
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hΨ1 hφt
  case htop => exact Nat.le_trans hΨ1 hφt
  case hlo => exact hlim
  case hneed => exact hneedW
  case hacc => exact hacc.of_geom hG1
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14t h15t hkept (by xanyL hm')))
  case hret =>
  intro s2 pb σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
  simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
  have hG2 : KGeom V x.x x2 := hG1.trans hgeo2
  have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
  have hX2_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk
  have hΨ2 : φ2 ≤ φ := Nat.le_trans hφ2 hΨ1
  have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ1
  have hpb : s2.regs.rax.toBitVec.toNat = pwCode pb := hres2
  have hla2 : LiveE σ2.store x.a.a := hla.ext (hext1.trans hext2)
  have hlb2 : LiveE σ2.store x.a.b := hlb.ext (hext1.trans hext2)
  xrun hk
  any_goals (
    have hcb : pwCode pb = 1 :=
      PropIrrel.code_eq hpb 1 ‹BitVec.setWidth 32 s2.regs.rax.toBitVec = 1#32› (by decide)
    xcut (.pi0 σ2 x2 φ2)
    · refine ⟨?_, hM'.trans (RM.ite_false (PropIrrel.pp_false2 hm1 hn1 hm2 hcb)), hbx, hbp, hla2, hlb2⟩
      unfold InPre
      exact ⟨hsp, by first | rfl | exact hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
        Nat.le_trans hΨ2 hφn, Nat.le_trans hΨ2 hφt, hΦ2, hrep2, hacc, hG2, hX2, hX2_pk⟩
    · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
      xsep hm)
  any_goals (
    have hca : pwCode pa = 2 :=
      PropIrrel.code_eq hpa 2 ‹BitVec.setWidth 32 s1.regs.rax.toBitVec = 2#32› (by decide)
    have hcb : pwCode pb = 2 :=
      PropIrrel.code_eq hpb 2 ‹BitVec.setWidth 32 s2.regs.rax.toBitVec = 2#32› (by decide)
    xend
    exact dl_retB V K PI LDS true σ2 x2 φ2 hsp (by omega) rfl (by first | rfl | exact hdf)
      ⟨rfl, rfl, rfl, rfl, h14t, h15t⟩ hkept (hM'.trans (RM.ite_true (PropIrrel.pp_true hm1 hm2 ⟨hca, hcb⟩))) rfl
      hrep2 hG2 hX2 hΦ2 hX2_pk hm)
  all_goals (
    have hn2 : pwCode pb ≠ 1 :=
      PropIrrel.code_ne hpb 1 ‹(BitVec.setWidth 32 s2.regs.rax.toBitVec == 1#32) = false› (by decide)
    have hns : ¬(pwCode pa = 2 ∧ pwCode pb = 2) := by
      first
        | exact fun h => PropIrrel.code_ne hpa 2 ‹(BitVec.setWidth 32 s1.regs.rax.toBitVec == 2#32) = false›
            (by decide) h.1
        | exact fun h => PropIrrel.code_ne hpb 2 ‹(BitVec.setWidth 32 s2.regs.rax.toBitVec == 2#32) = false›
            (by decide) h.2
    xcallK hpiA with (ConLecheX86.F2.Prove.F7.KArgs.next V x x2 σ2 φ2 (⟨x.a.a, x.a.b, x.a.d⟩ : HHD)) (frame := F3)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨zx32 hbx ha32, zx32 hbp hb32, h12, hla2, hlb2⟩
    case hrep => exact hrep2
    case hn => exact Nat.le_trans hΨ2 hφn
    case htop => exact Nat.le_trans hΨ2 hφt
    case hlo => exact hlim
    case hneed => exact hneedA
    case hacc => exact hacc.of_geom hG2
    case hxacc => trivial
    case harea => exact harea
    case hal => exact hal
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14t h15t hkept (by xanyL hm')))
    case hret =>
    intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    have hG3 : KGeom V x.x x3 := hG2.trans hgeo3
    have hX3 : x.σ.store.Ext σ3.store := hX2.trans hext3
    have hX3_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk
    have hΨ3 : φ3 ≤ φ := Nat.le_trans hφ3 hΨ2
    have hΦ3 : φ3 ≤ x.φ := Nat.le_trans hφ3 hΦ2
    have hS := PropIrrel.pp_slow (e := x.e) (k := K x.fe n x.e) (d := x.a.d) hm1 hn1 hm2 hn2 hns hm3
    xrun hk
    any_goals (
      rename_i hb
      have hv := resB_true hres3 hb
      subst hv
      xend
      exact dl_retB V K PI LDS true σ3 x3 φ3 hsp (by omega) rfl (by first | rfl | exact hdf)
        ⟨rfl, rfl, rfl, rfl, h14t, h15t⟩ hkept (hM'.trans (RM.ite_true hS)) rfl hrep3 hG3 hX3 hΦ3 hX3_pk hm)
    rename_i hb
    have hv := resB_false hres3 hb
    subst hv
    xcut (.pi0 σ3 x3 φ3)
    · refine ⟨?_, hM'.trans (RM.ite_false hS), hbx, hbp, hla2.ext hext3, hlb2.ext hext3⟩
      unfold InPre
      exact ⟨hsp, by first | rfl | exact hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
        Nat.le_trans hΨ3 hφn, Nat.le_trans hΨ3 hφt, hΦ3, hrep3, hacc, hG3, hX3, hX3_pk⟩
    · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
      xsep hm)

/-- An inner cut's facts hold at a state with the same registers but `rdx` and the flags. -/
theorem inPre_keptD {n : Nat} {x : KArgs V HHD} {t : MachineData} {σ : RState} {xi : KImg V} {φ : Nat}
    {s s' : MachineData} (h : InPre V n x t σ xi φ s) (hK : ConLecheX86.Hand.Prove.F5.HeadWalk.KeptD s s') :
    InPre V n x t σ xi φ s' := by
  obtain ⟨-, -, -, -, hsp, -, -, -, -, -, -, h12, -, h14, h15, -, hdf, -⟩ := hK
  obtain ⟨a1, a2, -, rest⟩ := h
  unfold InPre
  rw [hsp, hdf, h12, h14, h15]
  exact ⟨a1, a2, Kept.intro, rest⟩

set_option maxHeartbeats 16000000 in
/-- **The region at `defeq_lazy__pi0`**: `whnf_core`'s frame-less exit of the first side, inline. An application
whose spine head is a constant with a nonzero name word whose record is not a recursor's is its own cheap
`whnf_core` answer (`wc_fa_exit`), after two fuel steps (a give-up below two); on at `defeq_lazy__pz2` with its
spine head in `rcx`. Any other first side goes to `defeq_lazy__pz1_c`, the call. -/
theorem r_pi0 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqLazy.code k) (n : Nat)
    (W : KView) (hV : V = ConLecheX86.F2.Prove.F7.KView.withEnv W) (L : Lim2) (hKC : WcSlot K L)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat) :
    (cuts V K PI LDS n x R ra t).Region ((armC V K (fun e k fe => M3c.defeqLazyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Outcome 0 x R ra t) (.pi0 σ xi φ) := by
  subst hV
  xenter hk
  obtain ⟨hin, hM, hbx, hbp, hla, hlb⟩ := hpre
  have hin0 := hin
  obtain ⟨hsp, hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩ := hin
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hacc' := hacc.of_geom hG
  have hok := hrep.1
  have hB : WrOK s.regs.r15.toBitVec (4 * xi.img.us.length) := by rw [h15]; exact hacc'.1.2.1
  have hB1 : RdOK s.regs.r15.toBitVec (4 * xi.img.us.length) := RdOK.of_wr hB
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc'.1.1
  have hS1 : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hE1 : RdOK xi.env.eb (8 * xi.env.ews.length) := RdOK.of_wr hacc'.2.2.1.1
  have htop' : φ < 2 ^ 64 := by unfold fuelTop at hφt; omega
  simp only [InMemB, FrameB]
  rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
      ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
  simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← h15, ← h14]
  xstep 2
  refine walk_tail_to (hb_b4l hk) (hb_b4h hk) (he_b4h k) ⟨σ.store, xi.img, x.a.a⟩ _ (zx32 hbx ha32) hla hok
    (RdOK.within_wr hB (by simp)) (by xent) ?_ ?_
  ·
    intro s1 hK1
    have ebx : s1.regs.rbx = s.regs.rbx := hK1.2.1
    have ebp : s1.regs.rbp = s.regs.rbp := hK1.2.2.2.1
    have esp : s1.regs.rsp = s.regs.rsp := hK1.2.2.2.2.1
    xcut (.pz1c σ xi φ)
    · exact ⟨inPre_keptD _ (by exact hin0) hK1, hM, by rw [ebx]; exact hbx, by rw [ebp]; exact hbp, hla, hlb⟩
    · rw [esp]
      simp only [InMemB, FrameB]
      rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
          ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h15, ← h14]
      xsep hm
  ·
    intro s' f0 a0 hh hvc hfh hlh hdxh
    try dsimp only at hvc hfh hlh
    obtain ⟨vh, hvh⟩ := Option.isSome_iff_exists.mp hlh
    obtain ⟨htag, hfld, hh2, hh3, hh32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvh
    have hdx : s'.regs.rdx.toBitVec.toNat = hh := hdxh
    have hb0 : s'.regs.rdx.toBitVec.toNat < xi.img.us.length := by omega
    have hb2 : s'.regs.rdx.toBitVec.toNat + 2 < xi.img.us.length := by omega
    xrun hk
    all_goals try
      xcut (.pz1c σ xi φ)
      · exact ⟨hin0, hM, hbx, hbp, hla, hlb⟩
      · simp only [InMemB, FrameB]
        rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
            ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
        simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [← h15, ← h14]
        xsep hm
    rename_i h4
    rw [hdx] at h4
    have h4' : tagOf (.e vh) = 4 := by rw [← htag, ← ConLecheX86.F2.Prove.F5.Spine.tag_byte, h4]; rfl
    obtain ⟨cn, us', rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_const_tag h4'
    have hfld' : u64At xi.img.us (hh + 2) = pack cn us' := hfld
    obtain ⟨vn, hvn⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.const_name' hok.wf hvh
    obtain ⟨Ls, hL⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.const_us hok.wf hvh
    obtain ⟨-, hus2, hus32⟩ := ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux.ls_word hok hL
    obtain ⟨hcn2, hcn32⟩ := ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux.node_lt hok hvn
    simp only [Handle] at hus32 hus2 hcn32 hcn2 hfld'
    obtain ⟨hcnu0, -⟩ := u64At_pack hfld' hcn32 hus32
    have hcnu : xi.img.us.getD (hh + 2) 0#32 = BitVec.ofNat 32 cn := hcnu0
    have hcnv : (BitVec.setWidth 64 (xi.img.us.getD (s'.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = cn := by
      rw [hdx, hcnu]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hcn32
    have hnwl := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvn
    have hb4 : (BitVec.setWidth 64 (xi.img.us.getD (s'.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat + 4 <
        xi.img.us.length := by omega
    xrun hk
    all_goals try
      xcut (.pz1c σ xi φ)
      · exact ⟨hin0, hM, hbx, hbp, hla, hlb⟩
      · simp only [InMemB, FrameB]
        rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
            ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
        simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [← h15, ← h14]
        xsep hm
    rename_i hnz
    rw [hcnv] at hnz ⊢
    have hw0 : (xi.img.us.getD (cn + 4) 0#32).toNat ≠ 0 := ConLecheX86.F2.Prove.Env.u32_ne_zero hnz
    have hnwv := ConLecheX86.F2.Prove.Env.nw_toNat xi.img.us cn
    have hw : ConLecheX86.F2.Prove.Env.nw xi.img.us cn ≠ 0 := by rw [hnwv]; exact hw0
    obtain ⟨c, hfind, hcrec⟩ := ConLecheX86.F2.Prove.Env.findV_P hrep.2.2.1.1 hvn hw
    have hol := hcrec.1
    have het := hrep.2.2.1.1.et_le
    have hgeo := hrep.2.2.1.1.eb_geom
    have hu32 := (xi.img.us.getD (cn + 4) 0#32).isLt
    have hix : (BitVec.setWidth 64 (xi.img.us.getD (cn + 4) 0#32) * 8#64).toNat / 8 =
        ConLecheX86.F2.Prove.Env.nw xi.img.us cn := by
      rw [ConLecheX86.F2.Prove.Env.sw64_u32_mul8, BitVec.toNat_ofNat, hnwv]; omega
    xrun hk
    all_goals try
      xcut (.pz1c σ xi φ)
      · exact ⟨hin0, hM, hbx, hbp, hla, hlb⟩
      · simp only [InMemB, FrameB]
        rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
            ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
        simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [← h15, ← h14]
        xsep hm
    all_goals try
      xend
      exact ConLecheX86.F2.Prove.F7.rmC.out_end _ Exit.GiveUp.exhausted h14t h15t hdf Kept.intro (by xanyL hm)
    have hf : (BitVec.ofNat 64 φ).ult 2#64 = false := by assumption
    have hφ2 : 2 ≤ φ := ConLecheX86.Hand.Prove.F7.WcFast.fuel_ge2 hf htop'
    have hk6 := kind6_ne (by assumption)
    rw [hix] at hk6
    have hnr : ∀ cv mI rP isK rules, x.fe.findV σ.store cn ≠ some (.recInfo cv mI rP isK rules) := by
      intro cv mI rP isK rules h
      rw [hfind] at h
      cases h
      exact ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_kind_ne hcrec hk6 cv mI rP isK rules rfl
    have hwc := wc_fa_exit (f := n - 1) (e := x.e) (d := x.a.d) hKC hvc hfh hvh hnr
    rw [show n - 1 + 1 = n by omega] at hwc
    xcut (.pz2 σ xi (φ - 2) x.a.a)
    · refine ⟨?_, hM.trans (st2_first hwc), hbx, hbp, hla, hlb, headZ_of hfh (zx32 hdx hh32) hlh⟩
      unfold InPre
      exact ⟨hsp, by first | rfl | exact hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
        by omega, by omega, by omega, hrep, hacc, hG, hX, hX_pk⟩
    · simp only [InMemB, FrameB]
      rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
          ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h15, ← h14, ConLecheX86.Hand.Prove.F7.WcFast.fuel_sub2 hφ2 htop']
      xsep hm

set_option maxHeartbeats 4000000 in
/-- **The region at `defeq_lazy__pz1_c`**: the cheap `whnf_core` of the first side, called; on at
`defeq_lazy__pz2` with its answer, `rcx` cleared. -/
theorem r_pz1c {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqLazy.code k) (n : Nat) (hK : KnotMeets V K n)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat) :
    (cuts V K PI LDS n x R ra t).Region ((armC V K (fun e k fe => M3c.defeqLazyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Outcome 0 x R ra t) (.pz1c σ xi φ) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩, hM, hbx, hbp, hla, hlb⟩ := hpre
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hneed : x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  simp only [InMemB, FrameB]
  xrun hk
  xcallK hK.whnfCore with (ConLecheX86.F2.Prove.F7.KArgs.next V x xi σ φ (⟨x.a.a, true, x.a.d⟩ : HFD)) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx32 hbx ha32, rfl, h12, hla⟩
  case hrep => exact hrep
  case hn => exact hφn
  case htop => exact hφt
  case hlo => exact hlim
  case hneed => exact hneed
  case hacc => exact hacc.of_geom hG
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14t h15t hkept (by xanyL hm')))
  case hret =>
  intro s1 a' σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
  simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
  have hG1 : KGeom V x.x x1 := hG.trans hgeo1
  have hX1 : x.σ.store.Ext σ1.store := hX.trans hext1
  have hX1_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext1 hX_pk hext1_pk
  have hΨ1 : φ1 ≤ φ := hφ1
  have hΦ1 : φ1 ≤ x.φ := Nat.le_trans hφ1 hφx
  have ha'32 : a' < 2 ^ 32 := hres1.2.lt32 hrep1.1.wf
  have hza : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = a' := zx32 hres1.1 ha'32
  xrun hk
  xcut (.pz2 σ1 x1 φ1 a')
  · refine ⟨?_, hM.trans (st2_first hm1), hza, hbp, hres1.2, hlb.ext hext1, headZ_of_zero (by first | rfl | simp)⟩
    unfold InPre
    exact ⟨hsp, by first | rfl | exact hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
      Nat.le_trans hΨ1 hφn, Nat.le_trans hΨ1 hφt, hΦ1, hrep1, hacc, hG1, hX1, hX1_pk⟩
  · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
    xsep hm

set_option maxHeartbeats 16000000 in
/-- **The region at `defeq_lazy__pz2`**: `whnf_core`'s frame-less exit of the second side, inline, the first
side's answer `a` in `rbx`, 0 or its spine head in `rcx`. When it applies the second side is its own answer after
two fuel steps (a give-up below two): an `a` that is not an application goes to `defeq_lazy__q2`; two different
application nodes go through `defeq_lazy__q2h` (the second side's spine head into `r8`) to `defeq_lazy__q2c` with
`quick_defeq`'s answer `none` from its model (`qd_apps`); the same node to `defeq_lazy__q2`. Any other second side
goes to `defeq_lazy__pz2_c`, the call. -/
theorem r_pz2 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqLazy.code k) (n : Nat)
    (W : KView) (hV : V = ConLecheX86.F2.Prove.F7.KView.withEnv W) (L : Lim2) (hKC : WcSlot K L)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat)
    (a : Handle) :
    (cuts V K PI LDS n x R ra t).Region ((armC V K (fun e k fe => M3c.defeqLazyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Outcome 0 x R ra t) (.pz2 σ xi φ a) := by
  subst hV
  xenter hk
  obtain ⟨hin, hM, hbx, hbp, hla, hlb, hz⟩ := hpre
  have hin0 := hin
  obtain ⟨hsp, hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩ := hin
  have ha32 : a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hacc' := hacc.of_geom hG
  have hok := hrep.1
  have hB : WrOK s.regs.r15.toBitVec (4 * xi.img.us.length) := by rw [h15]; exact hacc'.1.2.1
  have hB1 : RdOK s.regs.r15.toBitVec (4 * xi.img.us.length) := RdOK.of_wr hB
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc'.1.1
  have hS1 : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hE1 : RdOK xi.env.eb (8 * xi.env.ews.length) := RdOK.of_wr hacc'.2.2.1.1
  have htop' : φ < 2 ^ 64 := by unfold fuelTop at hφt; omega
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla
  have htna := viewE_tag8 hok hva
  have hwa := viewE_span hok hva
  simp only [handle_eq] at hwa
  have hbx0 : s.regs.rbx.toBitVec.toNat < xi.img.us.length := by omega
  simp only [InMemB, FrameB]
  rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
      ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
  simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← h15, ← h14]
  xstep 2
  refine walk_tail_to (hb_b4zl hk) (hb_b4zh hk) (he_b4zh k) ⟨σ.store, xi.img, x.a.b⟩ _ (zx32 hbp hb32) hlb hok
    (RdOK.within_wr hB (by simp)) (by xent) ?_ ?_
  ·
    intro s1 hK1
    have ebx : s1.regs.rbx = s.regs.rbx := hK1.2.1
    have ebp : s1.regs.rbp = s.regs.rbp := hK1.2.2.2.1
    have esp : s1.regs.rsp = s.regs.rsp := hK1.2.2.2.2.1
    xcut (.pz2c σ xi φ a)
    · exact ⟨inPre_keptD _ (by exact hin0) hK1, hM, by rw [ebx]; exact hbx, by rw [ebp]; exact hbp, hla, hlb⟩
    · rw [esp]
      simp only [InMemB, FrameB]
      rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
          ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h15, ← h14]
      xsep hm
  ·
    intro s' f0 a0 hh hvc hfh hlh hdxh
    try dsimp only at hvc hfh hlh
    obtain ⟨vh, hvh⟩ := Option.isSome_iff_exists.mp hlh
    obtain ⟨htag, hfld, hh2, hh3, hh32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvh
    have hdx : s'.regs.rdx.toBitVec.toNat = hh := hdxh
    have hb0 : s'.regs.rdx.toBitVec.toNat < xi.img.us.length := by omega
    have hb2 : s'.regs.rdx.toBitVec.toNat + 2 < xi.img.us.length := by omega
    xrun hk
    all_goals try
      xcut (.pz2c σ xi φ a)
      · exact ⟨hin0, hM, hbx, hbp, hla, hlb⟩
      · simp only [InMemB, FrameB]
        rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
            ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
        simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [← h15, ← h14]
        xsep hm
    rename_i h4
    rw [hdx] at h4
    have h4' : tagOf (.e vh) = 4 := by rw [← htag, ← ConLecheX86.F2.Prove.F5.Spine.tag_byte, h4]; rfl
    obtain ⟨cn, us', rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_const_tag h4'
    have hfld' : u64At xi.img.us (hh + 2) = pack cn us' := hfld
    obtain ⟨vn, hvn⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.const_name' hok.wf hvh
    obtain ⟨Ls, hL⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.const_us hok.wf hvh
    obtain ⟨-, hus2, hus32⟩ := ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux.ls_word hok hL
    obtain ⟨hcn2, hcn32⟩ := ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux.node_lt hok hvn
    simp only [Handle] at hus32 hus2 hcn32 hcn2 hfld'
    obtain ⟨hcnu0, -⟩ := u64At_pack hfld' hcn32 hus32
    have hcnu : xi.img.us.getD (hh + 2) 0#32 = BitVec.ofNat 32 cn := hcnu0
    have hcnv : (BitVec.setWidth 64 (xi.img.us.getD (s'.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = cn := by
      rw [hdx, hcnu]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hcn32
    have hnwl := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvn
    have hb4 : (BitVec.setWidth 64 (xi.img.us.getD (s'.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat + 4 <
        xi.img.us.length := by omega
    xrun hk
    all_goals try
      xcut (.pz2c σ xi φ a)
      · exact ⟨hin0, hM, hbx, hbp, hla, hlb⟩
      · simp only [InMemB, FrameB]
        rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
            ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
        simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [← h15, ← h14]
        xsep hm
    rename_i hnz
    rw [hcnv] at hnz ⊢
    have hw0 : (xi.img.us.getD (cn + 4) 0#32).toNat ≠ 0 := ConLecheX86.F2.Prove.Env.u32_ne_zero hnz
    have hnwv := ConLecheX86.F2.Prove.Env.nw_toNat xi.img.us cn
    have hw : ConLecheX86.F2.Prove.Env.nw xi.img.us cn ≠ 0 := by rw [hnwv]; exact hw0
    obtain ⟨c, hfind, hcrec⟩ := ConLecheX86.F2.Prove.Env.findV_P hrep.2.2.1.1 hvn hw
    have hol := hcrec.1
    have het := hrep.2.2.1.1.et_le
    have hgeo := hrep.2.2.1.1.eb_geom
    have hu32 := (xi.img.us.getD (cn + 4) 0#32).isLt
    have hix : (BitVec.setWidth 64 (xi.img.us.getD (cn + 4) 0#32) * 8#64).toNat / 8 =
        ConLecheX86.F2.Prove.Env.nw xi.img.us cn := by
      rw [ConLecheX86.F2.Prove.Env.sw64_u32_mul8, BitVec.toNat_ofNat, hnwv]; omega
    xrun hk
    all_goals try
      xcut (.pz2c σ xi φ a)
      · exact ⟨hin0, hM, hbx, hbp, hla, hlb⟩
      · simp only [InMemB, FrameB]
        rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
            ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
        simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [← h15, ← h14]
        xsep hm
    all_goals try
      xend
      exact ConLecheX86.F2.Prove.F7.rmC.out_end _ Exit.GiveUp.exhausted h14t h15t hdf Kept.intro (by xanyL hm)
    all_goals have hf : (BitVec.ofNat 64 φ).ult 2#64 = false := by assumption
    all_goals have hφ2 : 2 ≤ φ := ConLecheX86.Hand.Prove.F7.WcFast.fuel_ge2 hf htop'
    all_goals have hk6 := kind6_ne (by assumption)
    all_goals rw [hix] at hk6
    all_goals
      have hnr : ∀ cv mI rP isK rules, x.fe.findV σ.store cn ≠ some (.recInfo cv mI rP isK rules) := by
        intro cv mI rP isK rules h
        rw [hfind] at h
        cases h
        exact ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_kind_ne hcrec hk6 cv mI rP isK rules rfl
    all_goals have hwc := wc_fa_exit (f := n - 1) (e := x.e) (d := x.a.d) hKC hvc hfh hvh hnr
    all_goals rw [show n - 1 + 1 = n by omega] at hwc
    all_goals have hM3 := hM.trans (st2b_run hwc)
    any_goals (
      rename_i hta hab
      first | rw [hbx] at hta | skip
      have hne : a ≠ x.a.b := by
        first
          | exact ne_of_w32 hbx hbp ha32 hb32 hab
          | exact (ne_of_w32 hbp hbx hb32 ha32 hab).symm
      have hqn := qd_apps (k := K x.fe n x.e) (d := x.a.d) hne hva hvc (tag_of_eq htna hta (by decide)) rfl
      xcut (.q2c σ xi (φ - 2) a x.a.b)
      · refine ⟨?_, hM3.trans (RM.match_none hqn), hbx, hbp, hla, hlb, hz, headZ_of hfh (zx32 hdx hh32) hlh⟩
        unfold InPre
        exact ⟨hsp, by first | rfl | exact hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
          by omega, by omega, by omega, hrep, hacc, hG, hX, hX_pk⟩
      · simp only [InMemB, FrameB]
        rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
            ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
        simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [← h15, ← h14, ConLecheX86.Hand.Prove.F7.WcFast.fuel_sub2 hφ2 htop']
        xsep hm)
    all_goals (
      xcut (.q2 σ xi (φ - 2) a x.a.b)
      · refine ⟨?_, hM3, hbx, hbp, hla, hlb⟩
        unfold InPre
        exact ⟨hsp, by first | rfl | exact hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
          by omega, by omega, by omega, hrep, hacc, hG, hX, hX_pk⟩
      · simp only [InMemB, FrameB]
        rw [kc_split, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B xi.env =
            ConLecheX86.Prove.Env.EnvCells x.S xi.env from rfl]
        simp only [ConLecheX86.Prove.Env.EnvCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [← h15, ← h14, ConLecheX86.Hand.Prove.F7.WcFast.fuel_sub2 hφ2 htop']
        xsep hm)

set_option maxHeartbeats 4000000 in
/-- **The region at `defeq_lazy__pz2_c`**: the cheap `whnf_core` of the second side, called, the first side's
answer `a` in `rbx`; two different application nodes go to `defeq_lazy__q2n` with `quick_defeq`'s answer `none`
from its model; any other pair to `defeq_lazy__q2`. -/
theorem r_pz2c {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqLazy.code k) (n : Nat) (hK : KnotMeets V K n)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat)
    (a : Handle) :
    (cuts V K PI LDS n x R ra t).Region ((armC V K (fun e k fe => M3c.defeqLazyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Outcome 0 x R ra t) (.pz2c σ xi φ a) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩, hM, hbx, hbp, hla, hlb⟩ := hpre
  have ha32 : a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hneed : x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  simp only [InMemB, FrameB]
  xrun hk
  xcallK hK.whnfCore with (ConLecheX86.F2.Prove.F7.KArgs.next V x xi σ φ (⟨x.a.b, true, x.a.d⟩ : HFD)) (frame := F2)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx32 hbp hb32, rfl, h12, hlb⟩
  case hrep => exact hrep
  case hn => exact hφn
  case htop => exact hφt
  case hlo => exact hlim
  case hneed => exact hneed
  case hacc => exact hacc.of_geom hG
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14t h15t hkept (by xanyL hm')))
  case hret =>
  intro s2 b' σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
  simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
  have hG2 : KGeom V x.x x2 := hG.trans hgeo2
  have hX2 : x.σ.store.Ext σ2.store := hX.trans hext2
  have hX2_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext2 hX_pk hext2_pk
  have hΨ2 : φ2 ≤ φ := hφ2
  have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hφx
  have hb'32 : b' < 2 ^ 32 := hres2.2.lt32 hrep2.1.wf
  have hM3 : LzM V K PI LDS n x x.σ = st3 x.e (K x.fe n x.e) x.fe (LDS x.e (K x.fe n x.e) x.fe) x.a.d a b' σ2 :=
    hM.trans (st2b_run hm2)
  have hla' : LiveE σ2.store a := hla.ext hext2
  have hlb' : LiveE σ2.store b' := hres2.2
  have hzb : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = b' := zx32 hres2.1 hb'32
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla'
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb'
  have htna := viewE_tag8 hrep2.1 hva
  have htnb := viewE_tag8 hrep2.1 hvb
  have hwa := viewE_span hrep2.1 hva
  have hwb := viewE_span hrep2.1 hvb
  have hB : WrOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by rw [h15]; exact (hacc.of_geom hG2).1.2.1
  simp only [handle_eq] at hwa hwb
  rw [kc_split]
  rw [← h15]
  xrun hk
  any_goals (
    rename_i hta htb hab
    first | rw [hbx] at hta | skip
    first | rw [hzb] at htb | rw [hres2.1] at htb | skip
    have hne : a ≠ b' := by
      first
        | exact ne_of_w32 hbx hzb ha32 hb'32 hab
        | exact ne_of_w32 hbx hres2.1 ha32 hb'32 hab
    have hqn := qd_apps (k := K x.fe n x.e) (d := x.a.d) hne hva hvb (tag_of_eq htna hta (by decide))
      (tag_of_eq htnb htb (by decide))
    xcut (.q2n σ2 x2 φ2 a b')
    · refine ⟨?_, hM3.trans (RM.match_none hqn), hbx, hzb, hla', hlb'⟩
      unfold InPre
      exact ⟨hsp, by first | rfl | exact hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
        Nat.le_trans hΨ2 hφn, Nat.le_trans hΨ2 hφt, hΦ2, hrep2, hacc, hG2, hX2, hX2_pk⟩
    · rw [h15, ← kc_split] at hm
      simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
      xsep hm)
  all_goals (
    xcut (.q2 σ2 x2 φ2 a b')
    · refine ⟨?_, hM3, hbx, hzb, hla', hlb'⟩
      unfold InPre
      exact ⟨hsp, by first | rfl | exact hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
        Nat.le_trans hΨ2 hφn, Nat.le_trans hΨ2 hφt, hΦ2, hrep2, hacc, hG2, hX2, hX2_pk⟩
    · rw [h15, ← kc_split] at hm
      simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
      xsep hm)

set_option maxHeartbeats 4000000 in
/-- **The region at `defeq_lazy__q2`**: the second `quick_defeq(a, b, d)`: an answer returns, `none` goes to
`defeq_lazy__q2n`. -/
theorem r_q2 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqLazy.code k) (n : Nat)
    (hq : (rmC V { regs := HHD.regs, res := resOB }
      (fun x fe e => quickDefEqHF2 (K fe n e) x.d x.a x.b) n).Meets 0 (Kraken.Labels.label! "quick_defeq"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat)
    (a b : Handle) :
    (cuts V K PI LDS n x R ra t).Region ((armC V K (fun e k fe => M3c.defeqLazyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Outcome 0 x R ra t) (.q2 σ xi φ a b) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩, hM, hbx, hbp, hla, hlb⟩ := hpre
  have ha32 : a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hneed : x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  simp only [InMemB, FrameB]
  xrun hk
  xcallK hq with (ConLecheX86.F2.Prove.F7.KArgs.next V x xi σ φ (⟨a, b, x.a.d⟩ : HHD)) (frame := F3)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx32 hbx ha32, zx32 hbp hb32, h12, hla, hlb⟩
  case hrep => exact hrep
  case hn => exact hφn
  case htop => exact hφt
  case hlo => exact hlim
  case hneed => exact hneed
  case hacc => exact hacc.of_geom hG
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14t h15t hkept (by xanyL hm')))
  case hret =>
  intro s3 q3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
  simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
  have hG3 : KGeom V x.x x3 := hG.trans hgeo3
  have hX3 : x.σ.store.Ext σ3.store := hX.trans hext3
  have hX3_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext3 hX_pk hext3_pk
  have hΨ3 : φ3 ≤ φ := hφ3
  have hΦ3 : φ3 ≤ x.φ := Nat.le_trans hφ3 hφx
  xrun hk
  any_goals (
    rename_i hq3
    obtain ⟨v3, rfl, hrax3⟩ := rax_ob hres3 hq3
    xend
    exact dl_retB V K PI LDS v3 σ3 x3 φ3 hsp (by omega) rfl (by first | rfl | exact hdf)
      ⟨rfl, rfl, rfl, rfl, h14t, h15t⟩ hkept (hM.trans (RM.match_some hm3)) hrax3 hrep3 hG3 hX3 hΦ3 hX3_pk hm)
  rename_i hq3
  have hq3n := rax_ob2 hres3 hq3
  subst hq3n
  xcut (.q2n σ3 x3 φ3 a b)
  · refine ⟨?_, hM.trans (RM.match_none hm3), hbx, hbp, hla.ext hext3, hlb.ext hext3⟩
    unfold InPre
    exact ⟨hsp, by first | rfl | exact hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
      Nat.le_trans hΨ3 hφn, Nat.le_trans hΨ3 hφt, hΦ3, hrep3, hacc, hG3, hX3, hX3_pk⟩
  · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
    xsep hm

set_option maxHeartbeats 4000000 in
/-- **The region at `defeq_lazy__q2n`**: no spine head is known: `rcx` and `r8` are cleared, on at
`defeq_lazy__q2c`. -/
theorem r_q2n {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqLazy.code k) (n : Nat)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat)
    (a b : Handle) :
    (cuts V K PI LDS n x R ra t).Region ((armC V K (fun e k fe => M3c.defeqLazyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Outcome 0 x R ra t) (.q2n σ xi φ a b) := by
  xenter hk
  obtain ⟨hin, hM, hbx, hbp, hla, hlb⟩ := hpre
  simp only [InMemB, FrameB]
  xrun hk
  xcut (.q2c σ xi φ a b)
  · exact ⟨hin, hM, hbx, hbp, hla, hlb, headZ_of_zero (by first | rfl | simp), headZ_of_zero (by first | rfl | simp)⟩
  · simp only [InMemB, FrameB]
    xsep hm

set_option maxHeartbeats 4000000 in
/-- **The region at `defeq_lazy__q2c`**: `lazy_delta`, `rcx` and `r8` each 0 or the spine head of its side; a
verdict returns; on `.unknown a₁ b₁` (the spine heads in `r8`, `r9`) a head `a₁` that is not a projection node goes
to `defeq_lazy__np` with `defeq_proj_pair`'s answer `false` from its model; otherwise `defeq_proj_pair` is called:
`true` returns, `false` jumps to `defeq_lazy__full` (`a₁` is its own head, a projection). -/
theorem r_q2c {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqLazy.code k) (n : Nat)
    (hld : (rmC V { regs := fun σ x t => HHD.regs σ x t ∧ ConLecheX86.F2.Prove.F7.Arm.HeadZ σ x.a t.regs.rcx.toBitVec ∧
        ConLecheX86.F2.Prove.F7.Arm.HeadZ σ x.b t.regs.r8.toBitVec, res := ConLecheX86.F2.Prove.F7.Arm.resLazyH }
      (fun x fe e => M3c.lazyDeltaReductionGHF2 e (K fe n e) fe (LDS e (K fe n e) fe) x.d defeqLoopFuel x.a x.b)
      n).Meets 0 (Kraken.Labels.label! "lazy_delta"))
    (hpp : (armC V K (fun e k fe => M3c.defeqProjPairGHF2 k fe (LDS e k fe)) n).Meets 0
      (Kraken.Labels.label! "defeq_proj_pair"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat)
    (a b : Handle) :
    (cuts V K PI LDS n x R ra t).Region ((armC V K (fun e k fe => M3c.defeqLazyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Outcome 0 x R ra t) (.q2c σ xi φ a b) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩, hM, hbx, hbp, hla, hlb, hzc, hz8⟩ := hpre
  have ha32 : a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hneed : x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  simp only [InMemB, FrameB]
  xrun hk
  xcallK hld with (ConLecheX86.F2.Prove.F7.KArgs.next V x xi σ φ (⟨a, b, x.a.d⟩ : HHD)) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨⟨zx32 hbx ha32, zx32 hbp hb32, h12, hla, hlb⟩, hzc, hz8⟩
  case hrep => exact hrep
  case hn => exact hφn
  case htop => exact hφt
  case hlo => exact hlim
  case hneed => exact hneed
  case hacc => exact hacc.of_geom hG
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14t h15t hkept (by xanyL hm')))
  case hret =>
  intro s1 r1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
  simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
  have hG1 : KGeom V x.x x1 := hG.trans hgeo1
  have hX1 : x.σ.store.Ext σ1.store := hX.trans hext1
  have hX1_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext1 hX_pk hext1_pk
  have hΨ1 : φ1 ≤ φ := hφ1
  have hΦ1 : φ1 ≤ x.φ := Nat.le_trans hφ1 hφx
  xrun hk
  any_goals (
    obtain ⟨v1, rfl, hrax1⟩ := lazy_verdict hres1 (by assumption)
    xend
    exact dl_retB V K PI LDS v1 σ1 x1 φ1 hsp (by omega) rfl (by first | rfl | exact hdf)
      ⟨rfl, rfl, rfl, rfl, h14t, h15t⟩ hkept (hM.trans (tailL_verdict hm1)) hrax1 hrep1 hG1 hX1 hΦ1 hX1_pk hm)
  obtain ⟨a₁, b₁, rfl, hrdx1, ha1, hb1, hla1, hlb1, hha1, hhb1⟩ := lazy_unknown hres1 (by assumption)
  have hM1 : LzM V K PI LDS n x x.σ = tailU x.e (K x.fe n x.e) x.fe (LDS x.e (K x.fe n x.e) x.fe) x.a.d a₁ b₁ σ1 :=
    hM.trans (tailL_unknown hm1)
  have hza1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rdx.toBitVec)).toNat = a₁ := lo32_of hrdx1 ha1
  have hzb1 : (BitVec.setWidth 64 (BitVec.setWidth 32 (s1.regs.rdx.toBitVec >>> 32))).toNat = b₁ :=
    hi32_of hrdx1 ha1 hb1
  obtain ⟨va1, hva1⟩ := Option.isSome_iff_exists.mp hla1
  obtain ⟨vb1, hvb1⟩ := Option.isSome_iff_exists.mp hlb1
  have htna1 := viewE_tag8 hrep1.1 hva1
  have hwa1 := viewE_span hrep1.1 hva1
  have hB : WrOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by rw [h15]; exact (hacc.of_geom hG1).1.2.1
  simp only [handle_eq] at hwa1
  rw [kc_split]
  rw [← h15]
  xrun hk
  any_goals (
    rename_i htag
    first | rw [hza1] at htag | skip
    have hnp : tagOf (.e va1) ≠ 11 := tag_of_ne htna1 htag (by decide)
    xcut (.np σ1 x1 φ1 a₁ b₁)
    · refine ⟨?_, hM1.trans (RM.ite_false (ProjPair.dpp_na hva1 hvb1 hnp)), hza1, hzb1, hla1, hlb1, hha1, hhb1⟩
      unfold InPre
      exact ⟨hsp, by first | rfl | exact hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
        Nat.le_trans hΨ1 hφn, Nat.le_trans hΨ1 hφt, hΦ1, hrep1, hacc, hG1, hX1, hX1_pk⟩
    · rw [h15, ← kc_split] at hm
      simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
      xsep hm)
  rename_i htagP
  first | rw [hza1] at htagP | skip
  have hpa : tagOf (.e va1) = 11 := tag_of_eq htna1 htagP (by decide)
  xcallK hpp with (ConLecheX86.F2.Prove.F7.KArgs.next V x x1 σ1 φ1 (⟨a₁, b₁, x.a.d⟩ : HHD)) (frame := F2)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    rw [h15, ← kc_split]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨hza1, hzb1, h12, hla1, hlb1⟩
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hΨ1 hφn
  case htop => exact Nat.le_trans hΨ1 hφt
  case hlo => exact hlim
  case hneed => exact hneed
  case hacc => exact hacc.of_geom hG1
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14t h15t hkept (by xanyL hm')))
  case hret =>
  intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
  simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
  have hG2 : KGeom V x.x x2 := hG1.trans hgeo2
  have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
  have hX2_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk
  have hΨ2 : φ2 ≤ φ := Nat.le_trans hφ2 hΨ1
  have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ1
  xrun hk
  any_goals (
    rename_i hb
    have hv := resB_true hres2 hb
    subst hv
    xend
    exact dl_retB V K PI LDS true σ2 x2 φ2 hsp (by omega) rfl (by first | rfl | exact hdf)
      ⟨rfl, rfl, rfl, rfl, h14t, h15t⟩ hkept (hM1.trans (RM.ite_true hm2)) rfl hrep2 hG2 hX2 hΦ2 hX2_pk hm)
  rename_i hb
  have hv := resB_false hres2 hb
  subst hv
  have hv2 : σ2.store.viewE? a₁ = some va1 := hext2.viewE? hva1
  have hapA : Red.appFnS σ2.store a₁ = some a₁ := by
    rw [Red.appFnS, hv2]; cases va1 <;> first | rfl | exact absurd hpa (by decide) | simp [tagOf] at hpa
  have hPa : headIsProjH a₁ σ2 = .ok (true, σ2) := by
    rw [headIsProj_run hapA hv2]; cases va1 <;> first | rfl | exact absurd hpa (by decide) | simp [tagOf] at hpa
  obtain ⟨hb2, hfb2, -, hlb2⟩ := ConLecheX86.F2.Prove.F7.Arm.HeadR.ext hext2 hhb1
  obtain ⟨vb2, hvb2⟩ := Option.isSome_iff_exists.mp hlb2
  have hPb := headIsProj_run hfb2 hvb2
  xcut (.full σ2 x2 φ2 a₁ b₁)
  · refine ⟨?_, (hM1.trans (RM.ite_false hm2)).trans (tailP_full hPa hPb (Or.inl rfl)), hza1, hzb1,
      hla1.ext hext2, hlb1.ext hext2⟩
    unfold InPre
    exact ⟨hsp, by first | rfl | exact hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
      Nat.le_trans hΨ2 hφn, Nat.le_trans hΨ2 hφt, hΦ2, hrep2, hacc, hG2, hX2, hX2_pk⟩
  · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell]
    xsep hm

set_option maxHeartbeats 4000000 in
/-- **The region at `defeq_lazy__np`**: the head tests on `r8` (the spine head of `a₁`) and `r9` (that of `b₁`),
which `lazy_delta` answered: a projection head goes to `defeq_lazy__full`, neither to `defeq_lazy__stuck`. The
hypothesis on `spine_len` is not used. -/
theorem r_np {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqLazy.code k) (n : Nat)
    (_hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (xi : KImg V) (φ : Nat) (a b : Handle) :
    (cuts V K PI LDS n x R ra t).Region ((armC V K (fun e k fe => M3c.defeqLazyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Outcome 0 x R ra t) (.np σ xi φ a b) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim, hφn, hφt, hφx, hrep,
    hacc, hG, hX, hX_pk⟩, hM, hbx, hbp, hla, hlb, hha, hhb⟩ := hpre
  obtain ⟨ha', hfa, hr8, hla'⟩ := hha
  obtain ⟨hb', hfb, hr9, hlb'⟩ := hhb
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla'
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb'
  have htna := viewE_tag8 hrep.1 hva
  have htnb := viewE_tag8 hrep.1 hvb
  have hwa := viewE_span hrep.1 hva
  have hwb := viewE_span hrep.1 hvb
  have hPa := headIsProj_run hfa hva
  have hPb := headIsProj_run hfb hvb
  have hB : WrOK s.regs.r15.toBitVec (4 * xi.img.us.length) := by rw [h15]; exact (hacc.of_geom hG).1.2.1
  simp only [handle_eq] at hwa hwb hr8 hr9
  simp only [InMemB, FrameB]
  rw [kc_split, ← h15]
  xrun hk
  all_goals first
    |
      (rename_i htag
       rw [hr8] at htag
       have hp := isProj_of_tag htna htag
       xcut (.full σ xi φ a b)
       · refine ⟨?_, hM.trans (tailP_full hPa hPb (Or.inl hp)), hbx, hbp, hla, hlb⟩
         unfold InPre
         exact ⟨hsp, by first | rfl | exact hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
           hφn, hφt, hφx, hrep, hacc, hG, hX, hX_pk⟩
       · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell, kc_split]
         try simp only [KnotWords, LimitCell, FuelCell, TowerCell] at hm
         rw [← h15]
         xsep hm)
    |
      (rename_i hta htb
       rw [hr8] at hta
       rw [hr9] at htb
       have hpa := notProj_of_tag htna hta
       have hpb := notProj_of_tag htnb htb
       rw [hpa] at hPa
       rw [hpb] at hPb
       xcut (.stuck σ xi φ a b)
       · refine ⟨?_, hM.trans (tailP_stuck hPa hPb), hbx, hbp, hla, hlb⟩
         unfold InPre
         exact ⟨hsp, by first | rfl | exact hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
           hφn, hφt, hφx, hrep, hacc, hG, hX, hX_pk⟩
       · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell, kc_split]
         try simp only [KnotWords, LimitCell, FuelCell, TowerCell] at hm
         rw [← h15]
         xsep hm)
    |
      (rename_i hta htb
       rw [hr9] at htb
       have hq := isProj_of_tag htnb htb
       xcut (.full σ xi φ a b)
       · refine ⟨?_, hM.trans (tailP_full hPa hPb (Or.inr hq)), hbx, hbp, hla, hlb⟩
         unfold InPre
         exact ⟨hsp, by first | rfl | exact hdf, hkept, h14t, h15t, h12, h14, h15, hal, hlo8, harea, hsr, hsw, hlim,
           hφn, hφt, hφx, hrep, hacc, hG, hX, hX_pk⟩
       · simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell, kc_split]
         try simp only [KnotWords, LimitCell, FuelCell, TowerCell] at hm
         rw [← h15]
         xsep hm)

end Machine

end ConLecheX86.F2.Prove.F7.DefeqLazy
