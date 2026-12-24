import ConLecheX86.F2.Prove.F7.Mask.WalkMem

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link ConLecheX86.Link.Head
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Mask
open_if_ns ConLecheX86.Prove

/-! ## One turn of the model -/

section Turn
variable {fe : EnvV} {σ : RState} {h f a : Handle} {E L : List MV} {p : MF} {w : MW}

theorem turn_app_full (hv : σ.store.viewE? h = some (.app f a)) (hL : 31 ≤ L.length) : maskStepF2 fe h E L p w σ = .ok (.ret false w, σ) := by
  unfold maskStepF2
  rw [bind_val (run_view hv)]
  dsimp only
  rw [ite_eq_left hL]; rfl

theorem turn_app (hv : σ.store.viewE? h = some (.app f a)) (hL : L.length < 31) {v : MV} (ha : maskArg a E σ = .ok (some v, σ)) :
    maskStepF2 fe h E L p w σ = .ok (.disp f E (v :: L) p w, σ) := by
  unfold maskStepF2
  rw [bind_val (run_view hv)]
  dsimp only
  rw [ite_eq_right (by omega), bind_val ha]; rfl

theorem arg_closed (h0 : σ.store.lbr a = 0) : maskArg a E σ = .ok (some (.clo a [] false), σ) := by
  unfold maskArg
  rw [bind_val (run_lbr a), ite_eq_left h0]; rfl

theorem arg_var {i : Nat} {v : MV} (h0 : σ.store.lbr a ≠ 0) (hv : σ.store.viewE? a = some (.bvar i)) (hE : E[i]? = some v) : maskArg a E σ = .ok (some v, σ) := by
  unfold maskArg
  rw [bind_val (run_lbr a), ite_eq_right h0, bind_val (run_view hv)]
  dsimp only
  rw [hE]; rfl

theorem arg_node {u : NodeE} (h0 : σ.store.lbr a ≠ 0) (hv : σ.store.viewE? a = some u) (hn : ∀ i, u ≠ .bvar i) :
    maskArg a E σ = .ok (some (.clo a E (anyOpen (E.take (σ.store.lbr a)))), σ) := by
  unfold maskArg
  rw [bind_val (run_lbr a), ite_eq_right h0, bind_val (run_view hv)]
  cases u with
  | bvar i => exact absurd rfl (hn i)
  | _ => rfl

theorem turn_var_hole {i j : Nat} (hv : σ.store.viewE? h = some (.bvar i)) (hE : E[i]? = some (.hole j)) : maskStepF2 fe h E L p w σ = .ok (.ret false w, σ) := by
  unfold maskStepF2
  rw [bind_val (run_view hv)]
  dsimp only
  rw [hE]; rfl

theorem turn_var {i : Nat} {t : Handle} {V : List MV} {o : Bool} (hv : σ.store.viewE? h = some (.bvar i)) (hE : E[i]? = some (.clo t V o)) :
    maskStepF2 fe h E L p w σ = .ok (.disp t V L p w, σ) := by
  unfold maskStepF2
  rw [bind_val (run_view hv)]
  dsimp only
  rw [hE]; rfl

theorem turn_letE {ty v b : Handle} (hv : σ.store.viewE? h = some (.letE ty v b)) : maskStepF2 fe h E L p w σ = .ok (.ret false w, σ) := by
  unfold maskStepF2
  rw [bind_val (run_view hv)]; rfl

theorem turn_const {c us : Handle} (hv : σ.store.viewE? h = some (.const c us)) : maskStepF2 fe h E L p w σ = maskConstF2 fe h c us L p w σ := by
  unfold maskStepF2
  rw [bind_val (run_view hv)]

theorem turn_fvar {i : Nat} {ty : Handle} (hv : σ.store.viewE? h = some (.fvar i ty)) : maskStepF2 fe h E L p w σ = maskStuckF2 fe h L p w σ := by
  unfold maskStepF2
  rw [bind_val (run_view hv)]

/-- The kinds that take nothing. -/
theorem turn_rest {u : NodeE} (hv : σ.store.viewE? h = some u) (h5 : tagOf (.e u) ≠ 5) (h4 : tagOf (.e u) ≠ 4) (h6 : tagOf (.e u) ≠ 6) (h1 : tagOf (.e u) ≠ 1)
    (h11 : tagOf (.e u) ≠ 11) (h2 : tagOf (.e u) ≠ 2) (h8 : tagOf (.e u) ≠ 8) : maskStepF2 fe h E L p w σ = maskOther h E L w σ := by
  unfold maskStepF2
  rw [bind_val (run_view hv)]
  cases u <;> first | rfl | (exfalso; simp [tagOf] at *)

end Turn

section Equations
variable {V : KView} {x : KArgs V WA} {lv : Nat} {g : St V} {w w' : MW} {h : Handle} {E L : List MV} {p : MF} {X Y : RM MNext}

theorem StepIs.to_disp (H : StepIs x lv g w X) (hX : X g.σ = .ok (.disp h E L p w, g.σ)) : DispIs x lv g w h E L p := by
  unfold StepIs RunIs at H
  rw [bind_val hX] at H
  exact H

theorem StepIs.to_no (H : StepIs x lv g w X) (hX : X g.σ = .ok (.ret false w', g.σ)) : EndIs x lv g false w' := by
  unfold StepIs RunIs at H
  rw [bind_val hX] at H
  exact H

theorem StepIs.congr (H : StepIs x lv g w X) (hX : X g.σ = Y g.σ) : StepIs x lv g w Y := by
  unfold StepIs RunIs at H ⊢
  rw [H]; exact bind_run hX

/-- The equations do not look at the area. -/
theorem DispIs.words (H : DispIs x lv g w h E L p) (ws : List (BitVec 64)) : DispIs x lv { g with ws := ws } w h E L p := H

end Equations

/-! ## The kinds of a head -/

section Kinds
variable {u : NodeE}

theorem kind1 (h : tagOf (.e u) = 1) : ∃ i, u = .bvar i := by cases u <;> simp [tagOf] at h ⊢
theorem kind2 (h : tagOf (.e u) = 2) : ∃ i ty, u = .fvar i ty := by cases u <;> simp [tagOf] at h ⊢
theorem kind4 (h : tagOf (.e u) = 4) : ∃ c us, u = .const c us := by cases u <;> simp [tagOf] at h ⊢
theorem kind5 (h : tagOf (.e u) = 5) : ∃ f a, u = .app f a := by cases u <;> simp [tagOf] at h ⊢
theorem kind6 (h : tagOf (.e u) = 6) : ∃ ty b, u = .lam ty b := by cases u <;> simp [tagOf] at h ⊢
theorem kind8 (h : tagOf (.e u) = 8) : ∃ ty v b, u = .letE ty v b := by cases u <;> simp [tagOf] at h ⊢
theorem kind11 (h : tagOf (.e u) = 11) : ∃ sn i e, u = .proj sn i e := by cases u <;> simp [tagOf] at h ⊢

end Kinds

/-- A live node stands in the image. -/
theorem node_lt {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {u : NodeE} (hv : st.viewE? h = some u) : h < img.us.length := by
  have h1 := (live_facts2 hok hv).2.2.2.1
  have h2 := Node.units_pos (.e u)
  omega

/-! ## The nodes -/

theorem lbr_app {st : Store} (hwf : st.WF) {h f a : Handle} (hv : st.viewE? h = some (.app f a)) : st.lbr h = max (st.lbr f) (st.lbr a) := by
  simp only [Store.lbr, ConLecheX86.Link.hdrD_of_viewE hwf hv, hdrOf]

theorem lbr_bvar {st : Store} (hwf : st.WF) {h : Handle} {i : Nat} (hv : st.viewE? h = some (.bvar i)) : st.lbr h = min (i + 1) satLbr := by
  simp only [Store.lbr, ConLecheX86.Link.hdrD_of_viewE hwf hv, hdrOf, lbrSucc]

/-- An application's units and children. -/
theorem app_node {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h f a : Nat} (hv : st.viewE? h = some (.app f a)) :
    img.us.getD (h + 1) 0#32 = BitVec.ofNat 32 f ∧ img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 a ∧ h + 2 < img.us.length ∧ LiveE st f ∧ LiveE st a := by
  obtain ⟨-, hF, -, hsp, h32⟩ := live_facts2 hok hv
  obtain ⟨-, -, hlf, hla⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
  have hu : (Node.e (NodeE.app f a)).units = 3 := rfl
  exact ⟨hF.1, hF.2, by omega, hlf, hla⟩

/-- A variable's number: the word that holds it. -/
theorem bvar_node {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h i : Nat} (hv : st.viewE? h = some (.bvar i)) :
    u64At img.us (h + 2) = BitVec.ofNat 64 i ∧ h + 3 < img.us.length := by
  obtain ⟨-, hF, -, hsp, -⟩ := live_facts2 hok hv
  have hu : (Node.e (NodeE.bvar i)).units = 6 := by simp [Node.units, Node.small, Node.words]
  exact ⟨hF, by omega⟩

/-- The environments' area is smaller than the largest range. -/
theorem EnvR.len {M nx : Nat} {st : Store} {ws : List (BitVec 64)} {A a : BitVec 64} {E : List MV} (h : EnvR M st ws A a nx E) : E.length ≤ nx := by
  rcases h with rfl | ⟨top, -, ht, h5, -⟩
  · exact Nat.zero_le _
  · omega

/-- A variable that stands under the environment has a value there. -/
theorem var_lt {st : Store} (hwf : st.WF) {M nx : Nat} {ws : List (BitVec 64)} {A r : BitVec 64} {E : List MV} {a : Handle} {i : Nat} (hv : st.viewE? a = some (.bvar i))
    (hr : st.lbr a ≤ E.length) (h : EnvR M st ws A r nx E) (hn : nx ≤ maskEnvCap) : i < E.length := by
  have h2 := h.len
  have h3 : satLbr = 65535 := rfl
  have hc : maskEnvCap = 1787 := rfl
  rw [lbr_bvar hwf hv] at hr
  omega

/-- **`negq %rcx; movq -8(%r12,%rcx,8)`**: the word of the environment's value `i`, where `n` is the number `i`. -/
theorem var_at {M nx : Nat} {st : Store} {ws : List (BitVec 64)} {A r n : BitVec 64} {E : List MV} {i : Nat} (h : EnvR M st ws A r nx E) (hi : i < E.length)
    (hn : nx ≤ maskEnvCap) (hw : n = BitVec.ofNat 64 i) : ∃ j, AtW A (r + -n * 8#64 - 8#64) j 0 ∧ VRep M st ws (5 + nx) (ws.getD j 0#64) E[i] := by
  obtain ⟨top, ha, ht, h5, h17, hV⟩ := h.get hi hn
  refine ⟨top - 1 - i, ?_, hV.mono (by omega)⟩
  have h3 := (env_at ha (show i < top by omega) h17).1
  rwa [show r - BitVec.ofNat 64 (8 * i + 8) = r + -n * 8#64 - 8#64 by
    subst hw
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_neg, BitVec.toNat_ofNat]; omega] at h3

theorem openBit_of0 : openBit 0#64 = false := by unfold openBit; decide

/-- The word of a node that needs no environment. -/
theorem cloW_closed (a : Nat) : cloW a 0 false = BitVec.ofNat 64 a := by
  unfold cloW
  rw [ite_eq_right Bool.false_ne_true, Nat.mul_zero, Nat.zero_mul]; rfl

/-! ## The area's words -/

section Words
variable {V : KView} {x : KArgs V WA} {lv : Nat} {g : St V} {w : MW} {h : Handle} {E L : List MV} {p : MF}

/-- A word of the frames changes: the walk's words stay. -/
theorem WalkS.put (H : WalkS x lv g w) {i : Nat} (hi : i < 32) (y : BitVec 64) : WalkS x lv { g with ws := g.ws.set (frameAt lv + i) y } w := by
  have hb : 1792 ≤ frameAt lv + i := by unfold frameAt; omega
  have hc : maskEnvCap = 1787 := rfl
  have hn := H.nx
  have hn2 := H.area.nx.2
  have e : ∀ j, j < 1792 → (g.ws.set (frameAt lv + i) y).getD j 0#64 = g.ws.getD j 0#64 := fun j hj => getD_set_ne y (by omega)
  refine ⟨⟨by rw [List.length_set]; exact H.area.len, ?_, ?_, ?_, ?_, ?_, H.area.lv⟩, hn, ⟨by rw [List.length_set]; exact H.area.len, ?_, ?_, ?_⟩⟩
  · show (g.ws.set _ y).getD 0 0#64 = _ ∧ _
    rw [e 0 (by decide)]; exact H.area.nx
  · show (g.ws.set _ y).getD 1 0#64 = _ ∧ _
    rw [e 1 (by decide)]; exact H.area.row
  · show (g.ws.set _ y).getD 2 0#64 = _ ∧ _
    rw [e 2 (by decide)]; exact H.area.steps
  · show (g.ws.set _ y).getD 3 0#64 = _ ∧ _
    rw [e 3 (by decide)]; exact H.area.wait
  · show (g.ws.set _ y).getD 4 0#64 = _
    rw [e 4 (by decide)]; exact H.area.frame
  · show (g.ws.set _ y).getD 4 0#64 = _
    rw [e 4 (by decide)]; exact H.kept.2.1
  · intro j h1 h2
    show (g.ws.set _ y).getD j 0#64 = _
    rw [e j (by omega)]; exact H.kept.2.2.1 j h1 h2
  · intro j h1
    show (g.ws.set _ y).getD j 0#64 = _
    rw [getD_set_ne y (by unfold frameAt at h1 ⊢; omega)]; exact H.kept.2.2.2 j h1

/-- **One argument more**: its word is written behind the others. -/
theorem HeadS.put {s s' : MachineData} (H : HeadS x lv g w h E L p s) (hL : L.length < 31) {v : MV} {y : BitVec 64}
    (hv : VRep x.a.M g.σ.store g.ws (5 + w.nx) y v) (hb : s'.regs.rbx = s.regs.rbx := by rfl) (h12 : s'.regs.r12 = s.regs.r12 := by rfl)
    (h13 : s'.regs.r13.toBitVec = s.regs.r13.toBitVec + 1#64 := by rfl) :
    HeadS x lv { g with ws := g.ws.set (frameAt lv + L.length) y } w h E (v :: L) p s' := by
  have hc : maskEnvCap = 1787 := rfl
  have hn2 := H.area.nx.2
  have hle := H.area.len
  have hlv := H.area.lv
  have h7 : maskLevels = 7 := rfl
  have hk : ∀ i, 5 ≤ i → i < 5 + w.nx → (g.ws.set (frameAt lv + L.length) y).getD i 0#64 = g.ws.getD i 0#64 :=
    fun i _ hi => getD_set_ne y (by unfold frameAt; omega)
  refine ⟨⟨H.toWalkS.put (by omega) y, ?_, ⟨by simp only [List.length_cons]; omega, ?_⟩, ?_⟩, by rw [hb]; exact H.rbx, H.live, H.lbr,
    by rw [h12]; exact H.env.keep (LKeep.refl _) (Nat.le_refl _) hk⟩
  · rw [h13, BitVec.toNat_add, H.r13]; simp only [BitVec.toNat_ofNat, List.length_cons]; omega
  · intro i hi
    have hi' : i < L.length + 1 := hi
    show VRep _ _ (g.ws.set _ y) _ ((g.ws.set _ y).getD _ 0#64) _
    cases i with
    | zero =>
      rw [show frameAt lv + ((v :: L).length - 1 - 0) = frameAt lv + L.length by simp only [List.length_cons]; omega, getD_set_self y (by unfold frameAt; omega)]
      exact hv.keep (LKeep.refl _) hk
    | succ i =>
      rw [show frameAt lv + ((v :: L).length - 1 - (i + 1)) = frameAt lv + (L.length - 1 - i) by simp only [List.length_cons]; omega, getD_set_ne y (by omega)]
      exact (H.args.2 i (by omega)).keep (LKeep.refl _) hk
  · show placeR ((g.ws.set _ y).getD _ 0#64) p
    rw [getD_set_ne y (by omega)]; exact H.place

/-- **A step paid.** -/
theorem HeadS.pay {s s' : MachineData} (H : HeadS x lv g w h E L p s) {n : Nat} (hn : w.steps = n + 1) {y : BitVec 64} (hy : y = BitVec.ofNat 64 n)
    (hb : s'.regs.rbx = s.regs.rbx := by rfl) (h12 : s'.regs.r12 = s.regs.r12 := by rfl) (h13 : s'.regs.r13 = s.regs.r13 := by rfl) :
    HeadS x lv { g with ws := g.ws.set 2 y } { w with steps := n } h E L p s' := by
  have hle := H.area.len
  have e : ∀ j, j ≠ 2 → (g.ws.set 2 y).getD j 0#64 = g.ws.getD j 0#64 := fun j hj => getD_set_ne y (Ne.symm hj)
  have hk : ∀ i, 5 ≤ i → i < 5 + w.nx → (g.ws.set 2 y).getD i 0#64 = g.ws.getD i 0#64 := fun i h5 _ => e i (by omega)
  refine ⟨⟨⟨⟨by rw [List.length_set]; exact hle, ?_, ?_, ?_, ?_, ?_, H.area.lv⟩, H.nx, ⟨by rw [List.length_set]; exact hle, ?_, ?_, ?_⟩⟩, by rw [h13]; exact H.r13,
    ⟨H.args.1, ?_⟩, ?_⟩, by rw [hb]; exact H.rbx, H.live, H.lbr, by rw [h12]; exact H.env.keep (LKeep.refl _) (Nat.le_refl _) hk⟩
  · show (g.ws.set 2 y).getD 0 0#64 = _ ∧ _
    rw [e 0 (by decide)]; exact H.area.nx
  · show (g.ws.set 2 y).getD 1 0#64 = _ ∧ _
    rw [e 1 (by decide)]; exact H.area.row
  · show (g.ws.set 2 y).getD 2 0#64 = BitVec.ofNat 64 n ∧ n ≤ maskSteps
    have := H.area.steps.2
    exact ⟨by rw [getD_set_self y (by omega)]; exact hy, by omega⟩
  · show (g.ws.set 2 y).getD 3 0#64 = _ ∧ _
    rw [e 3 (by decide)]; exact H.area.wait
  · show (g.ws.set 2 y).getD 4 0#64 = _
    rw [e 4 (by decide)]; exact H.area.frame
  · show (g.ws.set 2 y).getD 4 0#64 = _
    rw [e 4 (by decide)]; exact H.kept.2.1
  · intro j h1 h2
    show (g.ws.set 2 y).getD j 0#64 = _
    rw [e j (by omega)]; exact H.kept.2.2.1 j h1 h2
  · intro j h1
    show (g.ws.set 2 y).getD j 0#64 = _
    rw [e j (by unfold frameAt at h1; omega)]; exact H.kept.2.2.2 j h1
  · intro i hi
    show VRep _ _ (g.ws.set 2 y) _ ((g.ws.set 2 y).getD _ 0#64) _
    rw [e _ (by unfold frameAt; omega)]
    exact (H.args.2 i hi).keep (LKeep.refl _) hk
  · show placeR ((g.ws.set 2 y).getD _ 0#64) p
    rw [e _ (by unfold frameAt; omega)]; exact H.place

/-- Refused with the walk's words as they are. -/
theorem WalkS.word3 (H : WalkS x lv g w) : g.ws.getD 3 0#64 ≠ 0#64 ↔ w.wait = true := by
  rw [H.area.wait.1, H.area.wait.2]; simp

end Words

/-! ## The word of a node under the environment -/

/-- `movq %r12, %rcx; subq %rbp, %rcx; orq %rdx, %rcx; shlq $32, %rcx; orq %rcx, %rax`, the open bit in `d`. -/
theorem word_node {a top : Nat} {A r d : BitVec 64} (ha : a < 2 ^ 32) (ht : top ≤ 1792) (hr : r = A + BitVec.ofNat 64 (8 * top)) :
    BitVec.ofNat 64 a ||| ((r - A) ||| BitVec.setWidth 64 (BitVec.setWidth 32 d &&& 2147483648#32)) <<< 32 = cloW a top (openBit d) := by
  have h1 : (r - A).toNat = 8 * top := by
    subst hr; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : BitVec.setWidth 32 d &&& 2147483648#32 = if openBit d = true then 2147483648#32 else 0#32 := by
    rw [show (2147483648#32 : BitVec 32) = BitVec.twoPow 32 31 by decide, BitVec.and_twoPow]
    unfold openBit
    rw [BitVec.getLsbD_setWidth]
    rw [show (decide (31 < 32) && d.getLsbD 31) = d.getLsbD 31 from Bool.true_and _]
  rw [h2]
  have h4 : ∀ c, c < 2 ^ 32 → a ||| c <<< 32 % 2 ^ 64 = a + c * 2 ^ 32 := by
    intro c hc
    have h5 := Nat.shiftLeft_add_eq_or_of_lt ha c
    rw [Nat.or_comm, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), ← h5, Nat.shiftLeft_eq, Nat.add_comm]
  have h6 : (8 * top ||| 2 ^ 31) = 8 * top + 2 ^ 31 := by
    have h7 := Nat.shiftLeft_add_eq_or_of_lt (show 8 * top < 2 ^ 31 by omega) 1
    rw [Nat.or_comm, show (2 ^ 31 : Nat) = 1 <<< 31 by decide, ← h7, Nat.add_comm]
  apply BitVec.eq_of_toNat_eq
  rw [cloW_toNat ha (by omega), BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_or, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
  cases openBit d
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, show (BitVec.setWidth 64 0#32).toNat = 0 by decide, Nat.or_zero, h4 _ (by omega)]
    omega
  · rw [ite_eq_left rfl, ite_eq_left rfl, show (BitVec.setWidth 64 2147483648#32).toNat = 2 ^ 31 by decide, h6, h4 _ (by omega)]
    omega

end ConLecheX86.F2.Prove.F7.Mask
