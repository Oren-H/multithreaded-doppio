import ConLecheX86.F2.Prove.F7.Mask.WalkMem
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link ConLecheX86.Link.Head
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Mask.Lam
open_if_ns ConLecheX86.Prove

attribute [local xside] rdA rdAhi rdAlo wrA

/-! ## The model -/

section Model
variable {fe : EnvV} {σ : RState} {h ty b : Handle} {E L r : List MV} {v : MV} {p : MF} {w : MW}

/-- A lambda without an argument takes nothing. -/
theorem turn_other (hv : σ.store.viewE? h = some (.lam ty b)) : maskStepF2 fe h E [] p w σ = maskOther h E [] w σ := by
  unfold maskStepF2
  rw [bind_val (run_view hv)]; rfl

/-- No room for the environment. -/
theorem turn_full (hv : σ.store.viewE? h = some (.lam ty b)) (hL : 1 ≤ L.length) (hn : maskEnvCap < w.nx + σ.store.lbr h + 32) :
    maskStepF2 fe h E L p w σ = .ok (.ret false w, σ) := by
  unfold maskStepF2
  rw [bind_val (run_view hv)]
  dsimp only
  rw [ite_eq_right (by cases L with | nil => simp at hL | cons => simp), bind_val (run_lbr h), ite_eq_left hn]; rfl

/-- The lambdas take their arguments. -/
theorem turn_beta (hv : σ.store.viewE? h = some (.lam ty b)) (hL : 1 ≤ L.length) (hn : w.nx + σ.store.lbr h + 32 ≤ maskEnvCap) :
    maskStepF2 fe h E L p w σ = (maskBeta L.length h (E.take (σ.store.lbr h)) L >>= lamW p w) σ := by
  unfold maskStepF2
  rw [bind_val (run_view hv)]
  dsimp only
  rw [ite_eq_right (by cases L with | nil => simp at hL | cons => simp), bind_val (run_lbr h), ite_eq_right (by omega)]
  rfl

/-- One lambda, one argument. -/
theorem beta_lam (hv : σ.store.viewE? h = some (.lam ty b)) : maskBeta (v :: r).length h E (v :: r) σ = maskBeta r.length b (v :: E) r σ := by
  show (viewE h >>= _) σ = _
  rw [bind_val (run_view hv)]

/-- No argument is left. -/
theorem beta_nil : maskBeta ([] : List MV).length h E [] σ = .ok ((h, E, []), σ) := rfl

/-- The body is no lambda. -/
theorem beta_stop {u : NodeE} (hv : σ.store.viewE? h = some u) (hu : tagOf (.e u) ≠ 6) : maskBeta L.length h E L σ = .ok ((h, E, L), σ) := by
  cases L with
  | nil => rfl
  | cons v r =>
    show (viewE h >>= _) σ = _
    rw [bind_val (run_view hv)]
    cases u with
    | lam ty b => exact absurd rfl hu
    | _ => rfl

end Model

section Equations
variable {V : KView} {x : KArgs V WA} {lv : Nat} {g : St V} {w w' : MW} {h h' : Handle} {E E' L L' : List MV} {p : MF} {X Y : RM MNext}

theorem congr (H : StepIs x lv g w X) (hX : X g.σ = Y g.σ) : StepIs x lv g w Y := by
  unfold StepIs RunIs at H ⊢
  rw [H]; exact bind_run hX

theorem to_no (H : StepIs x lv g w X) (hX : X g.σ = .ok (.ret false w', g.σ)) : EndIs x lv g false w' := by
  unfold StepIs RunIs at H
  rw [bind_val hX] at H
  exact H

/-- The lambdas are through: the dispatcher again. -/
theorem to_disp (H : StepIs x lv g w (maskBeta L.length h E L >>= lamW p w)) (hb : maskBeta L.length h E L g.σ = .ok ((h', E', L'), g.σ)) :
    DispIs x lv g { w with nx := w.nx + E'.length } h' E' L' p := by
  unfold StepIs RunIs at H
  rw [bind_val (v := MNext.disp h' E' L' p { w with nx := w.nx + E'.length }) (σ' := g.σ) (by rw [bind_val hb]; rfl)] at H
  exact H

end Equations

/-! ## The nodes -/

theorem lbr_lam {st : Store} (hwf : st.WF) {h ty b : Handle} (hv : st.viewE? h = some (.lam ty b)) : st.lbr h = max (st.lbr ty) (lbrPred (st.lbr b)) := by
  simp only [Store.lbr, ConLecheX86.Link.hdrD_of_viewE hwf hv, hdrOf]

/-- The body reaches one variable farther than the lambda. -/
theorem lbr_body {st : Store} (hwf : st.WF) {h ty b : Handle} (hv : st.viewE? h = some (.lam ty b)) (hs : st.lbr h < satLbr) : st.lbr b ≤ st.lbr h + 1 := by
  have h1 := lbr_lam hwf hv
  have h2 : lbrPred (st.lbr b) ≤ st.lbr h := by rw [h1]; exact Nat.le_max_right _ _
  unfold lbrPred at h2
  split at h2 <;> omega

/-- A lambda's units and its body. -/
theorem lam_node {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h ty b : Nat} (hv : st.viewE? h = some (.lam ty b)) :
    img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 b ∧ h + 2 < img.us.length ∧ LiveE st b := by
  obtain ⟨-, hF, -, hsp, h32⟩ := live_facts2 hok hv
  have hu : (Node.e (NodeE.lam ty b)).units = 3 := rfl
  refine ⟨hF.2, by omega, ?_⟩
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv)
  rw [ConLecheX86.Link.decodeE_of_view hok.wf hv] at hE
  obtain ⟨-, eb, -, hb, -⟩ := ConLecheX86.Link.opt2_eq_some.1 hE
  exact Option.isSome_iff_exists.2 (by
    cases hvb : st.viewE? b with
    | none => rw [Store.decodeE.eq_def, hvb] at hb; simp at hb
    | some u => exact ⟨u, rfl⟩)

/-- The environments' area is smaller than the largest range. -/
theorem env_len {M nx : Nat} {st : Store} {ws : List (BitVec 64)} {A a : BitVec 64} {E : List MV} (h : EnvR M st ws A a nx E) : E.length ≤ nx := by
  rcases h with rfl | ⟨top, -, ht, h5, -⟩
  · exact Nat.zero_le _
  · omega

/-! ## The area's words -/

section Words
variable {M : Nat} {st : Store} {ws : List (BitVec 64)}

/-- A word behind the environments is written: the values stay. -/
theorem VRep.behind {q j : Nat} {y z : BitVec 64} {v : MV} (h : VRep M st ws q y v) (hj : q ≤ j) : VRep M st (ws.set j z) q y v :=
  h.keep (LKeep.refl _) fun _ _ hi => getD_set_ne z (by omega)

/-- **One value more**, the nearest: written at the environment's end. -/
theorem ERep.push {q : Nat} {top : Nat} {E : List MV} {y : BitVec 64} {v : MV} (hE : ERep M st ws top E) (hv : VRep M st ws q y v) (hq : q ≤ top) (hl : top < ws.length) :
    ERep M st (ws.set top y) (top + 1) (v :: E) := by
  refine ⟨by have := hE.1; simp only [List.length_cons]; omega, fun i hi => ?_⟩
  cases i with
  | zero =>
    show VRep _ _ _ (top + 1 - 1 - 0) ((ws.set top y).getD (top + 1 - 1 - 0) 0#64) v
    rw [show top + 1 - 1 - 0 = top by omega, getD_set_self y hl]
    exact (VRep.behind hv hq).mono hq
  | succ i =>
    have hi' : i < E.length := by simpa using hi
    show VRep _ _ _ (top + 1 - 1 - (i + 1)) ((ws.set top y).getD (top + 1 - 1 - (i + 1)) 0#64) E[i]
    rw [show top + 1 - 1 - (i + 1) = top - 1 - i by omega, getD_set_ne y (by have := hE.1; omega)]
    exact VRep.behind (hE.2 i hi') (by omega)

variable {V : KView} {x : KArgs V WA} {lv : Nat} {g : St V} {w : MW} {h : Handle} {E L : List MV} {p : MF}

/-- A word behind the environments and before the frames changes: the walk's words stay. -/
theorem WalkS.behind (H : WalkS x lv g w) {j : Nat} (h5 : 5 + w.nx ≤ j) (hj : j < 1792) (y : BitVec 64) : WalkS x lv { g with ws := g.ws.set j y } w := by
  have hn := H.nx
  have e : ∀ i, i ≠ j → (g.ws.set j y).getD i 0#64 = g.ws.getD i 0#64 := fun i hi => getD_set_ne y (Ne.symm hi)
  refine ⟨⟨by rw [List.length_set]; exact H.area.len, ?_, ?_, ?_, ?_, ?_, H.area.lv⟩, hn, ⟨by rw [List.length_set]; exact H.area.len, ?_, ?_, ?_⟩⟩
  · show (g.ws.set _ y).getD 0 0#64 = _ ∧ _
    rw [e 0 (by omega)]; exact H.area.nx
  · show (g.ws.set _ y).getD 1 0#64 = _ ∧ _
    rw [e 1 (by omega)]; exact H.area.row
  · show (g.ws.set _ y).getD 2 0#64 = _ ∧ _
    rw [e 2 (by omega)]; exact H.area.steps
  · show (g.ws.set _ y).getD 3 0#64 = _ ∧ _
    rw [e 3 (by omega)]; exact H.area.wait
  · show (g.ws.set _ y).getD 4 0#64 = _
    rw [e 4 (by omega)]; exact H.area.frame
  · show (g.ws.set _ y).getD 4 0#64 = _
    rw [e 4 (by omega)]; exact H.kept.2.1
  · intro i h1 h2
    show (g.ws.set _ y).getD i 0#64 = _
    rw [e i (by omega)]; exact H.kept.2.2.1 i h1 h2
  · intro i h1
    show (g.ws.set _ y).getD i 0#64 = _
    rw [e i (by unfold frameAt at h1; omega)]; exact H.kept.2.2.2 i h1

theorem ArgS.behind {s s' : MachineData} (H : ArgS x lv g w L p s) {j : Nat} (h5 : 5 + w.nx ≤ j) (hj : j < 1792) (y : BitVec 64)
    (h13 : s'.regs.r13 = s.regs.r13 := by rfl) : ArgS x lv { g with ws := g.ws.set j y } w L p s' := by
  refine ⟨WalkS.behind H.toWalkS h5 hj y, by rw [h13]; exact H.r13, ⟨H.args.1, fun i hi => ?_⟩, ?_⟩
  · show VRep _ _ (g.ws.set j y) _ ((g.ws.set j y).getD _ 0#64) _
    rw [getD_set_ne y (by unfold frameAt; omega)]
    exact VRep.behind (H.args.2 i hi) h5
  · show placeR ((g.ws.set j y).getD _ 0#64) p
    rw [getD_set_ne y (by unfold frameAt; omega)]; exact H.place

/-- The next argument is taken off. -/
theorem ArgS.tail {s s' : MachineData} {v : MV} {r : List MV} (H : ArgS x lv g w (v :: r) p s) (h13 : s'.regs.r13.toBitVec = s.regs.r13.toBitVec - 1#64) :
    ArgS x lv g w r p s' := by
  have h1 := H.r13
  have h2 := H.args.1
  simp only [List.length_cons] at h1 h2
  refine ⟨H.toWalkS, ?_, ⟨by omega, fun i hi => ?_⟩, H.place⟩
  · rw [h13, BitVec.toNat_sub, h1]; simp only [BitVec.toNat_ofNat]; omega
  · have := H.args.2 (i + 1) (by simp only [List.length_cons]; omega)
    rw [show (v :: r).length - 1 - (i + 1) = r.length - 1 - i by simp only [List.length_cons]; omega] at this
    exact this

/-- **The environments have grown**: the next free place is written. -/
theorem ArgS.grown {s s' : MachineData} (H : ArgS x lv g w L p s) {n : Nat} (hn : w.nx + n ≤ maskEnvCap) {y : BitVec 64} (hy : y = BitVec.ofNat 64 (40 + 8 * (w.nx + n)))
    (h13 : s'.regs.r13 = s.regs.r13 := by rfl) : ArgS x lv { g with ws := g.ws.set 0 y } { w with nx := w.nx + n } L p s' := by
  have hle := H.area.len
  have e : ∀ i, i ≠ 0 → (g.ws.set 0 y).getD i 0#64 = g.ws.getD i 0#64 := fun i hi => getD_set_ne y (Ne.symm hi)
  have hx := H.nx
  refine ⟨⟨⟨by rw [List.length_set]; exact hle, ?_, ?_, ?_, ?_, ?_, H.area.lv⟩, by show _ ≤ w.nx + n; omega, ⟨by rw [List.length_set]; exact hle, ?_, ?_, ?_⟩⟩,
    by rw [h13]; exact H.r13, ⟨H.args.1, fun i hi => ?_⟩, ?_⟩
  · show (g.ws.set 0 y).getD 0 0#64 = _ ∧ _
    rw [getD_set_self y (by omega)]; exact ⟨hy, hn⟩
  · show (g.ws.set 0 y).getD 1 0#64 = _ ∧ _
    rw [e 1 (by decide)]; exact H.area.row
  · show (g.ws.set 0 y).getD 2 0#64 = _ ∧ _
    rw [e 2 (by decide)]; exact H.area.steps
  · show (g.ws.set 0 y).getD 3 0#64 = _ ∧ _
    rw [e 3 (by decide)]; exact H.area.wait
  · show (g.ws.set 0 y).getD 4 0#64 = _
    rw [e 4 (by decide)]; exact H.area.frame
  · show (g.ws.set 0 y).getD 4 0#64 = _
    rw [e 4 (by decide)]; exact H.kept.2.1
  · intro i h1 h2
    show (g.ws.set 0 y).getD i 0#64 = _
    rw [e i (by omega)]; exact H.kept.2.2.1 i h1 h2
  · intro i h1
    show (g.ws.set 0 y).getD i 0#64 = _
    rw [e i (by unfold frameAt at h1; omega)]; exact H.kept.2.2.2 i h1
  · show VRep _ _ (g.ws.set 0 y) _ ((g.ws.set 0 y).getD _ 0#64) _
    rw [e _ (by unfold frameAt; omega)]
    exact ((H.args.2 i hi).keep (LKeep.refl _) fun i h5 _ => e i (by omega)).mono (by show 5 + w.nx ≤ 5 + (w.nx + n); omega)
  · show placeR ((g.ws.set 0 y).getD _ 0#64) p
    rw [e _ (by unfold frameAt; omega)]; exact H.place

/-- Refused with the walk's words as they are. -/
theorem WalkS.no (H : WalkS x lv g w) : g.ws.getD 3 0#64 ≠ 0#64 ↔ w.wait = true := by
  rw [H.area.wait.1, H.area.wait.2]; simp

end Words

/-- `movzwl 2(%r15,%rbx,4), %edx`: the stored range. -/
theorem rng {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE} (hv : st.viewE? h = some v) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16)))).toNat = st.lbr h := by
  have h1 := ConLecheX86.F2.Prove.F7.Infer.Body.App.rng_lbr hok hv
  rw [BitVec.toNat_setWidth, h1]
  have := (BitVec.setWidth 32 (BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16))).isLt
  rw [h1] at this; omega

end ConLecheX86.F2.Prove.F7.Mask.Lam

namespace ConLecheX86.F2.Prove.F7.Mask
open_if_ns ConLecheX86.Prove

attribute [local xside] rdA rdAhi rdAlo wrA

/-! ## The regions -/

section Regions

variable [XHost] (W : KView) {k : Nat} (hk : XInfixAt code k) (np lv : Nat) (x : KArgs (KView.withEnv W) WA) (R : SepProp) (ra : Int64) (t : MachineData)
include hk

set_option maxHeartbeats 4000000 in
/-- **The lambdas are through**: the grown environment is the head's. -/
theorem r_lamend (g : St (KView.withEnv W)) (w : MW) (h : Handle) (E L : List MV) (p : MF) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.lamend g w h E L p) := by
  xenter hk
  obtain ⟨hP, hB, hlb, hcap, hdi, hE, hD⟩ := hpre
  have hn2 := hB.area.nx.2
  have hc : maskEnvCap = 1787 := rfl
  have h0 : AtW x.a.A s.regs.rbp.toBitVec 0 0 := ⟨by rw [hP.rbp]; simp, by decide, by decide⟩
  have a0 := h0.wr (n := 8) hP.wr (by decide)
  have b0 : 0 < g.ws.length := by rw [hP.len]; decide
  have hy : s.regs.rdi.toBitVec - s.regs.rbp.toBitVec = BitVec.ofNat 64 (40 + 8 * (w.nx + E.length)) := by
    rw [hdi, hP.rbp]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  simp only [Cut.mem, MemF]
  xrun hk
  xcut (.disp { g with ws := g.ws.set 0 (s.regs.rdi.toBitVec - s.regs.rbp.toBitVec) } { w with nx := w.nx + E.length } h E L p)
  · refine ⟨(hP.same).store (List.length_set ..), ⟨Lam.ArgS.grown hB.toArgS (by omega) hy, hB.rbx, hB.live, hlb, .inr ⟨5 + w.nx + E.length, hdi, by show _ ≤ 5 + (w.nx + E.length); omega, ?_⟩⟩, hD⟩
    exact hE.keep (LKeep.refl _) fun i h5 _ => getD_set_ne _ (by omega)
  · simp only [Cut.mem, MemF]; xsep hm
  · show w.steps * 2 ^ 40 + 2 ^ 20 < w.steps * 2 ^ 40 + 2 ^ 35
    omega

set_option maxHeartbeats 4000000 in
/-- **One lambda, one argument.** -/
theorem r_laml (g : St (KView.withEnv W)) (w : MW) (h : Handle) (E L : List MV) (p : MF) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.laml g w h E L p) := by
  xenter hk
  obtain ⟨hP, hB, ⟨ty, b, hv⟩, hlb, hL, hcap, hdi, h11, hE, hS⟩ := hpre
  cases L with
  | nil => simp at hL
  | cons v r =>
  have hn2 := hB.area.nx.2
  have hc : maskEnvCap = 1787 := rfl
  have h13 := hB.r13
  have h31 := hB.args.1
  simp only [List.length_cons] at h13 h31 hcap
  have hok := hP.rep.1
  have hcapA : g.xi.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  obtain ⟨hub, hul, hlvb⟩ := Lam.lam_node hok hv
  have hbrx := hB.rbx
  have hA := hP.units
  have h32 : (b : Nat) < 4294967296 := hP.lt32 b hlvb
  have hvy : VRep x.a.M g.σ.store g.ws (5 + w.nx) (g.ws.getD (frameAt lv + r.length) 0#64) v := by
    have := hB.args.2 0 (by simp)
    rw [show frameAt lv + ((v :: r).length - 1 - 0) = frameAt lv + r.length by simp] at this
    exact this
  have h1 : AtW x.a.A (s.regs.r11.toBitVec + s.regs.r13.toBitVec * 8#64 - 8#64) (frameAt lv + r.length) 0 := by
    have e := frame_at x.a.A hB.area.lv (show r.length < 32 by omega)
    have e2 : s.regs.r11.toBitVec + s.regs.r13.toBitVec * 8#64 - 8#64 = frameP x.a.A lv + BitVec.ofNat 64 (8 * r.length) := by
      have e3 : s.regs.r13.toBitVec = BitVec.ofNat 64 (r.length + 1) := BitVec.eq_of_toNat_eq (by rw [h13, BitVec.toNat_ofNat]; omega)
      rw [h11, e3]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    rw [e2]; exact e
  have h2 : AtW x.a.A s.regs.rdi.toBitVec (5 + w.nx + E.length) 0 := ⟨by rw [hdi]; simp, by omega, by decide⟩
  have a1 := h1.rd (n := 8) hP.rd (by decide)
  have a2 := h2.wr (n := 8) hP.wr (by decide)
  have b1 : frameAt lv + r.length < g.ws.length := by rw [hP.len]; exact h1.lt
  have b2 : 5 + w.nx + E.length < g.ws.length := by rw [hP.len]; omega
  have hix : s.regs.rbx.toBitVec.toNat + 2 < g.xi.img.us.length := by rw [hbrx]; exact hul
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.1 hlvb
  have hsb := (live_facts2 hok hvb).2.2.2.1
  have hpb := Node.units_pos (Node.e vb)
  obtain ⟨F, hF⟩ : ∃ F, BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32) = F := ⟨_, rfl⟩
  have hFn : F.toNat = b := by
    rw [← hF, hbrx, hub, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show (b : Nat) < 2 ^ 32 from h32),
      Nat.mod_eq_of_lt (show (b : Nat) < 2 ^ 64 from Nat.lt_trans h32 (by decide))]
  have hixF : F.toNat < g.xi.img.us.length := by rw [hFn]; exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hpb) hsb
  obtain ⟨y, hy⟩ : ∃ y, g.ws.getD (frameAt lv + r.length) 0#64 = y := ⟨_, rfl⟩
  rw [hy] at hvy
  obtain ⟨g', hg'⟩ : ∃ g' : St (KView.withEnv W), g' = { g with ws := g.ws.set (5 + w.nx + E.length) y } := ⟨_, rfl⟩
  have hP' : PreF (KView.withEnv W) np lv x t g' s := by rw [hg']; exact hP.store (List.length_set ..)
  have hE' : ERep x.a.M g'.σ.store g'.ws (5 + w.nx + (v :: E).length) (v :: E) := by
    rw [hg']; exact Lam.ERep.push hE hvy (by omega) b2
  have hr : ∀ s' : MachineData, s'.regs.r13.toBitVec = s.regs.r13.toBitVec - 1#64 → ArgS x lv g' w r p s' := fun s' e => by
    rw [hg']; exact Lam.ArgS.tail (Lam.ArgS.behind (s' := s) hB.toArgS (by omega) (by omega) y) e
  have hlb' : g'.σ.store.lbr b ≤ (v :: E).length := by
    rw [hg']
    have := Lam.lbr_body hok.wf hv (by show _ < 65535; omega)
    simp only [List.length_cons]; show g.σ.store.lbr b ≤ _; omega
  have hS' : StepIs x lv g' w (maskBeta r.length b (v :: E) r >>= lamW p w) := by
    rw [hg']; exact Lam.congr hS (bind_run (Lam.beta_lam hv))
  have hdi' : s.regs.rdi.toBitVec + 8#64 = x.a.A + BitVec.ofNat 64 (8 * (5 + w.nx + (v :: E).length)) := by
    rw [hdi, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; simp only [List.length_cons]; congr 2
  show wpS _ _ _ _ (Satisfies (MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec))
  rw [memF_split, ← hP.r15]
  refine ConLecheX86.F2.Store.Given.wpS_rd (rdA (A := x.a.A) rfl h1 (by xent) b1) (fun rwv => ?_)
  xstep 2
  clear rwv
  refine ConLecheX86.F2.Store.Given.wpS_wr (wrA (A := x.a.A) (v := g.ws.getD (frameAt lv + r.length) 0#64) rfl h2 (by xent) b2) (fun wwv => ?_)
  xstep 3
  rw [hF, hy]
  xrun hk
  case ht =>
    rename_i hz
    have hr0 : r = [] := by
      have := congrArg BitVec.toNat hz
      rw [h13] at this; exact List.eq_nil_of_length_eq_zero (by simpa using this)
    subst hr0
    xcut (.lamend g' w b (v :: E) [] p)
    · refine ⟨hP'.same, ⟨hr _ rfl, hFn, by rw [hg']; exact hlvb⟩, hlb', by simp only [List.length_cons]; omega, hdi', hE', Lam.to_disp hS' Lam.beta_nil⟩
    · rw [hg']; show _ ⊨ MemF _ x R ra t _ _
      rw [memF_split, ← hP.r15]; xsep hm
    · show w.steps * 2 ^ 40 + 2 ^ 35 < w.steps * 2 ^ 40 + (2 ^ 36 + _); omega
  case ht =>
    rename_i hz h6
    have hr1 : 1 ≤ r.length := by
      rcases Nat.eq_zero_or_pos r.length with h0 | h0
      · rw [h0] at h13
        rw [show s.regs.r13.toBitVec = 1#64 from BitVec.eq_of_toNat_eq h13] at hz
        exact absurd hz (by decide)
      · exact h0
    rw [hFn] at h6
    have htg := ReduceNat.tag8_eq (c := 6#8) hok.arena hvb h6
    have hlam : ∃ ty' b', vb = .lam ty' b' := by
      cases vb with
      | lam ty' b' => exact ⟨_, _, rfl⟩
      | _ => exact absurd htg (by simp [tagOf])
    obtain ⟨ty', b', rfl⟩ := hlam
    xcut (.laml g' w b (v :: E) r p)
    · refine ⟨hP'.same, ⟨hr _ rfl, hFn, by rw [hg']; exact hlvb⟩, ⟨ty', b', by rw [hg']; exact hvb⟩, hlb', hr1, by simp only [List.length_cons]; omega, hdi', h11, hE', hS'⟩
    · rw [hg']; show _ ⊨ MemF _ x R ra t _ _
      rw [memF_split, ← hP.r15]; xsep hm
    · show w.steps * 2 ^ 40 + (2 ^ 36 + r.length) < w.steps * 2 ^ 40 + (2 ^ 36 + (r.length + 1)); omega
  rename_i hz h6
  rw [hFn] at h6
  have htg := ReduceNat.tag8_ne (c := 6#8) hok.arena hvb h6
  xcut (.lamend g' w b (v :: E) r p)
  · refine ⟨hP'.same, ⟨hr _ rfl, hFn, by rw [hg']; exact hlvb⟩, hlb', by simp only [List.length_cons]; omega, hdi', hE', Lam.to_disp hS' (Lam.beta_stop (by rw [hg']; exact hvb) htg)⟩
  · rw [hg']; show _ ⊨ MemF _ x R ra t _ _
    rw [memF_split, ← hP.r15]; xsep hm
  · show w.steps * 2 ^ 40 + 2 ^ 35 < w.steps * 2 ^ 40 + (2 ^ 36 + _); omega

set_option maxHeartbeats 4000000 in
theorem r_lamenv (g : St (KView.withEnv W)) (w : MW) (h : Handle) (E L : List MV) (p : MF) (ty b : Handle) (j : Nat) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.lamenv g w h E L p ty b j) := by
  xenter hk
  obtain ⟨hP, hH, hv, hL, hj, hcap, hdx, hsi, hdi, h11, hcp, hS⟩ := hpre
  obtain ⟨n, hn⟩ : ∃ n, g.σ.store.lbr h = n := ⟨_, rfl⟩
  have hlb := hH.lbr
  have hlen := Lam.env_len hH.env
  have hn2 := hH.area.nx.2
  have hc : maskEnvCap = 1787 := rfl
  have h31 := hH.args.1
  rw [hn] at hj hcap hdx hsi hcp hlb hS
  have hiE : n - 1 - j < E.length := by omega
  obtain ⟨top, h12, ht1, ht2, ht3, hvv⟩ := hH.env.get hiE hn2
  have h1 : AtW x.a.A s.regs.rsi.toBitVec (top - 1 - (n - 1 - j)) 0 := by
    have := (env_at (A := x.a.A) (i := n - 1 - j) h12 (by omega) ht3).1
    rw [show 8 * (n - 1 - j) + 8 = 8 * (n - j) by omega] at this
    rw [hsi]; exact this
  have h2 : AtW x.a.A s.regs.rdi.toBitVec (5 + w.nx + j) 0 := ⟨by rw [hdi]; simp, by omega, by decide⟩
  have a1 := h1.rd (n := 8) hP.rd (by decide)
  have a2 := h2.wr (n := 8) hP.wr (by decide)
  have b1 : top - 1 - (n - 1 - j) < g.ws.length := by rw [hP.len]; exact h1.lt
  have b2 : 5 + w.nx + j < g.ws.length := by rw [hP.len]; exact h2.lt
  obtain ⟨y, hy⟩ : ∃ y, g.ws.getD (top - 1 - (n - 1 - j)) 0#64 = y := ⟨_, rfl⟩
  rw [hy] at hvv
  obtain ⟨g', hg'⟩ : ∃ g' : St (KView.withEnv W), g' = { g with ws := g.ws.set (5 + w.nx + j) y } := ⟨_, rfl⟩
  have hP' : PreF (KView.withEnv W) np lv x t g' s := by rw [hg']; exact hP.store (List.length_set ..)
  have hA' : ArgS x lv g' w L p s := by rw [hg']; exact Lam.ArgS.behind (s' := s) hH.toArgS (by omega) (by omega) y
  have hS' : StepIs x lv g' w (maskBeta L.length h (E.take n) L >>= lamW p w) := by rw [hg']; exact hS
  have hcp' : ∀ k v, k < j + 1 → E[n - 1 - k]? = some v → VRep x.a.M g'.σ.store g'.ws (5 + w.nx) (g'.ws.getD (5 + w.nx + k) 0#64) v := by
    intro k v hk hEk
    rw [hg']
    show VRep _ _ (g.ws.set _ y) _ ((g.ws.set _ y).getD _ 0#64) v
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · rw [getD_set_ne y (by omega)]
      exact Lam.VRep.behind (hcp k v hlt hEk) (by omega)
    · rw [getD_set_self y b2]
      rw [List.getElem?_eq_getElem hiE] at hEk; cases hEk
      exact Lam.VRep.behind (hvv.mono (by omega)) (by omega)
  have hH' : HeadS x lv g' w h E L p s := by
    refine ⟨hA', hH.rbx, by rw [hg']; exact hH.live, by rw [hg']; exact hH.lbr, ?_⟩
    rw [hg']; exact hH.env.keep (LKeep.refl _) (Nat.le_refl _) fun i _ hi => getD_set_ne y (by omega)
  have hv' : g'.σ.store.viewE? h = some (.lam ty b) := by rw [hg']; exact hv
  have hn' : g'.σ.store.lbr h = n := by rw [hg']; exact hn
  have hdi' : s.regs.rdi.toBitVec + 8#64 = x.a.A + BitVec.ofNat 64 (8 * (5 + w.nx + (j + 1))) := by
    rw [hdi, BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 8 * (5 + w.nx + j) + 8 = 8 * (5 + w.nx + (j + 1)) by omega]
  simp only [Cut.mem, MemF]
  refine ConLecheX86.F2.Store.Given.wpS_rd (rdA (A := x.a.A) rfl h1 (by xent) b1) (fun rwv => ?_)
  xstep 2
  clear rwv
  refine ConLecheX86.F2.Store.Given.wpS_wr (wrA (A := x.a.A) (v := g.ws.getD (top - 1 - (n - 1 - j)) 0#64) rfl h2 (by xent) b2) (fun wwv => ?_)
  xrun hk
  case ht =>
    rename_i hz
    have hj1 : j + 1 < n := by
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hj) with h0 | h0
      · exact h0
      · rw [show s.regs.rdx.toBitVec = 1#64 from BitVec.eq_of_toNat_eq (by rw [hdx, ← h0]; simp)] at hz
        exact absurd hz (by decide)
    have hsi' : s.regs.rsi.toBitVec + 8#64 = s.regs.r12.toBitVec - BitVec.ofNat 64 (8 * (n - (j + 1))) := by
      have h8 : ∀ r a : BitVec 64, r - (a + 8#64) + 8#64 = r - a := fun r a => by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hsi, show 8 * (n - j) = 8 * (n - (j + 1)) + 8 by omega, ← BitVec.ofNat_add_ofNat]; exact h8 _ _
    have hdx' : (s.regs.rdx.toBitVec - 1#64).toNat = n - (j + 1) := by
      rw [BitVec.toNat_sub, hdx]; simp only [BitVec.toNat_ofNat]; omega
    xcut (.lamenv g' w h E L p ty b (j + 1))
    · refine ⟨hP'.same, hH'.regs, hv', hL, ?_, ?_, ?_, ?_, hdi', h11, ?_, ?_⟩
      · rw [hn']; exact hj1
      · rw [hn']; exact hcap
      · rw [hn']; exact hdx'
      · rw [hn']; exact hsi'
      · rw [hn']; exact hcp'
      · rw [hn']; exact hS'
    · rw [hg', ← hy]; simp only [Cut.mem, MemF]; xsep hm
    · show w.steps * 2 ^ 40 + (2 ^ 37 + (g'.σ.store.lbr h - (j + 1))) < w.steps * 2 ^ 40 + (2 ^ 37 + (g.σ.store.lbr h - j))
      rw [hn', hn]; omega
  rename_i hz
  have hj1 : j + 1 = n := by
    rw [hz] at hdx
    have e : (1#64).toNat = 1 := rfl
    omega
  have hlt : (E.take n).length = n := by rw [List.length_take]; omega
  have hE' : ERep x.a.M g'.σ.store g'.ws (5 + w.nx + (E.take n).length) (E.take n) := by
    rw [hlt]
    refine ⟨by omega, fun i hi => ?_⟩
    rw [hlt] at hi
    have := hcp' (n - 1 - i) E[i] (by omega) (by rw [show n - 1 - (n - 1 - i) = i by omega]; exact List.getElem?_eq_getElem (by omega))
    rw [show 5 + w.nx + (n - 1 - i) = 5 + w.nx + n - 1 - i by omega] at this
    rw [List.getElem_take]
    exact this.mono (by omega)
  xcut (.laml g' w h (E.take n) L p)
  · refine ⟨hP'.same, hH'.regs.bare, ⟨ty, b, hv'⟩, by rw [hn', hlt]; exact Nat.le_refl _, hL, by rw [hlt]; omega, by rw [hlt, ← hj1]; exact hdi', h11, hE', hS'⟩
  · rw [hg', ← hy]; simp only [Cut.mem, MemF]; xsep hm
  · show w.steps * 2 ^ 40 + (2 ^ 36 + L.length) < w.steps * 2 ^ 40 + (2 ^ 37 + _); omega

set_option maxHeartbeats 4000000 in
/-- **A lambda at the head.** -/
theorem r_lam (g : St (KView.withEnv W)) (w : MW) (h : Handle) (E L : List MV) (p : MF) (ty b : Handle) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.lam g w h E L p ty b) := by
  xenter hk
  obtain ⟨hP, hH, hv, hS⟩ := hpre
  have hok := hP.rep.1
  have hcapA : g.xi.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  obtain ⟨n, hn⟩ : ∃ n, g.σ.store.lbr h = n := ⟨_, rfl⟩
  have hlb := hH.lbr
  have hlen := Lam.env_len hH.env
  obtain ⟨hnx, hn2⟩ := hH.area.nx
  have hc : maskEnvCap = 1787 := rfl
  have h31 := hH.args.1
  have h13 := hH.r13
  have hbx := hH.rbx
  rw [hn] at hlb
  have hul := (Lam.lam_node hok hv).2.1
  have hA := hP.units
  have hix : s.regs.rbx.toBitVec.toNat < g.xi.img.us.length := by rw [hbx]; omega
  obtain ⟨d, hd⟩ : ∃ d, BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (g.xi.img.us.getD s.regs.rbx.toBitVec.toNat 0#32 >>> 16))) = d := ⟨_, rfl⟩
  have hdn : d.toNat = n := by rw [← hd, hbx, Lam.rng hok hv]; exact hn
  have h0 : AtW x.a.A s.regs.rbp.toBitVec 0 0 := ⟨by rw [hP.rbp]; simp, by decide, by decide⟩
  have h4 : AtW x.a.A (s.regs.rbp.toBitVec + 32#64) 4 0 := ⟨by rw [hP.rbp], by decide, by decide⟩
  have a0 := h0.rd (n := 8) hP.rd (by decide)
  have a4 := h4.rd (n := 8) hP.rd (by decide)
  have b0 : 0 < g.ws.length := by rw [hP.len]; decide
  have b4 : 4 < g.ws.length := by rw [hP.len]; decide
  have hF := hH.toWalkS.frame
  show wpS _ _ _ _ (Satisfies (MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec))
  rw [memF_split, ← hP.r15]
  have hsum : (g.ws.getD 0 0#64 + d * 8#64 + 256#64).toNat = 296 + 8 * w.nx + 8 * n := by
    rw [hnx, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, hdn]; simp only [BitVec.toNat_ofNat]; omega
  have hrdi : s.regs.rbp.toBitVec + g.ws.getD 0 0#64 = x.a.A + BitVec.ofNat 64 (8 * (5 + w.nx)) := by
    rw [hP.rbp, hnx, show 40 + 8 * w.nx = 8 * (5 + w.nx) by omega]
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := g.xi.img.us) (by xent) hA (fun hUr => ?_)
  obtain ⟨rrh, arh⟩ := hUr.high s.regs.rbx.toBitVec hix
  refine ConLecheX86.F2.Store.Given.wpS_rd (rdA (A := x.a.A) rfl h0 (by xent) b0) (fun rw0 => ?_)
  refine ConLecheX86.F2.Store.Given.wpS_rd (rdA (A := x.a.A) rfl h4 (by xent) b4) (fun rw4 => ?_)
  xrun hk
  case ht =>
    rename_i hz
    have hL0 : L = [] := List.eq_nil_of_length_eq_zero (by rw [← h13, hz]; rfl)
    subst hL0
    xcut (.other g w h E [] p)
    · exact ⟨hP.same, hH.regs, Lam.congr hS (Lam.turn_other hv)⟩
    · show _ ⊨ MemF _ x R ra t _ _
      rw [memF_split, ← hP.r15]; xsep hm
    · show w.steps * 2 ^ 40 + 2 ^ 30 < w.steps * 2 ^ 40 + 2 ^ 38; omega
  case ht =>
    rename_i hz hgt
    have hL1 : 1 ≤ L.length := by
      rcases Nat.eq_zero_or_pos L.length with h0 | h0
      · rw [show s.regs.r13.toBitVec = 0#64 from BitVec.eq_of_toNat_eq (h13.trans h0)] at hz
        exact absurd hz (by decide)
      · exact h0
    rw [hd, BitVec.ult, hsum, decide_eq_true_eq] at hgt
    have e : (14336#64).toNat = 14336 := rfl
    xcut (.no g w)
    · exact ⟨hP.same, Lam.WalkS.no hH.toWalkS, Lam.to_no hS (Lam.turn_full hv hL1 (by rw [hn]; omega))⟩
    · show _ ⊨ MemF _ x R ra t _ _
      rw [memF_split, ← hP.r15]; xsep hm
    · show 2 < w.steps * 2 ^ 40 + 2 ^ 38; omega
  case ht =>
    rename_i hz hgt _ hd0
    have hL1 : 1 ≤ L.length := by
      rcases Nat.eq_zero_or_pos L.length with h0 | h0
      · rw [show s.regs.r13.toBitVec = 0#64 from BitVec.eq_of_toNat_eq (h13.trans h0)] at hz
        exact absurd hz (by decide)
      · exact h0
    rw [hd, BitVec.ult, hsum, decide_eq_false_iff_not] at hgt
    have e : (14336#64).toNat = 14336 := rfl
    rw [hd] at hd0
    have hn0 : n = 0 := by rw [← hdn, hd0]; rfl
    subst hn0
    have hS' := Lam.congr hS (Lam.turn_beta (E := E) (L := L) (p := p) (w := w) hv hL1 (by rw [hn]; omega))
    rw [hn, List.take_zero] at hS'
    xcut (.laml g w h [] L p)
    · refine ⟨hP.same, hH.regs.bare, ⟨ty, b, hv⟩, by rw [hn]; exact Nat.le_refl _, hL1, by simp only [List.length_nil]; omega, hrdi, hF,
        ⟨by simp only [List.length_nil]; omega, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, hS'⟩
    · show _ ⊨ MemF _ x R ra t _ _
      rw [memF_split, ← hP.r15]; xsep hm
    · show w.steps * 2 ^ 40 + (2 ^ 36 + L.length) < w.steps * 2 ^ 40 + 2 ^ 38; omega
  rename_i hz hgt _ hd0 _ _
  have hL1 : 1 ≤ L.length := by
    rcases Nat.eq_zero_or_pos L.length with h0 | h0
    · rw [show s.regs.r13.toBitVec = 0#64 from BitVec.eq_of_toNat_eq (h13.trans h0)] at hz
      exact absurd hz (by decide)
    · exact h0
  rw [hd, BitVec.ult, hsum, decide_eq_false_iff_not] at hgt
  have e : (14336#64).toNat = 14336 := rfl
  rw [hd] at hd0
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [show d = 0#64 from BitVec.eq_of_toNat_eq (hdn.trans h0)] at hd0
      exact absurd hd0 (by decide)
    · exact h0
  have hS' := Lam.congr hS (Lam.turn_beta (E := E) (L := L) (p := p) (w := w) hv hL1 (by rw [hn]; omega))
  xcut (.lamenv g w h E L p ty b 0)
  · refine ⟨hP.same, hH.regs, hv, hL1, by rw [hn]; exact hn0, by rw [hn]; omega, ?_, ?_, hrdi, hF, fun k v hk _ => absurd hk (Nat.not_lt_zero _), hS'⟩
    · dsimp only; rw [hd, hn]; exact hdn
    · dsimp only; rw [hd, hn]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, hdn, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; congr 1; omega
  · show _ ⊨ MemF _ x R ra t _ _
    rw [memF_split, ← hP.r15]; xsep hm
  · show w.steps * 2 ^ 40 + (2 ^ 37 + (g.σ.store.lbr h - 0)) < w.steps * 2 ^ 40 + 2 ^ 38
    rw [hn]; omega

end Regions

end ConLecheX86.F2.Prove.F7.Mask
