import ConLecheX86.F2.Prove.F7.Mask.WalkMem
import ConLecheX86.F2.Prove.F7.Mask.WalkAppM
import ConLecheX86.F2.Prove.F7.ProjPair
import ConLecheX86.F2.Prove.F7.PairMeets2
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.F7.Spine
import ConLecheX86.F2.Prove.Head.ProjHead
import ConLecheX86.F2.Prove.Head.RegConstVal

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link ConLecheX86.Link.Head
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Mask.Pj
open_if_ns ConLecheX86.Prove
open ConLecheX86.F2.Prove.F7.Mask

variable [XHost] {V : KView} {np lv : Nat} {x : KArgs V WA} {t s s' : MachineData} {g : St V} {w w' : MW} {X Y : RM MNext} {r h : Handle} {E L : List MV} {p : MF}

/-! ## What stays between two cuts -/

/-- The frame at another state with the same frame registers. -/
theorem frSame (hp : PreF V np lv x t g s) (h1 : s'.regs.rsp = s.regs.rsp) (h2 : s'.regs.rbp = s.regs.rbp) (h3 : s'.regs.r14 = s.regs.r14) (h4 : s'.regs.r15 = s.regs.r15)
    (h5 : s'.df = false) (h6 : Kept t s') : PreF V np lv x t g s' where
  rsp := by rw [h1]; exact hp.rsp
  df := h5
  kept := h6
  bp := h2.trans hp.bp
  e14 := h3.trans hp.e14
  e15 := h4.trans hp.e15
  r14 := by rw [h3]; exact hp.r14
  r15 := by rw [h4]; exact hp.r15
  rbp := by rw [h2]; exact hp.rbp
  al := by rw [h1]; exact hp.al
  area := by rw [h1]; exact hp.area
  frd := by rw [h1]; exact hp.frd
  fwr := by rw [h1]; exact hp.fwr
  lim := hp.lim
  need := by rw [h1]; exact hp.need
  fuel := hp.fuel
  fuelx := hp.fuelx
  rep := hp.rep
  acc := hp.acc
  geom := hp.geom
  ext := hp.ext
  pads := hp.pads
  rd := hp.rd
  wr := hp.wr
  len := hp.len

omit [XHost] in
theorem argSame (ha : ArgS x lv g w L p s) (h1 : s'.regs.r13 = s.regs.r13) : ArgS x lv g w L p s' where
  toWalkS := ha.toWalkS
  r13 := by rw [h1]; exact ha.r13
  args := ha.args
  place := ha.place

/-! ## The equation -/

omit [XHost] in
theorem step_congr {g' : St V} (h : StepIs x lv g w X) (hX : X g.σ = Y g'.σ) : StepIs x lv g' w Y := Eq.trans h (bind_run hX)

omit [XHost] in
theorem step_disp {E' L' : List MV} {p' : MF} (h : StepIs x lv g w X) (hX : X g.σ = .ok (.disp r E' L' p' w, g.σ)) : DispIs x lv g w r E' L' p' :=
  Eq.trans h (bind_val hX)

omit [XHost] in
theorem step_ret {b : Bool} (h : StepIs x lv g w X) (hX : X g.σ = .ok (.ret b w', g.σ)) : EndIs x lv g b w' := Eq.trans h (bind_val hX)

omit [XHost] in
/-- The word `wait` where nothing has been refused for want of an answer. -/
theorem wait_iff (h : WalkS x lv g w) : (g.ws.getD 3 0#64 ≠ 0#64 ↔ w.wait = true) := by
  rw [h.area.wait.1, h.area.wait.2]; simp

variable {W : KView}

omit [XHost] in
/-- The stored range of a live node, as `cmpw $0, 2(..)` reads it. -/
theorem rng_iff {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} (hl : LiveE st h) :
    BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16) = 0#16 ↔ st.lbr h = 0 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  exact ⟨Head.cvRng_zero hok hv, Head.cvRng hok hv⟩

omit [XHost] in
theorem live_ix {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) : h < img.us.length ∧ h < 2 ^ 32 ∧ h ≠ 0 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨-, -, h2, h3, h4⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv
  have := Node.units_pos (.e v)
  omega

omit [XHost] in
theorem run_closed0 (h0 : g.σ.store.lbr r = 0) : maskClosed r L p w g.σ = .ok (.disp r [] L p w, g.σ) := by
  unfold maskClosed
  rw [bind_val (run_lbr r), ite_eq_left h0]; rfl

omit [XHost] in
theorem run_closed1 (h0 : g.σ.store.lbr r ≠ 0) : maskClosed r L p w g.σ = .ok (.ret false w, g.σ) := by
  unfold maskClosed
  rw [bind_val (run_lbr r), ite_eq_right h0]; rfl

theorem no_pre {x : KArgs (KView.withEnv W) WA} {g : St (KView.withEnv W)} (hF : PreF (KView.withEnv W) np lv x t g s') (hA : WalkS x lv g w) (h : EndIs x lv g false w) :
    Cut.pre W np lv x t (.no g w) s' := ⟨hF, wait_iff hA, h⟩

set_option maxHeartbeats 4000000 in
theorem r_closed {k : Nat} (hk : XInfixAt code k) (x : KArgs (KView.withEnv W) WA) (R : SepProp) (ra : Int64) (t : MachineData) (g : St (KView.withEnv W)) (w : MW) (r : Handle)
    (L : List MV) (p : MF) {post : MachineState → Prop} : (cuts W np lv x R ra t).Region post (.closed g w r L p) := by
  xenter hk
  obtain ⟨hF, hA, hax, hl, hS⟩ := hpre
  have hok := hF.rep.1
  have hcap : g.xi.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  obtain ⟨hlt, h32, -⟩ := live_ix hok hl
  have hB : RdOK s.regs.r15.toBitVec (4 * g.xi.img.us.length) := by rw [hF.r15]; exact (hF.acc.of_geom hF.geom).1.2.1
  have hbx := Spine.zext32 hax h32
  show wpS _ _ _ _ (SepProp.Satisfies (MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec))
  simp only [MemF]
  rw [Spine.KCells_eq, ← hF.r15]
  have hix : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat < g.xi.img.us.length := by rw [hbx]; exact hlt
  xrun hk
  ·
    rename_i hz
    rw [hbx, rng_iff hok hl] at hz
    xcut (.disp g w r [] L p)
    · exact ⟨frSame hF rfl rfl rfl rfl hF.df hF.kept, { toArgS := argSame hA rfl, rbx := hbx, live := hl, lbr := by rw [hz]; exact Nat.zero_le _, env := .inl rfl },
        step_disp hS (run_closed0 hz)⟩
    · show m ⊨ MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec
      simp only [MemF]; rw [Spine.KCells_eq, ← hF.r15]; exact hm
    · simp only [Cut.meas]; omega
  · rename_i hz
    rw [hbx] at hz
    have h0 : g.σ.store.lbr r ≠ 0 := fun h => by rw [(rng_iff hok hl).mpr h] at hz; exact absurd hz (by decide)
    xcut (.no g w)
    · exact no_pre (frSame hF rfl rfl rfl rfl hF.df hF.kept) hA.toWalkS (step_ret hS (run_closed1 h0))
    · show m ⊨ MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec
      simp only [MemF]; rw [Spine.KCells_eq, ← hF.r15]; exact hm
    · simp only [Cut.meas]; omega

/-- **The law of the kept values of constants**, as `wm_run` has it. -/
abbrev KvLaw (W : KView) : Prop := Head.Pj.KvLaw W

omit [XHost] in
theorem run_value_some (h0 : g.σ.constVal.get? h = some r) : valueW h L w g.σ = maskClosed r L .loop w g.σ := by
  unfold valueW
  rw [bind_val (show keptVal h g.σ = .ok (some r, g.σ) from congrArg (fun o => Except.ok (o, g.σ)) h0)]

omit [XHost] in
theorem run_value_none (h0 : g.σ.constVal.get? h = none) : valueW h L w g.σ = .ok (.ret false { w with wait := true }, g.σ) := by
  unfold valueW
  rw [bind_val (show keptVal h g.σ = .ok (none, g.σ) from congrArg (fun o => Except.ok (o, g.σ)) h0)]; rfl

set_option maxHeartbeats 4000000 in
theorem r_value {k : Nat} (hk : XInfixAt code k) (hKv : KvLaw W) (x : KArgs (KView.withEnv W) WA) (R : SepProp) (ra : Int64) (t : MachineData) (g : St (KView.withEnv W)) (w : MW)
    (h : Handle) (L : List MV) (c us : Handle) {post : MachineState → Prop} : (cuts W np lv x R ra t).Region post (.value g w h L c us) := by
  xenter hk
  obtain ⟨hF, hA, hv, hS⟩ := hpre
  have hok := hF.rep.1
  have hcap : g.xi.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  obtain ⟨-, -, -, hend, h32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv
  rw [Spine.units_const] at hend
  obtain ⟨hcv, hcl⟩ := hKv hF.rep.2.2.2.2 h ⟨c, us, ConLecheX86.Link.node?_of_viewE hv⟩
  rw [ConLecheX86.Prove.Kept.dec32_def, ConLecheX86.F2.Prove.Kept.cvalRead] at hcv
  have hB : RdOK s.regs.r15.toBitVec (4 * g.xi.img.us.length) := by rw [hF.r15]; exact (hF.acc.of_geom hF.geom).1.2.1
  have hix : s.regs.rbx.toBitVec.toNat + 7 < g.xi.img.us.length := by rw [hA.rbx]; exact hend
  show wpS _ _ _ _ (SepProp.Satisfies (MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec))
  simp only [MemF]
  rw [Spine.KCells_eq, ← hF.r15]
  xrun hk
  ·
    rename_i hz
    rw [hA.rbx] at hz
    have h7 : (g.xi.img.us.getD (h + 7) 0#32).toNat ≠ 0 := by
      intro h0
      rw [show g.xi.img.us.getD (h + 7) 0#32 = 0#32 from BitVec.eq_of_toNat_eq h0] at hz
      exact absurd hz (by decide)
    rw [ite_eq_right h7] at hcv
    xcut (.closed g w (g.xi.img.us.getD (h + 7) 0#32).toNat L .loop)
    · refine ⟨frSame hF rfl rfl rfl rfl hF.df hF.kept, argSame hA.toArgS rfl, ?_, hcl _ hcv, step_congr hS (run_value_some hcv)⟩
      rw [hA.rbx, BitVec.toNat_setWidth]
      have := (g.xi.img.us.getD (h + 7) 0#32).isLt
      omega
    · show m ⊨ MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec
      simp only [MemF]; rw [Spine.KCells_eq, ← hF.r15]; exact hm
    · simp only [Cut.meas]; omega
  · rename_i hz
    rw [hA.rbx] at hz
    rw [hz, ite_eq_left (by rfl)] at hcv
    xcut (.wait g w)
    · exact ⟨frSame hF rfl rfl rfl rfl hF.df hF.kept, step_ret hS (run_value_none hcv)⟩
    · show m ⊨ MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec
      simp only [MemF]; rw [Spine.KCells_eq, ← hF.r15]; exact hm
    · simp only [Cut.meas]; omega

/-- **The law of the kept weak head normal forms at a projection**: the memo is the node's unit 5 (0: none), its answers are live. -/
def T2Law (W : KView) : Prop :=
  ∀ {fe : EnvV} {img : StoreImg2} {kp : W.Kept} {σ : RState}, W.keptOK fe img kp σ → ∀ {u sn i e : Nat}, σ.store.viewE? u = some (.proj sn i e) →
    σ.t2.get? u = (if (img.us.getD (u + 5) 0#32).toNat = 0 then none else some (img.us.getD (u + 5) 0#32).toNat) ∧ ∀ r, σ.t2.get? u = some r → LiveE σ.store r

/-- A read fact that the step finds. -/
theorem rd_intro {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type}
    (hrd : X86WP.MemRd (Satisfies P) a w v) (h : X86WP.MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := h hrd

/-- A write fact that the step finds. -/
theorem wr_intro {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type}
    {M' : DataMem → Prop} (hwr : X86WP.MemWr (Satisfies P) a w v M') (h : X86WP.MemWr (Satisfies P) a w v M' → wpS p Q E s (Satisfies P)) :
    wpS p Q E s (Satisfies P) := h hwr

section Words
omit [XHost]
variable {A : BitVec 64} {ws : List (BitVec 64)} {P F : SepProp}

theorem place_off (hlv : lv ≤ maskLevels) : (A + BitVec.ofNat 64 (8 * frameAt lv) + 248#64 - A).toNat = 8 * (frameAt lv + 31) := by
  have e : A + BitVec.ofNat 64 (8 * frameAt lv) + 248#64 - A = BitVec.ofNat 64 (8 * (frameAt lv + 31)) := by
    rw [show 8 * (frameAt lv + 31) = 8 * frameAt lv + 248 by omega, ← BitVec.ofNat_add_ofNat]
    generalize BitVec.ofNat 64 (8 * frameAt lv) = a
    bv_omega
  have : lv ≤ 7 := hlv
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold frameAt; omega)]

/-- The place's word of the frame, read and written. -/
theorem rd_place (h : P ⊢ (A ↦₆₄* ws) ∗ F) (hl : ws.length = 2048) (hlv : lv ≤ maskLevels) :
    X86WP.MemRd (SepProp.Satisfies P) (A + BitVec.ofNat 64 (8 * frameAt lv) + 248#64) .W64 (ws.getD (frameAt lv + 31) 0#64) := by
  have : lv ≤ 7 := hlv
  have hr := X86WP.Heap.MemRd.of_words64_in_at (w := .W64) h (place_off hlv) (by simp only [Width.bytes]; omega) (by unfold frameAt; omega)
  rw [show 8 * (frameAt lv + 31) / 8 = frameAt lv + 31 by omega, show 8 * (8 * (frameAt lv + 31) % 8) = 0 by omega, BitVec.ushiftRight_zero] at hr
  exact hr

theorem wr_place {v : BitVec 64} (h : P ⊢ (A ↦₆₄* ws) ∗ F) (hl : ws.length = 2048) (hlv : lv ≤ maskLevels) :
    X86WP.MemWr (SepProp.Satisfies P) (A + BitVec.ofNat 64 (8 * frameAt lv) + 248#64) .W64 v (SepProp.Satisfies ((A ↦₆₄* ws.set (frameAt lv + 31) v) ∗ F)) := by
  have : lv ≤ 7 := hlv
  have hr := X86WP.Heap.MemWr.of_words64_in_at (w := .W64) (v := v) h (place_off hlv) (by simp only [Width.bytes]; omega) (by unfold frameAt; omega)
  rw [show 8 * (frameAt lv + 31) / 8 = frameAt lv + 31 by omega, show 8 * (frameAt lv + 31) % 8 = 0 by omega, putW_W64] at hr
  exact hr

theorem getD_set_ne {k i : Nat} {v : BitVec 64} (h : i ≠ k) : (ws.set k v).getD i 0#64 = ws.getD i 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem getD_set_eq {k : Nat} {v : BitVec 64} (h : k < ws.length) : (ws.set k v).getD k 0#64 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h]; rfl

end Words

abbrev setP (g : St V) (lv : Nat) (v : BitVec 64) : St V := { g with ws := g.ws.set (frameAt lv + 31) v }

theorem frSet {v : BitVec 64} (hp : PreF V np lv x t g s) : PreF V np lv x t (setP g lv v) s := { hp with len := by rw [List.length_set]; exact hp.len }

omit [XHost] in
theorem argSet {v : BitVec 64} {p' : MF} (ha : ArgS x lv g w L p s) (hp : placeR v p') : ArgS x lv (setP g lv v) w L p' s := by
  have h7 : lv ≤ 7 := ha.area.lv
  have hn : w.nx ≤ 1787 := ha.area.nx.2
  have hf : frameAt lv = 1792 + 32 * lv := rfl
  have hf' : frameAt (lv + 1) = 1792 + 32 * (lv + 1) := rfl
  have hl := ha.area.len
  have hw : ∀ i, i ≠ frameAt lv + 31 → (setP g lv v).ws.getD i 0#64 = g.ws.getD i 0#64 := fun i h => getD_set_ne h
  obtain ⟨hk1, hk2, hk3, hk4⟩ := ha.kept
  refine { area := ?_, nx := ha.nx, kept := ⟨by rw [List.length_set]; exact hl, ?_, ?_, ?_⟩, r13 := ha.r13, args := ⟨ha.args.1, fun i hi => ?_⟩, place := ?_ }
  · exact { len := by rw [List.length_set]; exact hl, nx := by rw [hw 0 (by omega)]; exact ha.area.nx, row := by rw [hw 1 (by omega)]; exact ha.area.row,
            steps := by rw [hw 2 (by omega)]; exact ha.area.steps, wait := by rw [hw 3 (by omega)]; exact ha.area.wait,
            frame := by rw [hw 4 (by omega)]; exact ha.area.frame, lv := ha.area.lv }
  · rw [hw 4 (by omega)]; exact hk2
  · intro i h1 h2
    have := ha.nx
    rw [hw i (by omega)]; exact hk3 i h1 h2
  · intro i h1
    rw [hw i (by omega)]; exact hk4 i h1
  · have h31 := ha.args.1
    rw [hw _ (by omega)]
    exact (ha.args.2 i hi).keep (LKeep.refl _) fun k h1 h2 => hw k (by omega)
  · rw [show (setP g lv v).ws = g.ws.set (frameAt lv + 31) v from rfl, getD_set_eq (by omega)]; exact hp

omit [XHost] in
theorem run_field_none {fe : EnvV} {u : Handle} (h0 : g.σ.t2.get? u = none) : maskFieldF2 fe u L p w g.σ = .ok (.ret false { w with wait := true }, g.σ) := by
  unfold maskFieldF2
  rw [bind_val (show (get : RM RState) g.σ = .ok (g.σ, g.σ) from rfl)]
  simp only [h0]; rfl

omit [XHost] in
theorem run_field_some {fe : EnvV} {u : Handle} (h0 : g.σ.t2.get? u = some r) :
    maskFieldF2 fe u L p w g.σ = (if r = u then maskStuckF2 fe u L p w else maskClosed r L p.next w) g.σ := by
  unfold maskFieldF2
  rw [bind_val (show (get : RM RState) g.σ = .ok (g.σ, g.σ) from rfl)]
  simp only [h0]

set_option maxHeartbeats 4000000 in
theorem r_ask {k : Nat} (hk : XInfixAt code k) (hKt : T2Law W) (x : KArgs (KView.withEnv W) WA) (R : SepProp) (ra : Int64) (t : MachineData) (g : St (KView.withEnv W)) (w : MW)
    (u : Handle) (L : List MV) (p : MF) {post : MachineState → Prop} : (cuts W np lv x R ra t).Region post (.ask g w u L p) := by
  xenter hk
  obtain ⟨hF, hA, hax, ⟨sn, i, e, hv⟩, h0, hS⟩ := hpre
  have hok := hF.rep.1
  have hcap : g.xi.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  obtain ⟨-, -, -, hend, h32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv
  rw [show (Node.e (NodeE.proj sn i e)).units = 8 from rfl] at hend
  obtain ⟨ht2, hcl⟩ := hKt hF.rep.2.2.2.2 hv
  have hB : RdOK s.regs.r15.toBitVec (4 * g.xi.img.us.length) := by rw [hF.r15]; exact (hF.acc.of_geom hF.geom).1.2.1
  have hix : s.regs.rax.toBitVec.toNat + 5 < g.xi.img.us.length := by rw [hax]; omega
  have hbx := Spine.zext32 hax h32
  have hrd := hF.rd
  have hwr := hF.wr
  have hlen := hF.len
  rw [← hF.rbp] at hrd hwr
  show wpS _ _ _ _ (SepProp.Satisfies (MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec))
  simp only [MemF]
  rw [Spine.KCells_eq, ← hF.r15, ← hF.rbp]
  xstep 8
  ·
    rename_i hz
    rw [hax] at hz
    rw [hz, ite_eq_left (by rfl)] at ht2
    xcut (.wait g w)
    · exact ⟨frSame hF rfl rfl rfl rfl hF.df hF.kept, step_ret hS (run_field_none ht2)⟩
    · show m ⊨ MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec
      simp only [MemF]; rw [Spine.KCells_eq, ← hF.r15, ← hF.rbp]; exact hm
    · simp only [Cut.meas]; omega
  ·
    rename_i hz he
    rw [hax] at hz he
    have hz' : (g.xi.img.us.getD (u + 5) 0#32).toNat ≠ 0 := by
      intro h; rw [show g.xi.img.us.getD (u + 5) 0#32 = 0#32 from BitVec.eq_of_toNat_eq h] at hz; exact absurd hz (by decide)
    have he' : (g.xi.img.us.getD (u + 5) 0#32).toNat = u := by rw [← he, BitVec.toNat_setWidth, hax]; exact Nat.mod_eq_of_lt h32
    rw [ite_eq_right hz', he'] at ht2
    xcut (.stuck g w u L p)
    · exact ⟨frSame hF rfl rfl rfl rfl hF.df hF.kept, { toArgS := argSame hA rfl, rbx := hbx, live := hcl _ ht2 },
        step_congr hS ((run_field_some ht2).trans (by simp only [↓reduceIte]))⟩
    · show m ⊨ MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec
      simp only [MemF]; rw [Spine.KCells_eq, ← hF.r15, ← hF.rbp]; exact hm
    · simp only [Cut.meas]; omega
  rename_i hz he
  rw [hax] at hz he ⊢
  have hz' : (g.xi.img.us.getD (u + 5) 0#32).toNat ≠ 0 := by
    intro h; rw [show g.xi.img.us.getD (u + 5) 0#32 = 0#32 from BitVec.eq_of_toNat_eq h] at hz; exact absurd hz (by decide)
  have he' : (g.xi.img.us.getD (u + 5) 0#32).toNat ≠ u := by
    intro h
    have : BitVec.setWidth 32 s.regs.rax.toBitVec = g.xi.img.us.getD (u + 5) 0#32 :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, hax, h]; exact Nat.mod_eq_of_lt h32)
    rw [this, beq_self_eq_true] at he; exact absurd he (by decide)
  rw [ite_eq_right hz'] at ht2
  have hS2 : StepIs x lv g w (maskClosed (g.xi.img.us.getD (u + 5) 0#32).toNat L p.next w) := step_congr hS ((run_field_some ht2).trans (by simp only [he', ↓reduceIte]))
  have hax' : (BitVec.setWidth 64 (g.xi.img.us.getD (u + 5) 0#32)).toNat = (g.xi.img.us.getD (u + 5) 0#32).toNat := by
    rw [BitVec.toNat_setWidth]; have := (g.xi.img.us.getD (u + 5) 0#32).isLt; omega
  have hlive := hcl _ ht2
  have h7 : lv ≤ 7 := hA.area.lv
  have hr11 := hA.area.frame
  rw [← hF.rbp] at hr11
  rw [hr11]
  have hok1 : RdOK (s.regs.rbp.toBitVec + BitVec.ofNat 64 (8 * frameAt lv) + 248#64) 8 := RdOK.within hrd (by rw [place_off h7]; unfold frameAt; omega)
  have hok2 : WrOK (s.regs.rbp.toBitVec + BitVec.ofNat 64 (8 * frameAt lv) + 248#64) 8 := WrOK.within hwr (by rw [place_off h7]; unfold frameAt; omega)
  refine rd_intro (rd_place (F := ?_) (by xent) hlen h7) (fun hrdP => ?_)
  xstep 2
  ·
    rename_i hz0
    have hp : p.next = p := by
      cases p with
      | loop => rw [show g.ws.getD (frameAt lv + 31) 0#64 = 0#64 from hA.place] at hz0; exact absurd hz0 (by decide)
      | _ => rfl
    rw [hp] at hS2
    xcut (.closed g w (g.xi.img.us.getD (u + 5) 0#32).toNat L p)
    · exact ⟨frSame hF rfl rfl rfl rfl hF.df hF.kept, argSame hA rfl, hax', hlive, hS2⟩
    · show m ⊨ MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec
      simp only [MemF]; rw [Spine.KCells_eq, ← hF.r15, ← hF.rbp]; exact hm
    · simp only [Cut.meas]; omega
  rename_i hz0
  have hp : p = .loop := by
    have h2 := hA.place
    cases p with
    | loop => rfl
    | field => rw [show g.ws.getD (frameAt lv + 31) 0#64 = 32#64 from h2] at hz0; exact absurd hz0 (by decide)
    | new => exact absurd hz0 h2.1
  subst hp
  clear hrdP
  refine wr_intro (wr_place (v := 32#64) (F := ?_) (by xent) hlen h7) (fun hwrP => ?_)
  xrun hk
  xcut (.closed (setP g lv 32#64) w (g.xi.img.us.getD (u + 5) 0#32).toNat L .field)
  · exact ⟨frSet (frSame hF rfl rfl rfl rfl hF.df hF.kept), argSet (argSame hA rfl) rfl, hax', hlive, hS2⟩
  · show m ⊨ MemF (KView.withEnv W) x R ra t (setP g lv 32#64) s.regs.rsp.toBitVec
    simp only [MemF]; rw [Spine.KCells_eq, ← hF.r15, ← hF.rbp]; xsep hm
  · simp only [Cut.meas]; omega

section Steps
omit [XHost]

variable {fe : EnvV} {sn i e : Nat}

/-- One turn at a projection: closed as it stands. -/
theorem run_proj0 (hv : g.σ.store.viewE? h = some (.proj sn i e)) (h0 : g.σ.store.lbr h = 0) : maskStepF2 fe h E L p w g.σ = maskFieldF2 fe h L p w g.σ := by
  unfold maskStepF2
  rw [bind_val (run_view hv)]
  dsimp only
  rw [bind_val (run_lbr h), ite_eq_left h0]

/-- One turn at a projection whose structure is closed, or is a variable's closed value. -/
theorem run_proj1 {f : Nat} (hv : g.σ.store.viewE? h = some (.proj sn i e)) (h0 : g.σ.store.lbr h ≠ 0) (hs : maskStruct e E g.σ = .ok (some f, g.σ)) :
    maskStepF2 fe h E L p w g.σ = (mkProjHF2 sn i f >>= fun u => maskFieldF2 fe u L p w) g.σ := by
  unfold maskStepF2
  rw [bind_val (run_view hv)]
  dsimp only
  rw [bind_val (run_lbr h), ite_eq_right h0, bind_val hs]

theorem run_proj_no (hv : g.σ.store.viewE? h = some (.proj sn i e)) (h0 : g.σ.store.lbr h ≠ 0) (hs : maskStruct e E g.σ = .ok (none, g.σ)) :
    maskStepF2 fe h E L p w g.σ = .ok (.ret false w, g.σ) := by
  unfold maskStepF2
  rw [bind_val (run_view hv)]
  dsimp only
  rw [bind_val (run_lbr h), ite_eq_right h0, bind_val hs]; rfl

theorem struct_closed (h0 : g.σ.store.lbr e = 0) : maskStruct e E g.σ = .ok (some e, g.σ) := by
  unfold maskStruct; rw [bind_val (run_lbr e), ite_eq_left h0]; rfl

theorem struct_other {v : NodeE} (h0 : g.σ.store.lbr e ≠ 0) (hv : g.σ.store.viewE? e = some v) (hn : ∀ j, v ≠ .bvar j) : maskStruct e E g.σ = .ok (none, g.σ) := by
  unfold maskStruct
  rw [bind_val (run_lbr e), ite_eq_right h0, bind_val (run_view hv)]
  cases v with
  | bvar j => exact absurd rfl (hn j)
  | _ => rfl

theorem struct_hole {j k : Nat} (h0 : g.σ.store.lbr e ≠ 0) (hv : g.σ.store.viewE? e = some (.bvar j)) (hj : E[j]? = some (.hole k)) :
    maskStruct e E g.σ = .ok (none, g.σ) := by
  unfold maskStruct
  rw [bind_val (run_lbr e), ite_eq_right h0, bind_val (run_view hv)]
  dsimp only
  rw [hj]; rfl

theorem struct_clo {j t' : Nat} {V' : List MV} {o : Bool} (h0 : g.σ.store.lbr e ≠ 0) (hv : g.σ.store.viewE? e = some (.bvar j)) (hj : E[j]? = some (.clo t' V' o)) :
    maskStruct e E g.σ = .ok ((if g.σ.store.lbr t' = 0 then some t' else none), g.σ) := by
  unfold maskStruct
  rw [bind_val (run_lbr e), ite_eq_right h0, bind_val (run_view hv)]
  dsimp only
  rw [hj]
  dsimp only
  rw [bind_val (run_lbr t')]
  split <;> rfl

end Steps

attribute [local xside] rdA rdAhi rdAlo wrA

set_option maxHeartbeats 4000000 in
theorem r_proj {k : Nat} (hk : XInfixAt code k) (x : KArgs (KView.withEnv W) WA) (R : SepProp) (ra : Int64) (t : MachineData) (g : St (KView.withEnv W)) (w : MW)
    (h : Handle) (E L : List MV) (p : MF) (sn i e : Nat) {post : MachineState → Prop} : (cuts W np lv x R ra t).Region post (.proj g w h E L p sn i e) := by
  xenter hk
  obtain ⟨hF, hA, hv, hS⟩ := hpre
  have hok := hF.rep.1
  have hcap : g.xi.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  obtain ⟨-, -, -, hend, h32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv
  rw [show (Node.e (NodeE.proj sn i e)).units = 8 from rfl] at hend
  obtain ⟨-, -, hle, -, -, -⟩ := ProjPair.proj_facts hok hv
  obtain ⟨ve, hve⟩ := Option.isSome_iff_exists.mp hle
  obtain ⟨-, hp3, -, -⟩ := ProjPair.Pair.proj_units hok hv
  obtain ⟨hltE, h32E, -⟩ := live_ix hok hle
  have hrg := ConLecheX86.F2.Prove.Walk.lbr_proj hok.wf hv
  have hB := hF.units
  have hbx := hA.rbx
  have hbx' := Spine.zext32 hbx h32
  have hix : s.regs.rbx.toBitVec.toNat + 3 < g.xi.img.us.length := by rw [hbx]; omega
  have hix0 : s.regs.rbx.toBitVec.toNat < g.xi.img.us.length := by omega
  have hza : (BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = e := by
    rw [hbx, hp3]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext h32E
  clear hp3
  have hback : ∀ m : DataMem, (m ⊨ (((((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec)) ∗
      (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec g.xi.img.us ∗ ConLecheX86.F2.Prove.F7.Binders.KRest (KView.withEnv W) x.S s.regs.r15.toBitVec g.xi) ∗
        KnotWords x.S x.lim g.φ x.e ∗ (x.a.A ↦₆₄* g.ws) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)))) →
      m ⊨ MemF (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec := fun m hm => by rw [memF_split, ← hF.r15]; exact hm
  simp only [Cut.mem]
  rw [memF_split, ← hF.r15]
  xstep 4
  ·
    rename_i hz
    rw [hbx, rng_iff hok hA.live] at hz
    xcut (.ask g w h L p)
    · exact ⟨hF.same, hA.toArgS.regs, hbx', ⟨sn, i, e, hv⟩, hz, step_congr hS (run_proj0 hv hz)⟩
    · exact hback _ hm
    · simp only [Cut.meas]; omega
  rename_i hz
  rw [hbx] at hz
  have h0 : g.σ.store.lbr h ≠ 0 := fun h' => by rw [(rng_iff hok hA.live).mpr h'] at hz; exact absurd hz (by decide)
  clear hz
  obtain ⟨X, hX⟩ : ∃ X, X = BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32) := ⟨_, rfl⟩
  rw [← hX] at hza
  have hi2 : X.toNat < g.xi.img.us.length := by rw [hza]; exact hltE
  xstep 1
  rw [← hX]
  clear hX
  xstep 2
  ·
    rename_i hz
    rw [hza, rng_iff hok hle] at hz
    xcut (.projn g w h L p sn i e e)
    · exact ⟨hF.same, hA.bare.regs, hv, hza, hle, hz, step_congr hS (run_proj1 hv h0 (struct_closed hz))⟩
    · exact hback _ hm
    · simp only [Cut.meas]; omega
  rename_i hz
  rw [hza] at hz
  have he0 : g.σ.store.lbr e ≠ 0 := fun h' => by rw [(rng_iff hok hle).mpr h'] at hz; exact absurd hz (by decide)
  clear hz
  xstep 2
  ·
    rename_i hz
    xcut (.no g w)
    · exact no_pre (hF.same) hA.toWalkS (step_ret hS (run_proj_no hv h0 (struct_other he0 hve
        (Infer.Body.App.tag1_not_bvar hok hve (by rw [← hza]; exact hz)))))
    · exact hback _ hm
    · simp only [Cut.meas]; omega
  rename_i hz
  obtain ⟨n, rfl⟩ := Infer.Body.App.tag1_bvar hok hve (by rw [← hza]; exact hz)
  clear hz
  have hnx := hA.area.nx.2
  obtain ⟨hw, hsa⟩ := bvar_node hok hve
  have hn := var_lt hok.wf hve (by rw [← hrg]; exact hA.lbr) hA.env hnx
  obtain ⟨j, h2, hV⟩ := var_at (n := u64At g.xi.img.us (X.toNat + 2)) hA.env hn hnx (by rw [hza]; exact hw)
  have hE : E[n]? = some E[n] := List.getElem?_eq_getElem hn
  have a1 := h2.rd (n := 4) hF.rd (by decide)
  have b1 : j < g.ws.length := by rw [hF.len]; exact h2.lt
  have hi3 : X.toNat + 3 < g.xi.img.us.length := by rw [hza]; exact hsa
  clear hw
  have hlo := hV.lo hA.area.row.2.2 (by have hc : maskEnvCap = 1787 := rfl; omega) hF.lt32
  xstep 3
  obtain ⟨Y, hY⟩ : ∃ Y, Y = BitVec.setWidth 32 (g.ws.getD j 0#64) := ⟨_, rfl⟩
  rw [← hY] at hlo ⊢
  clear hY a1 b1 h2 hi3
  have hY32 : (BitVec.setWidth 64 Y).toNat = Y.toNat := by rw [BitVec.toNat_setWidth]; have := Y.isLt; omega
  xstep 2
  ·
    rename_i hz
    rw [hz] at hlo
    have hh : ∃ i', E[n] = .hole i' := by
      cases hEn : E[n] with
      | hole i' => exact ⟨i', rfl⟩
      | clo t' V' o' =>
        rw [hEn] at hlo hV
        exact absurd hlo.symm (live_ix hok hV.clo_inv.1).2.2
    obtain ⟨i', hh⟩ := hh
    xcut (.no g w)
    · exact no_pre hF.same hA.toWalkS (step_ret hS (run_proj_no hv h0 (struct_hole he0 hve (by rw [hE, hh]))))
    · exact hback _ hm
    · simp only [Cut.meas]; omega
  rename_i hz
  have hc : ∃ t' V' o', E[n] = .clo t' V' o' := by
    cases hEn : E[n] with
    | hole i' =>
      rw [hEn] at hlo
      rw [show Y = 0#32 from BitVec.eq_of_toNat_eq hlo] at hz
      exact absurd hz (by decide)
    | clo t' V' o' => exact ⟨t', V', o', rfl⟩
  clear hz
  obtain ⟨t', V', o', hc⟩ := hc
  rw [hc] at hlo hV hE
  have hlo' : Y.toNat = t' := hlo
  have ht' := hV.clo_inv.1
  have hYt : (BitVec.setWidth 64 Y).toNat = t' := hY32.trans hlo'
  have hi4 : (BitVec.setWidth 64 Y).toNat < g.xi.img.us.length := by rw [hYt]; exact (live_ix hok ht').1
  have hst := struct_clo he0 hve hE
  xrun hk
  ·
    rename_i hz
    rw [hYt] at hz
    have ht0 : g.σ.store.lbr t' ≠ 0 := fun h' => by rw [(rng_iff hok ht').mpr h'] at hz; exact absurd hz (by decide)
    rw [ite_eq_right ht0] at hst
    xcut (.no g w)
    · exact no_pre hF.same hA.toWalkS (step_ret hS (run_proj_no hv h0 hst))
    · exact hback _ hm
    · simp only [Cut.meas]; omega
  · rename_i hz
    rw [hYt, rng_iff hok ht'] at hz
    rw [ite_eq_left hz] at hst
    xcut (.projn g w h L p sn i e t')
    · exact ⟨hF.same, hA.bare.regs, hv, hYt, ht', hz, step_congr hS (run_proj1 hv h0 hst)⟩
    · exact hback _ hm
    · simp only [Cut.meas]; omega

end ConLecheX86.F2.Prove.F7.Mask.Pj
