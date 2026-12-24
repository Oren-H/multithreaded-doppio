import ConLecheX86.F2.Prove.Head.RegRecrOld
import ConLecheX86.F2.Prove.Head.RPkFrame
import ConLecheX86.F2.Prove.Head.WmHeadLams
import ConLecheX86.F2.Prove.F7.UnfoldDefC
import ConLecheX86.F2.Prove.F7.Infer.Entry

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE resOH resH)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7.IotaB (BufCells)

namespace ConLecheX86.F2.Prove.Head

/-! ## The model, cut at the text's questions -/

section Model

variable {P : WmP} {s : MS} {σ : RState} {r : RcA} {m i : Nat}

/-- The state behind the second word of the place `i`. -/
def hotS (σ : RState) (i v : Nat) : RState := { σ with hm := { σ.hm with hot := σ.hm.hot.set i (hotW (σ.hm.hot.getD i 0#64).toNat v) } }

/-- Behind the application's node `p`: its head form. -/
def hotForm (P : WmP) (s : MS) (m i : Nat) (p : Handle) : RM Unit := do
  match ← P.C.head p P.d (s.sb - (s.a + m)) with
  | none => putHotV i s.t
  | some q => do
    putHotV i p
    P.C.keepHead p q

/-- Behind the arguments' look: the application's node. -/
def hotNode (P : WmP) (s : MS) (m i : Nat) : RM Unit := do
  let p ← P.C.apps s.t (s.A.nodesUp s.a m)
  let σ ← get
  if σ.store.lbr p ≠ 0 ∨ σ.store.hasFV p = true then putHotV i s.t else hotForm P s m i p

/-- Behind the first questions: are all the arguments built? -/
def hotLoop (P : WmP) (s : MS) (m i : Nat) : RM Unit := if (s.A.nodesUp s.a m).contains 0 then putHotV i s.t else hotNode P s m i

theorem make_mode (h : s.mode = 1) : rHotMake P s m i σ = .ok ((), σ) := by
  unfold rHotMake
  rw [ite_eq_left h]; rfl

theorem make_on (h : s.mode ≠ 1) (h1 : σ.hm.w.headOn ≠ 0) : rHotMake P s m i σ = .ok ((), σ) := by
  unfold rHotMake
  rw [ite_eq_right h, runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl), ite_eq_left h1]; rfl

theorem make_tower (h : s.mode ≠ 1) (h1 : σ.hm.w.headOn = 0) (h2 : (P.eager || !P.fe.ovl.isEmpty) = true) : rHotMake P s m i σ = .ok ((), σ) := by
  unfold rHotMake
  rw [ite_eq_right h, runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl), ite_eq_right (fun h => h h1), ite_eq_left h2]; rfl

theorem make_go (h : s.mode ≠ 1) (h1 : σ.hm.w.headOn = 0) (h2 : (P.eager || !P.fe.ovl.isEmpty) = false) : rHotMake P s m i σ = hotLoop P s m i σ := by
  unfold rHotMake
  rw [ite_eq_right h, runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl), ite_eq_right (fun h => h h1), ite_eq_right (by rw [h2]; decide)]
  rfl

theorem mem_nodesUp {A : Area} {a m : Nat} {x : Handle} (h : x ∈ A.nodesUp a m) : ∃ k, k < m ∧ x = A.h (a + k) := by
  unfold Area.nodesUp at h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  exact ⟨k, List.mem_range.mp hk, rfl⟩

theorem nodesUp_len (A : Area) (a m : Nat) : (A.nodesUp a m).length = m := by simp [Area.nodesUp]

theorem loop_zero {k : Nat} (hk : k < m) (h : s.A.h (s.a + k) = 0) : hotLoop P s m i σ = .ok ((), hotS σ i s.t) := by
  unfold hotLoop
  rw [ite_eq_left (by rw [List.contains_iff_mem]; exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, h⟩)]
  rfl

theorem loop_all (h : ∀ k, k < m → s.A.h (s.a + k) ≠ 0) : hotLoop P s m i σ = hotNode P s m i σ := by
  unfold hotLoop
  rw [ite_eq_right (fun hc => by
    obtain ⟨k, hk, e⟩ := mem_nodesUp (List.contains_iff_mem.mp hc)
    exact h k hk e.symm)]

theorem node_no {p : Handle} {σ1 : RState} (h : P.C.apps s.t (s.A.nodesUp s.a m) σ = .ok (p, σ1)) (hp : ¬ (σ1.store.lbr p = 0 ∧ σ1.store.hasFV p = false)) :
    hotNode P s m i σ = putHotV i s.t σ1 := by
  unfold hotNode
  rw [runBind h, runBind (show (get : RM RState) σ1 = .ok (σ1, σ1) from rfl), ite_eq_left]
  by_cases h0 : σ1.store.lbr p = 0
  · right; cases hf : σ1.store.hasFV p
    · exact absurd ⟨h0, hf⟩ hp
    · rfl
  · exact .inl h0

theorem node_yes {p : Handle} {σ1 : RState} (h : P.C.apps s.t (s.A.nodesUp s.a m) σ = .ok (p, σ1)) (hp : σ1.store.lbr p = 0 ∧ σ1.store.hasFV p = false) :
    hotNode P s m i σ = hotForm P s m i p σ1 := by
  unfold hotNode
  rw [runBind h, runBind (show (get : RM RState) σ1 = .ok (σ1, σ1) from rfl), ite_eq_right (fun hc => by
    rcases hc with hc | hc
    · exact hc hp.1
    · rw [hp.2] at hc; exact absurd hc (by decide))]

theorem form_none {p : Handle} {σ1 : RState} (h : P.C.head p P.d (s.sb - (s.a + m)) σ = .ok (none, σ1)) : hotForm P s m i p σ = putHotV i s.t σ1 := by
  unfold hotForm
  rw [runBind h]

theorem form_some {p q : Handle} {σ1 : RState} (h : P.C.head p P.d (s.sb - (s.a + m)) σ = .ok (some q, σ1)) : hotForm P s m i p σ = P.C.keepHead p q (hotS σ1 i p) := by
  unfold hotForm
  rw [runBind h]
  rfl

theorem rcMake_run {σ1 : RState} (h : rHotMake P s (r.mI + 1) i σ = .ok ((), σ1)) : rcMake P s r i σ = rcBack P s r σ1 := by
  unfold rcMake
  rw [runBind h]

end Model

/-! ## One half of a word of the table -/

theorem hotW_put (w : BitVec 64) (v : BitVec 32) : putW w 4 .W32 v = hotW w.toNat v.toNat := by
  rw [putW_hi32]
  apply BitVec.eq_of_toNat_eq
  have hv := v.isLt
  unfold hotW
  rw [BitVec.toNat_append, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero, Nat.shiftLeft_eq, Nat.mul_comm v.toNat (2 ^ 32), ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
  lia

/-- The address `e` is the second word of the place `i`. -/
structure IsHot (e S : BitVec 64) (i : Nat) : Prop where
  eq : e = S + 57671684#64 + BitVec.ofNat 64 (8 * i)

@[xside] theorem MemWr.hotV {P F : SepProp} {ea e S : BitVec 64} {ws : List (BitVec 64)} {i : Nat} {v : BitVec 32} (hk : ea = e) (hs : IsHot e S i) (h : P ⊢ (hotAt S ↦₆₄* ws) ∗ F)
    (hi : i < ws.length) : X86WP.MemWr (Satisfies P) ea .W32 v (Satisfies ((hotAt S ↦₆₄* ws.set i (hotW (ws.getD i 0#64).toNat v.toNat)) ∗ F)) := by
  subst hk
  have h1 := MemWr.of_words64_word (o := 4) (w := .W32) (v := v) h (by decide) hi
  rw [hotW_put] at h1
  rwa [show hotAt S + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 4 = ea by rw [hs.eq, hotAt_eq]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h1

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {lr : EnvV → Handle → Handle → Array Handle → RM Handle} {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

variable (W K C n y) in
/-- **What the making asks of its callees.** -/
structure HotCallees : Prop where
  apps : ∃ nd, nd + 48 ≤ cStackSlack ∧ (ConLecheX86.F2.Prove.F7.UnfoldDef.mkAppNK (KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "mk_app_n")
  appsF : ∀ f xs, (runP K C n y).C.apps f xs = Red.mkAppNF2 f xs
  head : (WmHead.wmHeadC W K (fun fe => (C fe y.e (K fe n y.e)).num) n).Meets 0 (Kraken.Labels.label! "wm_head")
  headF : ∀ p d k, (runP K C n y).C.head p d k = wmHeadHF2 y.fe (runP K C n y).C.num (K y.fe n y.e) p d k
  /-- a form that is made is a lambda without a loose variable -/
  headL : ∀ {p : Handle} {d k : Nat} {σ σ' : RState} {q : Handle}, 1 ≤ k → σ.store.WF → (runP K C n y).C.head p d k σ = .ok (some q, σ') →
    (∃ ty e, σ'.store.viewE? q = some (.lam ty e)) ∧ σ'.store.lbr q = 0
  put : ∃ np, np + 48 ≤ cStackSlack ∧ (ConLecheX86.F2.Prove.F7.Infer.Entry.wantPutK (KView.withEnv W) np).Meets 0 (Kraken.Labels.label! "kr_x_put")
  putF : ∀ p q, (runP K C n y).C.keepHead p q = wantPut1H y.e y.fe p q

variable (hs wm) in
/-- **The table of the heads that come back is none of the numbered walk's.** -/
def HotFree : Prop := ∀ (k : (KView.withEnv W).Kept) (ws : List (BitVec 64)), wm.gen (hs.setHot k ws) = wm.gen k ∧ wm.walk (hs.setHot k ws) = wm.walk k

/-- The ghost behind a half word of the table. -/
def G.hot (hs : W.Stk) (g : G W) (i v : Nat) : G W :=
  { g with σ := hotS g.σ i v, x := hs.setHots g.x ((hs.hots g.x).set i (hotW ((hs.hots g.x).getD i 0#64).toNat v)) }

/-- **At another place behind a half word of the table.** -/
theorem RcS.hot {g g' : G W} {r : RcA} {q : MachineData} (h : RcS K C wm n y t b g r g' q) {i v : Nat} (hv : LiveE g'.σ.store v) (h32 : v < 2 ^ 32)
    (hn : g'.w.nt = 0#64 ∨ HotFree hs wm) : RcS K C wm n y t b g r (g'.hot hs i v) q := by
  have hw := h.way
  obtain ⟨⟨e1, e2⟩, hl⟩ := hs.krep_hots hw.rep
  have hr : KRep (KView.withEnv W) y.fe (g'.hot hs i v).x (g'.hot hs i v).σ := by
    have h1 := hs.krep_setHots (ws := (hs.hots g'.x).set i (hotW ((hs.hots g'.x).getD i 0#64).toNat v)) hw.rep (by rw [List.length_set]) (fun x hx => by
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hl x (by rw [e1]; exact hx)
      · right
        have : (hotW ((hs.hots g'.x).getD i 0#64).toNat v).toNat / 2 ^ 32 = v := by
          unfold hotW
          rw [BitVec.toNat_ofNat]; lia
        rw [this]; exact hv)
    have e : (g'.hot hs i v).σ = { g'.σ with hm := { g'.σ.hm with hot := (hs.hots g'.x).set i (hotW ((hs.hots g'.x).getD i 0#64).toNat v) } } := by
      show hotS g'.σ i v = _
      unfold hotS
      rw [e1]
    rw [e]; exact h1
  refine { h with way := { hw with rep := hr, geom := hs.kgeom_setHots hw.geom (by rw [List.length_set]), note := ?_ } }
  show NoteOK wm g'.s.sb g'.w.nt g'.s.A g'.σ.store (hs.setHot g'.x.kept _)
  rcases hn with hn | hn
  · rw [hn]; exact NoteOK.zero
  · exact hw.note.step (fun _ _ _ => rfl) (hn _ _).1 (hn _ _).2 hw.rep.1.wf2 hw.rep.1.wf2 (Store.Ext.refl _)

/-- **The place `i` behind its address `p`**: its second word is in the table, and may be written. -/
theorem hot_place {S p : BitVec 64} {i : Nat} (hp : p = S + BitVec.ofNat 64 (8 * i)) (hi : i < 4096) (hw : WrOK (hotAt S) (8 * 4096)) :
    IsHot (p + 57671684#64) S i ∧ WrOK (p + 57671684#64) 4 := by
  have e : p + 57671684#64 = hotAt S + (BitVec.ofNat 64 (8 * i) + 4#64) := by
    rw [hp, hotAt_eq, show (57671684#64 : BitVec 64) = 57671680#64 + 4#64 from rfl]; ac_rfl
  refine ⟨⟨by rw [hp]; ac_rfl⟩, ?_⟩
  rw [e]
  refine hw.within ?_
  rw [X86WP.bv_add_sub_cancel_left]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

theorem wpS_hot {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {X F : SepProp} {S : BitVec 64} {ws : List (BitVec 64)} {i : Nat}
    (hs : IsHot (s.regs.rcx.toBitVec + 57671684#64) S i) (hw : WrOK (s.regs.rcx.toBitVec + 57671684#64) 4) (hi : i < ws.length)
    (h : wpS rest Q E s (Satisfies ((X ∗ (hotAt S ↦₆₄* ws.set i (hotW (ws.getD i 0#64).toNat (BitVec.setWidth 32 s.regs.rbx.toBitVec).toNat))) ∗ F))) :
    wpS (⸨prog|
      movl %ebx, 57671684(%rcx)⸩ ++ rest) Q E s (Satisfies ((X ∗ (hotAt S ↦₆₄* ws)) ∗ F)) := by
  have e : ∀ us : List (BitVec 64), ((X ∗ (hotAt S ↦₆₄* us)) ∗ F : SepProp) = (hotAt S ↦₆₄* us) ∗ (X ∗ F) := fun us => by ac_rfl
  rw [e] at h ⊢
  show wpS (_ :: rest) Q E s _
  xstep 1
  exact h

/-- The memory with the table apart. -/
theorem mem_hots (g : G W) : Mem y R ra t b g =
    ((hs.kRestH y.S y.B g.x ∗ (hotAt y.S ↦₆₄* hs.hots g.x)) ∗ KnotWords y.S y.lim g.φ y.e ∗ memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗
      (HwC b g.w ∗ AreaC b g.s.A) ∗ (WFrame ra t ∗ R)) := by
  unfold Mem
  rw [hs.kcells_hot]

theorem mem_hot (g : G W) (i v : Nat) : Mem y R ra t b (g.hot hs i v) =
    ((hs.kRestH y.S y.B g.x ∗ (hotAt y.S ↦₆₄* (hs.hots g.x).set i (hotW ((hs.hots g.x).getD i 0#64).toNat v))) ∗ KnotWords y.S y.lim g.φ y.e ∗
      memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗ (HwC b g.w ∗ AreaC b g.s.A) ∗ (WFrame ra t ∗ R)) := by
  unfold Mem
  show KCells (KView.withEnv W) y.S y.B (hs.setHots g.x _) ∗ _ = _
  rw [hs.kcells_setHots]
  rfl

set_option maxHeartbeats 1000000 in
/-- **A routine in the knot form called on the way**, at a rank of its own. -/
theorem wpS_knotF {α β : Type} {sig : KSig α β} {nk : Nat} {m : α → EnvV → Bool → RM β} {f : Int64}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp}
    (hf : (rmC (KView.withEnv W) sig m nk).Meets 0 f) (a : α) (hx : sig.xcells a = SepProp.emp) (hxa : sig.xacc a) (hu : sig.need + 48 ≤ cStackSlack)
    {l : Lab} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) {g' : G W} (w : Way wm y t b g g' s) (hnk : g'.φ ≤ nk)
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hmem : P ⊢ Mem y R ra t b g') (hregs : sig.regs g'.σ a (callEntry s 0).noMem) (hnt : g'.w.nt = 0#64)
    {post : MachineState → Prop} (hpost : EndsAt t R post) (hE : ∀ a s, post ⟨s, a⟩ → E a s)
    (hret : ∀ (s' : MachineData) (v : β) (σ' : RState) (x' : KImg (KView.withEnv W)) (φ' : Nat),
      m a y.fe y.e g'.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem → g'.σ.store.Ext σ'.store → φ' ≤ g'.φ →
      Way wm y t b g { g' with σ := σ', x := x', φ := φ' } (afterCall s s') →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (Mem y R ra t b { g' with σ := σ', x := x', φ := φ' }))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  obtain ⟨hal, hlo, harea⟩ := h.stk w.rsp (u := sig.need) hu
  have h14 : s.regs.r14.toBitVec = y.S := by rw [w.r14]; exact h.run.h14
  have h15 : s.regs.r15.toBitVec = y.B := by rw [w.r15]; exact h.run.h15
  refine wpS_callK (KView.withEnv W) htgt hf ⟨y.S, y.B, y.fe, g'.x, g'.σ, g'.φ, y.e, y.lo, y.lim, a⟩
    (F := (HwC b g'.w ∗ AreaC b g'.s.A) ∗ (WFrame ra t ∗ R)) ?_ h14 h15 hregs w.rep hnk
    (Nat.le_trans (Nat.le_trans w.fuel h.fuel) h.run.top) h.run.slack hlo (KAcc.of_geom h.acc w.geom) hxa harea hal w.df ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    simp only [Mem, KAt, hx, SepProp.emp_sepConj]
    rw [w.rsp]
    exact fun _ h => h
  · intro s' v σ' x' φ' h1 h2 h3 h4 h5 h6 h7
    refine wpS_conseq ?_ (hret s' v σ' x' φ' h1 h2 h5 h6
      ⟨w.rbp, w.rsp, rfl, w.r14, w.r15, h3, KGeom.trans w.geom h4, w.ext.trans h5, Nat.le_trans h6 w.fuel, KPadsKept.trans w.ext h5 w.pads h7,
        by show NoteOK wm _ g'.w.nt _ _ _; rw [hnt]; exact NoteOK.zero⟩)
    intro m hm
    refine Satisfies.mono ?_ hm
    simp only [Mem, KAt, hx, SepProp.emp_sepConj]
    rw [w.rsp]
    exact fun _ h => h
  · intro ra' a' s' hg hm'
    exact hE _ _ (hpost a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hg w.r14 w.r15 Kept.intro) (any_absorb (any_absorb hm')))

/-! ## The application built -/

omit [XHost] in
theorem nodes_buf {A : Area} (hA : A.Wf) {a m : Nat} (ham : a + m ≤ 1024) : (A.nodesUp a m).map (BitVec.ofNat 32) = (A.hp.drop a).take m := by
  have hl := hA.hp
  apply List.ext_getElem
  · rw [List.length_map, nodesUp_len, buf_len hA ham]
  · intro j h1 h2
    rw [List.length_map, nodesUp_len] at h1
    simp only [Area.nodesUp, List.map_map, List.getElem_map, List.getElem_range, Function.comp, List.getElem_take, List.getElem_drop, ofNat_h, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by lia)]
    rfl

set_option maxHeartbeats 1000000 in
/-- **`mk_app_n` called on the way**, its buffer the slots `a .. a + m - 1`. Behind it the walk's note says nothing: the text clears it. -/
theorem wpS_apps {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp}
    (hH : HotCallees W K C n y) {l : Lab} (hl : l ≠ .round) {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) {g' : G W} (w : Way wm y t b g g' s)
    (hA : g'.s.A.Wf) {f : Handle} {a m : Nat} (ham : a + m ≤ 1024) (hm0 : 0 < m) (hlf : LiveE g'.σ.store f) (hvs : ∀ k, k < m → LiveE g'.σ.store (g'.s.A.h (a + k)))
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr (Kraken.Labels.label! "mk_app_n").toBitVec)
    (hmem : P ⊢ Mem y R ra t b g') (hdi : s.regs.rdi.toBitVec.toNat = f) (hsi : s.regs.rsi.toBitVec = slotAt b a) (hdx : s.regs.rdx.toBitVec.toNat = 0)
    (hcx : s.regs.rcx.toBitVec.toNat = m) {post : MachineState → Prop} (hpost : EndsAt t R post) (hE : ∀ a s, post ⟨s, a⟩ → E a s)
    (hret : ∀ (s' : MachineData) (v : Handle) (σ' : RState) (x' : KImg (KView.withEnv W)) (φ' : Nat),
      (runP K C n y).C.apps f (g'.s.A.nodesUp a m) g'.σ = .ok (v, σ') → resH v σ' (afterCall s s').noMem → g'.σ.store.Ext σ'.store →
      Way wm y t b g { g' with σ := σ', x := x', φ := φ', w := { g'.w with nt := 0#64 } } (afterCall s s') →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (Mem y R ra t b { g' with σ := σ', x := x', φ := φ' }))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  obtain ⟨nd, hnd, hf⟩ := hH.apps
  obtain ⟨hal, hlo, harea⟩ := h.stk w.rsp (u := nd) hnd
  have h14 : s.regs.r14.toBitVec = y.S := by rw [w.r14]; exact h.run.h14
  have h15 : s.regs.r15.toBitVec = y.B := by rw [w.r15]; exact h.run.h15
  have hac := h.run.acc
  have hsn : (slotAt b a).toNat = b.toNat + 128 + 4 * a := by
    have := hac.2
    unfold slotAt Area.off
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hbuf := hp_buf (b := b) hA (a := a) (m := m) (show a < 1024 by lia)
  simp only [BufCells] at hbuf
  have hnb := nodes_buf hA ham
  have hnl := nodesUp_len g'.s.A a m
  refine wpS_callK (KView.withEnv W) htgt hf ⟨y.S, y.B, y.fe, g'.x, g'.σ, g'.φ, y.e, y.lo, y.lim, ⟨f, slotAt b a, g'.s.A.nodesUp a m⟩⟩
    (F := (HwC b g'.w ∗ (X86WP.Heap.pointsToWords32 (b + 128#64) (g'.s.A.hp.take a) ∗
        X86WP.Heap.pointsToWords32 (slotAt b a + BitVec.ofNat 64 (4 * ((g'.s.A.hp.drop a).take m).length)) ((g'.s.A.hp.drop a).drop m) ∗
        X86WP.Heap.pointsToWords32 (b + 8320#64) g'.s.A.rc)) ∗ (WFrame ra t ∗ R)) ?_ h14 h15 ?_ w.rep (Nat.le_trans (Nat.le_trans w.fuel h.fuel) h.run.top)
    (Nat.le_trans (Nat.le_trans w.fuel h.fuel) h.run.top) h.run.slack hlo (KAcc.of_geom h.acc w.geom) ?_ harea hal w.df ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    simp only [Mem, KAt, AreaC, ConLecheX86.Prove.F7.UnfoldDef.AppNA.xcells]
    rw [w.rsp, hbuf, hnb]
    xent
  · refine ⟨hdi, hsi, hdx, by rw [hnl]; exact hcx, hlf, fun x hx => ?_⟩
    obtain ⟨k, hk, rfl⟩ := mem_nodesUp hx
    exact hvs k hk
  · refine ⟨?_, ?_⟩
    · show RdOK (slotAt b a) (4 * (g'.s.A.nodesUp a m).length)
      rw [hnl]
      refine RdOK.of_wr (hac.1.within ?_)
      rw [slotAt, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
      unfold Area.off; lia
    · show (slotAt b a).toNat + 4 * (g'.s.A.nodesUp a m).length ≤ 2 ^ 64
      have := hac.2
      rw [hnl, hsn]; lia
  · intro s' v σ' x' φ' h1 h2 h3 h4 h5 h6 h7
    refine wpS_conseq ?_ (hret s' v σ' x' φ' (by rw [hH.appsF]; exact h1) h2 h5
      ⟨w.rbp, w.rsp, rfl, w.r14, w.r15, h3, KGeom.trans w.geom h4, w.ext.trans h5, Nat.le_trans h6 w.fuel, KPadsKept.trans w.ext h5 w.pads h7, NoteOK.zero⟩)
    intro m' hm
    refine Satisfies.mono ?_ hm
    simp only [Mem, KAt, AreaC, ConLecheX86.Prove.F7.UnfoldDef.AppNA.xcells]
    rw [w.rsp, hbuf, hnb]
    xent
  · intro ra' a' s' hg hm'
    exact hE _ _ (hpost a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hg w.r14 w.r15 Kept.intro) (any_absorb (any_absorb hm')))

end

end ConLecheX86.F2.Prove.Head
